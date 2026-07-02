/*
 * Original source from:
 *   git@github.com:NikolaKozina/j2534.git
 *
 * Fork modifications by:
 *   Denis Ryndine <dry@ghostintuit.com>
 *   Ghost Intuit Pty Ltd
 *
 * This fork includes refactoring, protocol handling changes,
 * periodic-message support, and OpenPort/Tactrix behaviour fixes.
 *
 * Notes and limitations:
 *   - Tactrix protocol details were inferred from testing; no
 *     official protocol specification was available.
 *
 *   - Development and testing focused primarily on CAN
 *     communication support.
 *
 *   - Other protocols may be incomplete, unimplemented,
 *     incompatible, or untested.
 *
 *   - Behaviour may differ from the original implementation,
 *     including communication sequences and timing.
 *
 *   - Tested primarily on:
 *         Host OS: Linux x86_64
 *         Device : Tactrix OpenPort 2.0
 *         FW ver : 1.17.4877
 *
 * This file remains subject to the original project license.
 * Refer to the upstream repository for the original version.
 */
/*
  Copyright (C) 2022
  Authors: NikolaKozina
			Dale Schultz

  You are free to use this software for any purpose, but please keep
  acknowledge where it came from!

  Before using this library, remove the SD card from the Openport 2.0

  On Linux, USB device requires write permission, add a udev rule entry in /etc/udev/rules.d/
  with the contents such as this to allow write access:
  SUBSYSTEM=="usb", ATTRS{idVendor}=="0403", ATTR{idProduct}=="cc4d", GROUP="dialout", MODE="0666"
  User must be a member of the dialout group on the system

  On Windows, the Openport 2.0 system driver has to be changed from the one provided by
  Tactrix to WinUSB.  The easiest way to complete this is to use Zadig (https://zadig.akeo.ie/).

  To enable runtime debug logging to a file, create an environment variable
  with the name LOG_ENABLE and set it to the path and filename to write to.
  To enable libusb messages, create a LIBUSB_DEBUG environment variable and set libusb
  message verbosity:
	NONE = 0, ERROR = 1, WARNING = 2, INFO = 3, DEBUG = 4

  If linked with libusb version 1.0.10 thru 1.0.12, define a preprocessor symbol LIBUSB1010  before
  compilation to enable libusb library version reporting in this library's version info string.
 */

#include "j2534.h"
#include <errno.h>
#include <libusb.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <ctype.h>

#ifdef _MSC_VER
BOOL APIENTRY DllMain(HMODULE hModule, DWORD ul_reason_for_call, LPVOID lpReserved) { return TRUE; }
#endif

// LIBUSBX_API_VERSION is available in libusb version 1.0.13 and later
#if defined(LIBUSB_API_VERSION) || defined(LIBUSBX_API_VERSION) || defined(LIBUSB1010)
#define GET_LIBUSB_VERSION
#endif

#define MAX_LEN	80+80	  // Maximum length of small data message
#define LE_LEN	80	    // Maximum length of an error message string
#define LM_LEN 256	    // Maximum length of writelog() message

#define TACTRIX_MAX_CMD_RESP 32
#define TACTRIX_EXT_ID_FLAG  0x00000100UL

typedef struct _connection
{
	uint8_t device_id;
	unsigned long channel_id;   /* J2534-facing channel handle. Currently equals protocol_id. */
	unsigned long protocol_id;  /* J2534 protocol ID used on PassThruConnect. */
	uint8_t channel_ch;         /* Tactrix ASCII channel char used in USB commands, e.g. '5'. */
	struct libusb_context *ctx;
	struct libusb_device_handle *dev_handle;
} connection_t;

typedef struct _endpoint
{
	uint8_t intf_num;
	uint8_t addr_in;
	uint8_t addr_out;
} endpoint_t;

typedef struct _fifo_msg
{
	PASSTHRU_MSG *pt_msg;
	struct _fifo_msg *next_in_q;
} fifo_msg_t;

const char *DELIMITERS = " \r\n";
const uint16_t VENDOR_ID = 0x0403;
const uint16_t PRODUCT_ID = 0xcc4d;
#define TACTRIX_CH_ISO9141  ((uint8_t)'3')
#define TACTRIX_CH_ISO14230 ((uint8_t)'4')
#define TACTRIX_CH_CAN      ((uint8_t)'5')
#define TACTRIX_CH_ISO15765 ((uint8_t)'6')
int8_t LAST_ERROR[LE_LEN];
int littleEndian = TRUE;
int write_log = FALSE;
int8_t log_msg[LM_LEN];
char fw_version[MAX_LEN];
FILE *logfile;
connection_t con[1];
endpoint_t endpoint[1];
fifo_msg_t *fifo_head = NULL;

static unsigned long tactrix_req_id = 1;

#define TACTRIX_WRITE_REQ_MIN     1UL
#define TACTRIX_WRITE_REQ_MAX     64UL
#define TACTRIX_WRITE_REQ_COUNT   64U
#define TACTRIX_RX_STATUS_TX_CONFIRM 0x00000001UL

/*Forwared declare. */
static void writelog(const char *str);
static void writelogpassthrumsg(const PASSTHRU_MSG *msg);
static int queue_msg(PASSTHRU_MSG *mBuf);

typedef struct _tactrix_write_req
{
	int in_use;
	unsigned long request_id;
	PASSTHRU_MSG msg;
} tactrix_write_req_t;

static tactrix_write_req_t tactrix_write_reqs[TACTRIX_WRITE_REQ_COUNT];
static uint64_t tactrix_write_req_busy_mask = 0;

static PASSTHRU_MSG *tactrix_pending_ar_msg = NULL;
static unsigned int tactrix_pending_ar_valid = FALSE;

static void tactrix_clear_pending_ar(void)
{
	if (tactrix_pending_ar_msg)
		free(tactrix_pending_ar_msg);

	tactrix_pending_ar_msg = NULL;
	tactrix_pending_ar_valid = FALSE;
}

static int tactrix_store_pending_ar(PASSTHRU_MSG *msg)
{
	if (!msg)
		return FALSE;

	/* Only one ar<> can be pending. If this ever happens, release the old
	 * pending frame as normal RX before replacing it, preserving ordering.
	 */
	if (tactrix_pending_ar_valid && tactrix_pending_ar_msg)
	{
		if (!queue_msg(tactrix_pending_ar_msg))
			return FALSE;
	}

	tactrix_pending_ar_msg = msg;
	tactrix_pending_ar_valid = TRUE;

	if (write_log)
		writelog("\tStored pending ar<> while waiting for immediate aro on next read\n");

	return TRUE;
}

static int tactrix_queue_pending_ar_as_rx(void)
{
	PASSTHRU_MSG *msg;

	if (!tactrix_pending_ar_valid || !tactrix_pending_ar_msg)
		return TRUE;

	msg = tactrix_pending_ar_msg;
	tactrix_pending_ar_msg = NULL;
	tactrix_pending_ar_valid = FALSE;

	if (write_log)
		writelog("\tPending ar<> did not match next aro; queueing as normal RX\n");

	if (!queue_msg(msg))
	{
		free(msg);
		return FALSE;
	}

	return TRUE;
}


static int tactrix_is_channel_response(uint8_t response_ch)
{
	return response_ch == con->channel_ch;
}

static void tactrix_clear_write_req_slot(unsigned int idx)
{
	if (idx >= TACTRIX_WRITE_REQ_COUNT)
		return;

	memset(&tactrix_write_reqs[idx], 0, sizeof(tactrix_write_reqs[idx]));
	tactrix_write_req_busy_mask &= ~(1ULL << idx);
}

static void tactrix_clear_write_req_id(unsigned long request_id)
{
	if (request_id < TACTRIX_WRITE_REQ_MIN || request_id > TACTRIX_WRITE_REQ_MAX)
		return;

	tactrix_clear_write_req_slot((unsigned int)(request_id - TACTRIX_WRITE_REQ_MIN));
}

static int tactrix_write_req_is_outstanding(unsigned long request_id)
{
	unsigned int idx;

	if (request_id < TACTRIX_WRITE_REQ_MIN || request_id > TACTRIX_WRITE_REQ_MAX)
		return FALSE;

	idx = (unsigned int)(request_id - TACTRIX_WRITE_REQ_MIN);
	return (tactrix_write_req_busy_mask & (1ULL << idx)) != 0 &&
		tactrix_write_reqs[idx].in_use;
}

static const PASSTHRU_MSG *tactrix_find_write_req(unsigned long request_id)
{
	unsigned int idx;

	if (!tactrix_write_req_is_outstanding(request_id))
		return NULL;

	idx = (unsigned int)(request_id - TACTRIX_WRITE_REQ_MIN);
	return &tactrix_write_reqs[idx].msg;
}

static int tactrix_write_req_matches_msg(unsigned long request_id,
	const PASSTHRU_MSG *msg)
{
	const PASSTHRU_MSG *req_msg = tactrix_find_write_req(request_id);

	if (!req_msg || !msg)
		return FALSE;

	if (req_msg->DataSize != msg->DataSize)
		return FALSE;

	if (req_msg->DataSize > PM_DATA_LEN)
		return FALSE;

	return memcmp(req_msg->Data, msg->Data, req_msg->DataSize) == 0;
}

static int tactrix_queue_completed_write_req(unsigned long request_id,
	const PASSTHRU_MSG *timestamp_msg)
{
	unsigned int idx;
	PASSTHRU_MSG *queued_msg;

	if (!tactrix_write_req_is_outstanding(request_id))
		return FALSE;

	idx = (unsigned int)(request_id - TACTRIX_WRITE_REQ_MIN);

	queued_msg = (PASSTHRU_MSG *)calloc(1, sizeof(*queued_msg));
	if (!queued_msg)
		return FALSE;

	*queued_msg = tactrix_write_reqs[idx].msg;

	if (timestamp_msg)
		queued_msg->Timestamp = timestamp_msg->Timestamp;

	queued_msg->RxStatus |= TACTRIX_RX_STATUS_TX_CONFIRM;

	if (!queue_msg(queued_msg))
	{
		free(queued_msg);
		return FALSE;
	}

	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"\tCompleted write request id %lu as TX confirmation%s\n",
			request_id, timestamp_msg ? " with ar timestamp" : "");
		writelog(log_msg);
		writelogpassthrumsg(queued_msg);
	}

	tactrix_clear_write_req_slot(idx);
	return TRUE;
}

static int tactrix_alloc_write_req(const PASSTHRU_MSG *msg, unsigned long *request_id_out)
{
	uint64_t free_mask = ~tactrix_write_req_busy_mask;
	unsigned int idx;

	if (!msg || !request_id_out)
		return FALSE;

	if (free_mask == 0)
		return FALSE;

	/* The bitmap tells us if there is a free request slot without scanning the
	 * request array. The short loop below only finds the first set bit in the
	 * bitmap and is bounded to the 64 valid request ids.
	 */
	for (idx = 0; idx < TACTRIX_WRITE_REQ_COUNT; idx++)
	{
		if (free_mask & (1ULL << idx))
			break;
	}

	if (idx >= TACTRIX_WRITE_REQ_COUNT)
		return FALSE;

	memset(&tactrix_write_reqs[idx], 0, sizeof(tactrix_write_reqs[idx]));
	tactrix_write_reqs[idx].in_use = TRUE;
	tactrix_write_reqs[idx].request_id = TACTRIX_WRITE_REQ_MIN + idx;
	tactrix_write_reqs[idx].msg = *msg;
	tactrix_write_req_busy_mask |= (1ULL << idx);

	*request_id_out = tactrix_write_reqs[idx].request_id;

	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"\tAllocated write request id %lu\n",
			*request_id_out);
		writelog(log_msg);
	}

	return TRUE;
}

static int tactrix_complete_write_req(unsigned long request_id)
{
	if (!tactrix_write_req_is_outstanding(request_id))
		return FALSE;

	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"\tCompleted write request id %lu\n", request_id);
		writelog(log_msg);
	}

	tactrix_clear_write_req_id(request_id);
	return TRUE;
}

static int tactrix_channel_ch_from_protocol(unsigned long protocol_id, uint8_t *channel_ch)
{
	if (!channel_ch)
		return FALSE;

	switch (protocol_id)
	{
	case ISO9141:
		*channel_ch = TACTRIX_CH_ISO9141;
		return TRUE;
	case ISO14230:
		*channel_ch = TACTRIX_CH_ISO14230;
		return TRUE;
	case CAN:
		*channel_ch = TACTRIX_CH_CAN;
		return TRUE;
	case ISO15765:
		*channel_ch = TACTRIX_CH_ISO15765;
		return TRUE;
	default:
		return FALSE;
	}
}

static int validate_channel_id(unsigned long ChannelID)
{
	if (ChannelID != con->channel_id)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: Invalid ChannelID");
		return FALSE;
	}

	return TRUE;
}


enum rx_msg_type {
	NORM_MSG,
	TX_DONE = 0x10,
	TX_LB_MSG = 0x20,
	RX_MSG_END_IND = 0x40,
	EXT_ADDR_MSG_END_IND = 0x44,
	LB_MSG_END_IND = 0x60,
	NORM_MSG_START_IND = 0x80,
	TX_LB_START_IND = 0xA0,
};


typedef enum _tactrix_resp_e {
	TACTRIX_RESP_NONE = 0,
	TACTRIX_RESP_OK,
	TACTRIX_RESP_ERR,
	TACTRIX_RESP_ARM,
	TACTRIX_RESP_UNKNOWN
} TACTRIX_RESP_E;

typedef struct _tactrix_resp {
	TACTRIX_RESP_E type;
	uint32_t code;
	uint32_t extra;
} TACTRIX_RESP;

static void writelog(const char *str)
{
	fprintf(logfile, "%s", str);
}

static void writeloghex(const int8_t num)
{
	fprintf(logfile, "%02X ", (uint8_t)num);
}

static void write_ascii_preview_token(uint8_t c)
{
	switch (c) {
	case '\r':
		fprintf(logfile, "\\r");
		break;
	case '\n':
		fprintf(logfile, "\\n");
		break;
	case '\t':
		fprintf(logfile, "\\t");
		break;
	default:
		if (isprint(c))
			fprintf(logfile, "%c", c);
		else
			fprintf(logfile, "?");
		break;
	}
}

static void writelogmsg(const uint8_t *data,
                        const unsigned long start,
                        const unsigned long len,
                        bool show_ascii,
                        unsigned long ascii_n)
{
	unsigned long i;

	if (show_ascii) {
		unsigned long available = len - start;
		unsigned long n = ascii_n;

		if (n > available)
			n = available;

		fprintf(logfile, "[");

		for (i = 0; i < n; i++)
			write_ascii_preview_token(data[start + i]);

		if (available > n)
			fprintf(logfile, " ...");

		fprintf(logfile, "]  ");
	}

	for (i = start; i < len; i++)
		fprintf(logfile, "%02X ", data[i]);
}

static void writelogpassthrumsg(const PASSTHRU_MSG *msg)
{
	fprintf(logfile,
		"\tMSG: %p\n"
		"\t\tProtocolID:\t%lu\n"
		"\t\tRxStatus:\t%08lX\n"
		"\t\tTxFlags:\t%08lX\n"
		"\t\tTimeStamp:\t0x%08lX (%lu \xC2\xB5sec)\n" // micro seconds
		"\t\tDataSize:\t%lu\n"
		"\t\tExtraData:\t%lu\n"
		"\t\tData:\n\t\t\t",
		msg, msg->ProtocolID, msg->RxStatus, msg->TxFlags, msg->Timestamp,
		msg->Timestamp, msg->DataSize, msg->ExtraDataIndex);
	writelogmsg(msg->Data, 0, msg->DataSize, false, 0);
	fprintf(logfile, "\n");
}

/*
   Determine the Endian of the CPU
 */
static int isLittleEndian()
{
	int r = -1;
	uint16_t a = 0x1234;
	if (*((uint8_t*)&a) == 0x12)
	{
		r = FALSE;
		if (write_log)
			writelog("CPU Endian: big\n");
	}
	else
	{
		r = TRUE;
		if (write_log)
			writelog("CPU Endian: little\n");
	}
	return r;
}

/*
   Byte swap and return the provided 4-byte value
 */
static uint32_t bswap(const uint32_t bytes)
{
	union {
		uint8_t  B0[4];
		uint32_t B4;
	} tmp_bytes;
	tmp_bytes.B0[0] = (uint8_t)(bytes >> 24);
	tmp_bytes.B0[1] = (uint8_t)(bytes >> 16);
	tmp_bytes.B0[2] = (uint8_t)(bytes >> 8);
	tmp_bytes.B0[3] = (uint8_t)(bytes & 0xff);
	return tmp_bytes.B4;
}

/*
  Parse a timestamp. This parse_ts function parses four bytes from
  the given data array and copies them to a long, then swaps them
  based on the processor endian.
 */
static uint32_t parse_ts(const void *data)
{
	uint32_t timestamp = 0;
	memcpy(&timestamp, data, 4);
	if (littleEndian)
		timestamp = bswap(timestamp);
	return timestamp;
}

/*
  This copy function copies bytes, 2 at a time between s_start to s_end
  from the object src into the object dest beginning at d_pos.
  */
static void datacopy(PASSTHRU_MSG *dest, const int8_t *src,
	const uint32_t d_pos, const uint32_t s_start, const uint32_t s_end)
{
	uint32_t i = d_pos;
	uint32_t dest_idx = dest->DataSize;
	uint32_t idx = dest_idx - d_pos;
	uint32_t limit = PM_DATA_LEN - dest_idx;
	uint32_t x2_end = s_end - 1;
	uint32_t x2_limit = limit - 1;

	if (write_log) writelog("\t\t\t  ");

	// Copy 2 bytes per iteration
	// check if at x2_end of src or dest->Data is almost full
	for (; (i < x2_end) && (i < x2_limit); i += 2)
	{
		dest->Data[idx + i] = src[s_start + i];
		dest->Data[idx + i + 1] = src[s_start + i + 1];
		if (write_log)
		{
			writeloghex(src[s_start + i]);
			writeloghex(src[s_start + i + 1]);
		}
	}
	// Copy last byte if any
	// check end of src or dest->Data is full
	for (; (i < s_end) && (i < limit); i++)
	{
		dest->Data[idx + i] = src[s_start + i];
		if (write_log) writeloghex(src[s_start + i]);
	}
	if (write_log) writelog("\n");
}

/*
   This open_dev_endpoints function locates the device to open by Vendor and
   Product.  Opens the device and sets the handle to use, then determines the
   addresses for the endpoint transmit and receive queues.
 */
static int open_dev_endpoints(libusb_device **devs, const ssize_t cnt,
	const uint16_t vendor_id, const uint16_t product_id, endpoint_t *endpoint)
{
	ssize_t x = 0;
	for (; x < cnt; x++)
	{
		struct libusb_device_descriptor desc;
		int r = libusb_get_device_descriptor(devs[x], &desc);
		if (r != LIBUSB_SUCCESS)
			return r;

		if (desc.idVendor == vendor_id && desc.idProduct == product_id)
		{
			r = libusb_open(devs[x], &con->dev_handle);
			if (r != LIBUSB_SUCCESS)
				return r;

			con->device_id = libusb_get_device_address(devs[x]);
			struct libusb_config_descriptor *config;
			r = libusb_get_config_descriptor(devs[x], 0, &config);
			if (r != LIBUSB_SUCCESS)
				return r;

			const struct libusb_interface *inter;
			const struct libusb_interface_descriptor *interdesc;
			const struct libusb_endpoint_descriptor *epdesc;
			uint8_t i = 0;
			for (; i < config->bNumInterfaces; i++)
			{
				inter = &config->interface[i];
				int j = 0;
				for (; j < inter->num_altsetting; j++)
				{
					interdesc = &inter->altsetting[j];
					if (interdesc->bNumEndpoints == 2)
					{
						uint8_t k = 0;
						for (; k < interdesc->bNumEndpoints; k++)
						{
							epdesc = &interdesc->endpoint[k];
							if ((epdesc->bmAttributes & LIBUSB_TRANSFER_TYPE_MASK) == LIBUSB_TRANSFER_TYPE_BULK)
							{
								if ((epdesc->bEndpointAddress & LIBUSB_ENDPOINT_IN) == LIBUSB_ENDPOINT_IN)
									endpoint->addr_in = epdesc->bEndpointAddress;
								if ((epdesc->bEndpointAddress & LIBUSB_ENDPOINT_IN) == LIBUSB_ENDPOINT_OUT)
									endpoint->addr_out = epdesc->bEndpointAddress;
							}
						}
						endpoint->intf_num = interdesc->bInterfaceNumber;
					}
				}
			}
			libusb_free_config_descriptor(config);
			return LIBUSB_SUCCESS;
		}
	}
	return LIBUSB_ERROR_NO_DEVICE;
}

/*
  Error map, convert a libusb error code value to a PassThru error code.
*/
static int error_map(const int usb_err)
{
	switch (usb_err) {
	case LIBUSB_SUCCESS:
		return J2534_NOERROR;
	case LIBUSB_ERROR_IO:
		return J2534_ERR_DEVICE_NOT_CONNECTED;
	case LIBUSB_ERROR_INVALID_PARAM:
		return J2534_ERR_FAILED;
	case LIBUSB_ERROR_ACCESS:
		return J2534_ERR_DEVICE_IN_USE;
	case LIBUSB_ERROR_NO_DEVICE:
		return J2534_ERR_DEVICE_NOT_CONNECTED;
	case LIBUSB_ERROR_NOT_FOUND:
		return J2534_ERR_DEVICE_NOT_CONNECTED;
	case LIBUSB_ERROR_BUSY:
		return J2534_ERR_DEVICE_IN_USE;
	case LIBUSB_ERROR_TIMEOUT:
		return J2534_ERR_TIMEOUT;
	case LIBUSB_ERROR_OVERFLOW:
		return J2534_ERR_BUFFER_OVERFLOW;
	case LIBUSB_ERROR_PIPE:
		return J2534_ERR_FAILED;
	case LIBUSB_ERROR_INTERRUPTED:
		return J2534_ERR_FAILED;
	case LIBUSB_ERROR_NO_MEM:
		return J2534_ERR_EXCEEDED_LIMIT;
	case LIBUSB_ERROR_NOT_SUPPORTED:
		return J2534_ERR_NOT_SUPPORTED;
	case LIBUSB_ERROR_OTHER:
		return J2534_ERR_FAILED;
	default:
		return usb_err;
	}
}

/*
	Check if characters converted correctly to a number
*/
static int is_valid(const unsigned long value)
{
	if (value == 0)
	{
		if (errno == EINVAL || errno == ERANGE)
		{
			if (write_log)
			{
				snprintf(log_msg, LM_LEN,
					"\n! Error: failed to convert characters to value [ %s ]\n",
					strerror(errno));
				writelog(log_msg);
			}
			snprintf(LAST_ERROR, LE_LEN, "Error: failed to convert characters to value");
			errno = 0;
			return FALSE;
		}
	}
	return TRUE;
}

/*
  Add a PT message to the receive FIFO queue
*/
static int queue_msg(PASSTHRU_MSG *mBuf)
{
	if (!mBuf){
		if (write_log) writelog("\tCannot queue NULL message\n");
		return FALSE;
	}

	fifo_msg_t *new_msg = (fifo_msg_t*)malloc(sizeof(fifo_msg_t));
	if (new_msg)
	{
		new_msg->pt_msg = mBuf;
		new_msg->next_in_q = NULL;
		if (fifo_head)
		{
			fifo_msg_t *temp = fifo_head;
			// find last in queue
			while (temp->next_in_q != NULL)
				temp = temp->next_in_q;
			// assign the new msg to last in queue
			temp->next_in_q = new_msg;
		}
		else
		{
			// new msg is now the first in the queue
			fifo_head = new_msg;
		}
		if (write_log)
			writelog("\tNew message queued\n");
		return TRUE;
	}
	return FALSE;
}

/*
  Read a PT message from the receive FIFO queue.
*/
static int read_queue_msg(PASSTHRU_MSG *mBuf)
{
	fifo_msg_t *temp = fifo_head;
	if (temp)
	{
		fifo_head = fifo_head->next_in_q;
		if (write_log)
			writelog("\tMessage dequeued\n");

			if (temp->pt_msg && mBuf)
			{
					memcpy(mBuf, temp->pt_msg, sizeof(PASSTHRU_MSG));
					free(temp->pt_msg);
					free(temp);

					if (write_log)
							writelogpassthrumsg(mBuf);

					return TRUE;
			}

			if (write_log)
					writelog("\tPT msg or output buffer is NULL\n");

			free(temp->pt_msg);   // safe even if NULL
			free(temp);
	}
	return FALSE;
}

static void free_tactrix_resps(TACTRIX_RESP **resps)
{
	unsigned int i = 0;

	if (!resps)
		return;

	for (; resps[i]; i++)
		free(resps[i]);

	free(resps);
}

static TACTRIX_RESP *new_tactrix_resp(TACTRIX_RESP_E type, uint32_t code, uint32_t extra)
{
	TACTRIX_RESP *resp = (TACTRIX_RESP *)calloc(1, sizeof(*resp));

	if (!resp)
		return NULL;

	resp->type = type;
	resp->code = code;
	resp->extra = extra;
	return resp;
}

static int add_tactrix_resp(TACTRIX_RESP **resps, unsigned int *resp_count,
	TACTRIX_RESP_E type, uint32_t code, uint32_t extra)
{
	if (*resp_count >= TACTRIX_MAX_CMD_RESP)
	{
		if (write_log)
			writelog("\tToo many command responses in one USB buffer\n");
		return FALSE;
	}

	resps[*resp_count] = new_tactrix_resp(type, code, extra);
	if (!resps[*resp_count])
	{
		if (write_log)
			writelog("\tFailed to allocate command response\n");
		return FALSE;
	}

	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"\tQueued command response: type=%d code=%u extra=%u\n",
			resps[*resp_count]->type,
			resps[*resp_count]->code,
			resps[*resp_count]->extra);
		writelog(log_msg);
	}

	(*resp_count)++;
	return TRUE;
}

static const char *tactrix_msg_type_name(uint8_t packet_type)
{
	switch (packet_type)
	{
	case NORM_MSG:
		return "RX";
	case TX_DONE:
		return "TX Done";
	case TX_LB_MSG:
		return "LB";
	case RX_MSG_END_IND:
		return "RX End";
	case EXT_ADDR_MSG_END_IND:
		return "Ext Addr RX End";
	case LB_MSG_END_IND:
		return "LB End";
	case NORM_MSG_START_IND:
		return "RX Start";
	case TX_LB_START_IND:
		return "TX LB Start";
	default:
		return "Unknown";
	}
}

static int decode_ar_channel_msg_alloc(const uint8_t *data, uint16_t data_len,
	uint16_t offset, uint16_t *frame_len, PASSTHRU_MSG **msg_out)
{
	const uint8_t *p = data + offset;
	uint8_t channel_id;
	uint8_t packet_type;
	uint8_t packet_type_raw;
	uint8_t is_ext;
	uint8_t pkt_len;
	unsigned long dataSize = 0;
	PASSTHRU_MSG *msgBuf = NULL;

	if (msg_out)
		*msg_out = NULL;

	if (data_len - offset < 5)
		return FALSE;

	channel_id = p[2];
	pkt_len = p[3];
	packet_type_raw = p[4];
	*frame_len = (uint16_t)pkt_len + 4;

	if (data_len - offset < *frame_len)
		return FALSE;

	msgBuf = (PASSTHRU_MSG *)calloc(1, sizeof(*msgBuf));
	if (!msgBuf)
		return FALSE;

	packet_type = packet_type_raw;
	is_ext = packet_type & 0x02;
	packet_type &= ~0x02;

	msgBuf->ProtocolID = con->protocol_id;
	msgBuf->TxFlags = is_ext ? TACTRIX_EXT_ID_FLAG : 0UL;

	if (packet_type == TX_DONE)
	{
		msgBuf->Timestamp = parse_ts(p + 5);
		if (channel_id == TACTRIX_CH_ISO15765)
		{
			datacopy(msgBuf, (const int8_t *)p, 4, 5, (pkt_len - 1));
			dataSize = msgBuf->DataSize + (pkt_len - 5);
			msgBuf->DataSize = dataSize;
			msgBuf->ExtraDataIndex = 0;
			msgBuf->RxStatus = 8;
		}
	}
	else if (packet_type == TX_LB_START_IND || packet_type == NORM_MSG_START_IND)
	{
		msgBuf->Timestamp = parse_ts(p + 5);
		if (channel_id == TACTRIX_CH_CAN || channel_id == TACTRIX_CH_ISO15765)
		{
			datacopy(msgBuf, (const int8_t *)p, 4, 5, (pkt_len - 1));
			dataSize = msgBuf->DataSize + (pkt_len - 5);
			msgBuf->DataSize = dataSize;
			msgBuf->ExtraDataIndex = 0;
			msgBuf->RxStatus = 2;
		}
		else if (channel_id == TACTRIX_CH_ISO9141 || channel_id == TACTRIX_CH_ISO14230)
		{
			msgBuf->DataSize = 0;
			msgBuf->ExtraDataIndex = 0;
			msgBuf->RxStatus = 2;
		}
	}
	else if (packet_type == TX_LB_MSG || packet_type == NORM_MSG)
	{
		msgBuf->RxStatus = (packet_type == TX_LB_MSG) ? 1 : 0;
		if (is_ext)
			msgBuf->RxStatus |= TACTRIX_EXT_ID_FLAG;

		if (channel_id == TACTRIX_CH_CAN || channel_id == TACTRIX_CH_ISO15765)
		{
			msgBuf->Timestamp = parse_ts(p + 5);
			datacopy(msgBuf, (const int8_t *)p, 4, 5, (pkt_len - 1));
			dataSize = msgBuf->DataSize + (pkt_len - 5);
			msgBuf->DataSize = dataSize;
			msgBuf->ExtraDataIndex = dataSize;
		}
		else if (channel_id == TACTRIX_CH_ISO9141 || channel_id == TACTRIX_CH_ISO14230)
		{
			datacopy(msgBuf, (const int8_t *)p, 0, 5, (pkt_len - 1));
			dataSize = msgBuf->DataSize + (pkt_len - 1);
			msgBuf->DataSize = dataSize;
			msgBuf->ExtraDataIndex = dataSize;
		}
	}
	else if (packet_type == RX_MSG_END_IND || packet_type == EXT_ADDR_MSG_END_IND || packet_type == LB_MSG_END_IND)
	{
		msgBuf->Timestamp = parse_ts(p + 5);
		if (channel_id == TACTRIX_CH_CAN || channel_id == TACTRIX_CH_ISO15765)
		{
			datacopy(msgBuf, (const int8_t *)p, 4, 5, (pkt_len - 1));
			dataSize = msgBuf->DataSize + (pkt_len - 5);
			msgBuf->DataSize = dataSize;
			msgBuf->ExtraDataIndex = dataSize;
			msgBuf->RxStatus = 0;
		}
	}
	else
	{
		if (write_log)
		{
			snprintf(log_msg, LM_LEN,
				"\tUnprocessed ar%c packet type: raw=%02X masked=%02X len=%u\n",
				channel_id, packet_type_raw, packet_type, pkt_len);
			writelog(log_msg);
			writelog("\t\t");
			writelogmsg(p, 0, *frame_len, true, 6);
			writelog("\n");
		}
		free(msgBuf);
		return TRUE;
	}

	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"\tDecoded ar%c %s Msg: len=%u frame_len=%u ts:%08lX DataSize:%lu RxStatus:%08lX\n",
			channel_id, tactrix_msg_type_name(packet_type), pkt_len, *frame_len,
			msgBuf->Timestamp, msgBuf->DataSize, msgBuf->RxStatus);
		writelog(log_msg);
		writelogpassthrumsg(msgBuf);
	}

	if (msg_out)
	{
		*msg_out = msgBuf;
		return TRUE;
	}

	if (!queue_msg(msgBuf))
	{
		free(msgBuf);
		return FALSE;
	}

	return TRUE;
}

static int decode_ar_channel_msg(const uint8_t *data, uint16_t data_len,
	uint16_t offset, uint16_t *frame_len)
{
	return decode_ar_channel_msg_alloc(data, data_len, offset, frame_len, NULL);
}

static int parse_aro_response_at(const uint8_t *data, uint16_t data_len,
	uint16_t offset, uint16_t *resp_len, uint32_t *request_id)
{
	const uint8_t *p;
	uint16_t remaining;
	uint16_t i = 3;

	if (resp_len)
		*resp_len = 0;
	if (request_id)
		*request_id = 0;

	if (data_len - offset < 5)
		return FALSE;

	p = data + offset;
	remaining = data_len - offset;

	if (p[0] != 0x61 || p[1] != 0x72 || p[2] != 0x6F)
		return FALSE;

	if (p[i] == 0x20)
	{
		char reqbuf[16];
		uint16_t n = 0;
		unsigned long reqnum = 0;

		i++;

		while (i < remaining && p[i] != 0x0D &&
			n < (sizeof(reqbuf) - 1))
		{
			reqbuf[n++] = (char)p[i++];
		}

		if (n == 0 || i + 1 >= remaining)
			return FALSE;

		if (p[i] != 0x0D || p[i + 1] != 0x0A)
			return FALSE;

		reqbuf[n] = '\0';
		errno = 0;
		reqnum = strtoul(reqbuf, NULL, 10);
		if (!is_valid(reqnum))
			return FALSE;

		if (request_id)
			*request_id = (uint32_t)reqnum;
		if (resp_len)
			*resp_len = i + 2;
		return TRUE;
	}

	if (p[i] == 0x0D && p[i + 1] == 0x0A)
	{
		if (resp_len)
			*resp_len = i + 2;
		return TRUE;
	}

	return FALSE;
}

static TACTRIX_RESP **process_incoming(const uint8_t *buff, uint16_t bufflen,
	uint8_t **last, uint16_t *lastn)
{
	uint16_t bytes_processed = 0;
	unsigned int resp_count = 0;
	unsigned int first_decoded_msg = TRUE;
	TACTRIX_RESP **resps = NULL;

	if (last)
		*last = (uint8_t *)buff;
	if (lastn)
		*lastn = 0;

	resps = (TACTRIX_RESP **)calloc(TACTRIX_MAX_CMD_RESP + 1, sizeof(*resps));
	if (!resps)
		return NULL;

	while (bytes_processed < bufflen)
	{
		const uint8_t *p = buff + bytes_processed;
		uint16_t remaining = bufflen - bytes_processed;

		if (remaining < 3)
			break;

		if (p[0] != 0x61 || p[1] != 0x72) /* 'a', 'r' */
		{
			if (write_log)
			{
				snprintf(log_msg, LM_LEN,
					"\tUnexpected incoming prefix at offset %u: %02X %02X\n",
					bytes_processed, p[0], p[1]);
				writelog(log_msg);
			}
			break;
		}

		/* A pending ar<> is allowed to match only the first decoded protocol
		 * record in this process_incoming() invocation. This handles the case
		 * where the Tactrix device sends ar<> and the following aro<> in two
		 * separate libusb_bulk_transfer() reads.
		 */
		if (first_decoded_msg && tactrix_pending_ar_valid &&
			tactrix_pending_ar_msg)
		{
			uint16_t aro_len = 0;
			uint32_t request_id = 0;

			if (parse_aro_response_at(buff, bufflen, bytes_processed,
				&aro_len, &request_id) &&
				request_id != 0 &&
				tactrix_write_req_matches_msg(request_id,
					tactrix_pending_ar_msg))
			{
				if (!tactrix_queue_completed_write_req(request_id,
					tactrix_pending_ar_msg))
					break;

				if (!add_tactrix_resp(resps, &resp_count,
					TACTRIX_RESP_OK, 0, request_id))
					break;

				if (write_log)
				{
					snprintf(log_msg, LM_LEN,
						"\tMatched pending ar<> + aro %u as TX confirmation\n",
						request_id);
					writelog(log_msg);
				}

				tactrix_clear_pending_ar();
				bytes_processed += aro_len;
				first_decoded_msg = FALSE;
				continue;
			}

			if (!tactrix_queue_pending_ar_as_rx())
				break;
		}

		first_decoded_msg = FALSE;

		if (tactrix_is_channel_response(p[2]))
		{
			uint16_t frame_len = 0;
			PASSTHRU_MSG *ar_msg = NULL;

			if (!decode_ar_channel_msg_alloc(buff, bufflen, bytes_processed,
				&frame_len, &ar_msg))
				break;

			if (ar_msg)
			{
				uint16_t aro_len = 0;
				uint32_t request_id = 0;
				uint16_t aro_offset = bytes_processed + frame_len;

				if (aro_offset < bufflen &&
					parse_aro_response_at(buff, bufflen, aro_offset,
						&aro_len, &request_id) &&
					request_id != 0 &&
					tactrix_write_req_matches_msg(request_id, ar_msg))
				{
					if (!tactrix_queue_completed_write_req(request_id, ar_msg))
					{
						free(ar_msg);
						break;
					}

					if (!add_tactrix_resp(resps, &resp_count,
						TACTRIX_RESP_OK, 0, request_id))
					{
						free(ar_msg);
						break;
					}

					if (write_log)
					{
						snprintf(log_msg, LM_LEN,
							"\tMatched ar%c + aro %u as TX confirmation\n",
							p[2], request_id);
						writelog(log_msg);
					}

					free(ar_msg);
					bytes_processed += frame_len + aro_len;
					continue;
				}

				if (aro_offset >= bufflen)
				{
					if (!tactrix_store_pending_ar(ar_msg))
					{
						free(ar_msg);
						break;
					}

					bytes_processed += frame_len;
					continue;
				}

				if (!queue_msg(ar_msg))
				{
					free(ar_msg);
					break;
				}
			}

			bytes_processed += frame_len;
			continue;
		}

		if (p[2] == 0x6D) /* 'm': arm<channel> <msg_id> <request_id>\r\n */
		{
			char msgid_buf[16];
			char reqid_buf[16];
			uint16_t i = 3;
			uint16_t n = 0;
			unsigned long msg_id = 0;
			unsigned long req_id = 0;

			/* Need at least: arm5 1 4\r\n */
			if (remaining < 10)
				break;

			if (!tactrix_is_channel_response(p[i]))
				break;

			i++;
			if (i >= remaining || p[i] != 0x20)
				break;
			i++;

			while (i < remaining && p[i] != 0x20 && p[i] != 0x0D &&
				n < (sizeof(msgid_buf) - 1))
				msgid_buf[n++] = (char)p[i++];
			msgid_buf[n] = '\0';

			if (n == 0 || i >= remaining || p[i] != 0x20)
				break;
			i++;

			n = 0;
			while (i < remaining && p[i] != 0x0D &&
				n < (sizeof(reqid_buf) - 1))
				reqid_buf[n++] = (char)p[i++];
			reqid_buf[n] = '\0';

			if (n == 0 || i + 1 >= remaining)
				break;

			if (p[i] != 0x0D || p[i + 1] != 0x0A)
				break;

			errno = 0;
			msg_id = strtoul(msgid_buf, NULL, 10);
			if (!is_valid(msg_id))
				break;

			errno = 0;
			req_id = strtoul(reqid_buf, NULL, 10);
			if (!is_valid(req_id))
				break;

			if (!add_tactrix_resp(resps, &resp_count,
				TACTRIX_RESP_ARM, (uint32_t)msg_id, (uint32_t)req_id))
				break;

			bytes_processed += i + 2;
			continue;
		}

		if (p[2] == 0x6F) /* 'o': aro\r\n or aro <request_id>\r\n */
		{
			uint16_t i = 3;
			uint32_t request_id = 0;

			if (remaining < 5)
				break;

			/*
			 * Accept:
			 *   aro\r\n
			 *   aro <request_id>\r\n
			 */
			if (p[i] == 0x20) /* space */
			{
				char reqbuf[16];
				uint16_t n = 0;
				unsigned long reqnum = 0;

				i++; /* skip space */

				while (i < remaining && p[i] != 0x0D &&
					n < (sizeof(reqbuf) - 1))
				{
					reqbuf[n++] = (char)p[i++];
				}

				if (n == 0)
					break;

				reqbuf[n] = '\0';

				if (i + 1 >= remaining)
					break;

				if (p[i] != 0x0D || p[i + 1] != 0x0A)
					break;

				errno = 0;
				reqnum = strtoul(reqbuf, NULL, 10);
				if (!is_valid(reqnum))
					break;

				request_id = (uint32_t)reqnum;

				if (!tactrix_queue_completed_write_req(request_id, NULL) && write_log)
				{
					snprintf(log_msg, LM_LEN,
						"\tUnmatched aro for request id %u\n", request_id);
					writelog(log_msg);
				}

				if (!add_tactrix_resp(resps, &resp_count,
					TACTRIX_RESP_OK, 0, request_id))
					break;

				bytes_processed += i + 2;
				continue;
			}

			if (p[i] == 0x0D && p[i + 1] == 0x0A)
			{
				if (!add_tactrix_resp(resps, &resp_count,
					TACTRIX_RESP_OK, 0, 0))
					break;

				bytes_processed += i + 2;
				continue;
			}
		}

		if (p[2] == 0x65) /* 'e': are <error>\r\n or are <error> <request_id>\r\n */
		{
			char errbuf[16];
			char reqbuf[16];
			uint16_t i = 4;
			uint16_t n = 0;
			unsigned long errnum = 0;
			unsigned long reqnum = 0;
			uint32_t request_id = 0;

			if (remaining < 6 || p[3] != 0x20)
				break;

			while (i < remaining && p[i] != 0x20 && p[i] != 0x0D &&
				n < (sizeof(errbuf) - 1))
				errbuf[n++] = (char)p[i++];

			if (n == 0 || i >= remaining)
				break;

			errbuf[n] = '\0';

			if (p[i] == 0x20)
			{
				i++;
				n = 0;
				while (i < remaining && p[i] != 0x0D &&
					n < (sizeof(reqbuf) - 1))
					reqbuf[n++] = (char)p[i++];

				if (n == 0)
					break;

				reqbuf[n] = '\0';
				errno = 0;
				reqnum = strtoul(reqbuf, NULL, 10);
				if (!is_valid(reqnum))
					break;

				request_id = (uint32_t)reqnum;
			}

			if (i + 1 >= remaining)
				break;

			if (p[i] != 0x0D || p[i + 1] != 0x0A)
				break;

			errno = 0;
			errnum = strtoul(errbuf, NULL, 10);
			if (!is_valid(errnum))
				break;

			if (request_id != 0 &&
				!tactrix_complete_write_req(request_id) && write_log)
			{
				snprintf(log_msg, LM_LEN,
					"\tUnmatched are %lu for request id %u\n",
					errnum, request_id);
				writelog(log_msg);
			}

			if (!add_tactrix_resp(resps, &resp_count,
				TACTRIX_RESP_ERR, (uint32_t)errnum, request_id))
				break;

			bytes_processed += i + 2;
			continue;
		}

		if (write_log)
		{
			snprintf(log_msg, LM_LEN,
				"\tUnknown non-channel response at offset %u: ar%c\n",
				bytes_processed, p[2]);
			writelog(log_msg);
		}

		if (!add_tactrix_resp(resps, &resp_count, TACTRIX_RESP_UNKNOWN, p[2], 0))
			break;

		break;
	}

	if (last)
		*last = (uint8_t *)(buff + bytes_processed);
	if (lastn)
		*lastn = bytes_processed;

	return resps;
}

/*
  Flush the receive FIFO queue.
*/
static void flush_queue()
{
	fifo_msg_t *current = NULL;
	unsigned int nm = 0U;
	while (fifo_head)
	{
		current = fifo_head;
		if (current->pt_msg)
			free(current->pt_msg);
		fifo_head = current->next_in_q;
		free(current);
		++nm;
	}
	if (write_log)
	{
		snprintf(log_msg, LM_LEN, "\tFlushed %u messages from recv FIFO\n", nm);
		writelog(log_msg);
	}
}

/*
  Serach through data to find a pattern match.
  Return offset in data where first match is found or -1
  if not found.
*/
static int pattern_search(const uint8_t *data, const int data_len, const uint8_t *pattern)
{
	if (data_len < (int)strlen(pattern))
		return -1;

	int search_len = data_len - (int)strlen(pattern) + 1;
	int i = 0;
	for (; i < search_len; ++i)
	{
		if (data[i] != pattern[0])
			continue;

		// first byte matched, test for the rest of the pattern
		int j = (int)strlen(pattern) - 1;
		for (; j >= 1; j--)
		{
			if (data[i + j] != pattern[j])
				break;
			if (j == 1)
				return i;
		}
	}
	return -1;
}

/*
  Send data and expect to receive a reply, using specified timeout.
  If expect is NULL then command is acknowledged by aro response.
*/
static int usb_send_expect(uint8_t *data, const size_t len,
	const int capacity, const uint32_t timeout, const uint8_t *expect,
	const unsigned int expected_aro_count, unsigned int *aro_seen_out)
{
	int bytes_written = 0, r = LIBUSB_SUCCESS;
	unsigned int aro_seen = 0;

	if (aro_seen_out)
		*aro_seen_out = 0;

	if (len > 0 && len <= (size_t)capacity)
	{
		r = libusb_bulk_transfer(con->dev_handle, endpoint->addr_out,
			data, (int)len, &bytes_written, timeout);

		if (write_log)
		{
			writelog("\tUSB stream Sent:\n\t\t");
			if (bytes_written > 0)
				writelogmsg(data, 0, bytes_written, true, 7);
			else
				writelog("bytes_written: 0, no USB stream Sent");
			writelog("\n");
		}
	}

	if (r != LIBUSB_SUCCESS)
	{
		if (write_log)
		{
			snprintf(log_msg, LM_LEN, "\tSend Error: %s\n", libusb_error_name(r));
			writelog(log_msg);
		}
		snprintf(LAST_ERROR, LE_LEN,
			"USB data transfer error sending %d bytes: %s",
			(int)len, libusb_error_name(r));
		return r;
	}

	if (timeout > 0)
	{
		int need_aro = expected_aro_count > 0;
		int need_exp = expect != NULL;
		int get_next = need_aro || need_exp;

		while (get_next)
		{
			int bytes_read = 0;
			uint8_t *last = NULL;
			uint16_t processed = 0;
			TACTRIX_RESP **resps = NULL;
			unsigned int i = 0;

			r = libusb_bulk_transfer(con->dev_handle, endpoint->addr_in,
				data, capacity, &bytes_read, timeout);

			if (bytes_read >= 0 && bytes_read < capacity)
				data[bytes_read] = '\0';

			if (r != LIBUSB_SUCCESS)
			{
				if (write_log)
				{
					snprintf(log_msg, LM_LEN,
						"\tReceive Error: %s\n", libusb_error_name(r));
					writelog(log_msg);
				}

				snprintf(LAST_ERROR, LE_LEN,
					"USB data transfer error: %s", libusb_error_name(r));
				return r;
			}

			if (write_log)
			{
				writelog("\tUSB stream Rcvd:\n\t\t");
				if (bytes_read > 0)
					writelogmsg(data, 0, bytes_read, true, 7);
				else
					writelog("bytes_read: 0, USB stream Rcvd");
				writelog("\n");
			}

			if (bytes_read <= 0)
				continue;

			resps = process_incoming(data, (uint16_t)bytes_read, &last, &processed);

			if (write_log)
			{
				snprintf(log_msg, LM_LEN,
					"\tProcessed incoming USB bytes: %u/%d\n",
					processed, bytes_read);
				writelog(log_msg);
			}

			for (i = 0; resps && resps[i]; i++)
			{
				if (resps[i]->type == TACTRIX_RESP_ERR)
				{
					uint32_t errcode = resps[i]->code;

					if (aro_seen_out)
						*aro_seen_out = aro_seen;

					snprintf(LAST_ERROR, LE_LEN,
						"Error: J2534 device comms error: %u", errcode);

					if (write_log)
					{
						snprintf(log_msg, LM_LEN,
							"\tCommand error response: are %u, aro_seen=%u/%u\n",
							errcode, aro_seen, expected_aro_count);
						writelog(log_msg);
					}

					free_tactrix_resps(resps);
					return (int)errcode;
				}

				if (need_aro && resps[i]->type == TACTRIX_RESP_OK)
				{
					aro_seen++;

					if (aro_seen_out)
						*aro_seen_out = aro_seen;

					if (write_log)
					{
						snprintf(log_msg, LM_LEN,
							"\t\tCommand acknowledged %u/%u\n",
							aro_seen, expected_aro_count);
						writelog(log_msg);
					}

					if (aro_seen >= expected_aro_count)
						need_aro = FALSE;
				}
			}

			free_tactrix_resps(resps);

			if (need_exp)
			{
				int exp_pos = pattern_search(data, bytes_read, expect);
				if (exp_pos >= 0)
				{
					need_exp = FALSE;
					if (write_log)
						writelog("\t\tAcknowledged by expect\n");
				}
			}

			get_next = need_aro || need_exp;
		}
	}

	if (aro_seen_out)
		*aro_seen_out = aro_seen;

	return r;
}


static int usb_send_expect_arm(uint8_t *data, const size_t len,
	const int capacity, const uint32_t timeout,
	const unsigned long request_id, unsigned long *msg_id_out)
{
	int bytes_written = 0, r = LIBUSB_SUCCESS;

	if (msg_id_out)
		*msg_id_out = 0;

	if (len == 0 || len > (size_t)capacity)
	{
		snprintf(LAST_ERROR, LE_LEN, "Invalid command length: %zu", len);
		return J2534_ERR_FAILED;
	}

	r = libusb_bulk_transfer(con->dev_handle, endpoint->addr_out,
		data, (int)len, &bytes_written, timeout);

	if (write_log)
	{
		writelog("\tUSB stream Sent:\n\t\t");
		if (bytes_written > 0)
			writelogmsg(data, 0, bytes_written, true, 7);
		else
			writelog("bytes_written: 0, no USB stream Sent");
		writelog("\n");
	}

	if (r != LIBUSB_SUCCESS)
	{
		snprintf(LAST_ERROR, LE_LEN,
			"USB data transfer error sending %d bytes: %s",
			(int)len, libusb_error_name(r));
		return r;
	}

	for (;;)
	{
		int bytes_read = 0;
		uint8_t *last = NULL;
		uint16_t processed = 0;
		TACTRIX_RESP **resps = NULL;
		unsigned int i = 0;

		r = libusb_bulk_transfer(con->dev_handle, endpoint->addr_in,
			data, capacity, &bytes_read, timeout);

		if (bytes_read >= 0 && bytes_read < capacity)
			data[bytes_read] = '\0';

		if (r != LIBUSB_SUCCESS)
		{
			snprintf(LAST_ERROR, LE_LEN,
				"USB data transfer error: %s", libusb_error_name(r));
			return r;
		}

		if (write_log)
		{
			writelog("\tUSB stream Rcvd:\n\t\t");
			if (bytes_read > 0)
				writelogmsg(data, 0, bytes_read, true, 7);
			else
				writelog("bytes_read: 0, USB stream Rcvd");
			writelog("\n");
		}

		if (bytes_read <= 0)
			continue;

		resps = process_incoming(data, (uint16_t)bytes_read, &last, &processed);

		if (write_log)
		{
			snprintf(log_msg, LM_LEN,
				"\tProcessed incoming USB bytes: %u/%d\n",
				processed, bytes_read);
			writelog(log_msg);
		}

		for (i = 0; resps && resps[i]; i++)
		{
			if (resps[i]->type == TACTRIX_RESP_ERR)
			{
				uint32_t errcode = resps[i]->code;
				snprintf(LAST_ERROR, LE_LEN,
					"Error: J2534 device comms error: %u", errcode);
				free_tactrix_resps(resps);
				return (int)errcode;
			}

			if (resps[i]->type == TACTRIX_RESP_ARM)
			{
				if (resps[i]->extra != (uint32_t)request_id)
					continue;

				if (msg_id_out)
					*msg_id_out = resps[i]->code;

				free_tactrix_resps(resps);
				return LIBUSB_SUCCESS;
			}
		}

		free_tactrix_resps(resps);
	}
}


/*
  Establish a connection with a PassThru device.
 */
int32_t PassThruOpen(const void *pName, unsigned long *pDeviceID)
{
	if (pDeviceID == NULL)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error initializing J2534 library: pDeviceID must not be NULL");
		return J2534_ERR_NULL_PARAMETER;
	}

	const char *le = getenv("LOG_ENABLE");
	if (le)
	{
		if (le[0] == '0')
			write_log = FALSE;
		else
			logfile = fopen(le, "a");
		if (logfile)
			write_log = TRUE;
	}

	littleEndian = isLittleEndian();
	if (write_log)
	{
		writelog("Opening...\n\t|\n\tDevice Name: ");
		if (pName == NULL)
			writelog("NULL");
		else
			writelog((int8_t*)pName);
		writelog("\n");
	}

	con->ctx = NULL; // use default context
	int r = libusb_init(&con->ctx);
	if (r != LIBUSB_SUCCESS)
	{
		if (write_log)
		{
			snprintf(log_msg, LM_LEN, "\tInit Error: %s\n", libusb_error_name(r));
			writelog(log_msg);
		}
		snprintf(LAST_ERROR, LE_LEN, "Error initializing USB library: %s", libusb_error_name(r));
		libusb_exit(con->ctx);
		return error_map(r);
	}

	libusb_device **devs;
	ssize_t cnt = libusb_get_device_list(con->ctx, &devs);
	if (cnt < 0)
	{
		if (write_log)
			writelog("\tError getting device list\n");
		snprintf(LAST_ERROR, LE_LEN, "Error getting USB device list");
		libusb_exit(con->ctx);
		return J2534_ERR_DEVICE_NOT_CONNECTED;
	}

	r = open_dev_endpoints(devs, cnt, VENDOR_ID, PRODUCT_ID, endpoint);
	libusb_free_device_list(devs, 1);
	if (r != LIBUSB_SUCCESS)
	{
		if (write_log)
		{
			snprintf(log_msg, LM_LEN, "\tCannot find device, error: %s\n", libusb_error_name(r));
			writelog(log_msg);
		}
		snprintf(LAST_ERROR, LE_LEN, "Cannot find device: %s", libusb_error_name(r));
		libusb_exit(con->ctx);
		return J2534_ERR_DEVICE_NOT_CONNECTED;
	}

	if (con->dev_handle == NULL)
	{
		if (write_log)
			writelog("\tCannot open device handle\n");
		snprintf(LAST_ERROR, LE_LEN, "Cannot open device handle (disconnected?)");
		libusb_exit(con->ctx);
		return J2534_ERR_DEVICE_NOT_CONNECTED;
	}
	else
	{
		*pDeviceID = con->device_id;
		if (write_log)
		{
			snprintf(log_msg, LM_LEN, "\tDeviceID %lu opened\n", *pDeviceID);
			writelog(log_msg);
		}
	}

	// find out if kernel driver is attached
	if (libusb_kernel_driver_active(con->dev_handle, 0) == 1)
	{
		if (write_log)
			writelog("\tKernel Driver Active\n");
		if (libusb_detach_kernel_driver(con->dev_handle, 0) == 0)
			if (write_log)
				writelog("\tKernel Driver Detached\n");
	}

	// claim interface
	r = libusb_claim_interface(con->dev_handle, endpoint->intf_num);
	if (r != LIBUSB_SUCCESS)
	{
		if (write_log)
			writelog("\tCannot Claim Interface\n");
		snprintf(LAST_ERROR, LE_LEN, "Cannot claim interface from kernel driver");
		libusb_close(con->dev_handle);
		libusb_exit(con->ctx);
		return error_map(r);
	}

	if (write_log)
	{
		snprintf(log_msg, LM_LEN, "\tClaimed Interface %u\n", endpoint->intf_num);
		writelog(log_msg);
	}

	uint8_t data[MAX_LEN];

	// init device
	strcpy(data, "\r\n\r\nati\r\n");
	// expect ari with FW version
	r = usb_send_expect(data, strlen(data), MAX_LEN, 2000, "ari ", 0, NULL);
	if (r == LIBUSB_SUCCESS)
		memcpy(fw_version, data, 80);
	else {
		snprintf(LAST_ERROR, LE_LEN, "Init: Tactrix returned error: %d", r);
		return r;
	}

	// open the device
	strcpy(data, "ata\r\n");
	r = usb_send_expect(data, strlen(data), MAX_LEN, 2000, NULL, 1, NULL);

	if (write_log && r == LIBUSB_SUCCESS)
		writelog("\tInit acknowledged\nInterface Opened\n");

	LAST_ERROR[0] = '\0';
	return J2534_NOERROR;
}

/*
  Terminate a connection with a Pass-Thru device.
 */
int32_t PassThruClose(const unsigned long DeviceID)
{
	if (write_log)
	{
		snprintf(log_msg, LM_LEN, "Closing...\n\t|\n\tDeviceID: %lu\n", DeviceID);
		writelog(log_msg);
	}

	int r = J2534_NOERROR;
	if ((uint8_t)DeviceID != con->device_id)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: Invalid DeviceID");
		r = J2534_ERR_INVALID_DEVICE_ID;
	}
	else
	{
		uint8_t data[MAX_LEN];
		strcpy(data, "atz\r\n");
		r = usb_send_expect(data, strlen(data), MAX_LEN, 2000, NULL, 1, NULL);
		r = libusb_release_interface(con->dev_handle, endpoint->intf_num);
		libusb_close(con->dev_handle);
		libusb_exit(con->ctx);
		if (write_log)
		{
			writelog("Closed\n");
			fclose(logfile);
		}
	}
	return r;
}

/*
  Establish a connection using a protocol channel.
 */
int32_t PassThruConnect(const unsigned long DeviceID, const unsigned long protocolID,
	const unsigned long flags, const unsigned long baud, unsigned long *pChannelID)
{
	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"Connecting...\n\t|\n"
			"\tDeviceID:\t%lu\n"
			"\tprotocolID:\t%lu\n"
			"\tflags:\t\t%08lX\n"
			"\tbaud:\t\t%lu\n"
			, DeviceID, protocolID, flags, baud);
		writelog(log_msg);
	}

	if ((uint8_t)DeviceID != con->device_id)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: Invalid DeviceID");
		return J2534_ERR_INVALID_DEVICE_ID;
	}

	if (!tactrix_channel_ch_from_protocol(protocolID, &con->channel_ch))
		return J2534_ERR_INVALID_PROTOCOL_ID;

	/* For now this library uses the J2534 protocol ID as the channel handle.
	 * Keep this as a separate field so a future implementation can allocate
	 * independent channel IDs without changing the Tactrix ASCII channel char.
	 */
	con->channel_id = protocolID;
	con->protocol_id = protocolID;

	int r = J2534_NOERROR;
	uint8_t data[MAX_LEN];
	snprintf(data, MAX_LEN, "ato%lu %lu %lu 0\r\n", protocolID, flags, baud);
	r = usb_send_expect(data, strlen(data), MAX_LEN, 2000, NULL, 1, NULL);
	*pChannelID = con->channel_id;
	if (write_log && r == LIBUSB_SUCCESS)
		writelog("Connected\n");
	return error_map(r);
}

/*
  Terminate a connection with a protocol channel.
 */
int32_t PassThruDisconnect(const unsigned long ChannelID)
{
	if (write_log)
	{
		snprintf(log_msg, LM_LEN, "Disconnecting\n\t|\n\tChannelID: %lu\n", ChannelID);
		writelog(log_msg);
	}

	if (!validate_channel_id(ChannelID))
		return J2534_ERR_INVALID_CHANNEL_ID;

	// If any messages in the FIFO queue delete them
	flush_queue();

	uint8_t data[MAX_LEN];
	snprintf((char *)data, MAX_LEN, "atc%c\r\n", con->channel_ch);
	int r = usb_send_expect(data, strlen(data), MAX_LEN, 2000, NULL, 1, NULL);

	if (write_log && r == LIBUSB_SUCCESS)
		writelog("Disconnected\n");
	return error_map(r);
}

static uint64_t monotonic_ms(void)
{
    struct timespec ts;

    clock_gettime(CLOCK_MONOTONIC, &ts);

    return ((uint64_t)ts.tv_sec * 1000ULL) +
           ((uint64_t)ts.tv_nsec / 1000000ULL);
}

/*
  Read message(s) from a protocol channel.
 */
int32_t PassThruReadMsgs(const unsigned long ChannelID, PASSTHRU_MSG *pMsg,
	unsigned long *pNumMsgs, const unsigned long Timeout)
{
	if (pMsg == NULL)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: *pMsg must not be NULL");
		return J2534_ERR_NULL_PARAMETER;
	}

	if (!validate_channel_id(ChannelID))
		return J2534_ERR_INVALID_CHANNEL_ID;

	uint32_t timeout = Timeout;
	unsigned long requested_cnt = *pNumMsgs;
	unsigned long remaining_cnt = requested_cnt;
	PASSTHRU_MSG *msgBuf = pMsg;
	int r = LIBUSB_SUCCESS;
	uint8_t data[PM_DATA_LEN];

	*pNumMsgs = 0;

	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"ReadMsgs\n\t|\n"
			"\tChannelID:\t%lu\n"
			"\tpNumMsgs:\t%lu\n"
			"\tTimeout:\t%u msec\n",
			ChannelID, requested_cnt, timeout);
		writelog(log_msg);
	}

	/* First drain anything already queued by process_incoming(), including frames
	 * that arrived while PassThruWriteMsgs()/usb_send_expect()
	 */
	while (remaining_cnt && read_queue_msg(msgBuf))
	{
		(*pNumMsgs)++;
		msgBuf++;
		remaining_cnt--;
	}

  if (remaining_cnt == 0) {
      /*
      * Caller's request is already satisfied from our queue.
      * Opportunistically poll USB once so the device/USB FIFO does not build up.
      * Do not let this affect the API result.
      */
      int bytes_read = 0;
      uint8_t *last = NULL;
      uint16_t processed = 0;
      TACTRIX_RESP **resps = NULL;

      r = libusb_bulk_transfer(con->dev_handle, endpoint->addr_in,
          data, PM_DATA_LEN, &bytes_read, 1);

      if (r == LIBUSB_SUCCESS && bytes_read > 0) {
          resps = process_incoming(data, (uint16_t)bytes_read, &last, &processed);
          free_tactrix_resps(resps);
      }

      return J2534_NOERROR;
  }

	uint64_t start_ms = monotonic_ms();
  uint64_t deadline_ms = start_ms + Timeout;

	while (remaining_cnt)
	{
    int bytes_read = 0;
    uint8_t *last = NULL;
    uint16_t processed = 0;
    TACTRIX_RESP **resps = NULL;
    unsigned int i = 0;
    //unsigned long before = *pNumMsgs;
    uint32_t usb_timeout;
    uint64_t now_ms;

    now_ms = monotonic_ms();

    if (Timeout == 0) {
        /* J2534 Timeout == 0 should mean don't wait.
         * libusb timeout 0 means wait forever, so do not pass 0.
         */
        usb_timeout = 1;
    } else {
        if (now_ms >= deadline_ms)
            break;
        usb_timeout = (uint32_t)(deadline_ms - now_ms);
        /* Once we already have at least one message for caller,
         * only do a very short drain read.
         */
        if (*pNumMsgs > 0 && usb_timeout > 1)
            usb_timeout = 1;
    }

		r = libusb_bulk_transfer(con->dev_handle, endpoint->addr_in,
			data, PM_DATA_LEN, &bytes_read, usb_timeout);

		if (r != LIBUSB_SUCCESS)
		{
			if (write_log)
			{
				snprintf(log_msg, LM_LEN, "\tRead Error: %s\n", libusb_error_name(r));
				writelog(log_msg);
			}
			snprintf(LAST_ERROR, LE_LEN, "USB data transfer error: %s", libusb_error_name(r));

	    if (*pNumMsgs > 0)
				return J2534_NOERROR;

			return error_map(r);
		}

		if (write_log)
		{
			snprintf(log_msg, LM_LEN,
				"\t\t*** USB READ: bytes_read:%d, USB:%s\n\t\t",
				bytes_read, libusb_error_name(r));
			writelog(log_msg);
			if (bytes_read > 0)
				writelogmsg(data, 0, bytes_read, true, 7);
			else
				writelog("bytes_read: 0");
			writelog("\n");
		}

		if (bytes_read <= 0)
			break;

		resps = process_incoming(data, (uint16_t)bytes_read, &last, &processed);
		if (write_log)
		{
			snprintf(log_msg, LM_LEN,
				"\tProcessed incoming USB bytes: %u/%d\n", processed, bytes_read);
			writelog(log_msg);
		}

		for (i = 0; resps && resps[i]; i++)
		{
			if (write_log)
			{
				snprintf(log_msg, LM_LEN,
					"\tCommand response while reading: type=%d code=%u extra=%u\n",
					resps[i]->type, resps[i]->code, resps[i]->extra);
				writelog(log_msg);
			}
		}
		free_tactrix_resps(resps);

		while (remaining_cnt && read_queue_msg(msgBuf))
		{
			(*pNumMsgs)++;
			msgBuf++;
			remaining_cnt--;
		}

		// if (*pNumMsgs == before)
		// 	break;
	}

	if (write_log)
	{
		uint32_t i = 0;
		for (; i < *pNumMsgs; i++)
			writelogpassthrumsg(pMsg + i);

		snprintf(log_msg, LM_LEN, "\tRX Buffers remaining:\t%lu\nEndReadMsg\n",
			remaining_cnt);
		writelog(log_msg);
	}

	return J2534_NOERROR;
}

/*
  Write message(s) to a protocol channel.
 */
int32_t PassThruWriteMsgs(const unsigned long ChannelID, const PASSTHRU_MSG *pMsg,
	unsigned long *pNumMsgs, const unsigned long timeInterval)
{
	if (pMsg == NULL || pNumMsgs == NULL)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: NULL parameter");
		return J2534_ERR_NULL_PARAMETER;
	}

	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"WriteMsgs\n\t|\n"
			"\tChannelID:\t%lu\n"
			"\tpNumMsgs:\t%lu\n"
			"\tTimeout:\t%lu msec\n",
			ChannelID, *pNumMsgs, timeInterval);
		writelog(log_msg);
	}

	const unsigned long msg_cnt = *pNumMsgs;

	/* Pass timeout to the device: it will try for that long. Passing to device
	 * seems was removed from later revision of J2534, tactrix/openport2 allows
	 * to pass it or not. */
	const unsigned long timeout_us = timeInterval * 1000UL;

	unsigned long i = 0;
	uint8_t data[PM_DATA_LEN];
	size_t pos = 0;
	int r = LIBUSB_SUCCESS;
	unsigned long request_ids[TACTRIX_WRITE_REQ_COUNT];
	unsigned int request_id_count = 0;

	memset(request_ids, 0, sizeof(request_ids));
	*pNumMsgs = 0;

	for (i = 0; i < msg_cnt; i++)
	{
		unsigned long msg_data_size = pMsg[i].DataSize;
		char hdr[128];
		int hdr_len;

		if (write_log)
			writelogpassthrumsg(&pMsg[i]);

		if (msg_data_size == 0 || msg_data_size > PM_DATA_LEN)
		{
			if (write_log)
			{
				snprintf(log_msg, LM_LEN,
					"\tInvalid message size: %lu\n",
					msg_data_size);
				writelog(log_msg);
			}

			snprintf(LAST_ERROR, LE_LEN,
				"Invalid message size: %lu",
				msg_data_size);

			return J2534_ERR_INVALID_MSG;
		}

		/*
		 * Tactrix observed format: Warning, not from any spec.
		 *
		 * Short version:
		 *   att<channel/proto?> <DataSize> <TxFlags>\r\n
		 *
		 * Long version:
		 *   att<channel/proto?> <DataSize> <TxFlags> <Timeout_us> <ProtocolID/Msg Handle?>\r\n
		 *
		 * Use long form only if timeout != 0.
		 */
		if (timeInterval != 0)
		{
			unsigned long request_id = 0;

			if (request_id_count >= TACTRIX_WRITE_REQ_COUNT ||
				!tactrix_alloc_write_req(&pMsg[i], &request_id))
			{
				unsigned int j;

				for (j = 0; j < request_id_count; j++)
					tactrix_clear_write_req_id(request_ids[j]);

				snprintf(LAST_ERROR, LE_LEN,
					"No free write request id available");
				return J2534_ERR_BUFFER_FULL;
			}

			request_ids[request_id_count++] = request_id;

			hdr_len = snprintf(hdr, sizeof(hdr),
				"att%c %lu %lu %lu %lu\r\n",
				con->channel_ch,
				msg_data_size,
				pMsg[i].TxFlags,
				timeout_us,
				request_id);
		}
		else
		{
			hdr_len = snprintf(hdr, sizeof(hdr),
				"att%c %lu %lu\r\n",
				con->channel_ch,
				msg_data_size,
				pMsg[i].TxFlags);
		}

		if (hdr_len < 0 || (size_t)hdr_len >= sizeof(hdr))
		{
			unsigned int j;

			for (j = 0; j < request_id_count; j++)
				tactrix_clear_write_req_id(request_ids[j]);

			snprintf(LAST_ERROR, LE_LEN,
				"Internal error formatting att command");

			return J2534_ERR_FAILED;
		}

		if (pos + (size_t)hdr_len + msg_data_size > sizeof(data))
		{
			snprintf(LAST_ERROR, LE_LEN,
				"Combined write too large: need %zu bytes, buffer is %zu",
				pos + (size_t)hdr_len + msg_data_size,
				sizeof(data));

			if (write_log)
			{
				snprintf(log_msg, LM_LEN,
					"\tCombined write too large at msg %lu: "
					"pos=%zu hdr=%d data=%lu PM_DATA_LEN=%u\n",
					i, pos, hdr_len, msg_data_size, PM_DATA_LEN);

				writelog(log_msg);
			}

			{
				unsigned int j;

				for (j = 0; j < request_id_count; j++)
					tactrix_clear_write_req_id(request_ids[j]);
			}

			return J2534_ERR_BUFFER_FULL;
		}

		memcpy(&data[pos], hdr, (size_t)hdr_len);
		pos += (size_t)hdr_len;

		memcpy(&data[pos], pMsg[i].Data, msg_data_size);
		pos += msg_data_size;
	}

	if (pos > 0)
	{
		if (timeInterval == 0)
		{
			/* not waiting for reply back, any*/
			r = usb_send_expect(data, pos, PM_DATA_LEN,
				0, NULL, (unsigned int)msg_cnt, NULL);
			if (r == LIBUSB_SUCCESS)
				*pNumMsgs = msg_cnt;
		}
		else
		{
			unsigned int aro_seen = 0;

			r = usb_send_expect(data, pos, PM_DATA_LEN,
				timeInterval + 10, NULL, (unsigned int)msg_cnt, &aro_seen);

			*pNumMsgs = aro_seen;
			if (r == LIBUSB_SUCCESS && aro_seen == msg_cnt)
				r = J2534_NOERROR;
		}
	}

	if (r != LIBUSB_SUCCESS && request_id_count)
	{
		unsigned int j;

		for (j = 0; j < request_id_count; j++)
			tactrix_clear_write_req_id(request_ids[j]);
	}

	if (write_log)
		writelog("EndWriteMsgs\n");

	return error_map(r);
}

/*
  Start sending a message at a specified time interval on a protocol channel.
 */
int32_t PassThruStartPeriodicMsg(const unsigned long ChannelID, const PASSTHRU_MSG *pMsg,
	unsigned long *pMsgID, const unsigned long timeInterval)
{
	uint8_t data[PM_DATA_LEN];
	char hdr[128];
	int hdr_len;
	size_t pos = 0;
	int r;
	unsigned long request_id;
	unsigned long msg_id = 0;
	unsigned long msg_data_size;
	unsigned long interval_us;

	if (pMsg == NULL || pMsgID == NULL)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: NULL parameter");
		return J2534_ERR_NULL_PARAMETER;
	}

	if (!validate_channel_id(ChannelID))
		return J2534_ERR_INVALID_CHANNEL_ID;

	msg_data_size = pMsg->DataSize;
	if (msg_data_size == 0 || msg_data_size > PM_DATA_LEN)
	{
		snprintf(LAST_ERROR, LE_LEN, "Invalid message size: %lu", msg_data_size);
		return J2534_ERR_INVALID_MSG;
	}

	/* J2534 TimeInterval is milliseconds. Tactrix atm uses microseconds. */
	interval_us = timeInterval * 1000UL;

	request_id = tactrix_req_id++;
	if (tactrix_req_id == 0)
		tactrix_req_id = 1;

	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"StartPeriodicMsg\n\t|\n"
			"\tChannelID:\t%lu\n"
			"\tTimeInterval:\t%lu msec (%lu usec)\n"
			"\tRequestID:\t%lu\n",
			ChannelID, timeInterval, interval_us, request_id);
		writelog(log_msg);
		writelogpassthrumsg(pMsg);
	}

	/*
	 * Observed Tactrix/OpenPort 2.0 command:
	 *   atm<channel> <interval_us> <TxFlags> 0 <DataSize> <request_id>\r\n
	 * followed by raw PASSTHRU_MSG data.
	 * Example:
	 *   atm5 1000000 0 0 8 4\r\n + CAN_ID/DATA bytes
	 * Response:
	 *   arm5 <periodic_msg_id> <request_id>\r\n
	 */
	hdr_len = snprintf(hdr, sizeof(hdr),
		"atm%c %lu %lu 0 %lu %lu\r\n",
		con->channel_ch, interval_us, pMsg->TxFlags, msg_data_size, request_id);

	if (hdr_len < 0 || (size_t)hdr_len >= sizeof(hdr))
	{
		snprintf(LAST_ERROR, LE_LEN, "Internal error formatting atm command");
		return J2534_ERR_FAILED;
	}

	if ((size_t)hdr_len + msg_data_size > sizeof(data))
	{
		snprintf(LAST_ERROR, LE_LEN,
			"Periodic command too large: need %zu bytes, buffer is %zu",
			(size_t)hdr_len + msg_data_size, sizeof(data));
		return J2534_ERR_BUFFER_FULL;
	}

	memcpy(&data[pos], hdr, (size_t)hdr_len);
	pos += (size_t)hdr_len;
	memcpy(&data[pos], pMsg->Data, msg_data_size);
	pos += msg_data_size;

	r = usb_send_expect_arm(data, pos, PM_DATA_LEN, 500, request_id, &msg_id);
	if (r == LIBUSB_SUCCESS)
	{
		*pMsgID = msg_id;
		r = J2534_NOERROR;
	}

	if (write_log)
		writelog("EndStartPeriodicMsg\n");

	return error_map(r);
}

/*
  Stop a periodic message.
 */
int32_t PassThruStopPeriodicMsg(const unsigned long ChannelID, const unsigned long msgID)
{
	uint8_t data[MAX_LEN];
	int len;
	int r;
	unsigned long request_id;
	unsigned int aro_seen = 0;

	if (!validate_channel_id(ChannelID))
		return J2534_ERR_INVALID_CHANNEL_ID;

	request_id = tactrix_req_id++;
	if (tactrix_req_id == 0)
		tactrix_req_id = 1;

	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"StopPeriodicMsg\n\t|\n"
			"\tChannelID:\t%lu\n"
			"\tMsgID:\t%lu\n"
			"\tRequestID:\t%lu\n",
			ChannelID, msgID, request_id);
		writelog(log_msg);
	}

	/* Observed stop command: atn<channel> <periodic_msg_id> <request_id>\r\n */
	len = snprintf((char *)data, sizeof(data),
		"atn%c %lu %lu\r\n", con->channel_ch, msgID, request_id);

	if (len < 0 || (size_t)len >= sizeof(data))
	{
		snprintf(LAST_ERROR, LE_LEN, "Internal error formatting atn command");
		return J2534_ERR_FAILED;
	}

	r = usb_send_expect(data, (size_t)len, MAX_LEN, 500, NULL, 1, &aro_seen);
	if (r == LIBUSB_SUCCESS && aro_seen == 1)
		r = J2534_NOERROR;

	if (write_log)
		writelog("EndStopPeriodicMsg\n");

	return error_map(r);
}

/*
  Start filtering incoming messages on a protocol channel.
 */
int32_t PassThruStartMsgFilter(const unsigned long ChannelID, const unsigned long FilterType,
	const PASSTHRU_MSG *pMaskMsg, const PASSTHRU_MSG *pPatternMsg,
	const PASSTHRU_MSG *pFlowControlMsg, unsigned long *pMsgID)
{
	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"StartMsgFilter\n\t|\n"
			"\tChannelID:\t%lu\n"
			"\tFilterType:\t%lu\n"
			"\tpMaskMsg:\n",
			ChannelID, FilterType);
		writelog(log_msg);
		writelogpassthrumsg(pMaskMsg);
		writelog("\n\tpPatternMsg:\n");
		writelogpassthrumsg(pPatternMsg);
		writelog("\n\tpFlowControlMsg:\n");
		if (pFlowControlMsg == NULL)
			writelog("\tNULL");
		else
			writelogpassthrumsg(pFlowControlMsg);
		writelog("\n");
	}

	if (pMaskMsg == NULL || pPatternMsg == NULL)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: PASSTHRU_MSG* must not be NULL");
		return J2534_ERR_NULL_PARAMETER;
	}
	if (pMaskMsg->DataSize > 12 || pPatternMsg->DataSize > 12)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: PASSTHRU_MSG invalid data length");
		return J2534_ERR_INVALID_MSG;
	}
	if (pMaskMsg->DataSize != pPatternMsg->DataSize)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: Mask and Pattern have differnt data lenghts");
		return J2534_ERR_INVALID_MSG;
	}
	if (pMaskMsg->TxFlags != pPatternMsg->TxFlags)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: Mask and Pattern have differnt TX flags");
		return J2534_ERR_INVALID_MSG;
	}
	if ((FilterType == J2534_PASS_FILTER || FilterType == J2534_BLOCK_FILTER)
		&& pFlowControlMsg)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: FilterType, FlowControlMsg mismatch");
		return J2534_ERR_INVALID_MSG;
	}

	uint8_t data[MAX_LEN];
	snprintf((char *)data, MAX_LEN, "atf%c %lu %lu %lu\r\n", con->channel_ch,
		FilterType, pMaskMsg->TxFlags, pMaskMsg->DataSize);

	// append the mask, pattern and flow control bytes keeping track of the final byte count
	size_t j = 0;
	size_t datalen = strlen(data);
	size_t i = datalen;
	datalen = datalen + pMaskMsg->DataSize;
	while (i < datalen)
		data[i++] = pMaskMsg->Data[j++];

	datalen = i + pPatternMsg->DataSize;
	j = 0;
	while (i < datalen)
		data[i++] = pPatternMsg->Data[j++];

	if (pFlowControlMsg)
	{
		datalen = i + pFlowControlMsg->DataSize;
		j = 0;
		while (i < datalen)
			data[i++] = pFlowControlMsg->Data[j++];
	}

	int r = usb_send_expect(data, i, MAX_LEN, 2000, "arf", 0, NULL);

	int failed = FALSE;
	int8_t *word = strtok(data, DELIMITERS);
	if (word)
	{
		word = strtok(NULL, DELIMITERS);
		if (word)
		{
			unsigned long lval = strtoul(word, NULL, 10);
			if (is_valid(lval))
				*pMsgID = lval;
			else
				failed = TRUE;
		}
		else
			failed = TRUE;
	}
	else
		failed = TRUE;

	if (failed)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: failed to parse reply");
		r = J2534_ERR_FAILED;
	}

	if (write_log)
		writelog("EndStartMsgFilter\n");
	return error_map(r);
}

/*
  Stops filtering incoming messages on a protocol channel.
 */
int32_t PassThruStopMsgFilter(const unsigned long ChannelID, const unsigned long msgID)
{
	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"StopMsgFilter\n\t|\n"
			"\tChannelID:\t%lu\n"
			"\tmsgID:\t\t%lu\n",
			ChannelID, msgID);
		writelog(log_msg);
	}

	int r = J2534_NOERROR;
	if (!validate_channel_id(ChannelID))
	{
		r = J2534_ERR_INVALID_CHANNEL_ID;
	}
	else
	{
		uint8_t data[MAX_LEN];
		snprintf((char *)data, MAX_LEN, "atk%c %lu\r\n", con->channel_ch, msgID);
		r = usb_send_expect(data, strlen((char *)data), MAX_LEN, 2000, NULL, 0, NULL);
	}
	if (write_log)
		writelog("EndStopMsgFilter\n");
	return error_map(r);
}

/*
  Set a programming voltage on a specific pin.
 */
int32_t PassThruSetProgrammingVoltage(const unsigned long DeviceID,
	const unsigned long pinNumber, const unsigned long voltage)
{
	if (write_log)
		writelog("SetProgrammingVoltage, not support\n");
	return J2534_ERR_NOT_SUPPORTED;
}

/*
  Reads the version information of the firmware, this DLL and API implmentation.
 */
int32_t PassThruReadVersion(const unsigned long DeviceID, char *pFirmwareVersion,
	char *pDllVersion, char *pApiVersion)
{
	if (pFirmwareVersion == NULL || pDllVersion == NULL
		|| pApiVersion == NULL)
	{
		snprintf(LAST_ERROR, LE_LEN, "Error: Version* must not be NULL");
		return J2534_ERR_NULL_PARAMETER;
	}

	char dll_ver[MAX_LEN];

#ifdef GET_LIBUSB_VERSION
	// version info only available for libusb 1.0.10 and later
	const struct libusb_version *ver = libusb_get_version();
	snprintf(dll_ver, MAX_LEN, "%s (libusb-%u.%u.%u.%u%s)", DLL_VERSION,
		ver->major, ver->minor, ver->micro, ver->nano, ver->rc);
#else
	snprintf(dll_ver, MAX_LEN, "%s", DLL_VERSION);
#endif
	int failed = FALSE;
	if (fw_version[0] != 0)
	{
		char *pos = strrchr(fw_version, ':');
		if (pos)
		{
			char *word = strtok(pos + 1, DELIMITERS);
			if (word)
				strcpy(pFirmwareVersion, word);
			else
				failed = TRUE;
		}
		else
			failed = TRUE;
	}
	if (failed)
		strcpy(pFirmwareVersion, "unavailable");

	strcpy(pDllVersion, dll_ver);
	strcpy(pApiVersion, API_VERSION);

	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"ReadVersion\n\t|\n"
			"\tfwVer : %s\n"
			"\tlibVer: %s\n"
			"\tapiVer: %s\n"
			"EndReadVersion\n",
			pFirmwareVersion, pDllVersion, pApiVersion);
		writelog(log_msg);
	}
	return J2534_NOERROR;
}

/*
  Gets the text description of the last error.
 */
int32_t PassThruGetLastError(char *pErrorDescription)
{
	if (write_log)
		writelog("GetLastError\n\t|\n\tErrorDescription:\t");
	if (pErrorDescription == NULL)
	{
		if (write_log)
			writelog("NULL");
		return J2534_ERR_NULL_PARAMETER;
	}
	pErrorDescription = LAST_ERROR;
	if (write_log)
	{
		writelog(pErrorDescription);
		writelog("\nEndGetLastError\n");
	}
	return J2534_NOERROR;
}

/*
  General I/O control functions for reading and writing
  protocol configuration parameters (e.g. initialization,
  baud rates, programming voltages, etc.).
 */
int32_t PassThruIoctl(const unsigned long ChannelID, const unsigned long ioctlID,
	const void *pInput, void *pOutput)
{
	if (write_log)
	{
		snprintf(log_msg, LM_LEN,
			"Ioctl\n\t|\n"
			"\tChannelID:\t%lu\n"
			"\tioctlID:\t%lu ",
			ChannelID, ioctlID);
		writelog(log_msg);
	}
	uint8_t data[MAX_LEN];
	ssize_t bytes_written = 0;
	size_t strln = 0;
	uint32_t i = 0, par_cnt = 0, bytes_read = 0;
	int r = LIBUSB_ERROR_NOT_SUPPORTED;
	if (ioctlID == J2534_GET_CONFIG)
	{
		const SCONFIG_LIST *inputlist = pInput;
		if (write_log)
		{
			snprintf(log_msg, LM_LEN,
				"[Config GET]\n\tNumOfParams: %lu\n",
				inputlist->NumOfParams);
			writelog(log_msg);
		}
		SCONFIG *cfgitem;
		par_cnt = inputlist->NumOfParams;
		for (i = 0; i < par_cnt; ++i)
		{
			cfgitem = &inputlist->ConfigPtr[i];
			snprintf((char *)data, MAX_LEN, "atg%c %lu\r\n", con->channel_ch, cfgitem->Parameter);
			r = usb_send_expect(data, strlen(data), MAX_LEN, 2000, "arg", 0, NULL);

			if (data[0] == 0x61		// a
				&& data[1] == 0x72	// r
				&& data[2] == 0x67)	// g
			{
				int8_t *word = strtok(data, DELIMITERS);
				if (word == NULL)
				{
					snprintf(LAST_ERROR, LE_LEN, "Error: failed to parse reply");
					r = J2534_ERR_FAILED;
					goto EXIT_IOCTL;
				}

				word = strtok(NULL, DELIMITERS);
				if (word == NULL)
				{
					snprintf(LAST_ERROR, LE_LEN, "Error: failed to parse reply");
					r = J2534_ERR_FAILED;
					goto EXIT_IOCTL;
				}

				unsigned long lval = strtoul(word, NULL, 10);
				if (is_valid(lval))
					cfgitem->Parameter = lval;

				word = strtok(NULL, DELIMITERS);
				if (word == NULL)
				{
					snprintf(LAST_ERROR, LE_LEN, "Error: failed to parse reply");
					r = J2534_ERR_FAILED;
					goto EXIT_IOCTL;
				}

				lval = strtoul(word, NULL, 10);
				if (is_valid(lval))
					cfgitem->Value = lval;

				if (write_log)
				{
					snprintf(log_msg, LM_LEN,
						"\t\tConfigItem(p,v): %02lX, %02lX\n",
						cfgitem->Parameter, cfgitem->Value);
					writelog(log_msg);
				}
			}
			else
			{
				snprintf(LAST_ERROR, LE_LEN, "Invalid parameter response");
				return J2534_ERR_INVALID_MSG;
			}
		}
	}
	if (ioctlID == J2534_SET_CONFIG)
	{
		const SCONFIG_LIST *inputlist = pInput;
		if (write_log)
		{
			snprintf(log_msg, LM_LEN,
				"[Config SET]\n\tNumOfParams: %lu\n",
				inputlist->NumOfParams);
			writelog(log_msg);
		}
		SCONFIG *cfgitem;
		par_cnt = inputlist->NumOfParams;
		for (i = 0; i < par_cnt; ++i)
		{
			cfgitem = &inputlist->ConfigPtr[i];
			snprintf((char *)data, MAX_LEN, "ats%c %lu %lu\r\n", con->channel_ch, cfgitem->Parameter, cfgitem->Value);
			if (write_log)
			{
				snprintf(log_msg, LM_LEN,
					"\t\tConfigItem(p,v): %02lX, %02lX\n",
					cfgitem->Parameter, cfgitem->Value);
				writelog(log_msg);
			}
			r = usb_send_expect(data, strlen(data), MAX_LEN, 2000, NULL, 1, NULL);
		}
	}
	if (ioctlID == J2534_READ_VBATT)
	{
		if (write_log)
			writelog("[READ_VBATT]\n");
		uint32_t *vBatt = pOutput;
		uint32_t pin = 16;
		snprintf(data, MAX_LEN, "atr %u\r\n", pin);
		r = usb_send_expect(data, strlen(data), MAX_LEN, 2000, "arr ", 0, NULL);

		int8_t *word = strtok(data, DELIMITERS);
		if (word == NULL)
		{
			snprintf(LAST_ERROR, LE_LEN, "Error: failed to parse reply");
			r = J2534_ERR_FAILED;
			goto EXIT_IOCTL;
		}

		word = strtok(NULL, DELIMITERS);
		if (word == NULL)
		{
			snprintf(LAST_ERROR, LE_LEN, "Error: failed to parse reply");
			r = J2534_ERR_FAILED;
			goto EXIT_IOCTL;
		}

		unsigned long lval = strtoul(word, NULL, 10);
		if (is_valid(lval))
		{
			if (pin == lval)
			{
				word = strtok(NULL, DELIMITERS);
				if (word == NULL)
				{
					snprintf(LAST_ERROR, LE_LEN, "Error: failed to parse reply");
					r = J2534_ERR_FAILED;
					goto EXIT_IOCTL;
				}

				lval = strtoul(word, NULL, 10);
				if (is_valid(lval))
					*vBatt = lval;
				else
				{
					r = J2534_ERR_FAILED;
					goto EXIT_IOCTL;
				}
			}
		}
		else
		{
			r = J2534_ERR_FAILED;
			goto EXIT_IOCTL;
		}

		if (write_log)
		{
			snprintf(log_msg, LM_LEN,
				"\t\tPin 16 Voltage:\t%umV\n", *vBatt);
			writelog(log_msg);
		}
	}
	if (ioctlID == J2534_FAST_INIT)
	{
		if (pInput == NULL || pOutput == NULL)
		{
			snprintf(LAST_ERROR, LE_LEN, "Error: pInput/Output must not be NULL");
			r = J2534_ERR_NULL_PARAMETER;
			goto EXIT_IOCTL;
		}

		const PASSTHRU_MSG *pMsg = pInput;
		unsigned long len = pMsg->DataSize;
		if (len > 0 && len <= MAX_LEN)
		{
			if (write_log)
			{
				writelog("[FAST INIT]\n");
				writelogpassthrumsg(pMsg);
			}
			snprintf((char *)data, MAX_LEN, "aty%c %lu 0\r\n", con->channel_ch, pMsg->DataSize);
			strln = strlen(data);
			for (i = 0; i < len; ++i)
				data[strln++] = pMsg->Data[i];

			r = usb_send_expect(data, strln, MAX_LEN, 2000, "ary", 0, NULL);
			if (r != LIBUSB_SUCCESS)
				goto EXIT_IOCTL;

			len = strtoul(data + 5, NULL, 10);
			if (len == 0)
			{
				snprintf(LAST_ERROR, LE_LEN, "Error: failed to convert to long");
				r = J2534_ERR_FAILED;
				goto EXIT_IOCTL;
			}

			r = libusb_bulk_transfer(con->dev_handle, endpoint->addr_in,
				data, MAX_LEN, &bytes_read, 500);
			if (r != LIBUSB_SUCCESS)
			{
				snprintf(LAST_ERROR, LE_LEN, "Error: failed to read timing: %s",
					libusb_error_name(r));
				goto EXIT_IOCTL;
			}

			PASSTHRU_MSG *pOutMsg = pOutput;
			pOutMsg->DataSize = 0;
			datacopy(pOutMsg, data, 0, 0, len);
			pOutMsg->DataSize = len;
			pOutMsg->ExtraDataIndex = len;
			pOutMsg->RxStatus = 0;
			pOutMsg->ProtocolID = con->protocol_id;
			if (write_log)
				writelogpassthrumsg(pOutMsg);
		}
		else
		{
			if (write_log)
			{
				snprintf(log_msg, LM_LEN,
					"\tInvalid message size: %lu\n", len);
				writelog(log_msg);
			}
			snprintf(LAST_ERROR, LE_LEN, "Invalid message size: %lu", len);
			return J2534_ERR_INVALID_MSG;
		}
	}
	if (ioctlID == J2534_CLEAR_TX_BUFFER)
	{
		if (write_log)
			writelog("[CLEAR_TX_BUFFER]\n");
		r = LIBUSB_SUCCESS;
	}
	if (ioctlID == J2534_CLEAR_RX_BUFFER)
	{
		if (write_log)
			writelog("[CLEAR_RX_BUFFER]\n");

		// If any messages in the FIFO queue delete them
		flush_queue();

		r = LIBUSB_SUCCESS;
	}
  if (ioctlID == J2534_CLEAR_MSG_FILTERS)
  {
    if (write_log)
      writelog("[CLEAR_MSG_FILTERS]: NOT SUPPORTED\n");
    r = LIBUSB_SUCCESS;
  }

	EXIT_IOCTL:
	if (write_log)
		writelog("EndIoctl\n");
	return error_map(r);
}
