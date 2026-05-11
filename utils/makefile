INC=../j2534

all: ../j2534/j2534.so
	gcc -Wall -g2 -I$(INC) ../j2534/j2534.so tcx-p2.c -o tcx-p2

../j2534/j2534.so:
	$(MAKE) -C ../j2534

