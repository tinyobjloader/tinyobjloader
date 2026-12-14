.PHONY: clean check all \
        check_c check_c_default check_c_window check_c_features check_c_cr check_tess check_c_freestanding \
        check_tess_fixtures check_tess_gen

# ---- pure C11 loader (tiny_obj_c) -------------------------------------------
CC ?= clang
CFLAGS ?= -g -O1
EXTRA_CFLAGS ?= -std=c11 -Wall -Wextra -fsanitize=address,undefined
C_SRCS = ../src/tiny_obj_c.c ../src/tobj_tess.c
C_DEPS = ../src/tiny_obj_c.h ../src/tiny_obj_c_pub.inc ../src/tiny_obj_c_impl.inc \
         ../src/tobj_tess.h ../src/tobj_tess_pub.inc ../src/tobj_tess_impl.inc acutest.h

all: tester_c tester_c_features tess_tester

# Default C build: scalar, single-threaded, file I/O + mmap, both precisions.
tester_c: tester_c.c $(C_SRCS) $(C_DEPS)
	$(CC) $(CFLAGS) $(EXTRA_CFLAGS) -DTOBJ_ENABLE_FILE_IO -DTOBJ_ENABLE_MMAP \
		-I../src -o tester_c tester_c.c $(C_SRCS) -lm

# Every line parsed as its own verified-core window (resume path).
tester_c_window: tester_c.c $(C_SRCS) $(C_DEPS)
	$(CC) $(CFLAGS) $(EXTRA_CFLAGS) -DTOBJ_ENABLE_FILE_IO -DTOBJ_ENABLE_MMAP \
		-DTOBJ_CORE_WINDOW_BYTES=1 -I../src -o tester_c_window tester_c.c $(C_SRCS) -lm

# Feature C build: exercise SIMD + multithreading paths.
tester_c_features: tester_c.c $(C_SRCS) $(C_DEPS)
	$(CC) $(CFLAGS) $(EXTRA_CFLAGS) -DTOBJ_ENABLE_FILE_IO -DTOBJ_ENABLE_MMAP \
		-DTOBJ_ENABLE_SIMD -DTOBJ_ENABLE_MULTITHREADING -pthread \
		-I../src -o tester_c_features tester_c.c $(C_SRCS) -lm

# Opt-in correctly rounded float parsing (proved bignum parser).
tester_c_cr: tester_c.c $(C_SRCS) $(C_DEPS)
	$(CC) $(CFLAGS) $(EXTRA_CFLAGS) -DTOBJ_ENABLE_FILE_IO -DTOBJ_ENABLE_MMAP \
		-DTOBJ_CORRECTLY_ROUNDED -I../src -o tester_c_cr tester_c.c $(C_SRCS) -lm

# Tessellator unit/property tests.
tess_tester: tess_tester.c ../src/tobj_tess.c ../src/tobj_tess.h ../src/tobj_tess_pub.inc \
             ../src/tobj_tess_impl.inc acutest.h
	$(CC) $(CFLAGS) $(EXTRA_CFLAGS) -I../src -o tess_tester tess_tester.c \
		../src/tobj_tess.c -lm

# Tessellation regression fixtures (tess/fixtures/*.obj; see tess_fixtures.c).
# tess_fixtures.c includes ../src/tobj_tess.c itself, so only the loader is linked.
TESS_FIXTURES = $(sort $(wildcard tess/fixtures/*.obj)) \
                ../models/issue-295-trianguation-failure.obj
tess_fixtures: tess_fixtures.c ../src/tiny_obj_c.c ../src/tobj_tess.c $(C_DEPS)
	$(CC) $(CFLAGS) $(EXTRA_CFLAGS) -DTOBJ_ENABLE_FILE_IO -I../src -o tess_fixtures \
		tess_fixtures.c ../src/tiny_obj_c.c -lm

# Freestanding compile/link check: no libc, caller-supplied allocator.
tester_c_freestanding: tester_c_freestanding.c $(C_SRCS) $(C_DEPS)
	$(CC) $(CFLAGS) -std=c11 -Wall -Wextra -ffreestanding -DTOBJ_NO_LIBC \
		-I../src -o tester_c_freestanding tester_c_freestanding.c $(C_SRCS)

check: check_c check_phys check_refine

# Pure C11 test suite.
check_c: check_c_default check_c_window check_c_features check_c_cr check_tess check_c_freestanding \
         check_tess_fixtures

check_c_default: tester_c
	./tester_c

check_c_window: tester_c_window
	./tester_c_window

check_c_features: tester_c_features
	./tester_c_features

check_c_cr: tester_c_cr
	./tester_c_cr

check_tess: tess_tester
	./tess_tester

check_c_freestanding: tester_c_freestanding
	./tester_c_freestanding

check_tess_fixtures: tess_fixtures
	./tess_fixtures $(TESS_FIXTURES)
	./tess_fixtures --quality=shape $(TESS_FIXTURES)
	./tess_fixtures --quality=area $(TESS_FIXTURES)
	./tess_fixtures --quality=quad $(TESS_FIXTURES)

# Generated fixtures and fuzzer seeds are current (needs python3; not in check).
check_tess_gen:
	python3 tess/gen_fixtures.py --check

# MaterialX-in-MTL (tobj_mtlx): loader integration on the spec fixtures.
check_mtlx: ../src/tobj_mtlx.c ../src/tobj_mtlx.h mtlx_loader_test.c mtlx_roundtrip.c
	$(CC) -std=c11 -g -fsanitize=address,undefined -o mtlx_loader_test mtlx_loader_test.c ../src/tiny_obj_c.c ../src/tobj_tess.c ../src/tobj_mtlx.c -lm
	./mtlx_loader_test ../formal/Mtlx/tests/*.mtl
	$(CC) -std=c11 -g -Wall -Wextra -fsanitize=address,undefined -o mtlx_roundtrip mtlx_roundtrip.c ../src/tobj_mtlx.c
	./mtlx_roundtrip ../formal/Mtlx/tests/*.mtl ../fuzzer/corpus/mtlx/*.mtl

# Subdivision tags (tobj_subd): C11 loader vs golden files, and the
# canonical round trip.
SUBD_FIXTURES = ../formal/Subd/tests/bad.obj ../formal/Subd/tests/box.obj \
                ../formal/Subd/tests/multi.obj ../models/catmark_torus_creases0.obj
check_subd: ../src/tobj_subd.c ../src/tobj_subd.h subd_test.c subd_roundtrip.c
	$(CC) -std=c11 -g -fsanitize=address,undefined -o subd_test subd_test.c ../src/tiny_obj_c.c ../src/tobj_tess.c ../src/tobj_subd.c -lm
	$(CC) -std=c11 -g -Wall -Wextra -fsanitize=address,undefined -o subd_roundtrip subd_roundtrip.c ../src/tobj_subd.c
	for f in $(SUBD_FIXTURES); do b=$$(basename $$f .obj); \
	  ./subd_test $$f | diff -u subd/$$b.expected - || exit 1; done
	./subd_roundtrip $(SUBD_FIXTURES) ../fuzzer/corpus/subd/*.obj
	@echo "check_subd: ok"

# Skeleton lines (tobj_skel): C11 loader vs golden files, and the
# canonical round trip.
SKEL_FIXTURES = ../formal/Skel/tests/bad.obj ../formal/Skel/tests/inline.obj \
                ../formal/Skel/tests/norig.obj ../formal/Skel/tests/rig.obj
check_skel: ../src/tobj_skel.c ../src/tobj_skel.h skel_test.c skel_roundtrip.c
	$(CC) -std=c11 -g -fsanitize=address,undefined -o skel_test skel_test.c ../src/tiny_obj_c.c ../src/tobj_tess.c ../src/tobj_skel.c -lm
	$(CC) -std=c11 -g -Wall -Wextra -fsanitize=address,undefined -o skel_roundtrip skel_roundtrip.c ../src/tobj_skel.c
	for f in $(SKEL_FIXTURES); do b=$$(basename $$f .obj); \
	  ./skel_test $$f | diff -u skel/$$b.expected - || exit 1; done
	./skel_roundtrip $(SKEL_FIXTURES) ../fuzzer/corpus/skel/*.obj
	@echo "check_skel: ok"

clean:
	rm -rf tester_c_window \
	       tester_c tester_c_features tester_c_cr tess_tester tester_c_freestanding \
	       tess_fixtures

.PHONY: check_phys
check_phys:
	@set -eu; tmp=$$(mktemp -d); trap 'rm -rf "$$tmp"' EXIT; \
	$(CC) -std=c11 -g -Wall -Wextra -fsanitize=address,undefined -o "$$tmp/phys_test" \
	  phys_test.c ../src/tiny_obj_c.c ../src/tobj_tess.c ../src/tobj_phys.c -lm; \
	"$$tmp/phys_test"

.PHONY: check_phys_import
# Face refinement sidecar (tobj_refine): interior lattice points, shared
# boundary splits, watertightness, attribute interpolation, random faces.
refine_tester: refine_tester.c ../src/tobj_refine.c ../src/tobj_refine.h ../src/tiny_obj_c.c ../src/tobj_tess.c
	$(CC) -std=c11 -g -Wall -Wextra -fsanitize=address,undefined -fno-sanitize-recover=all \
	  -o refine_tester refine_tester.c ../src/tiny_obj_c.c ../src/tobj_tess.c ../src/tobj_refine.c -lm

check_refine: refine_tester
	./refine_tester

check_phys_import:
	@set -eu; tmp=$$(mktemp -d); trap 'rm -rf "$$tmp"' EXIT; \
	$(CC) -std=c11 -O2 -o "$$tmp/phys_test" \
	  phys_test.c ../src/tiny_obj_c.c ../src/tobj_tess.c ../src/tobj_phys.c -lm; \
	python3 -B phys/import_test.py "$$tmp/phys_test" $(PHYS_IMPORT_MODES)

PHYS_IMPORT_MODES ?= usd urdf mjcf

.PHONY: check_phys_lean
check_phys_lean:
	@set -eu; tmp=$$(mktemp -d); trap 'rm -rf "$$tmp"' EXIT; \
	$(CC) -std=c11 -O2 -o "$$tmp/phys_test" \
	  phys_test.c ../src/tiny_obj_c.c ../src/tobj_tess.c ../src/tobj_phys.c -lm; \
	cd ../formal; lean Phys/Model.lean; \
	  python3 -B Phys/diff.py lean Phys/Model.lean "$$tmp/phys_test" "$$tmp"
