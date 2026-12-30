.PHONY: verify

PYTHON ?= python3
CURL ?= curl
SHA256SUM ?= sha256sum
TAR ?= tar
CC ?= cc
CADICAL_BIN ?=
DRAT_TRIM_BIN ?=
OUT_DIR ?=

verify:
	@set -eu; \
	TMP=$$(mktemp -d); \
	trap 'rm -rf "$$TMP"' EXIT HUP INT TERM; \
	CAD="$(CADICAL_BIN)"; \
	if [ -z "$$CAD" ]; then \
		CAD_URL=$$(awk '$$1=="cadical-c607304.tar.gz"{print $$2}' tools.txt); \
		CAD_SHA=$$(awk '$$1=="cadical-c607304.tar.gz"{print $$3}' tools.txt); \
		$(CURL) -fsSL "$$CAD_URL" -o "$$TMP/cadical-c607304.tar.gz"; \
		printf '%s  %s\n' "$$CAD_SHA" "$$TMP/cadical-c607304.tar.gz" | $(SHA256SUM) --check --status; \
		$(TAR) -xzf "$$TMP/cadical-c607304.tar.gz" -C "$$TMP"; \
		CAD_DIR="$$TMP/cadical-c60730422e758ef1cebe7aeddf2dda31c996bf04"; \
		(cd "$$CAD_DIR" && sh configure && $(MAKE) -j4) > "$$TMP/cadical-build.log" 2>&1 || { tail -20 "$$TMP/cadical-build.log"; exit 1; }; \
		CAD="$$CAD_DIR/build/cadical"; \
	fi; \
	DT="$(DRAT_TRIM_BIN)"; \
	if [ -z "$$DT" ]; then \
		DT_URL=$$(awk '$$1=="drat-trim.c"{print $$2}' tools.txt); \
		DT_SHA=$$(awk '$$1=="drat-trim.c"{print $$3}' tools.txt); \
		$(CURL) -fsSL "$$DT_URL" -o "$$TMP/drat-trim.c"; \
		printf '%s  %s\n' "$$DT_SHA" "$$TMP/drat-trim.c" | $(SHA256SUM) --check --status; \
		$(CC) -O2 -D_GNU_SOURCE "$$TMP/drat-trim.c" -o "$$TMP/drat-trim"; \
		DT="$$TMP/drat-trim"; \
	fi; \
	mkdir -p "$$TMP/cnfs"; \
	$(PYTHON) -IB verify.py --emit-dir "$$TMP/cnfs"; \
	for enc in truth512 unary; do \
		rc=0; "$$CAD" "$$TMP/cnfs/cal_block_$$enc.cnf" > "$$TMP/cnfs/cal_block_$$enc.sat.log" 2>&1 || rc=$$?; \
		if [ "$$rc" -ne 10 ]; then \
			echo "FAIL calibration 2x2 block [$$enc]: expected SAT exit 10, got $$rc"; \
			exit 1; \
		fi; \
	done; \
	echo "PASS Calibration: 2x2 block has a direct whole-plane distinct predecessor (3-cell L-tromino) and its M=1 relaxed window formulas are SAT under both encodings."; \
	for var in A B; do \
		for enc in truth512 unary; do \
			tag="var$${var}_$${enc}_M1"; \
			cnf="$$TMP/cnfs/uf_$$tag.cnf"; \
			drat="$$TMP/cnfs/uf_$$tag.drat"; \
			rc=0; "$$CAD" "$$cnf" "$$drat" > "$$TMP/cnfs/uf_$$tag.cad.log" 2>&1 || rc=$$?; \
			if [ "$$rc" -ne 20 ]; then \
				echo "FAIL Variant $$var [$$enc]: expected UNSAT exit 20, got $$rc"; \
				exit 1; \
			fi; \
			rc=0; "$$DT" "$$cnf" "$$drat" > "$$TMP/cnfs/uf_$$tag.dt.log" 2>&1 || rc=$$?; \
			if [ "$$rc" -ne 0 ]; then \
				cat "$$TMP/cnfs/uf_$$tag.dt.log"; \
				echo "FAIL drat-trim on uf_$$tag: exit $$rc"; \
				exit 1; \
			fi; \
			rc=0; "$$CAD" "$$TMP/cnfs/neg_drop_$$tag.cnf" > "$$TMP/cnfs/neg_drop_$$tag.log" 2>&1 || rc=$$?; \
			if [ "$$rc" -ne 10 ]; then \
				echo "FAIL drop-mismatch control on $$tag: expected SAT exit 10, got $$rc"; \
				exit 1; \
			fi; \
			rc=0; "$$DT" "$$TMP/cnfs/neg_tamp_$$tag.cnf" "$$drat" > "$$TMP/cnfs/neg_tamp_$$tag.dt.log" 2>&1 || rc=$$?; \
			if [ "$$rc" -ne 1 ]; then \
				cat "$$TMP/cnfs/neg_tamp_$$tag.dt.log"; \
				echo "FAIL tampered-CNF control on $$tag: expected exit 1, got $$rc"; \
				exit 1; \
			fi; \
		done; \
	done; \
	if [ -n "$(OUT_DIR)" ]; then \
		$(PYTHON) -IB verify.py --finalize-dir "$$TMP/cnfs" --out-dir "$(OUT_DIR)"; \
	else \
		$(PYTHON) -IB verify.py --finalize-dir "$$TMP/cnfs"; \
	fi
