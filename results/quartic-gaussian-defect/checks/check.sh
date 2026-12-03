#!/bin/sh
set -eu
export OPENBLAS_NUM_THREADS=1
unset PYTHONOPTIMIZE
exec python3 -B "$(dirname "$0")/check.py"
