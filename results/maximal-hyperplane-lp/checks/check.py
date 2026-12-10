#!/usr/bin/env python3
"""Run both exact-arithmetic checks of the rational certificate (standard library only)."""
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
import check_gram  # noqa: E402
import check_holder  # noqa: E402

certificate = json.loads(Path(__file__).with_name("certificate.json").read_text())
check_gram.check(certificate)
check_holder.audit(certificate)
print("OK")
