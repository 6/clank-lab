"""Check that verify.py and README.md give the same listings. Uses no network and no packages."""
from pathlib import Path
import sys

from verify import CLOBOR, CLVALI

notes = (Path(__file__).parent / "README.md").read_text(encoding="utf-8")
for source in (CLOBOR, CLVALI):
    offsets = [f"{record.offset:,}" for record in source.records]
    for value in (f"{source.count:,}", source.digest, source.capture, *offsets):
        if value not in notes:
            sys.exit(f"{source.name}: {value} is not in checks/README.md")
print("The checker and its notes agree.")
