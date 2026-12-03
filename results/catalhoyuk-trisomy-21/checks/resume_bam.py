"""Complete a partial ENA transfer using independently validated byte ranges."""
import argparse
from pathlib import Path

from aadr_counts import get_block


def resume(source, target, size):
    start = target.stat().st_size if target.exists() else 0
    if start > size:
        raise ValueError("partial transfer exceeds the size in the ENA manifest")
    with target.open("ab") as dest:
        while start < size:
            block, total = get_block(source, start, min(4_000_000, size - start))
            if total != size:
                raise ValueError("deposited object size changed")
            dest.write(block)
            start += len(block)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source")
    parser.add_argument("target", type=Path)
    parser.add_argument("size", type=int)
    args = parser.parse_args()
    resume(args.source, args.target, args.size)
