"""Cross-check that the Lean literals in Seed.lean and Grids.lean match the
4,096 completed seed signs, 64 popcounts, and 794 grid weights from data/H.txt."""
from ast import literal_eval
from pathlib import Path
import re

import check


HERE = Path(__file__).resolve().parent


def main():
    data = HERE.parent / 'data' / 'H.txt'
    seed = (HERE.parent / 'lean' / 'Seed.lean').read_text(encoding='utf-8')
    grids = (HERE.parent / 'lean' / 'Grids.lean').read_text(encoding='utf-8')
    bits = sum((x < 0) << i for i, x in enumerate(check.seed(data)))
    numbers = re.findall(r'0x[0-9a-f]+', seed)
    count6 = sum(i.bit_count() << (4 * i) for i in range(64))
    check.require(numbers == [hex(bits), hex(count6)], 'seed or popcount mismatch')
    tables = re.findall(r'\[[0-9,\s]+\]', grids)
    for level, n in enumerate([12, 24], 1):
        masks = [sum((v < 0) << j for j, v in enumerate(row))
                 for row in check.weights(n, level)]
        check.require(literal_eval(tables[level - 1]) == masks, 'weight mismatch')
    original = data.read_text(encoding='utf-8')
    check.require(original.startswith('4 13\n0 1 2 3 +\n'), 'first sign')
    print('Lean literals match 4096 signs, 64 popcounts and 794 weights')


if __name__ == '__main__':
    main()
