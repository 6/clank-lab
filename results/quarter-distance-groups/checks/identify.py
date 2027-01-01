"""Reads the six tables from the Lean file and prints a GAP program that identifies them.
Usage, from this folder: python3 -I identify.py ../lean/DQ/Data.lean | gap -q"""
import re, sys
text = open(sys.argv[1]).read()
part = text[text.index("def tabN"):text.index("def invN")]
tabs = [int(t, 16) for t in re.findall(r"=> (0x[0-9a-f]+)", part)]
assert len(tabs) == 6
for T in tabs:
    M = [[(T >> (6 * (64 * y + x))) % 64 + 1 for y in range(64)] for x in range(64)]
    print(f"Print(IdGroup(GroupByMultiplicationTable({M})), \"\\n\");")
print("QUIT;")
