"""Print the named statements and their standing hypotheses from the pinned source PDFs.

Usage: python3 named_inputs.py PDF_DIRECTORY [SOURCE]
Use Poppler pdftotext -layout (26.01.0 for the indexed rendering). Page numbers
in the output are physical PDF pages. Consult them for the original typography.
"""
import hashlib
from pathlib import Path
import subprocess
import sys

SOURCES = {'bklos': ('af4e5ab9b250700c95c09946509e88b8a3f4a4f7efedf6ddc882a5f742478880',
           'd99ea2424a24923ac10606303ec403fe5025e39a97cfa68d7f0ad63fd45a3152',
           [('Theorem 2.1 and the ordering', [(85, 109)]),
            ('Lemma 9.1 and equation (9.1)', [(644, 652)]),
            ('Cassels, equation (9.2)', [(672, 677)])]),
 'cgls': ('d1c1afe0e91cd43851918d6999481bbfa7a34ec8473a3817468f769a13783f38',
          'b4efe5b09e123ac5d5b50be5b6136a1ac72d0dde154dda7de3f4643386fef2d0',
          [('Theorem E', [(95, 104), (265, 271)]),
           ('Theorem 5.2.1 and Corollary 5.2.2', [(3151, 3159), (3209, 3213)]),
           ('Remark 5.2.4 (credit)', [(3227, 3236)])]),
 'cgs': ('4ca65e104b68ce441b2d62ba39af96bc4058fab26947919d5a8d4a6eb929382e',
         'ebf0defc323f7c88809789abd135ce7c60cdc1a42cc4e5e41e19ea0e951097cd',
         [('Theorem A', [(72, 85)]), ('Theorem D', [(297, 308)])]),
 'cst': ('3eef3f34a03d21575bdb352acfaa0bef2fbe3701068a65798cb89a6ae84333e7',
         '4a737ee2877cd44dec3afad06523d85546a2b32b7065522b443eb19e7a4cead2',
         [('Heegner conditions and Theorem 1.1', [(79, 90), (105, 140)]),
          ('Definite conditions and Theorem 1.2', [(159, 179), (214, 249)])]),
 'brau': ('d1d80ea34946f421c8026bb72438daeeb2bab3a411ffa434456a893936c8ba93',
          '72d36ce822ceeab610b89af83ab1cdb775b0d784eaa10b57979adb955bd7cb2c',
          [('Proposition 5.2 and standing hypotheses', [(608, 622), (640, 643)])]),
 'klpub': ('89fb8fc110c52f3b5351213ea4e018f744dd28fff8fa9c23f1b79cf8f84e80d1',
           '3d789b9c3b464d5d2e705b4afc7b663aafb8c0baabdf7a707bf195432e0ecb28',
           [('Even label and optimality (Remark 5.3)', [(334, 339), (1606, 1610)]),
            ('Theorem 7.1 (both alternatives)', [(2166, 2194)]),
            ('Equation (29)', [(2577, 2604)]),
            ('Corollary 8.3', [(2788, 2793)]),
            ('Definition 9.1, Theorem 9.2 and Proposition 9.3', [(2816, 2842), (2844, 2866)])]),
 'bd': ('c496d05db06b9a0c93738f7de4fcd6442c7d1ff7d9bc1ebdc4202b0a4086f4d8',
        'f6cf29d06883a30d7381f9bc01208917e733c47c80dddf9adc2cb05f19b88a0f',
        [('Theorem 2.2 and standing hypotheses', [(9, 28), (65, 79), (89, 107)])]),
 'bst': ('a8d89860b698d2a533abf4dcd4c76354728ec5888f619890d53439d5102a2b03',
         '5a8da9c0bbb85f9402c14c2c7a27d64e28e0ad61873894b3c3365227b48a633b',
         [('Davenport–Heilbronn, Theorem 1', [(50, 59)])])}

SOURCES['manin-semistable'] = ('61cde659ac3089225539b58bfdf0082cb63ce39d1ca8bd7f8952b424e7132b6c', 'f425c17d1a1f3ac7a485b6dc81f75f27ae96360e0120496c04da6a9a35e6e5fc', [('Theorem 1.2 (=2.13), optimality and the local valuation', [(60, 62)])])

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    root = Path(sys.argv[1])
    selected = sys.argv[2] if len(sys.argv) == 3 else None
    if selected is not None and selected not in SOURCES:
        raise SystemExit("Unknown source: " + selected)
    for name, (pdf_hash, text_hash, entries) in SOURCES.items():
        if selected is not None and selected != name:
            continue
        pdf = root / (name + ".pdf")
        if digest(pdf.read_bytes()) != pdf_hash:
            raise SystemExit("Different source PDF: " + str(pdf))
        data = subprocess.check_output(["pdftotext", "-enc", "UTF-8", "-layout", str(pdf), "-"])
        if digest(data) != text_hash:
            raise SystemExit("Different text rendering; use Poppler 26.01.0: " + str(pdf))
        lines = data.decode().split("\n")
        for label, spans in entries:
            print("\n" + name + " — " + label)
            for start, stop in spans:
                before = "\n".join(lines[:start-1])
                passage = "\n".join(lines[start-1:stop])
                first = 1 + before.count("\f") + int(passage.startswith("\f"))
                last = 1 + before.count("\f") + passage.count("\f")
                print(f"[original PDF pp. {first}–{last}; layout lines {start}–{stop}]")
                print(passage)
                if name == "bd" and start == 65:
                    print("[Typeset condition 1, p. 2: p ∤ 6cN·Disc(K). The negated divisibility glyph is split in the text layer.]")
if __name__ == "__main__":
    main()
