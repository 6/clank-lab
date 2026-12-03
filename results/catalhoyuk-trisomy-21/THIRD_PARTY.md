# Third-party material

`checks/rohrlach_model.py` is a Python port of the trisomy 21 model in `Rohrlach_Trisomy_analysis.R` from [BenRohrlach/TrisomyAncientDNAStudy](https://github.com/BenRohrlach/TrisomyAncientDNAStudy) (commit 6e48e12), which is under the MIT License:

```text
MIT License

Copyright (c) 2023 Ben Rohrlach

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

`checks/validate_rohrlach.sh` downloads that repository's read counts and Figure 1 source table at the same commit; they are not redistributed here.

The files in `data/` are counts derived from the alignments Yüncü and colleagues deposited in the European Nucleotide Archive (project PRJEB76443) and from release v66.p1 of the Allen Ancient DNA Resource, together with GC counts from the hg19 reference. No sequence reads, genotypes or images are redistributed. The quotations in the paper are from the cited sources.
