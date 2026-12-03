# The oldest known genetic evidence of trisomy 21 (Down syndrome): two related 8,700-year-old perinatal individuals from Neolithic Çatalhöyük

[![Checks](https://github.com/6/clank-lab/actions/workflows/catalhoyuk-trisomy-21.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/catalhoyuk-trisomy-21.yml)

[Çatalhöyük](https://en.wikipedia.org/wiki/%C3%87atalh%C3%B6y%C3%BCk), in central Anatolia, Türkiye, is one of the best-known Neolithic settlements; its people buried many of their dead beneath the floors of their houses. In 2025, Eren Yüncü, Mehmet Somel and colleagues, working with the Çatalhöyük Research Project, analyzed [131 ancient genomes from the site](https://doi.org/10.1126/science.adr2915), newly generated and previously published, and reconstructed family relationships among the burials. Two of the individuals they sequenced, cch130 and cch158, were related perinatal individuals of about 36 weeks' estimated development, buried beneath the floor of the same room about 8,700 years ago; the date comes from the house they were buried in, not from the remains themselves. In the public sequence data, the share of DNA fragments from chromosome 21, relative to the other non-sex chromosomes, is about one and a half times that of four individuals sequenced alongside them, along the whole of the chromosome's long arm, as a third copy of the chromosome would give. This is consistent with [trisomy 21 (Down syndrome)](https://en.wikipedia.org/wiki/Down_syndrome). The test follows earlier ancient-DNA work by [Cassidy and colleagues](https://doi.org/10.1038/s41586-020-2378-6), [Anastasiadou and colleagues](https://doi.org/10.1038/s42003-023-05642-z) and [Rohrlach and colleagues](https://doi.org/10.1038/s41467-024-45438-1). To our knowledge, this is the oldest evidence of trisomy 21 known from ancient DNA: the earliest previously published genetic case, PN07 from Poulnabrone, Ireland, is about 5,500 years old. Older cases have been proposed from skeletal features alone, among them [a Neanderthal child from Cova Negra, Spain](https://doi.org/10.1126/sciadv.adn9310). Whether the two share an inherited rearrangement or had two independent events is open.

<img src="data/dosage.svg" width="650" alt="Dosage ratio of each autosome: chromosome 21 near 1.5 for cch130 and cch158, every other autosome near 1, and the 26 other individuals of the comparison set near 1 everywhere">

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24785940](https://doi.org/10.5281/zenodo.24785940)

## Abstract

In public ancient DNA from Neolithic Çatalhöyük, Türkiye, two related children who died around the time of birth (perinatal individuals), cch130 and cch158, carry an excess of chromosome 21 DNA consistent with trisomy 21 (Down syndrome). Both were buried under the same room of a building whose occupation is dated to 6775–6700 BCE, about 8,700 years ago, in the site chronology of Plug, Hodder and Akkermans. To our knowledge, this is the oldest evidence of trisomy 21 known from ancient DNA, about 3,000 years older than the earliest previously published genetic case, PN07 from Poulnabrone, Ireland, about 5,500 years ago (Cassidy et al., Nature, 2020); older cases have been proposed from skeletal features alone. Relative to the other numbered chromosomes (the autosomes), each child has 1.545 times (cch130) and 1.518 times (cch158) as much chromosome 21 DNA as four individuals sequenced alongside them, close to the 3:2 ratio expected for three copies instead of two. Every other autosome lies between 0.93 and 1.02, and the excess extends along the long arm of chromosome 21. Independent analyses of the same sequence data reproduced the excess in both children. Yüncü and colleagues, who generated and published these data (Science, 2025), inferred that the two were second-degree relatives. Each child's DNA comes from a single preparation, so an error specific to that preparation remains possible. The reads cannot show how the extra DNA is arranged, or whether both relatives inherited the same rearrangement.

This work has not yet been reviewed by experts. The analyses, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Apply the test's criteria to cch130, cch158 and every other individual in the comparison set, regenerate the supporting tables and the figure, and check the paper's tables, figure, decisions and the values quoted for each individual against the recorded counts, in about two minutes with Python 3.11 or later, no packages, and Poppler's `pdftotext`. [checks/README.md](checks/README.md) says what each check covers.

```sh
bash checks/check.sh
```

To recount from the public archives, install curl and Python with pysam (and, for the last command, py2bit, pyBigWig and numpy). The first command downloads about 2.1 GB, the second about 7 GB, the third about 0.7 GB (the two-library comparison) and the fourth about 1.6 GB (damage counts and reference composition, run in the first command's directory after the third); each takes from several minutes to an hour, depending on the connection.

```sh
bash checks/reproduce.sh /tmp/catalhoyuk
bash checks/reproduce_batch.sh /tmp/catalhoyuk-batch
bash checks/reproduce_identity.sh /tmp/catalhoyuk
bash checks/reproduce_reference.sh /tmp/catalhoyuk
```

`bash checks/validate_rohrlach.sh /tmp/rohrlach` checks the ported model against Rohrlach and colleagues' released tables in under a second.

## Credits

The genomes, the kinship analysis, the burial and skeletal records and the dating of Building 6 are the work of Yüncü et al.: Eren Yüncü, Ayça Küçükakdağ Doğu, Damla Kaptan and Muhammed Sıddık Kılıç, who share first authorship, senior authors Clark Spencer Larsen, Scott D. Haddow, Anders Götherström, Christopher J. Knüsel, Füsun Özer, Ian Hodder and Mehmet Somel, and their coauthors, and of the excavators and specialists of the Çatalhöyük Research Project. Every finding here depends on their excavation, sequencing and public release of the data. Shahina Farid's 1999 archive report for the South Area describes the burials.

Jo-Hannah Plug, Ian Hodder and Peter Akkermans built the chronology of the site's levels that dates Building 6. Lara Cassidy and colleagues reported trisomy 21 in PN07, an infant buried at Poulnabrone, Ireland; Kyriaki Anastasiadou and colleagues reported it in an Iron Age neonate from Yorkshire; and Adam Ben Rohrlach and colleagues screened nearly 10,000 ancient individuals and released the model we ported. Mercedes Conde-Valverde and colleagues associated the inner-ear anatomy of a Neanderthal child from Cova Negra with Down syndrome. The Allen Ancient DNA Resource and the European Nucleotide Archive host the data. [Further credits](checks/README.md#further-credits). Apache-2.0 (see the repository's LICENSE), except the third-party material listed in [THIRD_PARTY.md](THIRD_PARTY.md).

## Cite

```bibtex
@misc{GrahamCatalhoyukTrisomy212026,
  author = {Graham, Peter},
  title = {{The oldest known genetic evidence of trisomy 21 (Down syndrome): two related 8,700-year-old perinatal individuals from Neolithic Çatalhöyük}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/catalhoyuk-trisomy-21-v1/results/catalhoyuk-trisomy-21}},
  doi          = {10.5281/zenodo.24785940}
}
```
