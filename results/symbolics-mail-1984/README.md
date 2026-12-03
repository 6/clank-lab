# Stanford received mail bearing symbolics.com 133 days before the domain's recorded registration

[![Checks](https://github.com/6/clank-lab/actions/workflows/symbolics-mail-1984.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/symbolics-mail-1984.yml)

On November 2, 1984, Stanford received two messages whose identifiers carry the name Symbolics.COM. Symbolics.com is commonly cited as the first registered .com. The Stanford receipt date precedes its recorded March 15, 1985 registration by 133 calendar days. The letters place that spelling on a computer outside Symbolics. The first grant and registration order remain open. [Stanford file directory](https://web.archive.org/web/20240112220459id_/https://saildart.org/%5BCOM,LSP%5D/toc1.html) · [Registry record](https://rdap.verisign.com/com/v1/domain/symbolics.com) · [ICANN’s anniversary account](https://www.icann.org/en/blogs/details/celebrating-the-rise-of-the-modern-internet-the-first-dot-com-domain-name-turns-30-16-3-2015-en)

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24781078](https://doi.org/10.5281/zenodo.24781078)

## Abstract

Two messages received at Stanford on November 2, 1984, carry the name Symbolics.COM in their Message-ID fields, the identifiers assigned by the senders. That was 133 calendar days before March 15, 1985, the recorded registration date of the domain commonly cited as the first registered .com. These are the earliest such messages we found in the Stanford correspondence we examined. Two days earlier, one of the same computers used a shorter name without .COM. The archived mail shows how the longer name traveled outside the company while delivery still used older host names. In April 1985 Charles Hornig of Symbolics confirmed that the domain was registered by then. The November letters leave open when the first grant occurred, which domain was registered first, and whether other computers could look up the name in November.

This work has not yet been reviewed by experts. The archival research, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Run this command from the result directory with Python 3.10 or later. Allow a few minutes for the first download. With both listings saved, it takes under a second on a recent laptop.

```sh
python3 checks/verify.py mail-cache
```

The program prints five original Message-IDs with their sender dates and Stanford receipt times, checks the .ARPA sender addresses and relay clocks, recomputes the 133-day local and 132-day UTC calendar intervals and tests ten deliberate corruptions. The same command works offline once the listings are in place. [Source files and decoding instructions](checks/README.md)

## Credits

Robert W. Kerns and David A. Moon wrote the two November 2 letters. Daniel L. Weinreb wrote a later one. Bruce Guenther Baumgart and the Stanford community preserved the correspondence in the SAILDART archive. R. E. Gorin documented Stanford’s DART tape format. David H. Crocker specified the Message-ID field in RFC 822. Their descriptions help readers interpret the stored words and the mail fields.

Charles Hornig documented the domain's registration status in April 1985. Kevin Murphy drew attention to Hornig’s letter in two articles in 2010. Frédéric Cambus observed in 2018 that the December 1987 domain summary omitted NORDU.NET. The paper credits Cambus for that observation. [Further credits](checks/README.md#further-credits). Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamSymbolicsMail19842026,
  author = {Graham, Peter},
  title = {{Stanford received mail bearing symbolics.com 133 days before the domain's recorded registration}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/symbolics-mail-1984-v1/results/symbolics-mail-1984}},
  doi          = {10.5281/zenodo.24781078}
}
```
