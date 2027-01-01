Build and check the paper site with Python 3.9+, Node.js 22+ and `pdftotext`:

```sh
npm ci --prefix site --ignore-scripts --no-audit --no-fund
python3 -m unittest discover -s site -p 'test_*.py'
python3 site/build.py . _site --base-url https://clanklab.org/
python3 site/check.py _site --base-url https://clanklab.org/
```

The output directory must be empty. The build verifies each paper's PDF
against the Zenodo checksum in `site/papers.json`. Use a Git checkout with
the public release tags. Each paper links to its result folder at the highest
numbered `<slug>-vN` tag when one exists. If you build from a different checkout,
pass that checkout to `check.py --checkout` as well.

Math is rendered to native MathML at build time using KaTeX 0.19.0,
pinned by the npm lockfile. Inline `$…$` and `\(…\)`, and display `$$…$$`
and `\[…\]`, are supported in visible titles and abstracts. Use `\$` for a
literal dollar; unmatched dollars and
currency such as `$5 or $10` are left as text. Whitespace immediately inside
single dollars, or a digit immediately after the closing dollar, prevents
them from being treated as math. Invalid TeX fails the build.

The browser renders MathML with its own math fonts. The generated pages
need no KaTeX scripts, stylesheets or fonts and work with JavaScript disabled,
except that the category filter then has no permalink.
MathML provides accessible formulas. Document titles and Highwire `citation_*`
metadata retain their original plain text, including TeX.
The checker rejects raw math in visible text, HTML in citation metadata,
and unexpected scripts, stylesheets or other assets. See
`vendor/katex/README.md` for the dependency and license.

## Publishing a paper

Builds and checks never contact Zenodo; they read `site/papers.json`. After a
paper or a new version is published, or its Zenodo record is edited, run

```sh
python3 site/update_paper.py <slug>
```

and commit `site/papers.json` with the DOI in the result's README. A new paper's
category comes from its MSC 2020 code; pass `--category` to choose another. An
existing category is kept. This normally makes one request. `--all` refreshes every paper with one paged query. The
build fails if a README's "Archived on Zenodo" DOI is missing from the file.
While a new version is being released, the site serves the PDF from the last
recorded release tag.

## Feed

`/feed.xml` is an Atom feed of the newest 50 papers, built from the same files as the
pages. An entry's ID is its page address, so don't rename a published slug.

## Hexagon links

A paper page links to Hexagon when `site/papers.json` has a `hexagon_id` for it.
`python3 site/update_paper.py --hexagon works.jsonl` adds missing IDs from a list
of the author's works, one JSON object with `title` and `url` per line, without
contacting Hexagon. Papers are matched by exact title. Zenodo updates keep the ID.

## Figures

A paper page shows the first SVG in the result's README, with its alt text as
the caption, so write the alt text for all readers. An entry in
`site/figures.json` overrides the file, alt text or caption. If the entry has no
`path`, the file is `site/figures/<slug>.svg`, for a figure that is only in the
paper or was redrawn for the site.

## Summaries

Keep each entry in `site/plain_summaries.json` near 60 words: the question, who
asked it, the answer and any major limit. The build warns above 100 words.

## Categories

Each paper's `category` in `site/papers.json` is shown on the homepage, and the
filter is built from them. The filter has a permalink such as
`/#number-theory`. Reuse an existing category where one fits. The build
warns about papers without one.

## Analytics

Set `ANALYTICS_TOKEN` in `build.py` to the Cloudflare Web Analytics site token
to add its script to every page. The token is public. With an empty token the
pages make no third-party requests. The checker allows only that exact script.

## Concurrent work

The optional `site/concurrent_work.json` maps each credited paper slug to
one HTTPS `url`, a link `label` and a single-line `timeline`. Supply plain
text. The build escapes all three fields and the checker expects the exact
link on that paper alone. To show the note before the renderer is deployed,
append a space, the label, a space and the timeline to the plain summary.
The renderer replaces that exact suffix with the linked note.

Build the site before and after adding the credits with the same records,
PDFs and release tags. Run `python3 site/test_concurrent_work.py before after`
on those output directories to check that only credited paper pages changed
and that every other file is byte-identical.
