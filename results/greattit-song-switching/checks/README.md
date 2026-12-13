# Checks and full replay

## Offline check (standard library only, under 1 second)

From the result root directory with Python 3.12:

```sh
python3 -B checks/replay.py
```

This checks the consistency of the published summary and runs synthetic unit tests for duty cycle, same-type baselines in other bouts, and the two window starts.

## Full replay from OSF `n8ac9` (about 10 seconds after downloading, requires NumPy and SciPy)

Download the three Wytham Great Tit Song Dataset CSV files (CC BY 4.0, Merino Recalde et al. 2024) from `https://osf.io/n8ac9/`:

- `main.csv` (`https://osf.io/download/tnj2y/`), SHA-256 `497cc05221f93cef597f95390ea7a8122cd42d7da5dba6cc9ed0dab3d475f4d9`
- `great-tit-hits.csv` (`https://osf.io/download/9a56y/`), SHA-256 `580fee8440d7e213b7c8507903818d7748efaf4052ed94740a25ec8c1e5ccb80`
- `feature_vectors.csv` (`https://osf.io/download/6zuec/`), SHA-256 `c422dcb8f89a66db02942bbd69db9de9051b428cb06aa0c370587ac408f5c861`

Then install `checks/requirements.txt` and run:

```sh
python3 -B checks/replay.py --wytham-dir /path/to/osf_n8ac9
```

The replay verifies all three file hashes, enforces the `2021+2022` holdout filter (`91,760` songs, excluding `2020` development songs), and recomputes the primary `665`-pair matched contrast, the annual `2021`/`2022` splits, the strict known-father same-starting-type `k >= 5` rematch (`426` pairs), with annual splits. For the 20- and 40-second windows it also checks the point estimates, cluster-bootstrap intervals, and signed-rank tests for both clock starts and their paired difference. Those checks cover all matches, the similar-pause subset, windows ending within the annotation coverage, and rematching without pause length. Other secondary estimates in the paper or summary are not recomputed from the CSVs by this script.

## Further credits

- [Weary, Krebs, Eddyshaw, McGregor, and Horn (1988)](https://doi.org/10.1016/S0003-3472(88)80088-5), [Lambrechts’s reply (1988)](https://doi.org/10.1016/S0003-3472(88)80089-7), [Weary, Lambrechts, and Krebs (1991)](https://doi.org/10.1016/S0003-3472(05)80860-7), and [Dhondt and Lambrechts (1991)](https://biblio.naturalsciences.be/associated_publications/bjz/bjz_121-2/bjz_121_dhondt_247-256.pdf) studied the roles of motivation, time of day, and singing constraints in great tits.
- [Adhikerana (1992)](https://hdl.handle.net/10023/15073) studied singing decline in coal tits. [Riebel and Slater (1999)](https://doi.org/10.1006/anbe.1998.0984), [Riebel and Slater (2000)](https://doi.org/10.1006/anbe.2000.1421), [Brumm and Slater (2006)](https://doi.org/10.1007/s00265-006-0188-y), [Brumm, Lachlan, Riebel, and Slater (2009)](https://doi.org/10.1016/j.anbehav.2008.09.009), and [Deoniziak and Osiejuk (2016)](https://doi.org/10.1111/eth.12520) studied the timing and switching of chaffinch song.
- [Schraft, Medina, McClure, Pereira, and Logue (2017)](https://doi.org/10.1016/j.anbehav.2016.12.026), [Dinh, Peters, and Nowicki (2020)](https://doi.org/10.1016/j.anbehav.2020.06.018), [Vazquez-Cardona, Bonnell, Mower, Medina, Jiskoot, and Logue (2023)](https://doi.org/10.1093/beheco/arad030), and [Sierro, de Kort, and Hartley (2023)](https://doi.org/10.1016/j.isci.2023.108206) studied changes in vocal performance across songs, across the morning, or within a song.
- [Merino Recalde (2023)](https://doi.org/10.1111/2041-210X.14155) developed the software used to label the Wytham songs. [Merino Recalde and colleagues (2025)](https://doi.org/10.1016/j.cub.2025.02.016) studied demography and song culture. [Gallego, Martinez-Vargas, and Lopez (2026)](https://doi.org/10.1111/2041-210X.70399) used the corpus for individual identification.
