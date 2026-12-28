# Input sources and reuse

## INTEGRAL/SPI

Thomas Siegert (2021), [Galactic Diffuse Emission Spectrum between 0.5 and 8.0 MeV and between 30 keV and 8 MeV for the search of PBH Dark Matter, v3](https://doi.org/10.5281/zenodo.6505275), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The NFW spectrum, total spectrum and response matrix in `data/multibin_responses/integral_spi/` are unmodified. The CSV extracts columns from the spectra. The analysis uses the last 22 bins, the reported statistical errors and a fixed spatial template. The response pack contains the author's whitened primary-photon columns and the corresponding normalized data. Please also cite [Berteaud et al. (2022)](https://doi.org/10.1103/PhysRevD.106.023030) for the physical analysis.

## OGLE

[Mróz et al. (2024), Nature](https://arxiv.org/abs/2403.02398) and [Mróz et al. (2024), ApJS](https://arxiv.org/abs/2403.02386). The [OGLE LMC optical depth archive](https://www.astrouw.edu.pl/ogle/ogle4/LMC_OPTICAL_DEPTH/) provides the field tables, detection efficiencies and published limits. The 13 reported event times used by the example are in `src/instruments.py`. The likelihood uses a conditional foreground prescription, as described in the manuscript.

For local full replay, place `table1.txt`, `table8.txt`, `eff_o3_o4.tar.gz` and `limits.txt` under `<mirror>/multibin_responses/ogle_20yr/`. See the [multibin input manifest](data/multibin_responses/manifest.json) for exact file URLs and hashes.

## Gravitational-wave sensitivity

[LIGO document T2000012-v2](https://dcc.ligo.org/LIGO-T2000012-v2/public) supplies the noise amplitude spectral densities. For local full replay, place `aligo_O3actual_H1.txt`, `aligo_O3actual_L1.txt`, `avirgo_O3actual.txt` and `aligo_O4low.txt` under `<mirror>/lvk_o3_o4a/`. See the [detector manifest](data/lvk_o3_o4a/manifest.json). The input manifests also identify comparison files that the replay does not require.

Use the original providers' terms for the OGLE and detector files. This release supplies the derived results and links to those eight inputs. The optional downloader checks each file against its recorded size and SHA-256 before use.

## Limit-curve inventory

The [PBHbounds inventory](data/pbhbounds_snapshot/manifest.json) identifies the curves and comments from [Bradley Kavanagh's PBHbounds](https://github.com/bradkav/PBHbounds/tree/96bc0911292ca637a6c6a61029afe98a311595ad), pinned to commit `96bc0911292c`. See the [upstream MIT license](data/pbhbounds_snapshot/LICENSE). The inventory documents the discussion of published curves. The numerical replay is independent of those curve files.
