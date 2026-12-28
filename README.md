# When Monochromatic Recasting Fails for Primordial Black Holes: Multi-Bin Spectroscopy and Gravitational-Wave Searches

[Haoyu Wang](https://orcid.org/0009-0005-9117-0842) · [Manuscript](paper/main.pdf) · [Zenodo archive](https://doi.org/10.5281/zenodo.25726866) · [Input sources](SOURCES.md)

How much information survives when a search publishes only a limit at each mass? This package compares the reciprocal integral of Carr et al. with direct limits from a multi-bin photon spectrum, a microlensing model and two binary search models. It contains the response matrices, numerical results, Python analysis, finite-sum Lean proofs and manuscript source.

## Try the 22-bin example

With only NumPy installed, run the following command in the repository root.

```sh
python src/example_spi_whitened_recast.py
```

For the critical-collapse spectrum peaking at 3.2 × 10¹⁷ g, the script returns a recast limit of **0.823** and a direct limit of **1.221**. Only the first would exclude a dark matter fraction of one. To test another spectrum, pass its mass fraction per unit natural log mass on the supplied mass grid to `recast_emf`. Mass is in grams. The routine normalizes the spectrum by Simpson quadrature.

## Reproduce the paper offline

Use Python 3.12 with the versions in [requirements.txt](requirements.txt). The PDF build uses pdfLaTeX and BibTeX with REVTeX 4.2. The release was tested with Python 3.12.4 and TeX Live 2023.

```sh
python -m pip install -r requirements.txt
python src/verify.py
python src/reproduce.py --pdf
```

The first check evaluates analytic identities and tests the archived results. The replay creates a new directory, regenerates six figures, 85 numerical macros and four numerical tables, compares the rounded values with the manuscript and compiles the PDF. Table IV is a summary of the assumptions. Omit `--pdf` to run without TeX. The output directory is printed at the end. Pass `--out PATH` to select a new directory.

## Recalculate the likelihoods and detector response

Full replay uses eight additional files from OGLE and LIGO. Choose one command. The first uses the [local mirror layout](SOURCES.md). The second explicitly requests downloads to the new replay directory. Both check the recorded hashes.

```sh
python src/reproduce.py --full --inputs /path/to/mirror --pdf
python src/reproduce.py --full --fetch --pdf
```

Allow roughly 1 GB of scratch space. Run the front end to keep the original files intact. Individual low-level scripts write to their parent tree. Full replay starts with the archived primary-photon response and rebuilds all seven waveform grids. The comparisons assume independent SPI bin errors, a conditional OGLE foreground and modeled binary selection. The package does not integrate the greybody equation, estimate the SPI covariance, refit the OGLE event catalog or reweight LVK injections.

## Find a result

- [SPI](results/spi.json) contains the component limits, background fits and mass-loss tests. [OGLE](results/ogle.json) records the empirical and disk foreground comparisons.
- [O3](results/o3.json) and [O4a](results/o4.json) use `evolved` and `zscan` for the redshift-dependent prescription. `local` and `scan` use the present-day suppression factor. Inspect `roots` and `allowed` to recover disconnected intervals. The field `b` uses the first crossing only.
- In `results/*_response.npz`, masses `m` are in solar units, `z` is redshift, and `t` is the cosmic age ratio raised to 0.44. Rows of `w` in Gpc³ yr follow `numpy.triu_indices(len(m))`. Its columns include the integration weights, selection, exposure, volume element, time dilation and early rate evolution. Apply late-time suppression before summing over redshift. The older matrix in `data/lvk_o3_o4a/` is used only for the O3 regression check.
- [Audit.lean](lean/Audit.lean) and its pinned toolchain cover the finite sums specified in Appendix A. The [archived check](data/stage3_lean4_results.json) records 14 theorems. Python checks the proof-file hashes. To rebuild separately, use `lake build Audit` from `lean/` with the specified Mathlib revision available.

## Citation and licenses

Cite the paper and [version 1.0.0 of the reproduction package](https://doi.org/10.5281/zenodo.25726866), together with the relevant [data sources](SOURCES.md). Software is MIT licensed. The author's manuscript, figures, documentation and derived data are CC BY 4.0. See [LICENSE](LICENSE). Verify the distributed files with `shasum -a 256 -c SHA256SUMS` from the repository root.
