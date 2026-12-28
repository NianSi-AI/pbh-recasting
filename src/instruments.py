"""Instrument inputs for the revised paper, adapted from the frozen analysis."""
from __future__ import annotations

import csv
import math
import pathlib
import tarfile

import numpy as np
from scipy import optimize, special
_trapz = getattr(np, "trapezoid", getattr(np, "trapz", None))
import astropy.constants as const
from astropy.io import fits
import astropy.units as u
REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "data"
SPI_DIR = DATA_DIR / "multibin_responses" / "integral_spi"
OGLE_DIR = DATA_DIR / "multibin_responses" / "ogle_20yr"

ME_KEV = 510.99895
DELTA_CHI2_95 = 2.705543
G_CGS = const.G.cgs.value
C_CM_S = const.c.cgs.value
MSUN_G = const.M_sun.cgs.value

def simpson_weights(x: np.ndarray) -> np.ndarray:
    n = len(x)
    assert n % 2 == 1 and n >= 3
    h = x[1] - x[0]
    w = np.ones(n, dtype=float)
    w[1:-1:2] = 4.0
    w[2:-2:2] = 2.0
    return w * (h / 3.0)


def spi():
    pack = np.load(DATA_DIR / "spi_22bin_whitened_recast_pack.npz")
    M_grid = pack["M_g"]
    log10_M = np.log10(M_grid)
    ln_M = np.log(M_grid)
    w_s = simpson_weights(ln_M)
    U_nfw = pack["U_nfw"]

    rows = list(csv.DictReader((SPI_DIR / "spi_multibin_spectrum.csv").open(encoding="utf-8")))
    sl22 = slice(2, 24)
    s22_nfw = np.array([float(r["NFW_stat_err"]) for r in rows])[sl22]
    d22_tot = np.array([float(r["Total_rate"]) for r in rows])[sl22]
    s22_tot = np.array([float(r["Total_stat_err"]) for r in rows])[sl22]
    K22 = U_nfw * s22_nfw[:, None]

    with fits.open(SPI_DIR / "spectral_response_0030-8000keV.rmf.fits.gz") as rmf:
        mat_tab = rmf["MATRIX"].data
        e_lo = np.array(mat_tab["ENERG_LO"], dtype=float)
        e_hi = np.array(mat_tab["ENERG_HI"], dtype=float)
        e_mid = 0.5 * (e_lo + e_hi)
        de = e_hi - e_lo
        R_mat = np.zeros((24, len(e_mid)), dtype=float)
        for j in range(len(e_mid)):
            ngrp = int(mat_tab["N_GRP"][j])
            if ngrp <= 0:
                continue
            f_ch = np.atleast_1d(mat_tab["F_CHAN"][j])
            n_ch = np.atleast_1d(mat_tab["N_CHAN"][j])
            vals = np.atleast_1d(mat_tab["MATRIX"][j])
            ptr = 0
            for g in range(ngrp):
                fc, nc = int(f_ch[g]), int(n_ch[g])
                R_mat[fc : fc + nc, j] = vals[ptr : ptr + nc]
                ptr += nc
    R22 = R_mat[sl22, :]

    def ore_powell_pdf(E: np.ndarray) -> np.ndarray:
        x = E / ME_KEV
        out = np.zeros_like(E)
        m = (x > 1e-6) & (x < 1.0 - 1e-6)
        xm = x[m]
        out[m] = (2.0 / (math.pi**2 - 9.0)) * (
            xm * (1.0 - xm) / ((2.0 - xm) ** 2)
            - 2.0 * ((1.0 - xm) ** 2) / ((2.0 - xm) ** 3) * np.log(1.0 - xm)
            + (2.0 - xm) / xm
            + 2.0 * (1.0 - xm) / (xm**2) * np.log(1.0 - xm)
        ) / ME_KEV
        return out

    def gauss_bin(mu: float, sig: float) -> np.ndarray:
        return 0.5 * (
            special.erf((e_hi - mu) / (math.sqrt(2.0) * sig))
            - special.erf((e_lo - mu) / (math.sqrt(2.0) * sig))
        )

    line_511 = R22 @ gauss_bin(511.0, 1.3)
    ops_cont = R22 @ (ore_powell_pdf(e_mid) * de)
    line_26_60 = R22 @ (gauss_bin(1809.0, 1.7) + 0.18 * (gauss_bin(1173.0, 1.5) + gauss_bin(1332.0, 1.5)))
    line_7 = R22 @ gauss_bin(478.0, 2.4)
    line_22 = R22 @ gauss_bin(1275.0, 8.5)

    t_ic = R22 @ (((e_mid / 1000.0) ** (-1.24)) * de)
    dt_ic = R22 @ (((e_mid / 1000.0) ** (-1.24)) * np.log(e_mid / 1000.0) * de)
    U_tot = K22 / s22_tot[:, None]
    # Flexible profile. Benchmark the three starts with profile_check.py.
    def bg_fit_uncon(pbh22: np.ndarray, f_pbh: float, robust=True, bounded=False) -> tuple[float, float, float, np.ndarray]:
        y_rem = d22_tot - f_pbh * pbh22

        def solve_lin(EC: float, a1: float) -> tuple[float, np.ndarray]:
            tv = R22 @ (np.exp(-e_mid / EC) * de)
            ti = R22 @ (((e_mid / 1000.0) ** a1) * de)
            annihilation = line_511 + 4.5 * ops_cont if bounded else ops_cont
            T = np.column_stack([tv, ti, line_511, annihilation, line_26_60, line_7, line_22])
            W_T = T / s22_tot[:, None]
            W_y = y_rem / s22_tot
            P = np.zeros((2, 7))
            P[0, 5] = 1.0 / 2.0e-4
            P[1, 6] = 1.0 / 1.3e-4
            coef, rnorm = optimize.nnls(np.vstack([W_T, P]), np.concatenate([W_y, [0.0, 0.0]]))
            return float(rnorm**2), coef

        def obj(p: list[float]) -> float:
            if not (2.0 <= p[0] <= 30.0 and -2.5 <= p[1] <= -0.5):
                return 1e12
            return solve_lin(float(p[0]), float(p[1]))[0]

        res = optimize.minimize(obj, [5.8, -1.24], method="Nelder-Mead", options={"xatol": 1e-4, "fatol": 1e-5})
        if robust:
            # A shallow valley can end on either cutoff or index boundary.
            candidates=[res]
            for ec0,alpha0 in [(2.1,-1.55),(17.,-.70)]:
                candidates.append(optimize.minimize(obj,[ec0,alpha0],method="Nelder-Mead",
                     bounds=((2.,30.),(-2.5,-.5)),options={"xatol":1.e-5,"fatol":1.e-7}))
            res=min(candidates,key=lambda t:t.fun)
        c2, coef = solve_lin(float(res.x[0]), float(res.x[1]))
        return c2, float(res.x[0]), float(res.x[1]), coef
    def bg_fit_bounded(pbh22,f_pbh,robust=True):
        return bg_fit_uncon(pbh22,f_pbh,robust,True)

    tv_58 = R22 @ (np.exp(-e_mid / 5.8) * de)

    def bg_fit_prior(pbh22: np.ndarray, f_pbh: float) -> tuple[float, float]:
        y_rem = d22_tot - f_pbh * pbh22

        def solve_a1(a1: float) -> float:
            ti = R22 @ (((e_mid / 1000.0) ** a1) * de)
            T = np.column_stack([tv_58, ti, line_511, line_511 + 4.5 * ops_cont, line_26_60, line_7, line_22])
            W_T = T / s22_tot[:, None]
            W_y = y_rem / s22_tot
            P = np.zeros((2, 7))
            P[0, 5] = 1.0 / 2.0e-4
            P[1, 6] = 1.0 / 1.3e-4
            _, rnorm = optimize.nnls(np.vstack([W_T, P]), np.concatenate([W_y, [0.0, 0.0]]))
            return float(rnorm**2) + ((a1 - (-1.245)) / 0.15) ** 2

        res = optimize.minimize_scalar(solve_a1, bounds=(-2.5, -0.5), method="bounded", options={"xatol": 1e-6})
        return float(res.fun), float(res.x)
    assert U_nfw.shape==(22,1201) and np.allclose(np.diff(ln_M),ln_M[1]-ln_M[0])
    return locals()

def ogle():
    t1_weights: dict[str, float] = {}
    for ln in (OGLE_DIR / "table1.txt").read_text(encoding="utf-8", errors="replace").splitlines():
        s = ln.strip()
        if not s or s.startswith("#") or not s.startswith("LMC"):
            continue
        parts = s.split()
        t1_weights[parts[0]] = float(parts[6])  # nstars1: stars observed in both OGLE-III and OGLE-IV

    t8_prefix_weights: dict[str, float] = {}
    for ln in (OGLE_DIR / "table8.txt").read_text(encoding="utf-8", errors="replace").splitlines():
        s = ln.strip()
        if not s or s.startswith("#") or not s.startswith("LMC"):
            continue
        parts = s.split()
        prefix = parts[0].split(".")[0]
        t8_prefix_weights[prefix] = t8_prefix_weights.get(prefix, 0.0) + float(parts[8])

    bins_lo = bins_hi = weighted_sum = None
    total_w = 0.0
    matched_fields = 0
    matched_t8_prefix = 0
    n_fields = 0
    with tarfile.open(OGLE_DIR / "eff_o3_o4.tar.gz", "r:gz") as tf:
        for m in tf.getmembers():
            if not m.isfile() or not m.name.endswith("_eff.txt"):
                continue
            field = pathlib.Path(m.name).name.replace("_eff.txt", "")
            arr = np.loadtxt(tf.extractfile(m))
            if bins_lo is None:
                bins_lo = arr[:, 0]
                bins_hi = arr[:, 1]
                weighted_sum = np.zeros_like(arr[:, 2])
            n_fields += 1
            if field in t1_weights and t1_weights[field] > 0.0:
                matched_fields += 1
                wv = t1_weights[field]
            else:
                wv = 0.0
            if field in t8_prefix_weights and t8_prefix_weights[field] > 0.0:
                matched_t8_prefix += 1
            weighted_sum += wv * arr[:, 2]
            total_w += wv

    assert n_fields == 43 and matched_fields == 43 and matched_t8_prefix == 43, (
        f"OGLE field matching incomplete: n={n_fields}, t1={matched_fields}, t8_prefix={matched_t8_prefix}"
    )
    assert bins_lo is not None and bins_hi is not None and weighted_sum is not None
    eff_20yr = weighted_sum / total_w
    n_bins = len(bins_lo)
    assert n_bins == 25

    lim_arr = np.loadtxt(OGLE_DIR / "limits.txt")
    tE_events = np.array([35.165, 165.941, 52.127, 13.497, 70.383, 80.791, 41.474, 45.923, 7.007, 88.188, 32.204, 41.800, 13.790])
    ltE_events = np.log10(tE_events)
    lt_mid = 0.5 * (bins_lo + bins_hi)
    d_lt = bins_hi - bins_lo
    d_ln_t = d_lt * math.log(10.0)
    n_obs_bins, _ = np.histogram(ltE_events, bins=np.append(bins_lo, bins_hi[-1]))
    assert int(np.sum(n_obs_bins)) == 13

    mu_bg = float(np.mean(ltE_events))
    sig_bg = float(np.std(ltE_events, ddof=1))
    # Empirical distribution of detections, integrated over bins.
    raw_bg = special.ndtr((bins_hi - mu_bg) / sig_bg) - special.ndtr((bins_lo - mu_bg) / sig_bg)
    lam_bg = 13.0 * raw_bg / float(np.sum(raw_bg))

    x_los = np.linspace(0.005, 0.995, 200)
    D_LMC_kpc, R_0_kpc, a_iso_kpc, v_c_kms = 50.0, 8.2, 5.0, 220.0
    cos_lb = math.cos(math.radians(280.5)) * math.cos(math.radians(-32.9))
    r_gal_sq = R_0_kpc**2 + (x_los * D_LMC_kpc) ** 2 - 2.0 * R_0_kpc * (x_los * D_LMC_kpc) * cos_lb
    rho_rel = (R_0_kpc**2 + a_iso_kpc**2) / (r_gal_sq + a_iso_kpc**2)
    D_s_cm = (D_LMC_kpc * u.kpc).to(u.cm).value
    R_E_1Msun_cm = np.sqrt(4.0 * G_CGS * MSUN_G * D_s_cm * x_los * (1.0 - x_los) / (C_CM_S**2))
    t_char_1Msun_d = (R_E_1Msun_cm / (v_c_kms * 1e5)) / 86400.0

    log10_M_grid = np.linspace(-6.0, 4.0, 501)
    ln_M_grid = log10_M_grid * math.log(10.0)
    w_simp_m = simpson_weights(ln_M_grid)
    M_grid = 10.0**log10_M_grid
    t_bin_d = 10.0**lt_mid

    K_ogle_raw = np.zeros((n_bins, len(M_grid)), dtype=float)
    for jm, m_val in enumerate(M_grid):
        sqrt_m = math.sqrt(m_val)
        uv = (sqrt_m * t_char_1Msun_d[None, :]) / t_bin_d[:, None]
        integrand_x = rho_rel[None, :] * R_E_1Msun_cm[None, :] * (uv**3) * np.exp(-(uv**2))
        dGamma_dlnT = (1.0 / sqrt_m) * _trapz(integrand_x, x_los, axis=1)
        K_ogle_raw[:, jm] = eff_20yr * dGamma_dlnT * d_ln_t

    # Normalize exposure to published f_lim1(1 M_sun)
    N95 = -math.log(0.05)
    j_ref = int(np.argmin(np.abs(log10_M_grid - 0.0)))
    j_lim_ref = int(np.argmin(np.abs(lim_arr[:, 0] - 0.0)))
    f_lim1_ref = float(lim_arr[j_lim_ref, 1])
    K_ogle = K_ogle_raw * (N95 / (f_lim1_ref * float(np.sum(K_ogle_raw[:, j_ref]))))
    return locals()
