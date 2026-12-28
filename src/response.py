"""IMRPhenomA forward response. Preserves the archived frequency and angle integration; exposes contributions per redshift for abundance-dependent rates."""
from __future__ import annotations

import math
import pathlib
import numpy as np
from scipy import integrate, special
from astropy.cosmology import Planck18
import astropy.constants as const
import astropy.units as u

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "data"
LVK_DIR = DATA_DIR / "lvk_o3_o4a"

G_SI = const.G.to(u.m**3 / (u.kg * u.s**2)).value
C_SI = const.c.to(u.m / u.s).value
MSUN_KG = const.M_sun.to(u.kg).value
T_SUN_S = G_SI * MSUN_KG / (C_SI**3)


def trapezoid_weights(x: np.ndarray) -> np.ndarray:
    n = len(x)
    assert n >= 2
    w = np.empty(n, dtype=float)
    w[0] = 0.5 * (x[1] - x[0])
    w[-1] = 0.5 * (x[-1] - x[-2])
    w[1:-1] = 0.5 * (x[2:] - x[:-2])
    return w


def exact_p_formula(sigma: float, a: float, b: float, p: float) -> float:
    pref = math.exp(((p - 2.0) / (4.0 * p)) * ((2.0 * a + b) ** 2) * (sigma**2))
    fn = lambda z: (math.cosh(sigma * z / math.sqrt(2.0)) ** b) * math.exp(-0.5 * z * z) / math.sqrt(2.0 * math.pi)
    val, _ = integrate.quad(fn, -20.0, 20.0, epsabs=1e-13, epsrel=1e-13)
    return pref * val


def build_pdet_interpolator(n_samples: int = 200000, seed: int = 20261206):
    rng = np.random.default_rng(seed)
    ci = rng.uniform(-1.0, 1.0, n_samples)
    cth = rng.uniform(-1.0, 1.0, n_samples)
    phi = rng.uniform(0.0, 2.0 * math.pi, n_samples)
    psi = rng.uniform(0.0, 2.0 * math.pi, n_samples)
    Fp = 0.5 * (1.0 + cth**2) * np.cos(2.0 * phi) * np.cos(2.0 * psi) - cth * np.sin(2.0 * phi) * np.sin(2.0 * psi)
    Fx = 0.5 * (1.0 + cth**2) * np.cos(2.0 * phi) * np.sin(2.0 * psi) + cth * np.sin(2.0 * phi) * np.cos(2.0 * psi)
    omega = np.sqrt(0.25 * ((1.0 + ci**2) ** 2) * (Fp**2) + (ci**2) * (Fx**2))
    r_grid = np.linspace(0.0, 1.0, 1001)
    idx = np.searchsorted(np.sort(omega), r_grid, side="right")
    return r_grid, 1.0 - idx / n_samples


def compute_vt_matrices_vectorized(
    m_grid: np.ndarray,
    f_common: np.ndarray,
    psd_net: np.ndarray,
    T_obs_yr: float,
    snr_c: float,
    f_low: float,
    r_grid: np.ndarray,
    pdet_grid: np.ndarray,
    nz=128,
):
    """
    Fast vectorized computation of BOTH symmetric <VT>_early (with (t(z)/t0)^(-34/37) early-binary
    redshift evolution) AND <VT>_const (constant merger rate density).
    Store upper triangle times redshift. All masses in solar units and time in years.
    """
    mask_f = f_common >= f_low
    f = f_common[mask_f]
    inv_psd = 1.0 / psd_net[mask_f]
    cum_insp = np.concatenate([[0.0], integrate.cumulative_trapezoid((f ** (-7.0 / 3.0)) * inv_psd, f)])
    cum_merg = np.concatenate([[0.0], integrate.cumulative_trapezoid((f ** (-4.0 / 3.0)) * inv_psd, f)])

    gl_x, gl_w = np.polynomial.legendre.leggauss(20)
    gl_u = 0.5 * (gl_x + 1.0)
    gl_wt = 0.5 * gl_w

    z_grid = np.geomspace(1e-4, 4.5, nz)
    dL_m = Planck18.luminosity_distance(z_grid).to(u.m).value
    dVc_dz = 4.0 * math.pi * Planck18.differential_comoving_volume(z_grid).to(u.Gpc**3 / u.sr).value
    t_over_t0 = (Planck18.age(z_grid) / Planck18.age(0.0)).decompose().value
    dz_wt = np.zeros_like(z_grid)
    dz_wt[0] = 0.5 * (z_grid[1] - z_grid[0])
    dz_wt[-1] = 0.5 * (z_grid[-1] - z_grid[-2])
    dz_wt[1:-1] = 0.5 * (z_grid[2:] - z_grid[:-2])
    z_wt_const = T_obs_yr * (dVc_dz / (1.0 + z_grid)) * dz_wt
    z_wt_early = z_wt_const * (t_over_t0 ** (-34.0 / 37.0))

    f_hi_max = float(f[-1])
    N = len(m_grid)
    wz = np.empty((N*(N+1)//2,nz))
    offset=0
    VT_early = np.zeros((N, N), dtype=float)
    VT_const = np.zeros((N, N), dtype=float)

    for i in range(N):
        m1 = float(m_grid[i])
        m2s = m_grid[i:]  # (K,)
        M_src = m1 + m2s  # (K,)
        eta = (m1 * m2s) / (M_src * M_src)  # (K,)
        # Shapes: (K, Nz)
        M_det = M_src[:, None] * (1.0 + z_grid[None, :])
        t_M = M_det * T_SUN_S
        inv_pi_tM = 1.0 / (math.pi * t_M)

        f_merg = (2.9740e-1 * eta[:, None] ** 2 + 4.4810e-2 * eta[:, None] + 9.5560e-2) * inv_pi_tM
        f_ring = (5.9411e-1 * eta[:, None] ** 2 + 8.9794e-2 * eta[:, None] + 1.9111e-1) * inv_pi_tM
        sigma = (5.0801e-1 * eta[:, None] ** 2 + 7.7515e-2 * eta[:, None] + 2.2369e-2) * inv_pi_tM
        f_cut = (8.4845e-1 * eta[:, None] ** 2 + 1.2848e-1 * eta[:, None] + 2.7299e-1) * inv_pi_tM

        f1_hi = np.clip(f_merg, f_low, f_hi_max)
        I1 = np.interp(f1_hi, f, cum_insp)

        f2_lo = np.clip(f_merg, f_low, f_hi_max)
        f2_hi = np.clip(f_ring, f_low, f_hi_max)
        I2 = np.where(f2_hi > f2_lo, (f_merg ** (-1.0)) * (np.interp(f2_hi, f, cum_merg) - np.interp(f2_lo, f, cum_merg)), 0.0)

        f3_lo = np.clip(f_ring, f_low, f_hi_max)
        f3_hi = np.clip(f_cut, f_low, f_hi_max)
        df3 = np.maximum(0.0, f3_hi - f3_lo)
        # Ringdown quadrature
        f3_pts = f3_lo[:, :, None] + df3[:, :, None] * gl_u[None, None, :]
        inv_psd3 = np.interp(f3_pts, f, inv_psd)
        lor = (sigma[:, :, None] ** 2) / (4.0 * ((f3_pts - f_ring[:, :, None]) ** 2) + sigma[:, :, None] ** 2)
        I3 = np.where(
            df3 > 0.0,
            (f_merg ** (-1.0)) * (f_ring ** (-4.0 / 3.0)) * df3 * np.sum((lor**2) * inv_psd3 * gl_wt[None, None, :], axis=2),
            0.0,
        )

        pref = np.sqrt(5.0 * eta[:, None] / 24.0) * (C_SI / dL_m[None, :]) * (t_M ** (5.0 / 6.0)) / (math.pi ** (2.0 / 3.0))
        snr = np.sqrt(np.maximum(0.0, 4.0 * (pref**2) * (I1 + I2 + I3)))
        pdet = np.where(snr > snr_c, np.interp(snr_c / np.maximum(snr, 1e-30), r_grid, pdet_grid), 0.0)

        wz[offset:offset+N-i]=pdet*z_wt_early
        offset+=N-i
        vt_e = pdet @ z_wt_early
        vt_c = pdet @ z_wt_const
        VT_early[i, i:] = vt_e
        VT_early[i:, i] = vt_e
        VT_const[i, i:] = vt_c
        VT_const[i:, i] = vt_c

    assert offset==len(wz) and np.allclose(wz.sum(axis=1), VT_early[np.triu_indices(N)],rtol=2e-12,atol=1e-19)
    return VT_early, VT_const, wz, t_over_t0**0.44, z_grid


def hutsi_S1_matrix(M_tot_mat: np.ndarray, f_pbh: float, mean_m: float, m2_over_m_sq: float, sigma_M: float = 0.004) -> np.ndarray:
    pref = math.sqrt(math.pi) * ((5.0 / 6.0) ** (21.0 / 74.0)) / special.gamma(29.0 / 37.0)
    Nbar = (M_tot_mat / mean_m) * (f_pbh / (f_pbh + sigma_M))
    arg_u = 5.0 * (f_pbh**2) / (6.0 * (sigma_M**2))
    u_val = float(special.hyperu(21.0 / 74.0, 0.5, arg_u))
    inner = (special.gamma(29.0 / 37.0) / math.sqrt(math.pi)) * u_val
    denom_c = (inner ** (-74.0 / 21.0)) - 1.0
    C_val = 1e30 if denom_c <= 0.0 else (f_pbh**2) * (m2_over_m_sq / (sigma_M**2)) / denom_c
    bracket = (m2_over_m_sq / (Nbar + C_val)) + (sigma_M**2) / (f_pbh**2)
    return pref * (bracket ** (-21.0 / 74.0)) * np.exp(-np.minimum(Nbar, 500.0))
