import Mathlib

/-!
# Formal Audit of Carr et al. (2017) Eq. (12) for Extended PBH Mass Functions

We formalize 14 machine-checked theorems exposing both structural failure modes
of Carr et al. (2017) *Phys. Rev. D* 96, 023514, Eq. (12) and certifying safe
`O(N)` two-moment 1D replacement prescriptions:

## Part 1: Multi-bin / Multi-experiment Envelope Bounds (`ℓ_∞` & `ℓ₂`)
1. `multibin_envelope_overconstraint_bounds` & `multibin_envelope_sharp_example`:
   Applying Eq. (12) to the monochromatic `ℓ_∞` lower envelope of `n` linear
   constraints satisfies the sharp two-sided bound
     `I_exact ≤ I_carr ≤ n * I_exact`,
   with the upper bound `n` attained by an explicit disjoint-support family.
2. `multibin_envelope_l2_bounds` & `multibin_envelope_l2_sharp_lower`:
   Against quadrature combination `I_l2 = √(∑_i I_i²)`, the `ℓ_∞` lower-envelope
   functional `I_carr` satisfies the exact two-sided tight bound
     `(1 / √n) * I_l2 ≤ I_carr ≤ √n * I_l2`
   (the lower factor `1 / √n` is sharp, showing `I_l2 ≤ I_carr` is FALSE in general
   for `n ≥ 2` overlapping probes).
3. `multibin_carr_l2_envelope_minkowski_bounds`:
   In contrast, Carr et al. (2017) Appendix A's `ℓ₂`-combined envelope functional
   `I_carr_l2 = ∑_j ψ_j √(∑_i (K_{ij}/C_i)²)` satisfies the true Minkowski bound
     `I_l2 ≤ I_carr_l2 ≤ √n * I_l2`.

## Part 2 & 3: Bilinear Kernel Conservativeness Criterion & Physical PBH Mergers
4. `bilinear_conservative_iff`:
   For a symmetric nonnegative bilinear observable kernel `K₂`, Carr's
   monochromatic-to-extended prescription `R_exact[ψ] ≤ (I_carr[ψ])^2` is
   conservative for all nonnegative mass functions `ψ` if and only if the
   pointwise geometric-mean condition `K₂ i j ≤ √(K₂ i i * K₂ j j)` holds.
5. `pbh_merger_kernel_violates_conservativeness`, `pbh_merger_early_universe_violates`,
   `pbh_merger_early_universe_fixed_norm_violates`, `pbh_merger_sgwb_violates`,
   `pbh_merger_halo_capture_violates`, & `pbh_merger_two_mass_counterexample`:
   Power-law merger kernels `K₂(M₁, M₂) = (M₁ * M₂)^a * (M₁ + M₂)^b` (`b > 0`),
   including early-universe binaries (`a = -32/37` and `a = -34/37`, `b = 36/37`),
   late-universe SGWB (`a = -5/7, b = 23/21`), and late-universe halo capture
   (`a = -5/7, b = 10/7`), strictly violate conservativeness for every `M₁ ≠ M₂`.

## Part 4: Certified `O(N)` Two-Moment 1D Sandwich Prescriptions
6. `two_moment_sandwich_concave` (`0 < b ≤ 1`):
     `2^b * J_a * J_{a+b} ≤ R_merger ≤ 2 * J_a * J_{a+b}`
   with guaranteed worst-case tightness `R_safe ≤ 2^(1 - b) * R_merger`.
7. `two_moment_sandwich_convex` (`1 ≤ b`):
     `2 * J_a * J_{a+b} ≤ R_merger ≤ 2^b * J_a * J_{a+b}`
   with guaranteed worst-case tightness `R_safe ≤ 2^(b - 1) * R_merger`.
-/

namespace CarrPBHAudit

noncomputable section

open scoped BigOperators

/-! ## Part 1: Multi-bin / Multi-experiment Envelope Over-Constraint -/

/-- Constraint integral for a single linear observable bin `i`. -/
def I_bin {n m : ℕ} (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (ψ : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin m, ψ j * (K i j / C i)

lemma fin_univ_nonempty {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Exact union (`ℓ_∞`) constraint across `n` linear bins. -/
def I_exact {n m : ℕ} (hn : 0 < n) (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (ψ : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (fin_univ_nonempty hn) (fun i : Fin n => I_bin K C ψ i)

/-- Monochromatic envelope kernel `max_i (K i j / C i)`. -/
def envK {n m : ℕ} (hn : 0 < n) (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (j : Fin m) : ℝ :=
  Finset.univ.sup' (fin_univ_nonempty hn) (fun i : Fin n => K i j / C i)

/-- Carr Eq. (12) constraint integral applied to the monochromatic envelope. -/
def I_carr {n m : ℕ} (hn : 0 < n) (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (ψ : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, ψ j * envK hn K C j

/-- **Theorem 1a**: Sharp two-sided bound `I_exact ≤ I_carr ≤ n * I_exact`. -/
theorem multibin_envelope_overconstraint_bounds
    {n m : ℕ} (hn : 0 < n)
    (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (ψ : Fin m → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hC : ∀ i, 0 < C i) (hψ : ∀ j, 0 ≤ ψ j) :
    I_exact hn K C ψ ≤ I_carr hn K C ψ ∧
    I_carr hn K C ψ ≤ (n : ℝ) * I_exact hn K C ψ := by
  constructor
  · -- Lower bound: I_exact ≤ I_carr
    unfold I_exact I_carr
    rw [Finset.sup'_le_iff]
    intro i _
    unfold I_bin
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun i' : Fin n => K i' j / C i') (Finset.mem_univ i)) (hψ j)
  · -- Upper bound: I_carr ≤ n * I_exact
    have henv_le : ∀ j : Fin m, envK hn K C j ≤ ∑ i : Fin n, K i j / C i := by
      intro j
      unfold envK
      rw [Finset.sup'_le_iff]
      intro i _
      exact Finset.single_le_sum
        (fun i' _ => div_nonneg (hK i' j) (le_of_lt (hC i'))) (Finset.mem_univ i)
    calc
      I_carr hn K C ψ
          = ∑ j : Fin m, ψ j * envK hn K C j := rfl
      _ ≤ ∑ j : Fin m, ψ j * (∑ i : Fin n, K i j / C i) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (henv_le j) (hψ j)
      _ = ∑ j : Fin m, ∑ i : Fin n, ψ j * (K i j / C i) := by
          refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ j : Fin m, ψ j * (K i j / C i) := Finset.sum_comm
      _ = ∑ i : Fin n, I_bin K C ψ i := rfl
      _ ≤ ∑ _i : Fin n, I_exact hn K C ψ := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold I_exact
          exact Finset.le_sup' (f := fun i' : Fin n => I_bin K C ψ i') (Finset.mem_univ i)
      _ = (n : ℝ) * I_exact hn K C ψ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

def deltaK (n : ℕ) : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else 0
def onesVec (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- **Theorem 1b**: Explicit disjoint-support construction attaining the factor `n`. -/
theorem multibin_envelope_sharp_example (n : ℕ) (hn : 0 < n) :
    I_exact hn (deltaK n) (onesVec n) (onesVec n) = 1 ∧
    I_carr hn (deltaK n) (onesVec n) (onesVec n) =
      (n : ℝ) * I_exact hn (deltaK n) (onesVec n) (onesVec n) := by
  have hbin : ∀ i : Fin n, I_bin (deltaK n) (onesVec n) (onesVec n) i = 1 := by
    intro i
    simp [I_bin, deltaK, onesVec]
  have hexact : I_exact hn (deltaK n) (onesVec n) (onesVec n) = 1 := by
    unfold I_exact
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      exact le_of_eq (hbin i)
    · rw [← hbin ⟨0, hn⟩]
      exact Finset.le_sup' (f := fun i : Fin n => I_bin (deltaK n) (onesVec n) (onesVec n) i)
        (Finset.mem_univ ⟨0, hn⟩)
  have henv : ∀ j : Fin n, envK hn (deltaK n) (onesVec n) j = 1 := by
    intro j
    unfold envK
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      unfold deltaK onesVec
      by_cases hij : i = j <;> simp [hij]
    · have hjj : deltaK n j j / onesVec n j = 1 := by simp [deltaK, onesVec]
      rw [← hjj]
      exact Finset.le_sup' (f := fun i : Fin n => deltaK n i j / onesVec n i)
        (Finset.mem_univ j)
  have hcarr : I_carr hn (deltaK n) (onesVec n) (onesVec n) = (n : ℝ) := by
    unfold I_carr
    calc
      ∑ j : Fin n, onesVec n j * envK hn (deltaK n) (onesVec n) j
          = ∑ _j : Fin n, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [henv j]; simp [onesVec]
      _ = (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ⟨hexact, by rw [hexact, hcarr, mul_one]⟩

/-! ### Part 1B: Exact `ℓ₂` Tight Bounds (`I_carr` vs Carr Appendix A `I_carr_l2`) -/

/-- Exact quadrature (`ℓ₂`) combination across `n` linear bins (Carr+2017 Eq. 13). -/
def I_l2 {n m : ℕ} (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (ψ : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (I_bin K C ψ i) ^ 2)

/-- Carr et al. (2017) Appendix A `ℓ₂`-combined monochromatic kernel. -/
def envK_l2 {n m : ℕ} (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (j : Fin m) : ℝ :=
  Real.sqrt (∑ i : Fin n, (K i j / C i) ^ 2)

/-- Carr Eq. (12) applied to the Appendix A `ℓ₂`-combined monochromatic bound. -/
def I_carr_l2 {n m : ℕ} (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (ψ : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, ψ j * envK_l2 K C j

/-- Elementary self-contained finite Cauchy-Schwarz via Lagrange's identity. -/
lemma finset_cauchy_schwarz {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i : Fin n, a i * b i) ^ 2 ≤ (∑ i : Fin n, (a i) ^ 2) * (∑ i : Fin n, (b i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2) =
        2 * ((∑ i : Fin n, (a i) ^ 2) * (∑ i : Fin n, (b i) ^ 2)) -
          2 * (∑ i : Fin n, a i * b i) ^ 2 := by
    have hterm : ∀ i j : Fin n,
        (a i * b j - a j * b i) ^ 2 =
          (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 -
            2 * ((a i * b i) * (a j * b j)) := fun i j => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, (a i) ^ 2 * (b j) ^ 2) =
        (∑ i : Fin n, (a i) ^ 2) * (∑ j : Fin n, (b j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, (a j) ^ 2 * (b i) ^ 2) =
        (∑ j : Fin n, (a j) ^ 2) * (∑ i : Fin n, (b i) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * ((a i * b i) * (a j * b j))) =
        2 * (∑ i : Fin n, a i * b i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  linarith

lemma sum_le_sqrt_card_mul_sqrt_sum_sq {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : Fin n, f i) ≤ Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (f i) ^ 2) := by
  have hcs := finset_cauchy_schwarz (fun _ : Fin n => (1 : ℝ)) f
  have hones : (∑ _i : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hmul : (∑ i : Fin n, (1 : ℝ) * f i) = ∑ i : Fin n, f i := by
    refine Finset.sum_congr rfl fun i _ => one_mul (f i)
  rw [hones, hmul] at hcs
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, f i := Finset.sum_nonneg fun i _ => hf i
  calc
    ∑ i : Fin n, f i = Real.sqrt ((∑ i : Fin n, f i) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
    _ ≤ Real.sqrt ((n : ℝ) * ∑ i : Fin n, (f i) ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (f i) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg n) _

lemma I_bin_nonneg {n m : ℕ} (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (ψ : Fin m → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hC : ∀ i, 0 < C i) (hψ : ∀ j, 0 ≤ ψ j) (i : Fin n) :
    0 ≤ I_bin K C ψ i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hψ j) (div_nonneg (hK i j) (le_of_lt (hC i)))

/-- **Theorem 1c**: Exact two-sided `ℓ₂` tight bounds for the `ℓ_∞` lower-envelope functional:
  `(1 / √n) * I_l2 ≤ I_carr ≤ √n * I_l2`.
Note that `I_l2 ≤ I_carr` does NOT hold in general when overlapping experiments reinforce. -/
theorem multibin_envelope_l2_bounds
    {n m : ℕ} (hn : 0 < n)
    (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (ψ : Fin m → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hC : ∀ i, 0 < C i) (hψ : ∀ j, 0 ≤ ψ j) :
    (1 / Real.sqrt (n : ℝ)) * I_l2 K C ψ ≤ I_carr hn K C ψ ∧
    I_carr hn K C ψ ≤ Real.sqrt (n : ℝ) * I_l2 K C ψ := by
  have hI_nonneg : ∀ i, 0 ≤ I_bin K C ψ i := I_bin_nonneg K C ψ hK hC hψ
  have hCarr_ge : ∀ i : Fin n, I_bin K C ψ i ≤ I_carr hn K C ψ := by
    intro i
    have h1 : I_bin K C ψ i ≤ I_exact hn K C ψ := by
      unfold I_exact
      exact Finset.le_sup' (f := fun i' : Fin n => I_bin K C ψ i') (Finset.mem_univ i)
    exact le_trans h1 (multibin_envelope_overconstraint_bounds hn K C ψ hK hC hψ).1
  have hCarr_nonneg : 0 ≤ I_carr hn K C ψ :=
    le_trans (hI_nonneg ⟨0, hn⟩) (hCarr_ge ⟨0, hn⟩)
  constructor
  · -- Lower bound: (1 / √n) * I_l2 ≤ I_carr
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq_sum : (∑ i : Fin n, (I_bin K C ψ i) ^ 2) ≤ (n : ℝ) * (I_carr hn K C ψ) ^ 2 := by
      calc
        ∑ i : Fin n, (I_bin K C ψ i) ^ 2
            ≤ ∑ _i : Fin n, (I_carr hn K C ψ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hi0 := hI_nonneg i
              have hic := hCarr_ge i
              nlinarith
        _ = (n : ℝ) * (I_carr hn K C ψ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hl2_le : I_l2 K C ψ ≤ Real.sqrt (n : ℝ) * I_carr hn K C ψ := by
      unfold I_l2
      calc
        Real.sqrt (∑ i : Fin n, (I_bin K C ψ i) ^ 2)
            ≤ Real.sqrt ((n : ℝ) * (I_carr hn K C ψ) ^ 2) := Real.sqrt_le_sqrt hsq_sum
        _ = Real.sqrt (n : ℝ) * Real.sqrt ((I_carr hn K C ψ) ^ 2) :=
            Real.sqrt_mul hn_pos.le _
        _ = Real.sqrt (n : ℝ) * I_carr hn K C ψ := by
            rw [Real.sqrt_sq hCarr_nonneg]
    calc
      (1 / Real.sqrt (n : ℝ)) * I_l2 K C ψ
          ≤ (1 / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * I_carr hn K C ψ) :=
            mul_le_mul_of_nonneg_left hl2_le (div_nonneg zero_le_one hsqn_pos.le)
      _ = I_carr hn K C ψ := by
            field_simp [hsqn_pos.ne']
  · -- Upper bound: I_carr ≤ √n * I_l2
    have henv_le : ∀ j : Fin m, envK hn K C j ≤ ∑ i : Fin n, K i j / C i := by
      intro j
      unfold envK
      rw [Finset.sup'_le_iff]
      intro i _
      exact Finset.single_le_sum
        (fun i' _ => div_nonneg (hK i' j) (le_of_lt (hC i'))) (Finset.mem_univ i)
    have hcarr_le_sum : I_carr hn K C ψ ≤ ∑ i : Fin n, I_bin K C ψ i := by
      calc
        I_carr hn K C ψ
            = ∑ j : Fin m, ψ j * envK hn K C j := rfl
        _ ≤ ∑ j : Fin m, ψ j * (∑ i : Fin n, K i j / C i) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (henv_le j) (hψ j)
        _ = ∑ j : Fin m, ∑ i : Fin n, ψ j * (K i j / C i) :=
            Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin n, ∑ j : Fin m, ψ j * (K i j / C i) := Finset.sum_comm
        _ = ∑ i : Fin n, I_bin K C ψ i := rfl
    exact le_trans hcarr_le_sum (sum_le_sqrt_card_mul_sqrt_sum_sq (I_bin K C ψ) hI_nonneg)

def constOneK (n : ℕ) : Fin n → Fin 1 → ℝ := fun _ _ => 1

/-- **Theorem 1c-sharp**: Overlapping identical probes attain `I_carr = (1 / √n) * I_l2`,
explicitly refuting `I_l2 ≤ I_carr` for every `n ≥ 2`. -/
theorem multibin_envelope_l2_sharp_lower (n : ℕ) (hn : 0 < n) :
    I_carr hn (constOneK n) (onesVec n) (onesVec 1) = 1 ∧
    I_l2 (constOneK n) (onesVec n) (onesVec 1) = Real.sqrt (n : ℝ) ∧
    I_carr hn (constOneK n) (onesVec n) (onesVec 1) =
      (1 / Real.sqrt (n : ℝ)) * I_l2 (constOneK n) (onesVec n) (onesVec 1) := by
  have hbin : ∀ i : Fin n, I_bin (constOneK n) (onesVec n) (onesVec 1) i = 1 := by
    intro i
    simp [I_bin, constOneK, onesVec]
  have henv : envK hn (constOneK n) (onesVec n) 0 = 1 := by
    unfold envK
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      simp [constOneK, onesVec]
    · have h0 : constOneK n ⟨0, hn⟩ 0 / onesVec n ⟨0, hn⟩ = 1 := by
        simp [constOneK, onesVec]
      rw [← h0]
      exact Finset.le_sup' (f := fun i : Fin n => constOneK n i 0 / onesVec n i)
        (Finset.mem_univ ⟨0, hn⟩)
  have hcarr : I_carr hn (constOneK n) (onesVec n) (onesVec 1) = 1 := by
    unfold I_carr
    rw [Fin.sum_univ_one]
    simp [onesVec, henv]
  have hl2 : I_l2 (constOneK n) (onesVec n) (onesVec 1) = Real.sqrt (n : ℝ) := by
    unfold I_l2
    have hsum : (∑ i : Fin n, (I_bin (constOneK n) (onesVec n) (onesVec 1) i) ^ 2) = (n : ℝ) := by
      simp [hbin, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hsum]
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  refine ⟨hcarr, hl2, ?_⟩
  rw [hcarr, hl2]
  field_simp [hsqn_pos.ne']

/-- **Theorem 1d**: Carr et al. (2017) Appendix A `ℓ₂`-combined envelope functional `I_carr_l2`
satisfies the exact Minkowski / Cauchy-Schwarz two-sided bound:
  `I_l2 ≤ I_carr_l2 ≤ √n * I_l2`. -/
theorem multibin_carr_l2_envelope_minkowski_bounds
    {n m : ℕ} (K : Fin n → Fin m → ℝ) (C : Fin n → ℝ) (ψ : Fin m → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hC : ∀ i, 0 < C i) (hψ : ∀ j, 0 ≤ ψ j) :
    I_l2 K C ψ ≤ I_carr_l2 K C ψ ∧
    I_carr_l2 K C ψ ≤ Real.sqrt (n : ℝ) * I_l2 K C ψ := by
  have hI_nonneg : ∀ i, 0 ≤ I_bin K C ψ i := I_bin_nonneg K C ψ hK hC hψ
  have hCarrL2_nonneg : 0 ≤ I_carr_l2 K C ψ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hψ j) (Real.sqrt_nonneg _)
  constructor
  · -- Lower bound (Minkowski): I_l2 ≤ I_carr_l2
    have hsq_le : (∑ i : Fin n, (I_bin K C ψ i) ^ 2) ≤ (I_carr_l2 K C ψ) ^ 2 := by
      have hexp_lhs :
          (∑ i : Fin n, (I_bin K C ψ i) ^ 2) =
            ∑ j : Fin m, ∑ l : Fin m,
              (ψ j * ψ l) * (∑ i : Fin n, (K i j / C i) * (K i l / C i)) := by
        have hstep1 :
            (∑ i : Fin n, (I_bin K C ψ i) ^ 2) =
              ∑ i : Fin n, ∑ j : Fin m, ∑ l : Fin m,
                (ψ j * ψ l) * ((K i j / C i) * (K i l / C i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold I_bin
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
      have hexp_rhs :
          (I_carr_l2 K C ψ) ^ 2 =
            ∑ j : Fin m, ∑ l : Fin m, (ψ j * ψ l) * (envK_l2 K C j * envK_l2 K C l) := by
        unfold I_carr_l2
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hexp_lhs, hexp_rhs]
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hψ j) (hψ l))
      have hcs := finset_cauchy_schwarz (fun i : Fin n => K i j / C i) (fun i : Fin n => K i l / C i)
      have hinner_nonneg : 0 ≤ ∑ i : Fin n, (K i j / C i) * (K i l / C i) :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (div_nonneg (hK i j) (le_of_lt (hC i))) (div_nonneg (hK i l) (le_of_lt (hC i)))
      have hsumj_nonneg : 0 ≤ ∑ i : Fin n, (K i j / C i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      unfold envK_l2
      calc
        ∑ i : Fin n, (K i j / C i) * (K i l / C i)
            = Real.sqrt ((∑ i : Fin n, (K i j / C i) * (K i l / C i)) ^ 2) :=
              (Real.sqrt_sq hinner_nonneg).symm
        _ ≤ Real.sqrt ((∑ i : Fin n, (K i j / C i) ^ 2) * (∑ i : Fin n, (K i l / C i) ^ 2)) :=
              Real.sqrt_le_sqrt hcs
        _ = Real.sqrt (∑ i : Fin n, (K i j / C i) ^ 2) *
              Real.sqrt (∑ i : Fin n, (K i l / C i) ^ 2) :=
              Real.sqrt_mul hsumj_nonneg _
    unfold I_l2
    calc
      Real.sqrt (∑ i : Fin n, (I_bin K C ψ i) ^ 2)
          ≤ Real.sqrt ((I_carr_l2 K C ψ) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = I_carr_l2 K C ψ := Real.sqrt_sq hCarrL2_nonneg
  · -- Upper bound: I_carr_l2 ≤ √n * I_l2
    have henv_le : ∀ j : Fin m, envK_l2 K C j ≤ ∑ i : Fin n, K i j / C i := by
      intro j
      have hnonneg : ∀ i : Fin n, 0 ≤ K i j / C i :=
        fun i => div_nonneg (hK i j) (le_of_lt (hC i))
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, K i j / C i := Finset.sum_nonneg fun i _ => hnonneg i
      have hsq : (∑ i : Fin n, (K i j / C i) ^ 2) ≤ (∑ i : Fin n, K i j / C i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i' _ => hnonneg i') (Finset.mem_univ i)) (hnonneg i)
      unfold envK_l2
      calc
        Real.sqrt (∑ i : Fin n, (K i j / C i) ^ 2)
            ≤ Real.sqrt ((∑ i : Fin n, K i j / C i) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ∑ i : Fin n, K i j / C i := Real.sqrt_sq hsum_nonneg
    have hcarr_le_sum : I_carr_l2 K C ψ ≤ ∑ i : Fin n, I_bin K C ψ i := by
      calc
        I_carr_l2 K C ψ
            = ∑ j : Fin m, ψ j * envK_l2 K C j := rfl
        _ ≤ ∑ j : Fin m, ψ j * (∑ i : Fin n, K i j / C i) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (henv_le j) (hψ j)
        _ = ∑ j : Fin m, ∑ i : Fin n, ψ j * (K i j / C i) :=
            Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin n, ∑ j : Fin m, ψ j * (K i j / C i) := Finset.sum_comm
        _ = ∑ i : Fin n, I_bin K C ψ i := rfl
    exact le_trans hcarr_le_sum (sum_le_sqrt_card_mul_sqrt_sum_sq (I_bin K C ψ) hI_nonneg)

/-! ## Part 2: Necessary and Sufficient Conservativeness Criterion for Bilinear Kernels -/

/-- Exact quadratic observable `R_exact[ψ] = ∑_{i,j} ψ_i ψ_j K₂(i, j)`. -/
def R_exact {m : ℕ} (K₂ : Fin m → Fin m → ℝ) (ψ : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, ψ i * ψ j * K₂ i j

/-- Carr Eq. (12) linear functional calibrated to the diagonal of `K₂`. -/
noncomputable def I_carr_quad {m : ℕ} (K₂ : Fin m → Fin m → ℝ) (ψ : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ψ i * Real.sqrt (K₂ i i)

lemma I_carr_quad_sq {m : ℕ} (K₂ : Fin m → Fin m → ℝ) (ψ : Fin m → ℝ)
    (hNonneg : ∀ i j, 0 ≤ K₂ i j) :
    (I_carr_quad K₂ ψ) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, ψ i * ψ j * Real.sqrt (K₂ i i * K₂ j j) := by
  unfold I_carr_quad
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.sqrt_mul (hNonneg i i)]
  ring

/-- **Theorem 2**: Carr's prescription is conservative for a symmetric nonnegative
bilinear kernel `K₂` iff `K₂ i j ≤ √(K₂ i i * K₂ j j)` pointwise. -/
theorem bilinear_conservative_iff {m : ℕ} (K₂ : Fin m → Fin m → ℝ)
    (hSymm : ∀ i j, K₂ i j = K₂ j i) (hNonneg : ∀ i j, 0 ≤ K₂ i j) :
    (∀ ψ : Fin m → ℝ, (∀ i, 0 ≤ ψ i) → R_exact K₂ ψ ≤ (I_carr_quad K₂ ψ) ^ 2) ↔
    (∀ i j : Fin m, K₂ i j ≤ Real.sqrt (K₂ i i * K₂ j j)) := by
  constructor
  · intro hcons i j
    let ψ : Fin m → ℝ := fun k => (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)
    have hψ : ∀ k, 0 ≤ ψ k := fun k => by
      dsimp [ψ]
      apply add_nonneg <;> (split_ifs <;> norm_num)
    have hle := hcons ψ hψ
    have hsum_lin : ∀ f : Fin m → ℝ, (∑ k : Fin m, ψ k * f k) = f i + f j := by
      intro f
      simp [ψ, add_mul, Finset.sum_add_distrib, ite_mul]
    have hcarr : I_carr_quad K₂ ψ = Real.sqrt (K₂ i i) + Real.sqrt (K₂ j j) := by
      unfold I_carr_quad
      exact hsum_lin (fun k => Real.sqrt (K₂ k k))
    have hcarr_sq : (I_carr_quad K₂ ψ) ^ 2 =
        K₂ i i + 2 * Real.sqrt (K₂ i i * K₂ j j) + K₂ j j := by
      rw [hcarr]
      have h1 : (Real.sqrt (K₂ i i)) ^ 2 = K₂ i i := Real.sq_sqrt (hNonneg i i)
      have h2 : (Real.sqrt (K₂ j j)) ^ 2 = K₂ j j := Real.sq_sqrt (hNonneg j j)
      have h3 : Real.sqrt (K₂ i i) * Real.sqrt (K₂ j j) = Real.sqrt (K₂ i i * K₂ j j) :=
        (Real.sqrt_mul (hNonneg i i) (K₂ j j)).symm
      calc
        (Real.sqrt (K₂ i i) + Real.sqrt (K₂ j j)) ^ 2
            = (Real.sqrt (K₂ i i)) ^ 2 + 2 * (Real.sqrt (K₂ i i) * Real.sqrt (K₂ j j)) +
              (Real.sqrt (K₂ j j)) ^ 2 := by ring
        _ = K₂ i i + 2 * Real.sqrt (K₂ i i * K₂ j j) + K₂ j j := by rw [h1, h2, h3]
    have hexact : R_exact K₂ ψ = K₂ i i + 2 * K₂ i j + K₂ j j := by
      unfold R_exact
      have hinner : ∀ k : Fin m,
          (∑ l : Fin m, ψ k * ψ l * K₂ k l) = ψ k * (K₂ k i + K₂ k j) := by
        intro k
        have : (∑ l : Fin m, ψ k * ψ l * K₂ k l) = ψ k * (∑ l : Fin m, ψ l * K₂ k l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [this, hsum_lin (fun l => K₂ k l)]
      simp_rw [hinner]
      rw [hsum_lin (fun k => K₂ k i + K₂ k j)]
      rw [hSymm j i]
      ring
    rw [hexact, hcarr_sq] at hle
    linarith
  · intro hpt ψ hψ
    rw [I_carr_quad_sq K₂ ψ hNonneg]
    unfold R_exact
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hpt i j) (mul_nonneg (hψ i) (hψ j))

/-! ## Part 3: PBH Binary Merger Kernels Violate Conservativeness -/

/-- Power-law PBH binary merger kernel `K₂(M₁, M₂) = (M₁ M₂)^a (M₁ + M₂)^b`. -/
noncomputable def pbhMergerKernel (a b M₁ M₂ : ℝ) : ℝ :=
  (M₁ * M₂) ^ a * (M₁ + M₂) ^ b

lemma am_gm_strict_two {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hne : M₁ ≠ M₂) :
    2 * Real.sqrt (M₁ * M₂) < M₁ + M₂ := by
  have hsqrt_ne : Real.sqrt M₁ ≠ Real.sqrt M₂ := by
    intro heq
    exact hne ((Real.sqrt_inj hM₁.le hM₂.le).mp heq)
  have hsq : 0 < (Real.sqrt M₁ - Real.sqrt M₂) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hsqrt_ne)
  have h1 : (Real.sqrt M₁) ^ 2 = M₁ := Real.sq_sqrt hM₁.le
  have h2 : (Real.sqrt M₂) ^ 2 = M₂ := Real.sq_sqrt hM₂.le
  have h3 : Real.sqrt M₁ * Real.sqrt M₂ = Real.sqrt (M₁ * M₂) :=
    (Real.sqrt_mul hM₁.le M₂).symm
  have hexp : (Real.sqrt M₁ - Real.sqrt M₂) ^ 2 = M₁ - 2 * Real.sqrt (M₁ * M₂) + M₂ := by
    calc
      (Real.sqrt M₁ - Real.sqrt M₂) ^ 2
          = (Real.sqrt M₁) ^ 2 - 2 * (Real.sqrt M₁ * Real.sqrt M₂) + (Real.sqrt M₂) ^ 2 := by ring
      _ = M₁ - 2 * Real.sqrt (M₁ * M₂) + M₂ := by rw [h1, h2, h3]
  linarith

lemma pbhMergerKernel_geom_mean (a b M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    Real.sqrt (pbhMergerKernel a b M₁ M₁ * pbhMergerKernel a b M₂ M₂) =
      (M₁ * M₂) ^ a * (2 * Real.sqrt (M₁ * M₂)) ^ b := by
  have hM12 : 0 < M₁ * M₂ := mul_pos hM₁ hM₂
  have hrhs_nonneg : 0 ≤ (M₁ * M₂) ^ a * (2 * Real.sqrt (M₁ * M₂)) ^ b :=
    mul_nonneg (Real.rpow_nonneg hM12.le a)
      (Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) b)
  have hlhs_nonneg : 0 ≤ pbhMergerKernel a b M₁ M₁ * pbhMergerKernel a b M₂ M₂ := by
    unfold pbhMergerKernel
    positivity
  rw [Real.sqrt_eq_iff_mul_self_eq hlhs_nonneg hrhs_nonneg]
  unfold pbhMergerKernel
  have ha : (M₁ * M₂) ^ a * (M₁ * M₂) ^ a = (M₁ * M₁) ^ a * (M₂ * M₂) ^ a := by
    rw [← Real.mul_rpow hM12.le hM12.le, ← Real.mul_rpow (mul_pos hM₁ hM₁).le (mul_pos hM₂ hM₂).le]
    congr 1
    ring
  have h2s : 0 ≤ 2 * Real.sqrt (M₁ * M₂) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hb : (2 * Real.sqrt (M₁ * M₂)) ^ b * (2 * Real.sqrt (M₁ * M₂)) ^ b =
      (M₁ + M₁) ^ b * (M₂ + M₂) ^ b := by
    rw [← Real.mul_rpow h2s h2s, ← Real.mul_rpow (by linarith) (by linarith)]
    congr 1
    have hms : Real.sqrt (M₁ * M₂) * Real.sqrt (M₁ * M₂) = M₁ * M₂ :=
      Real.mul_self_sqrt hM12.le
    calc
      2 * Real.sqrt (M₁ * M₂) * (2 * Real.sqrt (M₁ * M₂))
          = 4 * (Real.sqrt (M₁ * M₂) * Real.sqrt (M₁ * M₂)) := by ring
      _ = 4 * (M₁ * M₂) := by rw [hms]
      _ = (M₁ + M₁) * (M₂ + M₂) := by ring
  symm
  calc
    (M₁ * M₂) ^ a * (2 * Real.sqrt (M₁ * M₂)) ^ b *
        ((M₁ * M₂) ^ a * (2 * Real.sqrt (M₁ * M₂)) ^ b)
        = ((M₁ * M₂) ^ a * (M₁ * M₂) ^ a) *
          ((2 * Real.sqrt (M₁ * M₂)) ^ b * (2 * Real.sqrt (M₁ * M₂)) ^ b) := by ring
    _ = ((M₁ * M₁) ^ a * (M₂ * M₂) ^ a) * ((M₁ + M₁) ^ b * (M₂ + M₂) ^ b) := by rw [ha, hb]
    _ = (M₁ * M₁) ^ a * (M₁ + M₁) ^ b * ((M₂ * M₂) ^ a * (M₂ + M₂) ^ b) := by ring

/-- **Theorem 3a**: For every `a : ℝ`, `b > 0`, and distinct positive masses `M₁ ≠ M₂`,
the PBH binary merger kernel strictly violates the conservativeness criterion. -/
theorem pbh_merger_kernel_violates_conservativeness
    (a b M₁ M₂ : ℝ) (hb : 0 < b) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hne : M₁ ≠ M₂) :
    Real.sqrt (pbhMergerKernel a b M₁ M₁ * pbhMergerKernel a b M₂ M₂) <
      pbhMergerKernel a b M₁ M₂ := by
  rw [pbhMergerKernel_geom_mean a b M₁ M₂ hM₁ hM₂]
  unfold pbhMergerKernel
  have hM12 : 0 < M₁ * M₂ := mul_pos hM₁ hM₂
  have hpow : (2 * Real.sqrt (M₁ * M₂)) ^ b < (M₁ + M₂) ^ b :=
    Real.rpow_lt_rpow (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (am_gm_strict_two hM₁ hM₂ hne) hb
  exact mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hM12 a)

/-- Specialization to the early-universe merger exponents `a = -32/37`, `b = 36/37`. -/
theorem pbh_merger_early_universe_violates
    (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hne : M₁ ≠ M₂) :
    Real.sqrt (pbhMergerKernel (-32 / 37) (36 / 37) M₁ M₁ *
        pbhMergerKernel (-32 / 37) (36 / 37) M₂ M₂) <
      pbhMergerKernel (-32 / 37) (36 / 37) M₁ M₂ :=
  pbh_merger_kernel_violates_conservativeness (-32 / 37) (36 / 37) M₁ M₂
    (by norm_num) hM₁ hM₂ hne

/-- Specialization 1: Raidal+2019 / Hütsi+2021 fixed-norm early-universe binary kernel
`a = -34/37`, `b = 36/37`. -/
theorem pbh_merger_early_universe_fixed_norm_violates
    (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hne : M₁ ≠ M₂) :
    Real.sqrt (pbhMergerKernel (-34 / 37) (36 / 37) M₁ M₁ *
        pbhMergerKernel (-34 / 37) (36 / 37) M₂ M₂) <
      pbhMergerKernel (-34 / 37) (36 / 37) M₁ M₂ :=
  pbh_merger_kernel_violates_conservativeness (-34 / 37) (36 / 37) M₁ M₂
    (by norm_num) hM₁ hM₂ hne

/-- Specialization 2: Lehmann+2018 late-universe SGWB kernel `a = -5/7`, `b = 23/21`. -/
theorem pbh_merger_sgwb_violates
    (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hne : M₁ ≠ M₂) :
    Real.sqrt (pbhMergerKernel (-5 / 7) (23 / 21) M₁ M₁ *
        pbhMergerKernel (-5 / 7) (23 / 21) M₂ M₂) <
      pbhMergerKernel (-5 / 7) (23 / 21) M₁ M₂ :=
  pbh_merger_kernel_violates_conservativeness (-5 / 7) (23 / 21) M₁ M₂
    (by norm_num) hM₁ hM₂ hne

/-- Specialization 3: Bird+2016 / LVK O4a late-universe halo capture kernel
`a = -5/7`, `b = 10/7`. -/
theorem pbh_merger_halo_capture_violates
    (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hne : M₁ ≠ M₂) :
    Real.sqrt (pbhMergerKernel (-5 / 7) (10 / 7) M₁ M₁ *
        pbhMergerKernel (-5 / 7) (10 / 7) M₂ M₂) <
      pbhMergerKernel (-5 / 7) (10 / 7) M₁ M₂ :=
  pbh_merger_kernel_violates_conservativeness (-5 / 7) (10 / 7) M₁ M₂
    (by norm_num) hM₁ hM₂ hne

/-- **Theorem 3b**: Explicit two-mass distribution satisfying Carr's bound
`I_carr_quad K₂ ψ = 1` while the true quadratic merger rate satisfies `R_exact K₂ ψ > 1`. -/
theorem pbh_merger_two_mass_counterexample
    (a b M₁ M₂ : ℝ) (hb : 0 < b) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hne : M₁ ≠ M₂) :
    let M : Fin 2 → ℝ := ![M₁, M₂]
    let K₂ : Fin 2 → Fin 2 → ℝ := fun i j => pbhMergerKernel a b (M i) (M j)
    let ψ : Fin 2 → ℝ := fun i => 1 / (2 * Real.sqrt (K₂ i i))
    (∀ i, 0 < ψ i) ∧ I_carr_quad K₂ ψ = 1 ∧ 1 < R_exact K₂ ψ := by
  intro M K₂ ψ
  have hK00 : 0 < K₂ 0 0 := by
    dsimp [K₂, M, pbhMergerKernel]
    exact mul_pos (Real.rpow_pos_of_pos (mul_pos hM₁ hM₁) a)
      (Real.rpow_pos_of_pos (add_pos hM₁ hM₁) b)
  have hK11 : 0 < K₂ 1 1 := by
    dsimp [K₂, M, pbhMergerKernel]
    exact mul_pos (Real.rpow_pos_of_pos (mul_pos hM₂ hM₂) a)
      (Real.rpow_pos_of_pos (add_pos hM₂ hM₂) b)
  have hs0 : 0 < Real.sqrt (K₂ 0 0) := Real.sqrt_pos.mpr hK00
  have hs1 : 0 < Real.sqrt (K₂ 1 1) := Real.sqrt_pos.mpr hK11
  have hψ_pos : ∀ i : Fin 2, 0 < ψ i := by
    intro i
    fin_cases i
    · exact div_pos one_pos (mul_pos (by norm_num) hs0)
    · exact div_pos one_pos (mul_pos (by norm_num) hs1)
  have hcarr : I_carr_quad K₂ ψ = 1 := by
    unfold I_carr_quad
    rw [Fin.sum_univ_two]
    dsimp [ψ]
    have h0 : 1 / (2 * Real.sqrt (K₂ 0 0)) * Real.sqrt (K₂ 0 0) = (1 : ℝ) / 2 := by
      field_simp [hs0.ne']
    have h1 : 1 / (2 * Real.sqrt (K₂ 1 1)) * Real.sqrt (K₂ 1 1) = (1 : ℝ) / 2 := by
      field_simp [hs1.ne']
    rw [h0, h1]
    norm_num
  have hsymm01 : K₂ 1 0 = K₂ 0 1 := by
    dsimp [K₂, M, pbhMergerKernel]
    rw [mul_comm M₂ M₁, add_comm M₂ M₁]
  have hviol : Real.sqrt (K₂ 0 0 * K₂ 1 1) < K₂ 0 1 := by
    dsimp [K₂, M]
    exact pbh_merger_kernel_violates_conservativeness a b M₁ M₂ hb hM₁ hM₂ hne
  have hdiff : R_exact K₂ ψ - (I_carr_quad K₂ ψ) ^ 2 =
      2 * ψ 0 * ψ 1 * (K₂ 0 1 - Real.sqrt (K₂ 0 0 * K₂ 1 1)) := by
    simp only [R_exact, I_carr_quad, Fin.sum_univ_two]
    have hsq0 : (Real.sqrt (K₂ 0 0)) ^ 2 = K₂ 0 0 := Real.sq_sqrt hK00.le
    have hsq1 : (Real.sqrt (K₂ 1 1)) ^ 2 = K₂ 1 1 := Real.sq_sqrt hK11.le
    have hmul : Real.sqrt (K₂ 0 0) * Real.sqrt (K₂ 1 1) = Real.sqrt (K₂ 0 0 * K₂ 1 1) :=
      (Real.sqrt_mul hK00.le (K₂ 1 1)).symm
    have hcarr_sq : (ψ 0 * Real.sqrt (K₂ 0 0) + ψ 1 * Real.sqrt (K₂ 1 1)) ^ 2 =
        ψ 0 * ψ 0 * K₂ 0 0 + 2 * ψ 0 * ψ 1 * Real.sqrt (K₂ 0 0 * K₂ 1 1) +
          ψ 1 * ψ 1 * K₂ 1 1 := by
      calc
        (ψ 0 * Real.sqrt (K₂ 0 0) + ψ 1 * Real.sqrt (K₂ 1 1)) ^ 2
            = ψ 0 * ψ 0 * (Real.sqrt (K₂ 0 0)) ^ 2 +
              2 * ψ 0 * ψ 1 * (Real.sqrt (K₂ 0 0) * Real.sqrt (K₂ 1 1)) +
              ψ 1 * ψ 1 * (Real.sqrt (K₂ 1 1)) ^ 2 := by ring
        _ = ψ 0 * ψ 0 * K₂ 0 0 + 2 * ψ 0 * ψ 1 * Real.sqrt (K₂ 0 0 * K₂ 1 1) +
              ψ 1 * ψ 1 * K₂ 1 1 := by rw [hsq0, hsq1, hmul]
    rw [hcarr_sq, hsymm01]
    ring
  have hpos_diff : 0 < R_exact K₂ ψ - (I_carr_quad K₂ ψ) ^ 2 := by
    rw [hdiff]
    have hprod : 0 < 2 * ψ 0 * ψ 1 :=
      mul_pos (mul_pos (by norm_num) (hψ_pos 0)) (hψ_pos 1)
    exact mul_pos hprod (sub_pos.mpr hviol)
  have hgt : 1 < R_exact K₂ ψ := by
    rw [hcarr] at hpos_diff
    linarith
  exact ⟨hψ_pos, hcarr, hgt⟩

/-! ## Part 4: Certified `O(N)` Two-Moment 1D Sandwich Prescriptions -/

/-- 1D power-law moment `J_α[ψ] = ∑_i ψ_i * M_i^α`. -/
def moment1D {m : ℕ} (M ψ : Fin m → ℝ) (α : ℝ) : ℝ :=
  ∑ i : Fin m, ψ i * (M i) ^ α

/-- Exact 2D bilinear observable for the power-law merger kernel `(M_i M_j)^a (M_i + M_j)^b`. -/
def R_merger {m : ℕ} (a b : ℝ) (M ψ : Fin m → ℝ) : ℝ :=
  R_exact (fun i j => pbhMergerKernel a b (M i) (M j)) ψ

lemma two_moment_sum_identity {m : ℕ} (a b : ℝ) (M ψ : Fin m → ℝ) (hM : ∀ i, 0 < M i) :
    (∑ i : Fin m, ∑ j : Fin m, ψ i * ψ j * ((M i * M j) ^ a * ((M i) ^ b + (M j) ^ b))) =
      2 * moment1D M ψ a * moment1D M ψ (a + b) := by
  have hterm : ∀ i j : Fin m,
      ψ i * ψ j * ((M i * M j) ^ a * ((M i) ^ b + (M j) ^ b)) =
        (ψ i * (M i) ^ (a + b)) * (ψ j * (M j) ^ a) +
        (ψ i * (M i) ^ a) * (ψ j * (M j) ^ (a + b)) := by
    intro i j
    rw [Real.mul_rpow (hM i).le (hM j).le, Real.rpow_add (hM i), Real.rpow_add (hM j)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin m, ∑ j : Fin m, (ψ i * (M i) ^ (a + b)) * (ψ j * (M j) ^ a)) =
      moment1D M ψ (a + b) * moment1D M ψ a := by
    unfold moment1D
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have h2 : (∑ i : Fin m, ∑ j : Fin m, (ψ i * (M i) ^ a) * (ψ j * (M j) ^ (a + b))) =
      moment1D M ψ a * moment1D M ψ (a + b) := by
    unfold moment1D
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h1, h2]
  ring

lemma rpow_add_le_add_rpow_of_le_one {x y b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hb1 : b ≤ 1) :
    (x + y) ^ b ≤ x ^ b + y ^ b := by
  have hs : 0 < x + y := add_pos hx hy
  have hsb : 0 < (x + y) ^ b := Real.rpow_pos_of_pos hs b
  have htx0 : 0 < x / (x + y) := div_pos hx hs
  have htx1 : x / (x + y) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hty0 : 0 < y / (x + y) := div_pos hy hs
  have hty1 : y / (x + y) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have h1 : x / (x + y) ≤ (x / (x + y)) ^ b := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge htx0 htx1 hb1
  have h2 : y / (x + y) ≤ (y / (x + y)) ^ b := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hty0 hty1 hb1
  have hsum : (1 : ℝ) ≤ (x ^ b + y ^ b) / (x + y) ^ b := by
    have hxy : x / (x + y) + y / (x + y) = 1 := by field_simp [hs.ne']
    rw [Real.div_rpow hx.le hs.le] at h1
    rw [Real.div_rpow hy.le hs.le] at h2
    have hadd : (x / (x + y)) + (y / (x + y)) ≤ x ^ b / (x + y) ^ b + y ^ b / (x + y) ^ b :=
      add_le_add h1 h2
    rw [hxy, ← add_div] at hadd
    exact hadd
  exact (one_le_div hsb).mp hsum

lemma add_rpow_le_rpow_add_of_ge_one {x y b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hb1 : 1 ≤ b) :
    x ^ b + y ^ b ≤ (x + y) ^ b := by
  have hs : 0 < x + y := add_pos hx hy
  have hsb : 0 < (x + y) ^ b := Real.rpow_pos_of_pos hs b
  have htx0 : 0 < x / (x + y) := div_pos hx hs
  have htx1 : x / (x + y) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hty0 : 0 < y / (x + y) := div_pos hy hs
  have hty1 : y / (x + y) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have h1 : (x / (x + y)) ^ b ≤ x / (x + y) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge htx0 htx1 hb1
  have h2 : (y / (x + y)) ^ b ≤ y / (x + y) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hty0 hty1 hb1
  have hsum : (x ^ b + y ^ b) / (x + y) ^ b ≤ 1 := by
    have hxy : x / (x + y) + y / (x + y) = 1 := by field_simp [hs.ne']
    rw [Real.div_rpow hx.le hs.le] at h1
    rw [Real.div_rpow hy.le hs.le] at h2
    have hadd : x ^ b / (x + y) ^ b + y ^ b / (x + y) ^ b ≤ x / (x + y) + y / (x + y) :=
      add_le_add h1 h2
    rw [hxy, ← add_div] at hadd
    exact hadd
  exact (div_le_one hsb).mp hsum

lemma rpow_add_le_two_rpow_mul_add_rpow_of_ge_one {x y b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hb1 : 1 ≤ b) :
    (x + y) ^ b ≤ (2 : ℝ) ^ (b - 1) * (x ^ b + y ^ b) := by
  have hconv := (convexOn_rpow hb1).2 (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  have havg : (x + y) / 2 = (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y := by ring
  have hrhs : (1 / 2 : ℝ) * x ^ b + (1 / 2 : ℝ) * y ^ b = (x ^ b + y ^ b) / 2 := by ring
  rw [← havg, hrhs] at hconv
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hmul : (x + y) ^ b = (2 : ℝ) ^ b * ((x + y) / 2) ^ b := by
    rw [← Real.mul_rpow h2pos.le (by linarith)]
    congr 1
    ring
  rw [hmul]
  calc
    (2 : ℝ) ^ b * ((x + y) / 2) ^ b
        ≤ (2 : ℝ) ^ b * ((x ^ b + y ^ b) / 2) :=
          mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg h2pos.le b)
    _ = ((2 : ℝ) ^ b / (2 : ℝ) ^ (1 : ℝ)) * (x ^ b + y ^ b) := by
          rw [Real.rpow_one]
          ring
    _ = (2 : ℝ) ^ (b - 1) * (x ^ b + y ^ b) := by
          rw [← Real.rpow_sub h2pos]

lemma two_rpow_mul_add_rpow_le_rpow_add_of_le_one {x y b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    (2 : ℝ) ^ (b - 1) * (x ^ b + y ^ b) ≤ (x + y) ^ b := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hp1 : 1 ≤ 1 / b := (one_le_div hb0).mpr hb1
  have hxb : 0 < x ^ b := Real.rpow_pos_of_pos hx b
  have hyb : 0 < y ^ b := Real.rpow_pos_of_pos hy b
  have hstep := rpow_add_le_two_rpow_mul_add_rpow_of_ge_one hxb hyb hp1
  have hux : (x ^ b) ^ (1 / b) = x := by
    rw [← Real.rpow_mul hx.le, mul_one_div_cancel hb0.ne', Real.rpow_one]
  have huy : (y ^ b) ^ (1 / b) = y := by
    rw [← Real.rpow_mul hy.le, mul_one_div_cancel hb0.ne', Real.rpow_one]
  rw [hux, huy] at hstep
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (add_pos hxb hyb).le _) hstep hb0.le
  have hlhs_simp : ((x ^ b + y ^ b) ^ (1 / b)) ^ b = x ^ b + y ^ b := by
    rw [← Real.rpow_mul (add_pos hxb hyb).le, one_div_mul_cancel hb0.ne', Real.rpow_one]
  have hrhs_simp : ((2 : ℝ) ^ (1 / b - 1) * (x + y)) ^ b = (2 : ℝ) ^ (1 - b) * (x + y) ^ b := by
    rw [Real.mul_rpow (Real.rpow_nonneg h2pos.le _) (add_pos hx hy).le,
      ← Real.rpow_mul h2pos.le]
    congr 2
    field_simp [hb0.ne']
  rw [hlhs_simp, hrhs_simp] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg h2pos.le (b - 1))
  have h2cancel : (2 : ℝ) ^ (b - 1) * ((2 : ℝ) ^ (1 - b) * (x + y) ^ b) = (x + y) ^ b := by
    rw [← mul_assoc, ← Real.rpow_add h2pos]
    have h0 : b - 1 + (1 - b) = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  rwa [h2cancel] at hmul

/-- **Theorem 4a (Concave Two-Moment 1D Sandwich, `0 < b ≤ 1`)**:
For every nonnegative mass function `ψ` and positive masses `M` (including early-universe PBH
binaries `b = 36/37`), the exact 2D merger rate is sandwiched between two `O(N)` 1D moments:
  `2^b * J_a * J_{a+b} ≤ R_merger ≤ 2 * J_a * J_{a+b}`,
so `R_safe = 2 * J_a * J_{a+b}` is STRICTLY conservative with worst-case tightness `2^(1 - b)`
(`≤ 2^(1/37) ≈ 1.0189`, i.e., `< 1.89%` for early-universe binaries). -/
theorem two_moment_sandwich_concave {m : ℕ} (a b : ℝ) (M ψ : Fin m → ℝ)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hM : ∀ i, 0 < M i) (hψ : ∀ i, 0 ≤ ψ i) :
    (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b) ≤ R_merger a b M ψ ∧
    R_merger a b M ψ ≤ 2 * moment1D M ψ a * moment1D M ψ (a + b) ∧
    2 * moment1D M ψ a * moment1D M ψ (a + b) ≤ (2 : ℝ) ^ (1 - b) * R_merger a b M ψ := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlow : (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b) ≤ R_merger a b M ψ := by
    have h1 : (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b) =
        (2 : ℝ) ^ (b - 1) * (2 * moment1D M ψ a * moment1D M ψ (a + b)) := by
      have h2eq : (2 : ℝ) ^ (b - 1) * 2 = (2 : ℝ) ^ b := by
        calc
          (2 : ℝ) ^ (b - 1) * 2 = (2 : ℝ) ^ (b - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (b - 1 + 1) := (Real.rpow_add h2pos (b - 1) 1).symm
          _ = (2 : ℝ) ^ b := by ring_nf
      calc
        (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b)
            = ((2 : ℝ) ^ (b - 1) * 2) * moment1D M ψ a * moment1D M ψ (a + b) := by rw [h2eq]
        _ = (2 : ℝ) ^ (b - 1) * (2 * moment1D M ψ a * moment1D M ψ (a + b)) := by ring
    rw [h1, ← two_moment_sum_identity a b M ψ hM, Finset.mul_sum]
    unfold R_merger R_exact pbhMergerKernel
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpt := two_rpow_mul_add_rpow_le_rpow_add_of_le_one (hM i) (hM j) hb0 hb1
    have hcoeff : 0 ≤ ψ i * ψ j * (M i * M j) ^ a :=
      mul_nonneg (mul_nonneg (hψ i) (hψ j)) (Real.rpow_nonneg (mul_pos (hM i) (hM j)).le a)
    have hlhs_eq :
        (2 : ℝ) ^ (b - 1) * (ψ i * ψ j * ((M i * M j) ^ a * (M i ^ b + M j ^ b))) =
          (ψ i * ψ j * (M i * M j) ^ a) * ((2 : ℝ) ^ (b - 1) * (M i ^ b + M j ^ b)) := by ring
    have hrhs_eq :
        ψ i * ψ j * ((M i * M j) ^ a * (M i + M j) ^ b) =
          (ψ i * ψ j * (M i * M j) ^ a) * (M i + M j) ^ b := by ring
    rw [hlhs_eq, hrhs_eq]
    exact mul_le_mul_of_nonneg_left hpt hcoeff
  have hup : R_merger a b M ψ ≤ 2 * moment1D M ψ a * moment1D M ψ (a + b) := by
    rw [← two_moment_sum_identity a b M ψ hM]
    unfold R_merger R_exact pbhMergerKernel
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hpt := rpow_add_le_add_rpow_of_le_one (hM i) (hM j) hb1
    have hcoeff : 0 ≤ ψ i * ψ j * (M i * M j) ^ a :=
      mul_nonneg (mul_nonneg (hψ i) (hψ j)) (Real.rpow_nonneg (mul_pos (hM i) (hM j)).le a)
    have hlhs_eq :
        ψ i * ψ j * ((M i * M j) ^ a * (M i + M j) ^ b) =
          (ψ i * ψ j * (M i * M j) ^ a) * (M i + M j) ^ b := by ring
    have hrhs_eq :
        ψ i * ψ j * ((M i * M j) ^ a * (M i ^ b + M j ^ b)) =
          (ψ i * ψ j * (M i * M j) ^ a) * (M i ^ b + M j ^ b) := by ring
    rw [hlhs_eq, hrhs_eq]
    exact mul_le_mul_of_nonneg_left hpt hcoeff
  have htight : 2 * moment1D M ψ a * moment1D M ψ (a + b) ≤ (2 : ℝ) ^ (1 - b) * R_merger a b M ψ := by
    have hmul := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg h2pos.le (1 - b))
    have h2eq : (2 : ℝ) ^ (1 - b) * ((2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b)) =
        2 * moment1D M ψ a * moment1D M ψ (a + b) := by
      have hcomb : (2 : ℝ) ^ (1 - b) * (2 : ℝ) ^ b = 2 := by
        rw [← Real.rpow_add h2pos]
        have h1 : 1 - b + b = 1 := by ring
        rw [h1, Real.rpow_one]
      calc
        (2 : ℝ) ^ (1 - b) * ((2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b))
            = ((2 : ℝ) ^ (1 - b) * (2 : ℝ) ^ b) * moment1D M ψ a * moment1D M ψ (a + b) := by ring
        _ = 2 * moment1D M ψ a * moment1D M ψ (a + b) := by rw [hcomb]
    rwa [h2eq] at hmul
  exact ⟨hlow, hup, htight⟩

/-- **Theorem 4b (Convex Two-Moment 1D Sandwich, `1 ≤ b`)**:
For every nonnegative mass function `ψ` and positive masses `M` (including late-universe SGWB
`b = 23/21` and halo capture `b = 10/7`), the sandwich flips cleanly:
  `2 * J_a * J_{a+b} ≤ R_merger ≤ 2^b * J_a * J_{a+b}`,
so `R_safe = 2^b * J_a * J_{a+b}` is STRICTLY conservative with worst-case tightness `2^(b - 1)`
(`≤ 2^(2/21) ≈ 1.0682` for SGWB and `≤ 2^(3/7) ≈ 1.3459` for halo capture). -/
theorem two_moment_sandwich_convex {m : ℕ} (a b : ℝ) (M ψ : Fin m → ℝ)
    (hb1 : 1 ≤ b) (hM : ∀ i, 0 < M i) (hψ : ∀ i, 0 ≤ ψ i) :
    2 * moment1D M ψ a * moment1D M ψ (a + b) ≤ R_merger a b M ψ ∧
    R_merger a b M ψ ≤ (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b) ∧
    (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b) ≤ (2 : ℝ) ^ (b - 1) * R_merger a b M ψ := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlow : 2 * moment1D M ψ a * moment1D M ψ (a + b) ≤ R_merger a b M ψ := by
    rw [← two_moment_sum_identity a b M ψ hM]
    unfold R_merger R_exact pbhMergerKernel
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hpt := add_rpow_le_rpow_add_of_ge_one (hM i) (hM j) hb1
    have hcoeff : 0 ≤ ψ i * ψ j * (M i * M j) ^ a :=
      mul_nonneg (mul_nonneg (hψ i) (hψ j)) (Real.rpow_nonneg (mul_pos (hM i) (hM j)).le a)
    have hlhs_eq :
        ψ i * ψ j * ((M i * M j) ^ a * (M i ^ b + M j ^ b)) =
          (ψ i * ψ j * (M i * M j) ^ a) * (M i ^ b + M j ^ b) := by ring
    have hrhs_eq :
        ψ i * ψ j * ((M i * M j) ^ a * (M i + M j) ^ b) =
          (ψ i * ψ j * (M i * M j) ^ a) * (M i + M j) ^ b := by ring
    rw [hlhs_eq, hrhs_eq]
    exact mul_le_mul_of_nonneg_left hpt hcoeff
  have hup : R_merger a b M ψ ≤ (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b) := by
    have h1 : (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b) =
        (2 : ℝ) ^ (b - 1) * (2 * moment1D M ψ a * moment1D M ψ (a + b)) := by
      have h2eq : (2 : ℝ) ^ (b - 1) * 2 = (2 : ℝ) ^ b := by
        calc
          (2 : ℝ) ^ (b - 1) * 2 = (2 : ℝ) ^ (b - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (b - 1 + 1) := (Real.rpow_add h2pos (b - 1) 1).symm
          _ = (2 : ℝ) ^ b := by ring_nf
      calc
        (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b)
            = ((2 : ℝ) ^ (b - 1) * 2) * moment1D M ψ a * moment1D M ψ (a + b) := by rw [h2eq]
        _ = (2 : ℝ) ^ (b - 1) * (2 * moment1D M ψ a * moment1D M ψ (a + b)) := by ring
    rw [h1, ← two_moment_sum_identity a b M ψ hM, Finset.mul_sum]
    unfold R_merger R_exact pbhMergerKernel
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpt := rpow_add_le_two_rpow_mul_add_rpow_of_ge_one (hM i) (hM j) hb1
    have hcoeff : 0 ≤ ψ i * ψ j * (M i * M j) ^ a :=
      mul_nonneg (mul_nonneg (hψ i) (hψ j)) (Real.rpow_nonneg (mul_pos (hM i) (hM j)).le a)
    have hlhs_eq :
        ψ i * ψ j * ((M i * M j) ^ a * (M i + M j) ^ b) =
          (ψ i * ψ j * (M i * M j) ^ a) * (M i + M j) ^ b := by ring
    have hrhs_eq :
        (2 : ℝ) ^ (b - 1) * (ψ i * ψ j * ((M i * M j) ^ a * (M i ^ b + M j ^ b))) =
          (ψ i * ψ j * (M i * M j) ^ a) * ((2 : ℝ) ^ (b - 1) * (M i ^ b + M j ^ b)) := by ring
    rw [hlhs_eq, hrhs_eq]
    exact mul_le_mul_of_nonneg_left hpt hcoeff
  have htight :
      (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b) ≤ (2 : ℝ) ^ (b - 1) * R_merger a b M ψ := by
    have hmul := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg h2pos.le (b - 1))
    have h2eq : (2 : ℝ) ^ (b - 1) * (2 * moment1D M ψ a * moment1D M ψ (a + b)) =
        (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b) := by
      have hcomb : (2 : ℝ) ^ (b - 1) * 2 = (2 : ℝ) ^ b := by
        calc
          (2 : ℝ) ^ (b - 1) * 2 = (2 : ℝ) ^ (b - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (b - 1 + 1) := (Real.rpow_add h2pos (b - 1) 1).symm
          _ = (2 : ℝ) ^ b := by ring_nf
      calc
        (2 : ℝ) ^ (b - 1) * (2 * moment1D M ψ a * moment1D M ψ (a + b))
            = ((2 : ℝ) ^ (b - 1) * 2) * moment1D M ψ a * moment1D M ψ (a + b) := by ring
        _ = (2 : ℝ) ^ b * moment1D M ψ a * moment1D M ψ (a + b) := by rw [hcomb]
    rwa [h2eq] at hmul
  exact ⟨hlow, hup, htight⟩

/-! ## Axiom Audit (All 14 Theorems) -/

#print axioms multibin_envelope_overconstraint_bounds
#print axioms multibin_envelope_sharp_example
#print axioms multibin_envelope_l2_bounds
#print axioms multibin_envelope_l2_sharp_lower
#print axioms multibin_carr_l2_envelope_minkowski_bounds
#print axioms bilinear_conservative_iff
#print axioms pbh_merger_kernel_violates_conservativeness
#print axioms pbh_merger_early_universe_violates
#print axioms pbh_merger_early_universe_fixed_norm_violates
#print axioms pbh_merger_sgwb_violates
#print axioms pbh_merger_halo_capture_violates
#print axioms pbh_merger_two_mass_counterexample
#print axioms two_moment_sandwich_concave
#print axioms two_moment_sandwich_convex

end

end CarrPBHAudit
