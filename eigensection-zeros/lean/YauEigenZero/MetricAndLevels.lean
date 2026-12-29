module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-!
# Section 2: The Kähler Metric and Its Regular Levels

This file formalizes Section 2 and Lemma 1 of *Zero Sets of Dolbeault Eigensections*:
* The smooth 2π-periodic positive amplitude `F` (eq. (4)) and its explicit derivatives `FDeriv1`, `FDeriv2`;
* The exponential-trigonometric decay estimate `exp(-csc²(x/2)) |sin(x/2)|⁻ʲ ≤ j! |sin(x/2)|ʲ`;
* The global bounds `99/100 ≤ F(x) ≤ 101/100`, `100 |F''(x)| ≤ 18`, and positivity of the Kähler
  metric coefficient `gB_xx(x) = 1 - F''(x) / F(x) ≥ 9/11 > 0` (eq. (3));
* **Lemma 1** (`lemma1_regular_levels`): for every `N ≥ 1` and
  `a ∈ [1 + exp(-2πN)/200, 1 + exp(-2πN)/50]`, the level set `{x ∈ [0, 2π) | F x = a}` has exact
  cardinality `4 * N` and `F'(x) ≠ 0` at every point, together with the `4 * N` disjoint monotone
  intervals used in Section 5 for the volume lower bound `8π³ N`.
-/

namespace YauEigenZero

open Real Set Filter Topology

/-- `cscSq x = 1 / sin(x/2)^2 = csc²(x/2)`. -/
public noncomputable def cscSq (x : ℝ) : ℝ :=
  1 / (Real.sin (x / 2)) ^ 2

/-- First derivative of `csc²(x/2)` away from `2πℤ`: `-cos(x/2) / sin³(x/2)`. -/
public noncomputable def cscSqDeriv1 (x : ℝ) : ℝ :=
  -(Real.cos (x / 2)) / (Real.sin (x / 2)) ^ 3

/-- Second derivative of `csc²(x/2)` away from `2πℤ`: `(1 + 2 cos²(x/2)) / (2 sin⁴(x/2))`. -/
public noncomputable def cscSqDeriv2 (x : ℝ) : ℝ :=
  (1 + 2 * (Real.cos (x / 2)) ^ 2) / (2 * (Real.sin (x / 2)) ^ 4)

/-- The positive amplitude `F(x)` from eq. (4). -/
@[expose] public noncomputable def F (x : ℝ) : ℝ :=
  if Real.sin (x / 2) = 0 then 1
  else 1 - (1 / 100 : ℝ) * Real.exp (-cscSq x) * Real.sin (cscSq x)

/-- First derivative `F'(x)` (extended smoothly by `0` on `2πℤ`). -/
@[expose] public noncomputable def FDeriv1 (x : ℝ) : ℝ :=
  if Real.sin (x / 2) = 0 then 0
  else (1 / 100 : ℝ) * Real.exp (-cscSq x) *
    (Real.sin (cscSq x) - Real.cos (cscSq x)) * cscSqDeriv1 x

/-- Second derivative `F''(x)` (extended smoothly by `0` on `2πℤ`). -/
@[expose] public noncomputable def FDeriv2 (x : ℝ) : ℝ :=
  if Real.sin (x / 2) = 0 then 0
  else (1 / 100 : ℝ) *
    (2 * Real.exp (-cscSq x) * Real.cos (cscSq x) * (cscSqDeriv1 x) ^ 2 +
      Real.exp (-cscSq x) * (Real.sin (cscSq x) - Real.cos (cscSq x)) * cscSqDeriv2 x)

/-- The Kähler metric coefficient `g_{B,xx}(x) = 1 - F''(x)/F(x)` from eq. (3). -/
@[expose] public noncomputable def gB_xx (x : ℝ) : ℝ :=
  1 - FDeriv2 x / F x

/-- Auxiliary function `h(u) = -e⁻ᵘ sin u` used in Lemma 1 (`100(F(x) - 1) = h(csc²(x/2))`). -/
public noncomputable def levelH (u : ℝ) : ℝ :=
  -Real.exp (-u) * Real.sin u

/-! ### Basic periodicity, symmetry, and pointwise bounds -/

public lemma cscSq_periodic (x : ℝ) : cscSq (x + 2 * Real.pi) = cscSq x := by
  unfold cscSq
  have h : (x + 2 * Real.pi) / 2 = x / 2 + Real.pi := by ring
  rw [h, Real.sin_add_pi]
  ring

public lemma F_periodic : Function.Periodic F (2 * Real.pi) := by
  intro x
  have h : (x + 2 * Real.pi) / 2 = x / 2 + Real.pi := by ring
  have hs : Real.sin ((x + 2 * Real.pi) / 2) = -Real.sin (x / 2) := by
    rw [h, Real.sin_add_pi]
  by_cases hx : Real.sin (x / 2) = 0
  · have hx' : Real.sin ((x + 2 * Real.pi) / 2) = 0 := by rw [hs, hx, neg_zero]
    simp [F, hx, hx']
  · have hx' : Real.sin ((x + 2 * Real.pi) / 2) ≠ 0 := by rw [hs]; exact neg_ne_zero.mpr hx
    simp [F, hx, hx', cscSq_periodic]

public lemma F_even (x : ℝ) : F (-x) = F x := by
  have hs : Real.sin ((-x) / 2) = -Real.sin (x / 2) := by
    rw [show (-x) / 2 = -(x / 2) by ring, Real.sin_neg]
  have hc : cscSq (-x) = cscSq x := by
    unfold cscSq; rw [hs]; ring
  by_cases hx : Real.sin (x / 2) = 0
  · have hx' : Real.sin ((-x) / 2) = 0 := by rw [hs, hx, neg_zero]
    simp [F, hx, hx']
  · have hx' : Real.sin ((-x) / 2) ≠ 0 := by rw [hs]; exact neg_ne_zero.mpr hx
    simp [F, hx, hx', hc]

public lemma cscSq_pos {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) : 0 < cscSq x := by
  unfold cscSq
  positivity

public lemma one_le_cscSq {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) : 1 ≤ cscSq x := by
  unfold cscSq
  rw [one_le_div (by positivity)]
  exact Real.sin_sq_le_one (x / 2)

public lemma F_bounds (x : ℝ) : (99 / 100 : ℝ) ≤ F x ∧ F x ≤ (101 / 100 : ℝ) := by
  unfold F
  split_ifs with h
  · constructor <;> norm_num
  · have hexp_le : Real.exp (-cscSq x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [cscSq_pos h]
    have hexp_pos : 0 < Real.exp (-cscSq x) := Real.exp_pos _
    have hsin : |Real.sin (cscSq x)| ≤ 1 := Real.abs_sin_le_one _
    have hprod : |Real.exp (-cscSq x) * Real.sin (cscSq x)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hexp_pos]
      nlinarith
    rw [abs_le] at hprod
    constructor <;> linarith

public lemma F_pos (x : ℝ) : 0 < F x := by
  linarith [(F_bounds x).1]

/-! ### Exponential-trigonometric decay bounds -/

public lemma pow_div_factorial_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    t ^ j / (j.factorial : ℝ) ≤ Real.exp t := by
  simpa using Real.pow_div_factorial_le_exp t ht j

/-- Key decay bound from Section 2: `e^{-csc²(x/2)} |sin(x/2)|^{-j} ≤ j! |sin(x/2)|^j`. -/
public lemma exp_neg_cscSq_mul_inv_sin_pow_le {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) (j : ℕ) :
    Real.exp (-cscSq x) * |Real.sin (x / 2)| ^ (-(j : ℤ)) ≤
      (j.factorial : ℝ) * |Real.sin (x / 2)| ^ j := by
  have hs_pos : 0 < |Real.sin (x / 2)| := abs_pos.mpr hx
  have hc_pos : 0 ≤ cscSq x := le_of_lt (cscSq_pos hx)
  have hexp : (cscSq x) ^ j / (j.factorial : ℝ) ≤ Real.exp (cscSq x) :=
    pow_div_factorial_le_exp_of_nonneg hc_pos j
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hcsq : (cscSq x) ^ j = (|Real.sin (x / 2)| ^ (2 * j))⁻¹ := by
    unfold cscSq
    rw [one_div, inv_pow, ← sq_abs, ← pow_mul]
  have hinv : Real.exp (-cscSq x) ≤ (j.factorial : ℝ) * |Real.sin (x / 2)| ^ (2 * j) := by
    rw [Real.exp_neg]
    have h1 : (|Real.sin (x / 2)| ^ (2 * j))⁻¹ / (j.factorial : ℝ) ≤ Real.exp (cscSq x) := by
      rwa [← hcsq]
    have h2 : (1 : ℝ) / ((j.factorial : ℝ) * |Real.sin (x / 2)| ^ (2 * j)) ≤ Real.exp (cscSq x) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
    have hpos_den : 0 < (j.factorial : ℝ) * |Real.sin (x / 2)| ^ (2 * j) := by positivity
    rw [inv_le_comm₀ (Real.exp_pos _) hpos_den]
    simpa [one_div] using h2
  have hmul := mul_le_mul_of_nonneg_right hinv (show 0 ≤ |Real.sin (x / 2)| ^ (-(j : ℤ)) by positivity)
  refine hmul.trans_eq ?_
  rw [mul_assoc, ← zpow_natCast |Real.sin (x / 2)| (2 * j), ← zpow_add₀ (ne_of_gt hs_pos)]
  have hexp_eq : ((2 * j : ℕ) : ℤ) + -(j : ℤ) = (j : ℤ) := by omega
  rw [hexp_eq, zpow_natCast]

/-- Corollary: for any `k : ℕ`, `e^{-csc²(x/2)} / |sin(x/2)|^k ≤ (k+2)! * |sin(x/2)|^2`. -/
lemma exp_neg_cscSq_div_sin_pow_le {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) (k : ℕ) :
    Real.exp (-cscSq x) / |Real.sin (x / 2)| ^ k ≤
      ((k + 2).factorial : ℝ) * |Real.sin (x / 2)| ^ 2 := by
  have hs_pos : 0 < |Real.sin (x / 2)| := abs_pos.mpr hx
  have hs_le : |Real.sin (x / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h1 := exp_neg_cscSq_mul_inv_sin_pow_le hx (k + 2)
  have hstep : Real.exp (-cscSq x) / |Real.sin (x / 2)| ^ k ≤
      Real.exp (-cscSq x) * |Real.sin (x / 2)| ^ (-((k + 2 : ℕ) : ℤ)) := by
    rw [div_eq_mul_inv, zpow_neg, zpow_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    calc |Real.sin (x / 2)| ^ (k + 2)
        = |Real.sin (x / 2)| ^ k * |Real.sin (x / 2)| ^ 2 := by ring
      _ ≤ |Real.sin (x / 2)| ^ k * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = |Real.sin (x / 2)| ^ k := mul_one _
  refine hstep.trans (h1.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |Real.sin (x / 2)| ^ (k + 2)
      = |Real.sin (x / 2)| ^ k * |Real.sin (x / 2)| ^ 2 := by ring
    _ ≤ 1 * |Real.sin (x / 2)| ^ 2 := by
        refine mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hs_le) (by positivity)
    _ = |Real.sin (x / 2)| ^ 2 := one_mul _

/-- Near any zero `x₀` of `sin(x/2)`, `|sin(x/2)| ≤ |x - x₀| / 2`. -/
lemma abs_sin_half_le_of_sin_eq_zero {x₀ : ℝ} (h₀ : Real.sin (x₀ / 2) = 0) (x : ℝ) :
    |Real.sin (x / 2)| ≤ |x - x₀| / 2 := by
  have h1 : |Real.sin (x / 2) - Real.sin (x₀ / 2)| ≤ |x / 2 - x₀ / 2| :=
    Real.abs_sin_sub_sin_le (x / 2) (x₀ / 2)
  rw [h₀, sub_zero] at h1
  have h2 : |x / 2 - x₀ / 2| = |x - x₀| / 2 := by
    rw [show x / 2 - x₀ / 2 = (x - x₀) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Generic `O((x - x₀)²)` derivative-zero criterion. -/
lemma hasDerivAt_zero_of_sq_bound {g : ℝ → ℝ} {x₀ C : ℝ} (hg₀ : g x₀ = 0)
    (hC : 0 ≤ C) (hb : ∀ x, |g x| ≤ C * |x - x₀| ^ 2) :
    HasDerivAt g 0 x₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε / (C + 1), by positivity, ?_⟩
  intro t ht0 ht
  rw [dist_zero_right] at ht ⊢
  rw [Real.norm_eq_abs, smul_eq_mul, hg₀, sub_zero, abs_mul, abs_inv]
  have ht_ne : t ≠ 0 := by simpa using ht0
  have hbt := hb (x₀ + t)
  rw [add_sub_cancel_left] at hbt
  calc |t|⁻¹ * |g (x₀ + t)|
      ≤ |t|⁻¹ * (C * |t| ^ 2) := mul_le_mul_of_nonneg_left hbt (inv_nonneg.mpr (abs_nonneg t))
    _ = C * |t| := by
        have ht_pos : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
        field_simp
    _ < (C + 1) * (ε / (C + 1)) := by
        have hlt : |t| < ε / (C + 1) := by simpa [Real.norm_eq_abs] using ht
        nlinarith [abs_pos.mpr ht_ne]
    _ = ε := by field_simp

lemma continuousAt_zero_of_sq_bound {g : ℝ → ℝ} {x₀ C : ℝ} (hg₀ : g x₀ = 0)
    (hC : 0 ≤ C) (hb : ∀ x, |g x| ≤ C * |x - x₀| ^ 2) :
    ContinuousAt g x₀ :=
  (hasDerivAt_zero_of_sq_bound hg₀ hC hb).continuousAt

/-! ### Explicit derivatives of `cscSq`, `F`, and `FDeriv1` -/

public lemma hasDerivAt_cscSq {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    HasDerivAt cscSq (cscSqDeriv1 x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have h2 := h1.sin
  have h3 := h2.fun_pow 2
  have h4 := (hasDerivAt_const x (1 : ℝ)).fun_div h3 (pow_ne_zero 2 hx)
  refine h4.congr_deriv ?_
  unfold cscSqDeriv1
  field_simp [hx]
  norm_num

public lemma hasDerivAt_cscSqDeriv1 {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    HasDerivAt cscSqDeriv1 (cscSqDeriv2 x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have hcos := h1.cos.fun_neg
  have hsin := h1.sin
  have hsin3 := hsin.fun_pow 3
  have hq := hcos.fun_div hsin3 (pow_ne_zero 3 hx)
  refine hq.congr_deriv ?_
  unfold cscSqDeriv2
  have hpyth : Real.sin (x / 2) ^ 2 = 1 - Real.cos (x / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  field_simp [hx]
  norm_num
  rw [show Real.sin (x / 2) ^ 4 = (Real.sin (x / 2) ^ 2) ^ 2 by ring, hpyth]
  ring

/-- `F` is differentiable everywhere with derivative `FDeriv1`. -/
public theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (FDeriv1 x) x := by
  by_cases hx : Real.sin (x / 2) = 0
  · have hF0 : F x = 1 := by simp [F, hx]
    have hFD0 : FDeriv1 x = 0 := by simp [FDeriv1, hx]
    rw [hFD0]
    have hsub : HasDerivAt (fun t => F t - 1) 0 x := by
      refine hasDerivAt_zero_of_sq_bound (by simp [hF0]) (by positivity : (0 : ℝ) ≤ 1) ?_
      intro t
      by_cases ht : Real.sin (t / 2) = 0
      · simp only [F, ht, ↓reduceIte, sub_self, abs_zero, one_mul]
        exact sq_nonneg |t - x|
      · have h1 : F t - 1 = -(1 / 100 : ℝ) * Real.exp (-cscSq t) * Real.sin (cscSq t) := by
          simp [F, ht]
        rw [h1, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100),
          abs_of_pos (Real.exp_pos _)]
        have hsin1 : |Real.sin (cscSq t)| ≤ 1 := Real.abs_sin_le_one _
        have hdec := exp_neg_cscSq_div_sin_pow_le ht 0
        simp only [pow_zero, div_one, Nat.factorial] at hdec
        have hsin_t := abs_sin_half_le_of_sin_eq_zero hx t
        calc (1 / 100 : ℝ) * Real.exp (-cscSq t) * |Real.sin (cscSq t)|
            ≤ (1 / 100 : ℝ) * Real.exp (-cscSq t) * 1 := by gcongr
          _ ≤ (1 / 100 : ℝ) * (2 * |Real.sin (t / 2)| ^ 2) := by
              have : ((2 : ℕ) : ℝ) = 2 := by norm_num
              nlinarith
          _ ≤ (1 / 100 : ℝ) * (2 * (|t - x| / 2) ^ 2) := by gcongr
          _ ≤ 1 * |t - x| ^ 2 := by nlinarith [sq_nonneg |t - x|]
    simpa using hsub.add_const (1 : ℝ)
  · have hopen : IsOpen {t : ℝ | Real.sin (t / 2) ≠ 0} :=
      isOpen_ne.preimage (Real.continuous_sin.comp (continuous_id.div_const 2))
    have hev : F =ᶠ[𝓝 x] (fun t => 1 - (1 / 100 : ℝ) * Real.exp (-cscSq t) * Real.sin (cscSq t)) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      simp [F, ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hc := hasDerivAt_cscSq hx
    have hexp : HasDerivAt (fun t => Real.exp (-cscSq t))
        (Real.exp (-cscSq x) * (-cscSqDeriv1 x)) x := hc.fun_neg.exp
    have hsin : HasDerivAt (fun t => Real.sin (cscSq t))
        (Real.cos (cscSq x) * cscSqDeriv1 x) x := hc.sin
    have hprod := (hexp.const_mul (1 / 100 : ℝ)).fun_mul hsin
    have hfull := (hasDerivAt_const x (1 : ℝ)).fun_sub hprod
    convert hfull using 1
    simp [FDeriv1, hx]
    ring

/-- `F'` is differentiable everywhere with derivative `FDeriv2`. -/
public theorem hasDerivAt_FDeriv1 (x : ℝ) : HasDerivAt FDeriv1 (FDeriv2 x) x := by
  by_cases hx : Real.sin (x / 2) = 0
  · have hFD1 : FDeriv1 x = 0 := by simp [FDeriv1, hx]
    have hFD2 : FDeriv2 x = 0 := by simp [FDeriv2, hx]
    rw [hFD2]
    refine hasDerivAt_zero_of_sq_bound hFD1 (by positivity : (0 : ℝ) ≤ 100) ?_
    intro t
    by_cases ht : Real.sin (t / 2) = 0
    · simp only [FDeriv1, ht, ↓reduceIte, abs_zero]
      positivity
    · simp only [FDeriv1, ht, ↓reduceIte, cscSqDeriv1]
      have hsc : |Real.sin (cscSq t) - Real.cos (cscSq t)| ≤ 2 := by
        calc |Real.sin (cscSq t) - Real.cos (cscSq t)|
            ≤ |Real.sin (cscSq t)| + |Real.cos (cscSq t)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          _ = 2 := by norm_num
      have hcos : |Real.cos (t / 2)| ≤ 1 := Real.abs_cos_le_one _
      have hdec := exp_neg_cscSq_div_sin_pow_le ht 3
      have hfac : ((3 + 2).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [hfac] at hdec
      have hsin_t := abs_sin_half_le_of_sin_eq_zero hx t
      have hstep : |(1 / 100 : ℝ) * Real.exp (-cscSq t) * (Real.sin (cscSq t) - Real.cos (cscSq t)) *
          (-Real.cos (t / 2) / Real.sin (t / 2) ^ 3)| ≤
          (2 / 100 : ℝ) * (Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 3) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100),
          abs_of_pos (Real.exp_pos _), abs_div, abs_neg, abs_pow]
        have hpos : 0 ≤ (1 / 100 : ℝ) * Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 3 := by positivity
        have hprod_le : |Real.sin (cscSq t) - Real.cos (cscSq t)| * |Real.cos (t / 2)| ≤ 2 := by
          nlinarith [abs_nonneg (Real.sin (cscSq t) - Real.cos (cscSq t))]
        calc (1 / 100 : ℝ) * Real.exp (-cscSq t) * |Real.sin (cscSq t) - Real.cos (cscSq t)| *
              (|Real.cos (t / 2)| / |Real.sin (t / 2)| ^ 3)
            = ((1 / 100 : ℝ) * Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 3) *
              (|Real.sin (cscSq t) - Real.cos (cscSq t)| * |Real.cos (t / 2)|) := by ring
          _ ≤ ((1 / 100 : ℝ) * Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 3) * 2 := by gcongr
          _ = (2 / 100 : ℝ) * (Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 3) := by ring
      calc |(1 / 100 : ℝ) * Real.exp (-cscSq t) * (Real.sin (cscSq t) - Real.cos (cscSq t)) *
              (-Real.cos (t / 2) / Real.sin (t / 2) ^ 3)|
          ≤ (2 / 100 : ℝ) * (Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 3) := hstep
        _ ≤ (2 / 100 : ℝ) * (120 * |Real.sin (t / 2)| ^ 2) := by gcongr
        _ ≤ (2 / 100 : ℝ) * (120 * (|t - x| / 2) ^ 2) := by gcongr
        _ ≤ 100 * |t - x| ^ 2 := by nlinarith [sq_nonneg |t - x|]
  · have hopen : IsOpen {t : ℝ | Real.sin (t / 2) ≠ 0} :=
      isOpen_ne.preimage (Real.continuous_sin.comp (continuous_id.div_const 2))
    have hev : FDeriv1 =ᶠ[𝓝 x] (fun t => (1 / 100 : ℝ) * Real.exp (-cscSq t) *
        (Real.sin (cscSq t) - Real.cos (cscSq t)) * cscSqDeriv1 t) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      simp [FDeriv1, ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hc := hasDerivAt_cscSq hx
    have hc1 := hasDerivAt_cscSqDeriv1 hx
    have hexp := hc.fun_neg.exp
    have hsin := hc.sin
    have hcos := hc.cos
    have hdiff := hsin.fun_sub hcos
    have hfull := ((hexp.const_mul (1 / 100 : ℝ)).fun_mul hdiff).fun_mul hc1
    refine hfull.congr_deriv ?_
    simp [FDeriv2, hx]
    ring

/-- `F''` is continuous everywhere on `ℝ`. -/
public theorem continuous_FDeriv2 : Continuous FDeriv2 := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : Real.sin (x / 2) = 0
  · refine continuousAt_zero_of_sq_bound (by simp [FDeriv2, hx]) (by positivity : (0 : ℝ) ≤ 1000) ?_
    intro t
    by_cases ht : Real.sin (t / 2) = 0
    · simp only [FDeriv2, ht, ↓reduceIte, abs_zero]
      positivity
    · simp only [FDeriv2, ht, ↓reduceIte, cscSqDeriv1, cscSqDeriv2]
      have hsin_t := abs_sin_half_le_of_sin_eq_zero hx t
      have hcos_sq : (Real.cos (t / 2)) ^ 2 ≤ 1 := Real.cos_sq_le_one (t / 2)
      have hsc : |Real.sin (cscSq t) - Real.cos (cscSq t)| ≤ 2 := by
        calc |Real.sin (cscSq t) - Real.cos (cscSq t)|
            ≤ |Real.sin (cscSq t)| + |Real.cos (cscSq t)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          _ = 2 := by norm_num
      have hdec6 := exp_neg_cscSq_div_sin_pow_le ht 6
      have hfac6 : ((6 + 2).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
      rw [hfac6] at hdec6
      have hdec4 := exp_neg_cscSq_div_sin_pow_le ht 4
      have hfac4 : ((4 + 2).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfac4] at hdec4
      have hterm1 : |2 * Real.exp (-cscSq t) * Real.cos (cscSq t) *
          (-Real.cos (t / 2) / Real.sin (t / 2) ^ 3) ^ 2| ≤
          2 * (Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 6) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (Real.exp_pos _), abs_pow, abs_div, abs_neg, abs_pow,
          div_pow, ← pow_mul, sq_abs]
        have hbound : |Real.cos (cscSq t)| * Real.cos (t / 2) ^ 2 ≤ 1 := by
          nlinarith [Real.abs_cos_le_one (cscSq t), abs_nonneg (Real.cos (cscSq t)), sq_nonneg (Real.cos (t / 2))]
        have hpos : 0 ≤ 2 * Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 6 := by positivity
        calc 2 * Real.exp (-cscSq t) * |Real.cos (cscSq t)| *
              (Real.cos (t / 2) ^ 2 / |Real.sin (t / 2)| ^ 6)
            = (2 * Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 6) *
              (|Real.cos (cscSq t)| * Real.cos (t / 2) ^ 2) := by ring
          _ ≤ (2 * Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 6) * 1 := by gcongr
          _ = 2 * (Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 6) := by ring
      have hterm2 : |Real.exp (-cscSq t) * (Real.sin (cscSq t) - Real.cos (cscSq t)) *
          ((1 + 2 * Real.cos (t / 2) ^ 2) / (2 * Real.sin (t / 2) ^ 4))| ≤
          3 * (Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 4) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
          abs_of_pos (by positivity : 0 < 1 + 2 * Real.cos (t / 2) ^ 2),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        have hnum : |Real.sin (cscSq t) - Real.cos (cscSq t)| * (1 + 2 * Real.cos (t / 2) ^ 2) ≤ 6 := by
          nlinarith [abs_nonneg (Real.sin (cscSq t) - Real.cos (cscSq t))]
        have hpos : 0 ≤ Real.exp (-cscSq t) / (2 * |Real.sin (t / 2)| ^ 4) := by positivity
        calc Real.exp (-cscSq t) * |Real.sin (cscSq t) - Real.cos (cscSq t)| *
              ((1 + 2 * Real.cos (t / 2) ^ 2) / (2 * |Real.sin (t / 2)| ^ 4))
            = (Real.exp (-cscSq t) / (2 * |Real.sin (t / 2)| ^ 4)) *
              (|Real.sin (cscSq t) - Real.cos (cscSq t)| * (1 + 2 * Real.cos (t / 2) ^ 2)) := by ring
          _ ≤ (Real.exp (-cscSq t) / (2 * |Real.sin (t / 2)| ^ 4)) * 6 := by gcongr
          _ = 3 * (Real.exp (-cscSq t) / |Real.sin (t / 2)| ^ 4) := by ring
      have hsum : |(1 / 100 : ℝ) * (2 * Real.exp (-cscSq t) * Real.cos (cscSq t) *
          (-Real.cos (t / 2) / Real.sin (t / 2) ^ 3) ^ 2 +
          Real.exp (-cscSq t) * (Real.sin (cscSq t) - Real.cos (cscSq t)) *
          ((1 + 2 * Real.cos (t / 2) ^ 2) / (2 * Real.sin (t / 2) ^ 4)))| ≤
          (1 / 100 : ℝ) * (2 * (40320 * |Real.sin (t / 2)| ^ 2) +
            3 * (720 * |Real.sin (t / 2)| ^ 2)) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
        have htri := abs_add_le
          (2 * Real.exp (-cscSq t) * Real.cos (cscSq t) * (-Real.cos (t / 2) / Real.sin (t / 2) ^ 3) ^ 2)
          (Real.exp (-cscSq t) * (Real.sin (cscSq t) - Real.cos (cscSq t)) *
            ((1 + 2 * Real.cos (t / 2) ^ 2) / (2 * Real.sin (t / 2) ^ 4)))
        nlinarith
      calc |(1 / 100 : ℝ) * _|
          ≤ (1 / 100 : ℝ) * (2 * (40320 * |Real.sin (t / 2)| ^ 2) +
              3 * (720 * |Real.sin (t / 2)| ^ 2)) := hsum
        _ = 828 * |Real.sin (t / 2)| ^ 2 := by ring
        _ ≤ 828 * (|t - x| / 2) ^ 2 := by gcongr
        _ ≤ 1000 * |t - x| ^ 2 := by nlinarith [sq_nonneg |t - x|]
  · have hopen : IsOpen {t : ℝ | Real.sin (t / 2) ≠ 0} :=
      isOpen_ne.preimage (Real.continuous_sin.comp (continuous_id.div_const 2))
    have hev : FDeriv2 =ᶠ[𝓝 x] (fun t => (1 / 100 : ℝ) *
        (2 * Real.exp (-cscSq t) * Real.cos (cscSq t) * (cscSqDeriv1 t) ^ 2 +
          Real.exp (-cscSq t) * (Real.sin (cscSq t) - Real.cos (cscSq t)) * cscSqDeriv2 t)) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      simp [FDeriv2, ht]
    refine ContinuousAt.congr ?_ hev.symm
    have hc_sin : ContinuousAt (fun t => Real.sin (t / 2)) x :=
      (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt
    have hc_cos : ContinuousAt (fun t => Real.cos (t / 2)) x :=
      (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt
    have hc_csc : ContinuousAt cscSq x :=
      continuousAt_const.div (hc_sin.pow 2) (pow_ne_zero 2 hx)
    have hc_d1 : ContinuousAt cscSqDeriv1 x :=
      hc_cos.neg.div (hc_sin.pow 3) (pow_ne_zero 3 hx)
    have hc_d2 : ContinuousAt cscSqDeriv2 x :=
      (continuousAt_const.add (continuousAt_const.mul (hc_cos.pow 2))).div
        (continuousAt_const.mul (hc_sin.pow 4)) (mul_ne_zero two_ne_zero (pow_ne_zero 4 hx))
    have hc_exp : ContinuousAt (fun t => Real.exp (-cscSq t)) x :=
      Real.continuous_exp.continuousAt.comp hc_csc.neg
    have hc_sc : ContinuousAt (fun t => Real.sin (cscSq t)) x :=
      Real.continuous_sin.continuousAt.comp hc_csc
    have hc_cc : ContinuousAt (fun t => Real.cos (cscSq t)) x :=
      Real.continuous_cos.continuousAt.comp hc_csc
    fun_prop

public theorem continuous_F : Continuous F :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_F x).continuousAt

public theorem continuous_FDeriv1 : Continuous FDeriv1 :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_FDeriv1 x).continuousAt

/-! ### Exact Section 2 estimate: `100 |F''(x)| ≤ 18` and `gB_xx(x) ≥ 9/11 > 0` -/

public theorem abs_FDeriv2_le (x : ℝ) : 100 * |FDeriv2 x| ≤ 18 := by
  unfold FDeriv2
  split_ifs with hx
  · norm_num
  · have hcos_sq : (Real.cos (x / 2)) ^ 2 ≤ 1 := Real.cos_sq_le_one (x / 2)
    have hsc : |Real.sin (cscSq x) - Real.cos (cscSq x)| ≤ 2 := by
      calc |Real.sin (cscSq x) - Real.cos (cscSq x)|
          ≤ |Real.sin (cscSq x)| + |Real.cos (cscSq x)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
    have hcs_pos : 0 < cscSq x := cscSq_pos hx
    have hj3 : Real.exp (-cscSq x) * (cscSq x) ^ 3 ≤ 6 := by
      have h := pow_div_factorial_le_exp_of_nonneg (le_of_lt hcs_pos) 3
      have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac] at h
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith
    have hj2 : Real.exp (-cscSq x) * (cscSq x) ^ 2 ≤ 2 := by
      have h := pow_div_factorial_le_exp_of_nonneg (le_of_lt hcs_pos) 2
      have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfac] at h
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith
    have hc3 : (cscSq x) ^ 3 = 1 / (Real.sin (x / 2)) ^ 6 := by
      unfold cscSq; rw [div_pow, one_pow, ← pow_mul]
    have hc2 : (cscSq x) ^ 2 = 1 / (Real.sin (x / 2)) ^ 4 := by
      unfold cscSq; rw [div_pow, one_pow, ← pow_mul]
    have ht1 : |2 * Real.exp (-cscSq x) * Real.cos (cscSq x) * (cscSqDeriv1 x) ^ 2| ≤
        2 * (Real.exp (-cscSq x) * (cscSq x) ^ 3) := by
      unfold cscSqDeriv1
      rw [hc3, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Real.exp_pos _), abs_pow, abs_div, abs_neg, abs_pow, div_pow, ← pow_mul, sq_abs]
      have hsin6 : |Real.sin (x / 2)| ^ 6 = (Real.sin (x / 2)) ^ 6 := by
        have : |Real.sin (x / 2)| ^ 6 = (|Real.sin (x / 2)| ^ 2) ^ 3 := by ring
        rw [this, sq_abs]; ring
      rw [hsin6]
      have hden_pos : 0 < (Real.sin (x / 2)) ^ 6 := by
        have : (Real.sin (x / 2)) ^ 6 = ((Real.sin (x / 2)) ^ 2) ^ 3 := by ring
        rw [this]; positivity
      have hbound : |Real.cos (cscSq x)| * Real.cos (x / 2) ^ 2 ≤ 1 := by
        nlinarith [Real.abs_cos_le_one (cscSq x), abs_nonneg (Real.cos (cscSq x)), sq_nonneg (Real.cos (x / 2))]
      have hpos : 0 ≤ 2 * Real.exp (-cscSq x) / (Real.sin (x / 2)) ^ 6 := by positivity
      calc 2 * Real.exp (-cscSq x) * |Real.cos (cscSq x)| *
            (Real.cos (x / 2) ^ 2 / (Real.sin (x / 2)) ^ 6)
          = (2 * Real.exp (-cscSq x) / (Real.sin (x / 2)) ^ 6) *
            (|Real.cos (cscSq x)| * Real.cos (x / 2) ^ 2) := by ring
        _ ≤ (2 * Real.exp (-cscSq x) / (Real.sin (x / 2)) ^ 6) * 1 := by gcongr
        _ = 2 * (Real.exp (-cscSq x) * (1 / (Real.sin (x / 2)) ^ 6)) := by ring
    have ht2 : |Real.exp (-cscSq x) * (Real.sin (cscSq x) - Real.cos (cscSq x)) *
        cscSqDeriv2 x| ≤ 3 * (Real.exp (-cscSq x) * (cscSq x) ^ 2) := by
      unfold cscSqDeriv2
      rw [hc2, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
        abs_of_pos (by positivity : 0 < 1 + 2 * (Real.cos (x / 2)) ^ 2),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsin4 : |(Real.sin (x / 2)) ^ 4| = (Real.sin (x / 2)) ^ 4 := by
        have : (Real.sin (x / 2)) ^ 4 = ((Real.sin (x / 2)) ^ 2) ^ 2 := by ring
        rw [this]; exact abs_of_nonneg (by positivity)
      rw [hsin4]
      have hden_pos : 0 < 2 * (Real.sin (x / 2)) ^ 4 := by
        have : (Real.sin (x / 2)) ^ 4 = ((Real.sin (x / 2)) ^ 2) ^ 2 := by ring
        rw [this]; positivity
      have hnum : |Real.sin (cscSq x) - Real.cos (cscSq x)| *
          (1 + 2 * (Real.cos (x / 2)) ^ 2) ≤ 6 := by
        nlinarith [abs_nonneg (Real.sin (cscSq x) - Real.cos (cscSq x))]
      have hpos : 0 ≤ Real.exp (-cscSq x) / (2 * (Real.sin (x / 2)) ^ 4) := by positivity
      calc Real.exp (-cscSq x) * |Real.sin (cscSq x) - Real.cos (cscSq x)| *
            ((1 + 2 * (Real.cos (x / 2)) ^ 2) / (2 * (Real.sin (x / 2)) ^ 4))
          = (Real.exp (-cscSq x) / (2 * (Real.sin (x / 2)) ^ 4)) *
            (|Real.sin (cscSq x) - Real.cos (cscSq x)| * (1 + 2 * (Real.cos (x / 2)) ^ 2)) := by
            ring
        _ ≤ (Real.exp (-cscSq x) / (2 * (Real.sin (x / 2)) ^ 4)) * 6 := by gcongr
        _ = 3 * (Real.exp (-cscSq x) * (1 / (Real.sin (x / 2)) ^ 4)) := by ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    have htri := abs_add_le
      (2 * Real.exp (-cscSq x) * Real.cos (cscSq x) * (cscSqDeriv1 x) ^ 2)
      (Real.exp (-cscSq x) * (Real.sin (cscSq x) - Real.cos (cscSq x)) * cscSqDeriv2 x)
    linarith

/-- Positivity of the Kähler metric coefficient: `g_{B,xx}(x) = 1 - F''(x)/F(x) ≥ 9/11 > 0`. -/
public theorem gB_xx_ge (x : ℝ) : (9 / 11 : ℝ) ≤ gB_xx x := by
  unfold gB_xx
  have hF := (F_bounds x).1
  have hF2 := abs_FDeriv2_le x
  have hle : FDeriv2 x ≤ 18 / 100 := by
    have := le_abs_self (FDeriv2 x); linarith
  have hdiv : FDeriv2 x / F x ≤ (18 / 100) / (99 / 100) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith

public lemma gB_xx_pos (x : ℝ) : 0 < gB_xx x := by
  linarith [gB_xx_ge x]

public lemma continuous_gB_xx : Continuous gB_xx :=
  continuous_const.sub (continuous_FDeriv2.div continuous_F fun x => ne_of_gt (F_pos x))

/-! ### Lemma 1: Exact regular level count `4N` and disjoint monotone intervals -/

lemma hasDerivAt_levelH (u : ℝ) :
    HasDerivAt levelH (Real.exp (-u) * (Real.sin u - Real.cos u)) u := by
  have h1 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-u)) u := by
    have h := (hasDerivAt_id u).fun_neg.exp.fun_neg
    refine h.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun t : ℝ => Real.sin t) (Real.cos u) u := Real.hasDerivAt_sin u
  refine (h1.fun_mul h2).congr_deriv ?_
  ring

lemma levelH_deriv_pos_on (j : ℕ) {u : ℝ}
    (hu1 : ((2 * j + 1 : ℕ) : ℝ) * Real.pi < u)
    (hu2 : u < ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) :
    0 < Real.exp (-u) * (Real.sin u - Real.cos u) := by
  refine mul_pos (Real.exp_pos _) ?_
  set t := u - ((2 * j + 1 : ℕ) : ℝ) * Real.pi
  have ht0 : 0 < t := by linarith
  have ht4 : t < Real.pi / 4 := by linarith
  have hu_eq : u = t + Real.pi + (j : ℝ) * (2 * Real.pi) := by dsimp only [t]; push_cast; ring
  have hsin : Real.sin u = -Real.sin t := by
    rw [hu_eq, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  have hcos : Real.cos u = -Real.cos t := by
    rw [hu_eq, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  rw [hsin, hcos]
  have hlt : Real.sin t < Real.cos t := by
    have hsin_lt : Real.sin t < Real.sin (Real.pi / 4) :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht4
    have hcos_gt : Real.cos (Real.pi / 4) < Real.cos t :=
      Real.strictAntiOn_cos
        ⟨le_of_lt ht0, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht4
    rw [Real.sin_pi_div_four] at hsin_lt
    rw [Real.cos_pi_div_four] at hcos_gt
    linarith
  linarith

lemma levelH_deriv_neg_on (j : ℕ) {u : ℝ}
    (hu1 : ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4 < u)
    (hu2 : u < ((2 * j + 2 : ℕ) : ℝ) * Real.pi) :
    Real.exp (-u) * (Real.sin u - Real.cos u) < 0 := by
  have hexp : 0 < Real.exp (-u) := Real.exp_pos _
  suffices h : Real.sin u - Real.cos u < 0 by nlinarith
  set t := u - ((2 * j + 1 : ℕ) : ℝ) * Real.pi
  have ht1 : Real.pi / 4 < t := by linarith
  have ht2 : t < Real.pi := by
    have h2 : ((2 * j + 2 : ℕ) : ℝ) * Real.pi = ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi := by
      push_cast; ring
    linarith
  have hu_eq : u = t + Real.pi + (j : ℝ) * (2 * Real.pi) := by dsimp only [t]; push_cast; ring
  have hsin : Real.sin u = -Real.sin t := by
    rw [hu_eq, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  have hcos : Real.cos u = -Real.cos t := by
    rw [hu_eq, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  rw [hsin, hcos]
  suffices hlt : Real.cos t < Real.sin t by linarith
  by_cases hmid : t ≤ Real.pi / 2
  · have hsin_gt : Real.sin (Real.pi / 4) < Real.sin t :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hmid⟩ ht1
    have hcos_lt : Real.cos t < Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht1
    rw [Real.sin_pi_div_four] at hsin_gt
    rw [Real.cos_pi_div_four] at hcos_lt
    linarith
  · push Not at hmid
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) ht2
    have hcos_neg : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hmid (by linarith [Real.pi_pos])
    linarith

lemma levelH_strictMonoOn_left (j : ℕ) :
    StrictMonoOn levelH (Icc (((2 * j + 1 : ℕ) : ℝ) * Real.pi)
      (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_levelH u).continuousAt).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_levelH u).deriv]
    exact levelH_deriv_pos_on j hu.1 hu.2

lemma levelH_strictAntiOn_right (j : ℕ) :
    StrictAntiOn levelH (Icc (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
      (((2 * j + 2 : ℕ) : ℝ) * Real.pi)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_levelH u).continuousAt).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_levelH u).deriv]
    exact levelH_deriv_neg_on j hu.1 hu.2

lemma levelH_peak_gt (N : ℕ) (j : ℕ) (hj : j < N) :
    2 * Real.exp (-(2 * Real.pi * N)) <
      levelH (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) := by
  have hmid_lt : ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4 <
      ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by linarith [Real.pi_pos]
  have hmid_mem : ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 ∈
      Icc (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
          (((2 * j + 2 : ℕ) : ℝ) * Real.pi) := by
    constructor <;> push_cast <;> linarith [Real.pi_pos]
  have hpeak_gt_mid : levelH (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) <
      levelH (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) :=
    levelH_strictAntiOn_right j
      ⟨le_refl _, by push_cast; linarith [Real.pi_pos]⟩ hmid_mem hmid_lt
  have hval : levelH (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) =
      Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2)) := by
    unfold levelH
    have heq : ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 =
        (Real.pi / 2 + Real.pi) + (j : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  rw [hval] at hpeak_gt_mid
  have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
  have hexp_ge : Real.exp (Real.pi / 2) * Real.exp (-(2 * Real.pi * N)) ≤
      Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [Real.pi_pos]
  have h2_lt_exp : (2 : ℝ) < Real.exp (Real.pi / 2) := by
    have h1 := Real.add_one_le_exp (Real.pi / 2)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have h2_mul : 2 * Real.exp (-(2 * Real.pi * N)) <
      Real.exp (Real.pi / 2) * Real.exp (-(2 * Real.pi * N)) :=
    mul_lt_mul_of_pos_right h2_lt_exp (Real.exp_pos _)
  linarith

lemma levelH_tail_lt (N : ℕ) {u : ℝ} (hu : ((2 * N + 1 : ℕ) : ℝ) * Real.pi ≤ u) :
    levelH u < (1 / 2 : ℝ) * Real.exp (-(2 * Real.pi * N)) := by
  have h1 : levelH u ≤ Real.exp (-u) := by
    unfold levelH
    have hsin : -Real.sin u ≤ 1 := by linarith [(abs_le.mp (Real.abs_sin_le_one u)).1]
    have hexp : 0 < Real.exp (-u) := Real.exp_pos _
    nlinarith
  have h2 : Real.exp (-u) ≤ Real.exp (-Real.pi) * Real.exp (-(2 * Real.pi * N)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast at hu
    linarith
  have h3 : Real.exp (-Real.pi) < (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 := Real.add_one_le_exp Real.pi
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have h4 : Real.exp (-Real.pi) * Real.exp (-(2 * Real.pi * N)) <
      (1 / 2 : ℝ) * Real.exp (-(2 * Real.pi * N)) :=
    mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
  linarith

lemma levelH_zero_endpoints (j : ℕ) :
    levelH (((2 * j + 1 : ℕ) : ℝ) * Real.pi) = 0 ∧
    levelH (((2 * j + 2 : ℕ) : ℝ) * Real.pi) = 0 := by
  unfold levelH
  constructor
  · rw [Real.sin_nat_mul_pi]; ring
  · rw [Real.sin_nat_mul_pi]; ring

/-- Helper: two open half-lobes `(j₁, b₁)` and `(j₂, b₂)` are disjoint unless `(j₁, b₁) = (j₂, b₂)`. -/
lemma halfLobe_unique {j1 j2 : ℕ} {b1 b2 : Bool} {u : ℝ}
    (h1 : if b1 then u ∈ Ioo (((2 * j1 + 1 : ℕ) : ℝ) * Real.pi)
                             (((2 * j1 + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
          else u ∈ Ioo (((2 * j1 + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
                       (((2 * j1 + 2 : ℕ) : ℝ) * Real.pi))
    (h2 : if b2 then u ∈ Ioo (((2 * j2 + 1 : ℕ) : ℝ) * Real.pi)
                             (((2 * j2 + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
          else u ∈ Ioo (((2 * j2 + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
                       (((2 * j2 + 2 : ℕ) : ℝ) * Real.pi)) :
    j1 = j2 ∧ b1 = b2 := by
  have hbounds : ∀ (j : ℕ) (b : Bool),
      (if b then u ∈ Ioo (((2 * j + 1 : ℕ) : ℝ) * Real.pi)
                         (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
       else u ∈ Ioo (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
                    (((2 * j + 2 : ℕ) : ℝ) * Real.pi)) →
      ((2 * j + 1 : ℕ) : ℝ) * Real.pi < u ∧ u < ((2 * j + 2 : ℕ) : ℝ) * Real.pi := by
    intro j b hb
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb
    · exact ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩
    · exact ⟨hb.1, by push_cast at hb ⊢; linarith [hb.2, Real.pi_pos]⟩
  have hb1 := hbounds j1 b1 h1
  have hb2 := hbounds j2 b2 h2
  have hlt1 : (2 * j1 + 1 : ℝ) < (2 * j2 + 2 : ℝ) := by
    have : ((2 * j1 + 1 : ℕ) : ℝ) * Real.pi < ((2 * j2 + 2 : ℕ) : ℝ) * Real.pi := lt_trans hb1.1 hb2.2
    have h := lt_of_mul_lt_mul_right this (le_of_lt Real.pi_pos)
    push_cast at h; linarith
  have hlt2 : (2 * j2 + 1 : ℝ) < (2 * j1 + 2 : ℝ) := by
    have : ((2 * j2 + 1 : ℕ) : ℝ) * Real.pi < ((2 * j1 + 2 : ℕ) : ℝ) * Real.pi := lt_trans hb2.1 hb1.2
    have h := lt_of_mul_lt_mul_right this (le_of_lt Real.pi_pos)
    push_cast at h; linarith
  have hj12 : 2 * j1 + 1 < 2 * j2 + 2 := by exact_mod_cast hlt1
  have hj21 : 2 * j2 + 1 < 2 * j1 + 2 := by exact_mod_cast hlt2
  have hj : j1 = j2 := by omega
  subst hj
  refine ⟨rfl, ?_⟩
  cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  · rfl
  · linarith [h1.1, h2.2]
  · linarith [h1.2, h2.1]
  · rfl

/-- For `c ∈ [e^{-2πN}/2, 2 e^{-2πN}]` (`N ≥ 1`), the set `{u > 1 | levelH u = c}` has
    exact cardinality `2 * N`, and `deriv levelH u ≠ 0` at every solution. -/
lemma levelH_solutions_card {N : ℕ} (_hN : 1 ≤ N) {c : ℝ}
    (hc_lo : (1 / 2 : ℝ) * Real.exp (-(2 * Real.pi * N)) ≤ c)
    (hc_hi : c ≤ 2 * Real.exp (-(2 * Real.pi * N))) :
    ({u : ℝ | 1 < u ∧ levelH u = c}).ncard = 2 * N ∧
    ∀ u, 1 < u → levelH u = c → Real.exp (-u) * (Real.sin u - Real.cos u) ≠ 0 := by
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_lo
  have huniq : ∀ (jb : Fin N × Bool),
      ∃! u : ℝ, (if jb.2 then
        u ∈ Ioo (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi)
                (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
      else
        u ∈ Ioo (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
                (((2 * jb.1.val + 2 : ℕ) : ℝ) * Real.pi)) ∧ levelH u = c := by
    intro ⟨⟨j, hj⟩, b⟩
    have hcont : Continuous levelH :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_levelH u).continuousAt
    have hpeak : c < levelH (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) :=
      lt_of_le_of_lt hc_hi (levelH_peak_gt N j hj)
    have hend := levelH_zero_endpoints j
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hab : ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4 ≤ ((2 * j + 2 : ℕ) : ℝ) * Real.pi := by
        push_cast; linarith [Real.pi_pos]
      have hivt := intermediate_value_Icc' hab hcont.continuousOn
      have hmem : c ∈ Icc (levelH (((2 * j + 2 : ℕ) : ℝ) * Real.pi))
          (levelH (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)) := by
        rw [hend.2]; exact ⟨le_of_lt hc_pos, le_of_lt hpeak⟩
      obtain ⟨u, hu_icc, hu_eq⟩ := hivt hmem
      have hu_ioo : u ∈ Ioo (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
          (((2 * j + 2 : ℕ) : ℝ) * Real.pi) := by
        refine ⟨lt_of_le_of_ne hu_icc.1 ?_, lt_of_le_of_ne hu_icc.2 ?_⟩
        · intro heq; rw [heq, hu_eq] at hpeak; exact lt_irrefl _ hpeak
        · intro heq; rw [heq, hend.2] at hu_eq; linarith
      refine ⟨u, ⟨hu_ioo, hu_eq⟩, ?_⟩
      intro v ⟨hv_ioo, hv_eq⟩
      exact (levelH_strictAntiOn_right j).injOn (Ioo_subset_Icc_self hv_ioo)
        (Ioo_subset_Icc_self hu_ioo) (hv_eq.trans hu_eq.symm)
    · simp only [↓reduceIte]
      have hab : ((2 * j + 1 : ℕ) : ℝ) * Real.pi ≤ ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4 := by
        linarith [Real.pi_pos]
      have hivt := intermediate_value_Icc hab hcont.continuousOn
      have hmem : c ∈ Icc (levelH (((2 * j + 1 : ℕ) : ℝ) * Real.pi))
          (levelH (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)) := by
        rw [hend.1]; exact ⟨le_of_lt hc_pos, le_of_lt hpeak⟩
      obtain ⟨u, hu_icc, hu_eq⟩ := hivt hmem
      have hu_ioo : u ∈ Ioo (((2 * j + 1 : ℕ) : ℝ) * Real.pi)
          (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) := by
        refine ⟨lt_of_le_of_ne hu_icc.1 ?_, lt_of_le_of_ne hu_icc.2 ?_⟩
        · intro heq; rw [← heq, hend.1] at hu_eq; linarith
        · intro heq; rw [← heq, hu_eq] at hpeak; exact lt_irrefl _ hpeak
      refine ⟨u, ⟨hu_ioo, hu_eq⟩, ?_⟩
      intro v ⟨hv_ioo, hv_eq⟩
      exact (levelH_strictMonoOn_left j).injOn (Ioo_subset_Icc_self hv_ioo)
        (Ioo_subset_Icc_self hu_ioo) (hv_eq.trans hu_eq.symm)
  have hmem_lobe : ∀ u, 1 < u → levelH u = c →
      ∃ jb : Fin N × Bool,
        (if jb.2 then
          u ∈ Ioo (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi)
                  (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
        else
          u ∈ Ioo (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
                  (((2 * jb.1.val + 2 : ℕ) : ℝ) * Real.pi)) := by
    intro u hu1 huc
    have hsin_neg : Real.sin u < 0 := by
      unfold levelH at huc
      have hexp : 0 < Real.exp (-u) := Real.exp_pos _
      nlinarith
    have hu_lt : u < ((2 * N + 1 : ℕ) : ℝ) * Real.pi := by
      by_contra hge
      push Not at hge
      have := levelH_tail_lt N hge
      linarith
    set k : ℕ := Nat.floor (u / Real.pi)
    have hup : 0 ≤ u / Real.pi := div_nonneg (by linarith) (le_of_lt Real.pi_pos)
    have hk_le : (k : ℝ) * Real.pi ≤ u := by
      have := Nat.floor_le hup
      rwa [le_div_iff₀ Real.pi_pos] at this
    have hk_lt : u < ((k + 1 : ℕ) : ℝ) * Real.pi := by
      have := Nat.lt_floor_add_one (u / Real.pi)
      rw [div_lt_iff₀ Real.pi_pos] at this
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hk_odd : k % 2 = 1 := by
      by_contra hne
      have hev : k % 2 = 0 := by omega
      obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      have hu_eq : u = (u - (m : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi) := by ring
      have ht0 : 0 ≤ u - (m : ℝ) * (2 * Real.pi) := by
        rw [hm] at hk_le; push_cast at hk_le; linarith
      have ht1 : u - (m : ℝ) * (2 * Real.pi) ≤ Real.pi := by
        rw [hm] at hk_lt; push_cast at hk_lt; linarith
      have hsin_nn : 0 ≤ Real.sin u := by
        rw [hu_eq, Real.sin_add_nat_mul_two_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht1
      linarith
    set j := k / 2
    have hk_eq : k = 2 * j + 1 := by omega
    have hj_lt : j < N := by
      by_contra hge
      push Not at hge
      have h1 : ((2 * N + 1 : ℕ) : ℝ) * Real.pi ≤ (k : ℝ) * Real.pi := by
        have hkn : (2 * N + 1 : ℕ) ≤ k := by omega
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) (le_of_lt Real.pi_pos)
      linarith
    have hu_gt_lo : ((2 * j + 1 : ℕ) : ℝ) * Real.pi < u := by
      refine lt_of_le_of_ne (by simpa [hk_eq] using hk_le) ?_
      intro heq
      rw [← heq, (levelH_zero_endpoints j).1] at huc
      linarith
    have hu_lt_hi : u < ((2 * j + 2 : ℕ) : ℝ) * Real.pi := by
      have : k + 1 = 2 * j + 2 := by omega
      simpa [this] using hk_lt
    have hu_ne_peak : u ≠ ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4 := by
      intro heq
      have hpeak := levelH_peak_gt N j hj_lt
      rw [← heq, huc] at hpeak
      linarith
    rcases lt_or_gt_of_ne hu_ne_peak with hlt | hgt
    · exact ⟨(⟨j, hj_lt⟩, true), by simpa using And.intro hu_gt_lo hlt⟩
    · exact ⟨(⟨j, hj_lt⟩, false), by simpa using And.intro hgt hu_lt_hi⟩
  choose sol hsol_spec hsol_uniq using huniq
  have hsol_gt_one : ∀ jb, 1 < sol jb := by
    intro ⟨⟨j, hj⟩, b⟩
    have hsp := (hsol_spec (⟨j, hj⟩, b)).1
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp
    · push_cast at hsp; nlinarith [hsp.1]
    · push_cast at hsp; nlinarith [hsp.1]
  have hrange : Set.range sol = {u : ℝ | 1 < u ∧ levelH u = c} := by
    ext u
    constructor
    · rintro ⟨jb, rfl⟩
      exact ⟨hsol_gt_one jb, (hsol_spec jb).2⟩
    · rintro ⟨hu1, huc⟩
      obtain ⟨jb, hjb⟩ := hmem_lobe u hu1 huc
      exact ⟨jb, (hsol_uniq jb u ⟨hjb, huc⟩).symm⟩
  have hinj : Function.Injective sol := by
    intro ⟨⟨j1, hj1⟩, b1⟩ ⟨⟨j2, hj2⟩, b2⟩ heq
    have h1 := (hsol_spec (⟨j1, hj1⟩, b1)).1
    have h2 := (hsol_spec (⟨j2, hj2⟩, b2)).1
    rw [heq] at h1
    obtain ⟨hj, hb⟩ := halfLobe_unique h1 h2
    subst hj; subst hb; rfl
  constructor
  · rw [← hrange, Set.ncard_range_of_injective hinj]
    simp [mul_comm]
  · intro u hu1 huc
    obtain ⟨⟨⟨j, hj⟩, b⟩, hjb⟩ := hmem_lobe u hu1 huc
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hjb
    · exact ne_of_lt (levelH_deriv_neg_on j hjb.1 hjb.2)
    · exact ne_of_gt (levelH_deriv_pos_on j hjb.1 hjb.2)

/-- `cscSq` maps `(0, π)` bijectively onto `(1, ∞)`. -/
lemma cscSq_bijOn_left :
    Set.BijOn cscSq (Ioo 0 Real.pi) (Ioi 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hsin_pos : 0 < Real.sin (x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
    have hsin_lt : Real.sin (x / 2) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, hx.1], by linarith [hx.2]⟩
        ⟨by linarith [Real.pi_pos], le_refl _⟩ (by linarith [hx.2])
    change 1 < 1 / (Real.sin (x / 2)) ^ 2
    rw [one_lt_div (by positivity)]
    nlinarith
  · intro x hx y hy heq
    have hsx : 0 < Real.sin (x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
    have hsy : 0 < Real.sin (y / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2, Real.pi_pos])
    have hsq : Real.sin (x / 2) ^ 2 = Real.sin (y / 2) ^ 2 := by
      unfold cscSq at heq
      have hx2 : Real.sin (x / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsx)
      have hy2 : Real.sin (y / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsy)
      field_simp at heq
      linarith
    have hsin_eq : Real.sin (x / 2) = Real.sin (y / 2) := by nlinarith
    have hhalf := Real.strictMonoOn_sin.injOn
      ⟨by linarith [Real.pi_pos, hx.1], by linarith [hx.2]⟩
      ⟨by linarith [Real.pi_pos, hy.1], by linarith [hy.2]⟩ hsin_eq
    linarith
  · intro u hu
    rw [mem_Ioi] at hu
    set s := (Real.sqrt u)⁻¹
    have hsq_gt1 : 1 < Real.sqrt u := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have hs_pos : 0 < s := by positivity
    have hs_lt : s < 1 := by
      rw [inv_lt_one_iff₀]; right; exact hsq_gt1
    set x := 2 * Real.arcsin s
    have hx_pos : 0 < x := by
      have : 0 < Real.arcsin s := Real.arcsin_pos.mpr hs_pos
      linarith
    have hx_lt : x < Real.pi := by
      have : Real.arcsin s < Real.pi / 2 := by
        rw [← Real.arcsin_one]
        exact Real.arcsin_lt_arcsin (by linarith) hs_lt (le_refl 1)
      linarith
    refine ⟨x, ⟨hx_pos, hx_lt⟩, ?_⟩
    unfold cscSq
    have hhalf : x / 2 = Real.arcsin s := by ring
    rw [hhalf, Real.sin_arcsin (by linarith) (le_of_lt hs_lt)]
    have : s ^ 2 = u⁻¹ := by
      dsimp [s]; rw [inv_pow, Real.sq_sqrt (by linarith)]
    rw [this, one_div, inv_inv]

/-- `cscSq` maps `(π, 2π)` bijectively onto `(1, ∞)`. -/
lemma cscSq_bijOn_right :
    Set.BijOn cscSq (Ioo Real.pi (2 * Real.pi)) (Ioi 1) := by
  have hsymm : ∀ x, cscSq (2 * Real.pi - x) = cscSq x := by
    intro x; unfold cscSq
    have h : (2 * Real.pi - x) / 2 = Real.pi - x / 2 := by ring
    rw [h, Real.sin_pi_sub]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [← hsymm x]
    exact cscSq_bijOn_left.mapsTo ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro x hx y hy heq
    rw [← hsymm x, ← hsymm y] at heq
    have := cscSq_bijOn_left.injOn
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ heq
    linarith
  · intro u hu
    obtain ⟨t, ht, htu⟩ := cscSq_bijOn_left.surjOn hu
    refine ⟨2 * Real.pi - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rwa [hsymm]

lemma cscSqDeriv1_ne_zero_of_Ioo {x : ℝ}
    (hx : x ∈ Ioo 0 Real.pi ∨ x ∈ Ioo Real.pi (2 * Real.pi)) :
    cscSqDeriv1 x ≠ 0 := by
  unfold cscSqDeriv1
  rcases hx with ⟨h0, h1⟩ | ⟨h1, h2⟩
  · have hsin : Real.sin (x / 2) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hcos : Real.cos (x / 2) ≠ 0 :=
      ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
    exact div_ne_zero (neg_ne_zero.mpr hcos) (pow_ne_zero 3 hsin)
  · have hsin : Real.sin (x / 2) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith))
    have hcos : Real.cos (x / 2) ≠ 0 :=
      ne_of_lt (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos]))
    exact div_ne_zero (neg_ne_zero.mpr hcos) (pow_ne_zero 3 hsin)

/-- **Lemma 1** of *Zero Sets of Dolbeault Eigensections*:
    For every `N ≥ 1` and `1 + e^{-2πN}/200 ≤ a ≤ 1 + e^{-2πN}/50`, the level set
    `{x ∈ [0, 2π) | F x = a}` has exact cardinality `4 * N`, and `F'(x) ≠ 0` at every point. -/
public theorem lemma1_regular_levels {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    (ha_lo : 1 + Real.exp (-(2 * Real.pi * N)) / 200 ≤ a)
    (ha_hi : a ≤ 1 + Real.exp (-(2 * Real.pi * N)) / 50) :
    ({x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ F x = a}).ncard = 4 * N ∧
    ∀ x, x ∈ Ico 0 (2 * Real.pi) → F x = a → FDeriv1 x ≠ 0 := by
  set c := 100 * (a - 1)
  have hc_lo : (1 / 2 : ℝ) * Real.exp (-(2 * Real.pi * N)) ≤ c := by linarith
  have hc_hi : c ≤ 2 * Real.exp (-(2 * Real.pi * N)) := by linarith
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_lo
  have ha_gt : 1 < a := by linarith
  obtain ⟨hcard_u, hreg_u⟩ := levelH_solutions_card hN hc_lo hc_hi
  set U := {u : ℝ | 1 < u ∧ levelH u = c}
  set S_L := {x : ℝ | x ∈ Ioo 0 Real.pi ∧ F x = a}
  set S_R := {x : ℝ | x ∈ Ioo Real.pi (2 * Real.pi) ∧ F x = a}
  set S := {x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ F x = a}
  have hF0 : F 0 ≠ a := by
    have : F 0 = 1 := by simp [F]
    linarith
  have hFpi : F Real.pi ≠ a := by
    have hsin_ne : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
    have hcsq_pi : cscSq Real.pi = 1 := by unfold cscSq; rw [Real.sin_pi_div_two]; norm_num
    have hsin1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hle1 : F Real.pi < 1 := by
      simp only [F, hsin_ne, ↓reduceIte, hcsq_pi]
      have hexp : 0 < Real.exp (-1) := Real.exp_pos _
      nlinarith
    linarith
  have hS_eq : S = S_L ∪ S_R := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hx2⟩, hFx⟩
      have hx_ne0 : x ≠ 0 := fun h => hF0 (h ▸ hFx)
      have hx_nepi : x ≠ Real.pi := fun h => hFpi (h ▸ hFx)
      rcases lt_or_gt_of_ne hx_nepi with hlt | hgt
      · left; exact ⟨⟨lt_of_le_of_ne hx0 (Ne.symm hx_ne0), hlt⟩, hFx⟩
      · right; exact ⟨⟨hgt, hx2⟩, hFx⟩
    · rintro (⟨⟨h0, h1⟩, hFx⟩ | ⟨⟨h1, h2⟩, hFx⟩)
      · exact ⟨⟨le_of_lt h0, by linarith [Real.pi_pos]⟩, hFx⟩
      · exact ⟨⟨by linarith [Real.pi_pos], h2⟩, hFx⟩
  have hdisj : Disjoint S_L S_R := by
    rw [Set.disjoint_left]
    intro x hL hR
    linarith [hL.1.2, hR.1.1]
  have hiff : ∀ x, Real.sin (x / 2) ≠ 0 → (F x = a ↔ levelH (cscSq x) = c) := by
    intro x hx
    simp only [F, hx, ↓reduceIte, levelH, c]
    constructor <;> intro h <;> linarith
  have hbij_L : Set.BijOn cscSq S_L U := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨hx, hFx⟩
      have hs : Real.sin (x / 2) ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos]))
      exact ⟨cscSq_bijOn_left.mapsTo hx, (hiff x hs).mp hFx⟩
    · exact cscSq_bijOn_left.injOn.mono (fun x hx => hx.1)
    · rintro u ⟨hu1, huc⟩
      obtain ⟨x, hx, rfl⟩ := cscSq_bijOn_left.surjOn hu1
      have hs : Real.sin (x / 2) ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos]))
      exact ⟨x, ⟨hx, (hiff x hs).mpr huc⟩, rfl⟩
  have hbij_R : Set.BijOn cscSq S_R U := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨hx, hFx⟩
      have hs : Real.sin (x / 2) ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2]))
      exact ⟨cscSq_bijOn_right.mapsTo hx, (hiff x hs).mp hFx⟩
    · exact cscSq_bijOn_right.injOn.mono (fun x hx => hx.1)
    · rintro u ⟨hu1, huc⟩
      obtain ⟨x, hx, rfl⟩ := cscSq_bijOn_right.surjOn hu1
      have hs : Real.sin (x / 2) ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2]))
      exact ⟨x, ⟨hx, (hiff x hs).mpr huc⟩, rfl⟩
  have hU_fin : U.Finite := by
    by_contra hinf
    have := Set.Infinite.ncard hinf
    omega
  have hL_fin : S_L.Finite := by
    rw [← hbij_L.image_eq] at hU_fin
    exact Set.Finite.of_finite_image hU_fin hbij_L.injOn
  have hR_fin : S_R.Finite := by
    rw [← hbij_R.image_eq] at hU_fin
    exact Set.Finite.of_finite_image hU_fin hbij_R.injOn
  have hcard_L : S_L.ncard = 2 * N := by
    rw [← hcard_u]
    exact Set.ncard_congr (fun x _ => cscSq x) (fun x hx => hbij_L.mapsTo hx)
      (fun x y hx hy h => hbij_L.injOn hx hy h)
      (fun u hu => by obtain ⟨x, hx, rfl⟩ := hbij_L.surjOn hu; exact ⟨x, hx, rfl⟩)
  have hcard_R : S_R.ncard = 2 * N := by
    rw [← hcard_u]
    exact Set.ncard_congr (fun x _ => cscSq x) (fun x hx => hbij_R.mapsTo hx)
      (fun x y hx hy h => hbij_R.injOn hx hy h)
      (fun u hu => by obtain ⟨x, hx, rfl⟩ := hbij_R.surjOn hu; exact ⟨x, hx, rfl⟩)
  constructor
  · rw [hS_eq, Set.ncard_union_eq hdisj hL_fin hR_fin, hcard_L, hcard_R]
    omega
  · intro x hx hFx
    have hx_mem : x ∈ S := ⟨hx, hFx⟩
    rw [hS_eq] at hx_mem
    have hx_ioo : x ∈ Ioo 0 Real.pi ∨ x ∈ Ioo Real.pi (2 * Real.pi) :=
      hx_mem.imp (fun h => h.1) (fun h => h.1)
    have hs : Real.sin (x / 2) ≠ 0 := by
      rcases hx_ioo with ⟨h0, h1⟩ | ⟨h1, h2⟩
      · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith))
    have hu_mem : cscSq x ∈ U := by
      rcases hx_mem with hL | hR
      · exact hbij_L.mapsTo hL
      · exact hbij_R.mapsTo hR
    have hdh := hreg_u (cscSq x) hu_mem.1 hu_mem.2
    have hdc := cscSqDeriv1_ne_zero_of_Ioo hx_ioo
    simp only [FDeriv1, hs, ↓reduceIte]
    have : (1 / 100 : ℝ) ≠ 0 := by norm_num
    have hprod : (1 / 100 : ℝ) * (Real.exp (-cscSq x) *
        (Real.sin (cscSq x) - Real.cos (cscSq x))) * cscSqDeriv1 x ≠ 0 :=
      mul_ne_zero (mul_ne_zero this hdh) hdc
    convert hprod using 1
    ring

/-! ### Auxiliary: the `4N` pairwise disjoint monotone intervals for Section 5 -/

/-- For each `N ≥ 1`, there exist `4N` pairwise disjoint intervals `(a_i, b_i) ⊂ (0, 2π)` on each
    of which `F` is strictly monotone (either increasing or decreasing) and sweeps out the full
    window `[1 + e^{-2πN}/200, 1 + e^{-2πN}/50]`. -/
public theorem exists_4N_monotone_intervals {N : ℕ} (_hN : 1 ≤ N) :
    ∃ (I : Fin (4 * N) → ℝ × ℝ),
      (∀ i, 0 < (I i).1 ∧ (I i).1 < (I i).2 ∧ (I i).2 < 2 * Real.pi) ∧
      Pairwise (fun i j => Disjoint (Ioo (I i).1 (I i).2) (Ioo (I j).1 (I j).2)) ∧
      (∀ i,
        (StrictMonoOn F (Icc (I i).1 (I i).2) ∧
          F (I i).1 = 1 + Real.exp (-(2 * Real.pi * N)) / 200 ∧
          F (I i).2 = 1 + Real.exp (-(2 * Real.pi * N)) / 50) ∨
        (StrictAntiOn F (Icc (I i).1 (I i).2) ∧
          F (I i).1 = 1 + Real.exp (-(2 * Real.pi * N)) / 50 ∧
          F (I i).2 = 1 + Real.exp (-(2 * Real.pi * N)) / 200)) := by
  set lo := (1 / 2 : ℝ) * Real.exp (-(2 * Real.pi * N))
  set hi := 2 * Real.exp (-(2 * Real.pi * N))
  have hlo_pos : 0 < lo := by positivity
  have hlo_lt_hi : lo < hi := by dsimp [lo, hi]; linarith [Real.exp_pos (-(2 * Real.pi * N))]
  have hu_int : ∀ (jb : Fin N × Bool),
      ∃ p : ℝ × ℝ,
        1 < p.1 ∧ p.1 < p.2 ∧
        (if jb.2 then
          p.1 ∈ Ioo (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi)
                    (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) ∧
          p.2 ∈ Ioo (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi)
                    (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) ∧
          StrictMonoOn levelH (Icc p.1 p.2) ∧ levelH p.1 = lo ∧ levelH p.2 = hi
        else
          p.1 ∈ Ioo (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
                    (((2 * jb.1.val + 2 : ℕ) : ℝ) * Real.pi) ∧
          p.2 ∈ Ioo (((2 * jb.1.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
                    (((2 * jb.1.val + 2 : ℕ) : ℝ) * Real.pi) ∧
          StrictAntiOn levelH (Icc p.1 p.2) ∧ levelH p.1 = hi ∧ levelH p.2 = lo) := by
    intro ⟨⟨j, hj⟩, b⟩
    have hcont : Continuous levelH :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_levelH u).continuousAt
    have hpeak : hi < levelH (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) :=
      levelH_peak_gt N j hj
    have hend := levelH_zero_endpoints j
    have hgt1 : 1 < ((2 * j + 1 : ℕ) : ℝ) * Real.pi := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      push_cast; nlinarith
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hab : ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4 ≤ ((2 * j + 2 : ℕ) : ℝ) * Real.pi := by
        push_cast; linarith [Real.pi_pos]
      have hivt := intermediate_value_Icc' hab hcont.continuousOn
      obtain ⟨u1, hu1_icc, hu1_eq⟩ := hivt (show hi ∈ Icc _ _ by rw [hend.2]; exact ⟨by linarith, le_of_lt hpeak⟩)
      obtain ⟨u2, hu2_icc, hu2_eq⟩ := hivt (show lo ∈ Icc _ _ by rw [hend.2]; exact ⟨le_of_lt hlo_pos, by linarith⟩)
      have hu1_ioo : u1 ∈ Ioo (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) (((2 * j + 2 : ℕ) : ℝ) * Real.pi) := by
        refine ⟨lt_of_le_of_ne hu1_icc.1 ?_, lt_of_le_of_ne hu1_icc.2 ?_⟩
        · intro h; rw [h, hu1_eq] at hpeak; exact lt_irrefl _ hpeak
        · intro h; rw [h, hend.2] at hu1_eq; linarith
      have hu2_ioo : u2 ∈ Ioo (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) (((2 * j + 2 : ℕ) : ℝ) * Real.pi) := by
        refine ⟨lt_of_le_of_ne hu2_icc.1 ?_, lt_of_le_of_ne hu2_icc.2 ?_⟩
        · intro h; rw [h, hu2_eq] at hpeak; linarith
        · intro h; rw [h, hend.2] at hu2_eq; linarith
      have hu12 : u1 < u2 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith
        · have := levelH_strictAntiOn_right j hu2_icc hu1_icc hlt; linarith
      refine ⟨(u1, u2), by linarith [hu1_ioo.1, Real.pi_pos], hu12, hu1_ioo, hu2_ioo, ?_, hu1_eq, hu2_eq⟩
      exact (levelH_strictAntiOn_right j).mono (Icc_subset_Icc hu1_icc.1 hu2_icc.2)
    · simp only [↓reduceIte]
      have hab : ((2 * j + 1 : ℕ) : ℝ) * Real.pi ≤ ((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4 := by
        linarith [Real.pi_pos]
      have hivt := intermediate_value_Icc hab hcont.continuousOn
      obtain ⟨u1, hu1_icc, hu1_eq⟩ := hivt (show lo ∈ Icc _ _ by rw [hend.1]; exact ⟨le_of_lt hlo_pos, by linarith⟩)
      obtain ⟨u2, hu2_icc, hu2_eq⟩ := hivt (show hi ∈ Icc _ _ by rw [hend.1]; exact ⟨by linarith, le_of_lt hpeak⟩)
      have hu1_ioo : u1 ∈ Ioo (((2 * j + 1 : ℕ) : ℝ) * Real.pi) (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) := by
        refine ⟨lt_of_le_of_ne hu1_icc.1 ?_, lt_of_le_of_ne hu1_icc.2 ?_⟩
        · intro h; rw [← h, hend.1] at hu1_eq; linarith
        · intro h; rw [← h, hu1_eq] at hpeak; linarith
      have hu2_ioo : u2 ∈ Ioo (((2 * j + 1 : ℕ) : ℝ) * Real.pi) (((2 * j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4) := by
        refine ⟨lt_of_le_of_ne hu2_icc.1 ?_, lt_of_le_of_ne hu2_icc.2 ?_⟩
        · intro h; rw [← h, hend.1] at hu2_eq; linarith
        · intro h; rw [← h, hu2_eq] at hpeak; exact lt_irrefl _ hpeak
      have hu12 : u1 < u2 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith
        · have := levelH_strictMonoOn_left j hu2_icc hu1_icc hlt; linarith
      refine ⟨(u1, u2), by linarith [hu1_ioo.1], hu12, hu1_ioo, hu2_ioo, ?_, hu1_eq, hu2_eq⟩
      exact (levelH_strictMonoOn_left j).mono (Icc_subset_Icc hu1_icc.1 hu2_icc.2)
  choose U hU_gt1 hU_lt hU_spec using hu_int
  let invL : ℝ → ℝ := fun u => 2 * Real.arcsin (Real.sqrt u)⁻¹
  let invR : ℝ → ℝ := fun u => 2 * Real.pi - 2 * Real.arcsin (Real.sqrt u)⁻¹
  have hinvL_mem : ∀ {u}, 1 < u → invL u ∈ Ioo 0 Real.pi := by
    intro u hu
    have hsq_gt1 : 1 < Real.sqrt u := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have hs_pos : 0 < (Real.sqrt u)⁻¹ := by positivity
    have hs_lt : (Real.sqrt u)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; exact hsq_gt1
    refine ⟨by have := Real.arcsin_pos.mpr hs_pos; dsimp [invL]; linarith, ?_⟩
    have : Real.arcsin (Real.sqrt u)⁻¹ < Real.pi / 2 := by
      rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hs_lt (le_refl 1)
    dsimp [invL]; linarith
  have hinvL_anti : StrictAntiOn invL (Ioi 1) := by
    intro u hu v hv huv
    have hu1 : 1 < u := mem_Ioi.mp hu
    have hv1 : 1 < v := mem_Ioi.mp hv
    have hsq_u : 1 < Real.sqrt u := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have hsq_v : 0 < Real.sqrt v := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt u < Real.sqrt v := Real.sqrt_lt_sqrt (by linarith) huv
    have hinv : (Real.sqrt v)⁻¹ < (Real.sqrt u)⁻¹ := inv_strictAnti₀ (by linarith) hsq
    have hle1 : (Real.sqrt u)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact le_of_lt hsq_u
    have hge : (-1 : ℝ) ≤ (Real.sqrt v)⁻¹ := by
      have : 0 ≤ (Real.sqrt v)⁻¹ := by positivity
      linarith
    have harc := Real.arcsin_lt_arcsin hge hinv hle1
    dsimp [invL]; linarith
  have hinvR_mono : StrictMonoOn invR (Ioi 1) := by
    intro u hu v hv huv
    have := hinvL_anti hu hv huv
    dsimp [invR, invL] at *; linarith
  have hcsc_invL : ∀ {u}, 1 < u → cscSq (invL u) = u := by
    intro u hu
    have hsq_gt1 : 1 < Real.sqrt u := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have hs_pos : 0 < (Real.sqrt u)⁻¹ := by positivity
    have hs_le : (Real.sqrt u)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact le_of_lt hsq_gt1
    unfold cscSq invL
    rw [show 2 * Real.arcsin (Real.sqrt u)⁻¹ / 2 = Real.arcsin (Real.sqrt u)⁻¹ by ring,
      Real.sin_arcsin (by linarith) hs_le, inv_pow, Real.sq_sqrt (by linarith), one_div, inv_inv]
  have hcsc_invR : ∀ {u}, 1 < u → cscSq (invR u) = u := by
    intro u hu
    have : cscSq (invR u) = cscSq (invL u) := by
      unfold cscSq invR invL
      rw [show (2 * Real.pi - 2 * Real.arcsin (Real.sqrt u)⁻¹) / 2 =
        Real.pi - Real.arcsin (Real.sqrt u)⁻¹ by ring, Real.sin_pi_sub,
        show 2 * Real.arcsin (Real.sqrt u)⁻¹ / 2 = Real.arcsin (Real.sqrt u)⁻¹ by ring]
    rw [this, hcsc_invL hu]
  have hcsc_anti_L : StrictAntiOn cscSq (Ioo 0 Real.pi) := by
    intro x hx y hy hxy
    have hsin : Real.sin (x / 2) < Real.sin (y / 2) :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, hx.1], by linarith [hx.2]⟩
        ⟨by linarith [Real.pi_pos, hy.1], by linarith [hy.2]⟩ (by linarith)
    have hsx : 0 < Real.sin (x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
    unfold cscSq
    rw [one_div, one_div]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)
  have hcsc_mono_R : StrictMonoOn cscSq (Ioo Real.pi (2 * Real.pi)) := by
    intro x hx y hy hxy
    have hsymm : ∀ t, cscSq t = cscSq (2 * Real.pi - t) := by
      intro t; unfold cscSq
      rw [show (2 * Real.pi - t) / 2 = Real.pi - t / 2 by ring, Real.sin_pi_sub]
    rw [hsymm x, hsymm y]
    exact hcsc_anti_L ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hF_eq : ∀ x, Real.sin (x / 2) ≠ 0 → F x = 1 + (1 / 100 : ℝ) * levelH (cscSq x) := by
    intro x hx; simp [F, hx, levelH]; ring
  let eqv : Fin (4 * N) ≃ Bool × (Fin N × Bool) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)).symm
  let mkInt : Bool × (Fin N × Bool) → ℝ × ℝ := fun ⟨side, jb⟩ =>
    if side then (invL (U jb).2, invL (U jb).1)
    else (invR (U jb).1, invR (U jb).2)
  refine ⟨fun i => mkInt (eqv i), ?_, ?_, ?_⟩
  · intro i
    rcases heq : eqv i with ⟨side, jb⟩
    dsimp only
    rw [heq]
    have h1 := hU_gt1 jb
    have h12 := hU_lt jb
    have h2 : 1 < (U jb).2 := lt_trans h1 h12
    cases side <;> simp only [mkInt, Bool.false_eq_true, ↓reduceIte]
    · have hm1 := hinvL_mem h1
      have hm2 := hinvL_mem h2
      refine ⟨by dsimp [invR, invL] at *; linarith [hm1.2, Real.pi_pos],
        hinvR_mono h1 h2 h12, by dsimp [invR, invL] at *; linarith [hm2.1]⟩
    · have hm1 := hinvL_mem h1
      have hm2 := hinvL_mem h2
      refine ⟨hm2.1, hinvL_anti h1 h2 h12, by linarith [hm1.2, Real.pi_pos]⟩
  · intro i1 i2 hne
    have hne' : eqv i1 ≠ eqv i2 := fun h => hne (eqv.injective h)
    have hU_disj : ∀ {jb1 jb2 : Fin N × Bool}, jb1 ≠ jb2 →
        Disjoint (Ioo (U jb1).1 (U jb1).2) (Ioo (U jb2).1 (U jb2).2) := by
      intro ⟨⟨j1, hj1⟩, b1⟩ ⟨⟨j2, hj2⟩, b2⟩ hjb
      rw [Set.disjoint_left]
      intro u hu1 hu2
      have hsub : ∀ (j : Fin N) (b : Bool) (u : ℝ), u ∈ Ioo (U (j, b)).1 (U (j, b)).2 →
          (if b then u ∈ Ioo (((2 * j.val + 1 : ℕ) : ℝ) * Real.pi)
                             (((2 * j.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
           else u ∈ Ioo (((2 * j.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 4)
                        (((2 * j.val + 2 : ℕ) : ℝ) * Real.pi)) := by
        intro j b u hu
        have hs := hU_spec (j, b)
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        · exact ⟨lt_trans hs.1.1 hu.1, lt_trans hu.2 hs.2.1.2⟩
        · exact ⟨lt_trans hs.1.1 hu.1, lt_trans hu.2 hs.2.1.2⟩
      obtain ⟨hj, hb⟩ := halfLobe_unique (hsub ⟨j1, hj1⟩ b1 u hu1) (hsub ⟨j2, hj2⟩ b2 u hu2)
      subst hj; subst hb
      exact hjb rfl
    rcases heq1 : eqv i1 with ⟨s1, jb1⟩
    rcases heq2 : eqv i2 with ⟨s2, jb2⟩
    rw [heq1, heq2] at hne'
    dsimp only
    rw [heq1, heq2]
    rw [Set.disjoint_left]
    intro x hx1 hx2
    cases s1 <;> cases s2 <;> simp only [mkInt, Bool.false_eq_true, ↓reduceIte] at hx1 hx2
    · have hjb : jb1 ≠ jb2 := fun h => hne' (by simp [h])
      have h1a := hU_gt1 jb1; have h1b := lt_trans h1a (hU_lt jb1)
      have h2a := hU_gt1 jb2; have h2b := lt_trans h2a (hU_lt jb2)
      have hx_R : x ∈ Ioo Real.pi (2 * Real.pi) :=
        ⟨by have := (hinvL_mem h1a).2; dsimp [invR, invL] at hx1 ⊢; linarith [hx1.1],
         by have := (hinvL_mem h1b).1; dsimp [invR, invL] at hx1 ⊢; linarith [hx1.2]⟩
      have hu1 : cscSq x ∈ Ioo (U jb1).1 (U jb1).2 := by
        rw [← hcsc_invR h1a, ← hcsc_invR h1b]
        have hm1 : invR (U jb1).1 ∈ Ioo Real.pi (2 * Real.pi) := by
          have := hinvL_mem h1a; dsimp [invR, invL]; constructor <;> linarith [this.1, this.2]
        have hm2 : invR (U jb1).2 ∈ Ioo Real.pi (2 * Real.pi) := by
          have := hinvL_mem h1b; dsimp [invR, invL]; constructor <;> linarith [this.1, this.2]
        exact ⟨hcsc_mono_R hm1 hx_R hx1.1, hcsc_mono_R hx_R hm2 hx1.2⟩
      have hu2 : cscSq x ∈ Ioo (U jb2).1 (U jb2).2 := by
        rw [← hcsc_invR h2a, ← hcsc_invR h2b]
        have hm1 : invR (U jb2).1 ∈ Ioo Real.pi (2 * Real.pi) := by
          have := hinvL_mem h2a; dsimp [invR, invL]; constructor <;> linarith [this.1, this.2]
        have hm2 : invR (U jb2).2 ∈ Ioo Real.pi (2 * Real.pi) := by
          have := hinvL_mem h2b; dsimp [invR, invL]; constructor <;> linarith [this.1, this.2]
        exact ⟨hcsc_mono_R hm1 hx_R hx2.1, hcsc_mono_R hx_R hm2 hx2.2⟩
      exact (Set.disjoint_left.mp (hU_disj hjb)) hu1 hu2
    · have hm1 := (hinvL_mem (hU_gt1 jb1)).2
      have hm2 := (hinvL_mem (hU_gt1 jb2)).2
      dsimp [invR, invL] at hx1 hx2
      linarith [hx1.1, hx2.2]
    · have hm1 := (hinvL_mem (hU_gt1 jb1)).2
      have hm2 := (hinvL_mem (hU_gt1 jb2)).2
      dsimp [invR, invL] at hx1 hx2
      linarith [hx1.2, hx2.1]
    · have hjb : jb1 ≠ jb2 := fun h => hne' (by simp [h])
      have h1a := hU_gt1 jb1; have h1b := lt_trans h1a (hU_lt jb1)
      have h2a := hU_gt1 jb2; have h2b := lt_trans h2a (hU_lt jb2)
      have hx_L : x ∈ Ioo 0 Real.pi :=
        ⟨lt_trans (hinvL_mem h1b).1 hx1.1, lt_trans hx1.2 (hinvL_mem h1a).2⟩
      have hu1 : cscSq x ∈ Ioo (U jb1).1 (U jb1).2 := by
        rw [← hcsc_invL h1a, ← hcsc_invL h1b]
        exact ⟨hcsc_anti_L hx_L (hinvL_mem h1a) hx1.2, hcsc_anti_L (hinvL_mem h1b) hx_L hx1.1⟩
      have hu2 : cscSq x ∈ Ioo (U jb2).1 (U jb2).2 := by
        rw [← hcsc_invL h2a, ← hcsc_invL h2b]
        exact ⟨hcsc_anti_L hx_L (hinvL_mem h2a) hx2.2, hcsc_anti_L (hinvL_mem h2b) hx_L hx2.1⟩
      exact (Set.disjoint_left.mp (hU_disj hjb)) hu1 hu2
  · intro i
    rcases heq : eqv i with ⟨side, ⟨j, b⟩⟩
    dsimp only
    rw [heq]
    have h1 := hU_gt1 (j, b)
    have h12 := hU_lt (j, b)
    have h2 : 1 < (U (j, b)).2 := lt_trans h1 h12
    have hsp := hU_spec (j, b)
    have hlo_eq : 1 + (1 / 100 : ℝ) * lo = 1 + Real.exp (-(2 * Real.pi * N)) / 200 := by
      dsimp [lo]; ring
    have hhi_eq : 1 + (1 / 100 : ℝ) * hi = 1 + Real.exp (-(2 * Real.pi * N)) / 50 := by
      dsimp [hi]; ring
    cases side <;> simp only [mkInt, Bool.false_eq_true, ↓reduceIte]
    · have hm1 : invR (U (j, b)).1 ∈ Ioo Real.pi (2 * Real.pi) := by
        have := hinvL_mem h1; dsimp [invR, invL]; constructor <;> linarith [this.1, this.2]
      have hm2 : invR (U (j, b)).2 ∈ Ioo Real.pi (2 * Real.pi) := by
        have := hinvL_mem h2; dsimp [invR, invL]; constructor <;> linarith [this.1, this.2]
      have hsub_R : Icc (invR (U (j, b)).1) (invR (U (j, b)).2) ⊆ Ioo Real.pi (2 * Real.pi) :=
        fun x hx => ⟨lt_of_lt_of_le hm1.1 hx.1, lt_of_le_of_lt hx.2 hm2.2⟩
      have hsin_ne : ∀ x ∈ Icc (invR (U (j, b)).1) (invR (U (j, b)).2), Real.sin (x / 2) ≠ 0 := by
        intro x hx; have := hsub_R hx
        exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [this.1, Real.pi_pos]) (by linarith [this.2]))
      have hcsc_maps : ∀ x ∈ Icc (invR (U (j, b)).1) (invR (U (j, b)).2),
          cscSq x ∈ Icc (U (j, b)).1 (U (j, b)).2 := by
        intro x hx
        rw [← hcsc_invR h1, ← hcsc_invR h2]
        exact ⟨(hcsc_mono_R.monotoneOn) hm1 (hsub_R hx) hx.1,
               (hcsc_mono_R.monotoneOn) (hsub_R hx) hm2 hx.2⟩
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      · right
        refine ⟨?_, ?_, ?_⟩
        · intro x hx y hy hxy
          rw [hF_eq x (hsin_ne x hx), hF_eq y (hsin_ne y hy)]
          have hc := hcsc_mono_R (hsub_R hx) (hsub_R hy) hxy
          have hh := hsp.2.2.1 (hcsc_maps x hx) (hcsc_maps y hy) hc
          linarith
        · rw [hF_eq _ (hsin_ne _ ⟨le_refl _, le_of_lt (hinvR_mono h1 h2 h12)⟩), hcsc_invR h1, hsp.2.2.2.1, hhi_eq]
        · rw [hF_eq _ (hsin_ne _ ⟨le_of_lt (hinvR_mono h1 h2 h12), le_refl _⟩), hcsc_invR h2, hsp.2.2.2.2, hlo_eq]
      · left
        refine ⟨?_, ?_, ?_⟩
        · intro x hx y hy hxy
          rw [hF_eq x (hsin_ne x hx), hF_eq y (hsin_ne y hy)]
          have hc := hcsc_mono_R (hsub_R hx) (hsub_R hy) hxy
          have hh := hsp.2.2.1 (hcsc_maps x hx) (hcsc_maps y hy) hc
          linarith
        · rw [hF_eq _ (hsin_ne _ ⟨le_refl _, le_of_lt (hinvR_mono h1 h2 h12)⟩), hcsc_invR h1, hsp.2.2.2.1, hlo_eq]
        · rw [hF_eq _ (hsin_ne _ ⟨le_of_lt (hinvR_mono h1 h2 h12), le_refl _⟩), hcsc_invR h2, hsp.2.2.2.2, hhi_eq]
    · have hm1 := hinvL_mem h1
      have hm2 := hinvL_mem h2
      have hsub_L : Icc (invL (U (j, b)).2) (invL (U (j, b)).1) ⊆ Ioo 0 Real.pi :=
        fun x hx => ⟨lt_of_lt_of_le hm2.1 hx.1, lt_of_le_of_lt hx.2 hm1.2⟩
      have hsin_ne : ∀ x ∈ Icc (invL (U (j, b)).2) (invL (U (j, b)).1), Real.sin (x / 2) ≠ 0 := by
        intro x hx; have := hsub_L hx
        exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [this.1]) (by linarith [this.2, Real.pi_pos]))
      have hcsc_maps : ∀ x ∈ Icc (invL (U (j, b)).2) (invL (U (j, b)).1),
          cscSq x ∈ Icc (U (j, b)).1 (U (j, b)).2 := by
        intro x hx
        rw [← hcsc_invL h1, ← hcsc_invL h2]
        exact ⟨(hcsc_anti_L.antitoneOn) (hsub_L hx) hm1 hx.2,
               (hcsc_anti_L.antitoneOn) hm2 (hsub_L hx) hx.1⟩
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      · left
        refine ⟨?_, ?_, ?_⟩
        · intro x hx y hy hxy
          rw [hF_eq x (hsin_ne x hx), hF_eq y (hsin_ne y hy)]
          have hc := hcsc_anti_L (hsub_L hx) (hsub_L hy) hxy
          have hh := hsp.2.2.1 (hcsc_maps y hy) (hcsc_maps x hx) hc
          linarith
        · rw [hF_eq _ (hsin_ne _ ⟨le_refl _, le_of_lt (hinvL_anti h1 h2 h12)⟩), hcsc_invL h2, hsp.2.2.2.2, hlo_eq]
        · rw [hF_eq _ (hsin_ne _ ⟨le_of_lt (hinvL_anti h1 h2 h12), le_refl _⟩), hcsc_invL h1, hsp.2.2.2.1, hhi_eq]
      · right
        refine ⟨?_, ?_, ?_⟩
        · intro x hx y hy hxy
          rw [hF_eq x (hsin_ne x hx), hF_eq y (hsin_ne y hy)]
          have hc := hcsc_anti_L (hsub_L hx) (hsub_L hy) hxy
          have hh := hsp.2.2.1 (hcsc_maps y hy) (hcsc_maps x hx) hc
          linarith
        · rw [hF_eq _ (hsin_ne _ ⟨le_refl _, le_of_lt (hinvL_anti h1 h2 h12)⟩), hcsc_invL h2, hsp.2.2.2.2, hhi_eq]
        · rw [hF_eq _ (hsin_ne _ ⟨le_of_lt (hinvL_anti h1 h2 h12), le_refl _⟩), hcsc_invL h1, hsp.2.2.2.1, hlo_eq]

end YauEigenZero
