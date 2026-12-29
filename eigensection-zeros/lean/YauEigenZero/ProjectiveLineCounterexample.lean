module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-!
# Section 6 & Theorem 2: Positive Line Bundle `𝒪(m)` on `ℂℙ¹`

This file formalizes Section 6 and **Theorem 2** of *Zero Sets of Dolbeault Eigensections*:
* The smooth section `s` of `𝒪(m)` on `ℂℙ¹` (eq. (12)) and its homogeneity `s(α Z₀, α Z₁) = α^m s(Z₀, Z₁)`;
* Positivity of the curvature `-∂_z ∂_{\bar z} log h = m / (1 + |z|²)² > 0` for `h = (1 + |z|²)^{-m}`;
* Wirtinger derivatives `∂_z, ∂_{\bar z}`, the real Jacobian identity `det D_ℝ P = |P_z|² - |P_{\bar z}|²`,
  and the exact Dolbeault Laplacian eigenvalue identity `□_m s = 2k(k + m + 1) s` (eq. (13));
* Zero localization to the two disjoint discs `[1 : z]` (`|z| < 1/4`) and `[w : 1]` (`|w| < 1/4`);
* Exact derivative ratios `|P_{\bar z}| / |P_z| ≤ 5/12 < 1` (index `+1`) in disc 1 and
  `|Q_w| / |Q_{\bar w}| ≤ 5/6 < 1` (index `-1`) in disc 2;
* Exact zero counts `k + m` in disc 1 and `k` in disc 2 via the Banach Fixed Point Theorem
  (`ContractingWith.exists_fixedPoint`), proving `#Z(s) = 2k + m` and disproving the lower bound
  even linearly in the eigenvalue: `(2k + m) / (2k(k + m + 1)) ≤ 3 / (2k) → 0`.
-/

namespace YauEigenZero

open Real Complex Set Filter Topology

/-! ### Wirtinger calculus and real Jacobian on `ℂ` -/

/-- Real partial derivative `∂_x f(z) = d/dt|_{t=0} f(z + t)`. -/
@[expose] public noncomputable def pdx (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => f (z + (t : ℂ))) 0

/-- Real partial derivative `∂_y f(z) = d/dt|_{t=0} f(z + i t)`. -/
@[expose] public noncomputable def pdy (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => f (z + (t : ℂ) * Complex.I)) 0

/-- Holomorphic Wirtinger derivative `∂_z f = (1/2)(∂_x f - i ∂_y f)`. -/
@[expose] public noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (pdx f z - Complex.I * pdy f z)

/-- Antiholomorphic Wirtinger derivative `∂_{\bar z} f = (1/2)(∂_x f + i ∂_y f)`. -/
@[expose] public noncomputable def dzbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (pdx f z + Complex.I * pdy f z)

/-- Real Jacobian determinant `det D_ℝ f(z) = Re(f_x) Im(f_y) - Im(f_x) Re(f_y)`. -/
@[expose] public noncomputable def realJac (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (pdx f z).re * (pdy f z).im - (pdx f z).im * (pdy f z).re

/-- **Real Jacobian identity (p. 8)**: `det D_ℝ f(z) = ‖∂_z f(z)‖² - ‖∂_{\bar z} f(z)‖²`. -/
public theorem realJac_eq_norm_sq_sub (f : ℂ → ℂ) (z : ℂ) :
    realJac f z = ‖dz f z‖ ^ 2 - ‖dzbar f z‖ ^ 2 := by
  unfold realJac dz dzbar
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  set a := pdx f z
  set b := pdy f z
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    one_div, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.normSq_ofNat]
  ring

/-- The Dolbeault Laplacian `□_m u = -2 (1 + |z|²)^{m+2} ∂_z ((1 + |z|²)^{-m} ∂_{\bar z} u)`
    on `𝒪(m)` in the standard chart `[1 : z]` of `ℂℙ¹` (eq. (5)). -/
@[expose] public noncomputable def boxCP1 (m : ℕ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  -2 * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (m + 2) *
    dz (fun w => ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ)) * dzbar u w) z

/-! ### Helper Wirtinger derivative rules -/

structure HasWirtinger (f : ℂ → ℂ) (fz fzbar : ℂ) (z : ℂ) : Prop where
  hx : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (fz + fzbar) 0
  hy : HasDerivAt (fun t : ℝ => f (z + (t : ℂ) * Complex.I)) (Complex.I * (fz - fzbar)) 0

lemma HasWirtinger.dz_eq {f : ℂ → ℂ} {fz fzbar z : ℂ} (h : HasWirtinger f fz fzbar z) :
    dz f z = fz := by
  unfold dz pdx pdy
  rw [h.hx.deriv, h.hy.deriv]
  linear_combination -(1 / 2 : ℂ) * (fz - fzbar) * Complex.I_mul_I

lemma HasWirtinger.dzbar_eq {f : ℂ → ℂ} {fz fzbar z : ℂ} (h : HasWirtinger f fz fzbar z) :
    dzbar f z = fzbar := by
  unfold dzbar pdx pdy
  rw [h.hx.deriv, h.hy.deriv]
  linear_combination (1 / 2 : ℂ) * (fz - fzbar) * Complex.I_mul_I

lemma hasWirtinger_const (c z : ℂ) : HasWirtinger (fun _ => c) 0 0 z where
  hx := by simpa using hasDerivAt_const (0 : ℝ) c
  hy := by simpa using hasDerivAt_const (0 : ℝ) c

lemma hasWirtinger_id (z : ℂ) : HasWirtinger (fun w => w) 1 0 z where
  hx := by
    have h := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
    simpa using h.const_add z
  hy := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    simpa using h.const_add z

lemma hasWirtinger_conj (z : ℂ) : HasWirtinger (fun w => starRingEnd ℂ w) 0 1 z where
  hx := by
    have h := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
    have h1 := h.const_add (starRingEnd ℂ z)
    convert h1 using 1
    · ext t; simp
    · simp
  hy := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (-Complex.I)).const_add (starRingEnd ℂ z)
    convert h using 1
    · ext t; simp [mul_neg]
    · simp

lemma HasWirtinger.add {f g : ℂ → ℂ} {fz fzb gz gzb z : ℂ}
    (hf : HasWirtinger f fz fzb z) (hg : HasWirtinger g gz gzb z) :
    HasWirtinger (fun w => f w + g w) (fz + gz) (fzb + gzb) z where
  hx := (hf.hx.fun_add hg.hx).congr_deriv (by ring)
  hy := (hf.hy.fun_add hg.hy).congr_deriv (by ring)

lemma HasWirtinger.sub {f g : ℂ → ℂ} {fz fzb gz gzb z : ℂ}
    (hf : HasWirtinger f fz fzb z) (hg : HasWirtinger g gz gzb z) :
    HasWirtinger (fun w => f w - g w) (fz - gz) (fzb - gzb) z where
  hx := (hf.hx.fun_sub hg.hx).congr_deriv (by ring)
  hy := (hf.hy.fun_sub hg.hy).congr_deriv (by ring)

lemma HasWirtinger.const_mul (c : ℂ) {f : ℂ → ℂ} {fz fzb z : ℂ}
    (hf : HasWirtinger f fz fzb z) :
    HasWirtinger (fun w => c * f w) (c * fz) (c * fzb) z where
  hx := (hf.hx.const_mul c).congr_deriv (by ring)
  hy := (hf.hy.const_mul c).congr_deriv (by ring)

lemma HasWirtinger.mul {f g : ℂ → ℂ} {fz fzb gz gzb z : ℂ}
    (hf : HasWirtinger f fz fzb z) (hg : HasWirtinger g gz gzb z) :
    HasWirtinger (fun w => f w * g w) (fz * g z + f z * gz) (fzb * g z + f z * gzb) z where
  hx := by
    have h := hf.hx.fun_mul hg.hx
    simp only [Complex.ofReal_zero, add_zero] at h
    exact h.congr_deriv (by ring)
  hy := by
    have h := hf.hy.fun_mul hg.hy
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.congr_deriv (by ring)

lemma HasWirtinger.pow {f : ℂ → ℂ} {fz fzb z : ℂ}
    (hf : HasWirtinger f fz fzb z) (n : ℕ) :
    HasWirtinger (fun w => f w ^ n) (n * f z ^ (n - 1) * fz) (n * f z ^ (n - 1) * fzb) z where
  hx := by
    have h := hf.hx.fun_pow n
    simp only [Complex.ofReal_zero, add_zero] at h
    exact h.congr_deriv (by ring)
  hy := by
    have h := hf.hy.fun_pow n
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.congr_deriv (by ring)

lemma HasWirtinger.inv {f : ℂ → ℂ} {fz fzb z : ℂ}
    (hf : HasWirtinger f fz fzb z) (h0 : f z ≠ 0) :
    HasWirtinger (fun w => (f w)⁻¹) (-fz / f z ^ 2) (-fzb / f z ^ 2) z where
  hx := by
    have h := hf.hx.fun_inv (by simpa using h0)
    simp only [Complex.ofReal_zero, add_zero] at h
    exact h.congr_deriv (by ring)
  hy := by
    have h := hf.hy.fun_inv (by simpa using h0)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.congr_deriv (by ring)

lemma ofReal_one_add_norm_sq (w : ℂ) :
    ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) = 1 + w * starRingEnd ℂ w := by
  rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.mul_conj']

lemma one_add_norm_sq_ne_zero (w : ℂ) : ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

lemma hasWirtinger_one_add_norm_sq (z : ℂ) :
    HasWirtinger (fun w => ((1 + ‖w‖ ^ 2 : ℝ) : ℂ)) (starRingEnd ℂ z) z z := by
  have h := (hasWirtinger_const 1 z).add ((hasWirtinger_id z).mul (hasWirtinger_conj z))
  convert h using 1
  · ext w; exact ofReal_one_add_norm_sq w
  · ring
  · ring

lemma hasWirtinger_one_add_norm_sq_zpow_neg (n : ℕ) (z : ℂ) :
    HasWirtinger (fun w => ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(n : ℤ)))
      (-(n : ℂ) * starRingEnd ℂ z * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-((n + 1 : ℕ) : ℤ)))
      (-(n : ℂ) * z * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) z := by
  have h1 := ((hasWirtinger_one_add_norm_sq z).pow n).inv
    (pow_ne_zero n (one_add_norm_sq_ne_zero z))
  have hne : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := one_add_norm_sq_ne_zero z
  have hfun : (fun w : ℂ => ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(n : ℤ))) =
      (fun w : ℂ => (((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ n)⁻¹) := by
    ext w; rw [zpow_neg, zpow_natCast]
  rw [hfun]
  have he1 : -(↑n * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (n - 1) * starRingEnd ℂ z) /
      (((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n) ^ 2 =
      -(n : ℂ) * starRingEnd ℂ z * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [zpow_neg, zpow_natCast]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hne]
      ring
  have he2 : -(↑n * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (n - 1) * z) /
      (((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n) ^ 2 =
      -(n : ℂ) * z * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [zpow_neg, zpow_natCast]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hne]
      ring
  rw [← he1, ← he2]
  exact h1

/-! ### Positive curvature of `𝒪(m)` on `ℂℙ¹` (Section 6, p. 6) -/

/-- For `h(z) = (1 + |z|²)^{-m}`, the curvature coefficient satisfies
    `-∂_z ∂_{\bar z} (log h(z)) = m / (1 + |z|²)² > 0` for `m ≥ 1`. -/
public theorem curvature_Om_pos (m : ℕ) (z : ℂ) :
    -dz (fun w => dzbar (fun u => ((Real.log ((1 + ‖u‖ ^ 2) ^ (-(m : ℤ))) : ℝ) : ℂ)) w) z =
      (m : ℂ) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  have hlog_eq : ∀ u : ℂ, ((Real.log ((1 + ‖u‖ ^ 2) ^ (-(m : ℤ))) : ℝ) : ℂ) =
      -(m : ℂ) * ((Real.log (1 + ‖u‖ ^ 2) : ℝ) : ℂ) := by
    intro u
    rw [Real.log_zpow]
    push_cast
    ring
  have hdzbar_log : ∀ w : ℂ,
      dzbar (fun u => ((Real.log ((1 + ‖u‖ ^ 2) ^ (-(m : ℤ))) : ℝ) : ℂ)) w =
        -(m : ℂ) * w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(1 : ℤ)) := by
    intro w
    simp_rw [hlog_eq]
    have hden : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
    have hx_norm : HasDerivAt (fun t : ℝ => 1 + ‖w + (t : ℂ)‖ ^ 2) (2 * w.re) 0 := by
      have hsq : ∀ t : ℝ, 1 + ‖w + (t : ℂ)‖ ^ 2 = 1 + (w.re + t) ^ 2 + w.im ^ 2 := by
        intro t; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      simp_rw [hsq]
      have h1 := ((((hasDerivAt_id (0 : ℝ)).const_add w.re).fun_pow 2).const_add (1 : ℝ)).add_const (w.im ^ 2)
      refine h1.congr_deriv ?_; norm_num
    have hy_norm : HasDerivAt (fun t : ℝ => 1 + ‖w + (t : ℂ) * Complex.I‖ ^ 2) (2 * w.im) 0 := by
      have hsq : ∀ t : ℝ, 1 + ‖w + (t : ℂ) * Complex.I‖ ^ 2 = 1 + w.re ^ 2 + (w.im + t) ^ 2 := by
        intro t; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      simp_rw [hsq]
      have h1 := (((hasDerivAt_id (0 : ℝ)).const_add w.im).fun_pow 2).const_add (1 + w.re ^ 2)
      refine h1.congr_deriv ?_; norm_num
    have hdx_r : HasDerivAt (fun t : ℝ => Real.log (1 + ‖w + (t : ℂ)‖ ^ 2))
        (2 * w.re / (1 + ‖w‖ ^ 2)) 0 := by
      simpa using hx_norm.log (by simpa using hden)
    have hdy_r : HasDerivAt (fun t : ℝ => Real.log (1 + ‖w + (t : ℂ) * Complex.I‖ ^ 2))
        (2 * w.im / (1 + ‖w‖ ^ 2)) 0 := by
      simpa using hy_norm.log (by simpa using hden)
    unfold dzbar pdx pdy
    rw [(hdx_r.ofReal_comp.const_mul (-(m : ℂ))).deriv,
        (hdy_r.ofReal_comp.const_mul (-(m : ℂ))).deriv]
    rw [zpow_neg, zpow_one]
    have hne : ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := one_add_norm_sq_ne_zero w
    have hw_reim : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
      rw [mul_comm, Complex.re_add_im]
    push_cast at hne ⊢
    field_simp [hne]
    linear_combination -(m : ℂ) * hw_reim
  simp_rw [hdzbar_log]
  have hw := (((hasWirtinger_id z).mul (hasWirtinger_one_add_norm_sq_zpow_neg 1 z)).const_mul (-(m : ℂ)))
  have hdz := hw.dz_eq
  simp only [Nat.cast_one] at hdz
  rw [show (fun w : ℂ => -(m : ℂ) * w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(1 : ℤ))) =
      (fun w : ℂ => -(m : ℂ) * (w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(1 : ℤ)))) by ext w; ring]
  rw [hdz]
  have hne : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := one_add_norm_sq_ne_zero z
  have hmul : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']; push_cast; rfl
  rw [zpow_neg, zpow_one, show (-((1 + 1 : ℕ) : ℤ)) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  push_cast at hne hmul ⊢
  field_simp [hne]
  linear_combination -(m : ℂ) * hmul

/-! ### The Section `s` of `𝒪(m)` (eq. (12)) and Exact Eigenvalue Identity (eq. (13)) -/

/-- The explicit section `s([Z₀ : Z₁])` of `𝒪(m)` from eq. (12). -/
@[expose] public noncomputable def cp1Section (m k : ℕ) (Z0 Z1 : ℂ) : ℂ :=
  (Z1 ^ (k + m) * (starRingEnd ℂ Z0) ^ k -
    (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) * (Z0 + Z1) ^ (k + m) *
      (starRingEnd ℂ Z1 - starRingEnd ℂ Z0) ^ k) /
  (((‖Z0‖ ^ 2 + ‖Z1‖ ^ 2 : ℝ) : ℂ) ^ k)

/-- **Homogeneity (p. 6)**: `s(α Z₀, α Z₁) = α^m s(Z₀, Z₁)` for all `α ≠ 0`. -/
public theorem cp1Section_homogeneous (m k : ℕ) {α : ℂ} (hα : α ≠ 0) (Z0 Z1 : ℂ) :
    cp1Section m k (α * Z0) (α * Z1) = α ^ m * cp1Section m k Z0 Z1 := by
  unfold cp1Section
  have hαn : (‖α‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
  have hαC : ((‖α‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαn
  have hα_conj : α * starRingEnd ℂ α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']; push_cast; rfl
  have hden : ((‖α * Z0‖ ^ 2 + ‖α * Z1‖ ^ 2 : ℝ) : ℂ) ^ k =
      ((‖α‖ ^ 2 : ℝ) : ℂ) ^ k * ((‖Z0‖ ^ 2 + ‖Z1‖ ^ 2 : ℝ) : ℂ) ^ k := by
    rw [← mul_pow]
    congr 1
    rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add]
    push_cast; rfl
  have hpow_fac : α ^ (k + m) * (starRingEnd ℂ α) ^ k = α ^ m * ((‖α‖ ^ 2 : ℝ) : ℂ) ^ k := by
    rw [pow_add, mul_comm (α ^ k) (α ^ m), mul_assoc, ← mul_pow, hα_conj]
  rw [hden]
  have hnum1 : (α * Z1) ^ (k + m) * (starRingEnd ℂ (α * Z0)) ^ k =
      α ^ m * ((‖α‖ ^ 2 : ℝ) : ℂ) ^ k * (Z1 ^ (k + m) * (starRingEnd ℂ Z0) ^ k) := by
    rw [mul_pow, map_mul, mul_pow]
    linear_combination (Z1 ^ (k + m) * (starRingEnd ℂ Z0) ^ k) * hpow_fac
  have hnum2 : (α * Z0 + α * Z1) ^ (k + m) * (starRingEnd ℂ (α * Z1) - starRingEnd ℂ (α * Z0)) ^ k =
      α ^ m * ((‖α‖ ^ 2 : ℝ) : ℂ) ^ k * ((Z0 + Z1) ^ (k + m) * (starRingEnd ℂ Z1 - starRingEnd ℂ Z0) ^ k) := by
    rw [← mul_add, mul_pow, map_mul, map_mul, ← mul_sub, mul_pow]
    linear_combination ((Z0 + Z1) ^ (k + m) * (starRingEnd ℂ Z1 - starRingEnd ℂ Z0) ^ k) * hpow_fac
  rw [mul_assoc (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ), hnum1, hnum2]
  have hden_ne : ((‖α‖ ^ 2 : ℝ) : ℂ) ^ k ≠ 0 := pow_ne_zero k hαC
  by_cases hZ : ((‖Z0‖ ^ 2 + ‖Z1‖ ^ 2 : ℝ) : ℂ) ^ k = 0
  · rw [hZ, mul_zero, div_zero, div_zero, mul_zero]
  · field_simp [hden_ne, hZ]

/-- General **eq. (13)** on `ℂℙ¹`. -/
theorem boxCP1_div_pow_eq (m k : ℕ) {P Pz Pzb : ℂ → ℂ} {Pzzb z : ℂ}
    (hP : ∀ w, HasWirtinger P (Pz w) (Pzb w) w)
    (hPzb : HasWirtinger Pzb Pzzb (dzbar Pzb z) z) :
    boxCP1 m (fun w => P w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(k : ℤ))) z -
      (2 * k * (k + m + 1) : ℂ) * (P z * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-(k : ℤ))) =
      2 * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (1 - (k : ℤ)) *
        (-((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * Pzzb + (k : ℂ) * z * Pz z +
          ((k + m : ℕ) : ℂ) * starRingEnd ℂ z * Pzb z - (k : ℂ) * ((k + m : ℕ) : ℂ) * P z) := by
  unfold boxCP1
  have hne : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := one_add_norm_sq_ne_zero z
  have hdzbar : ∀ w : ℂ,
      dzbar (fun u => P u * ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) ^ (-(k : ℤ))) w =
        Pzb w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(k : ℤ)) -
        (k : ℂ) * w * P w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    intro w
    have hw := (hP w).mul (hasWirtinger_one_add_norm_sq_zpow_neg k w)
    rw [hw.dzbar_eq]
    ring
  simp_rw [hdzbar]
  have hmul_h : (fun w => ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ)) *
      (Pzb w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(k : ℤ)) -
        (k : ℂ) * w * P w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-((k + 1 : ℕ) : ℤ)))) =
      (fun w => Pzb w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-((k + m : ℕ) : ℤ)) -
        (k : ℂ) * (w * P w) * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-((k + m + 1 : ℕ) : ℤ))) := by
    ext w
    have hwne : ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := one_add_norm_sq_ne_zero w
    have hz1 : ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ)) * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(k : ℤ)) =
        ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-((k + m : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hwne]; congr 1; push_cast; ring
    have hz2 : ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ)) * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) =
        ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-((k + m + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hwne]; congr 1; push_cast; ring
    linear_combination Pzb w * hz1 - (k : ℂ) * w * P w * hz2
  rw [hmul_h]
  have ht1 := hPzb.mul (hasWirtinger_one_add_norm_sq_zpow_neg (k + m) z)
  have ht2 := (((hasWirtinger_id z).mul (hP z)).const_mul (k : ℂ)).mul
    (hasWirtinger_one_add_norm_sq_zpow_neg (k + m + 1) z)
  rw [(ht1.sub ht2).dz_eq]
  set R : ℂ := ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)
  have hzz : z * starRingEnd ℂ z = R - 1 := by
    dsimp [R]; rw [ofReal_one_add_norm_sq]; ring
  have hr1 : R ^ (m + 2) * R ^ (-((k + m : ℕ) : ℤ)) = R ^ (2 - (k : ℤ)) := by
    rw [← zpow_natCast R (m + 2), ← zpow_add₀ hne]; congr 1; push_cast; ring
  have hr2 : R ^ (m + 2) * R ^ (-((k + m + 1 : ℕ) : ℤ)) = R ^ (1 - (k : ℤ)) := by
    rw [← zpow_natCast R (m + 2), ← zpow_add₀ hne]; congr 1; push_cast; ring
  have hr3 : R ^ (m + 2) * R ^ (-((k + m + 1 + 1 : ℕ) : ℤ)) = R ^ (-(k : ℤ)) := by
    rw [← zpow_natCast R (m + 2), ← zpow_add₀ hne]; congr 1; push_cast; ring
  have hr_step1 : R ^ (2 - (k : ℤ)) = R * R ^ (1 - (k : ℤ)) := by
    rw [← zpow_one_add₀ hne]; congr 1; ring
  have hr_step2 : R ^ (1 - (k : ℤ)) = R * R ^ (-(k : ℤ)) := by
    rw [← zpow_one_add₀ hne]; congr 1
  have h1 : R ^ (m + 2) * (Pzzb * R ^ (-((k + m : ℕ) : ℤ)) +
      Pzb z * (-((k + m : ℕ) : ℂ) * starRingEnd ℂ z * R ^ (-((k + m + 1 : ℕ) : ℤ))) -
      ((k : ℂ) * (1 * P z + z * Pz z) * R ^ (-((k + m + 1 : ℕ) : ℤ)) +
        (k : ℂ) * (z * P z) * (-((k + m + 1 : ℕ) : ℂ) * starRingEnd ℂ z * R ^ (-((k + m + 1 + 1 : ℕ) : ℤ))))) =
      Pzzb * (R * R ^ (1 - (k : ℤ))) - ((k + m : ℕ) : ℂ) * starRingEnd ℂ z * Pzb z * R ^ (1 - (k : ℤ)) -
      (k : ℂ) * (P z + z * Pz z) * R ^ (1 - (k : ℤ)) +
      (k : ℂ) * ((k + m + 1 : ℕ) : ℂ) * (R - 1) * P z * R ^ (-(k : ℤ)) := by
    linear_combination Pzzb * (hr1.trans hr_step1) -
      ((k + m : ℕ) : ℂ) * starRingEnd ℂ z * Pzb z * hr2 -
      (k : ℂ) * (P z + z * Pz z) * hr2 +
      (k : ℂ) * ((k + m + 1 : ℕ) : ℂ) * P z * z * starRingEnd ℂ z * hr3 +
      (k : ℂ) * ((k + m + 1 : ℕ) : ℂ) * P z * R ^ (-(k : ℤ)) * hzz
  rw [mul_assoc (-2 : ℂ) (R ^ (m + 2)), h1]
  push_cast
  linear_combination 2 * (k : ℂ) * ((k : ℂ) + (m : ℂ) + 1) * P z * hr_step2

/-- **Exact Dolbeault eigenvalue equation for `s` on `ℂℙ¹`** (Theorem 2, eq. (13)):
    In the chart `[1 : z]`, `□_m s = 2k(k + m + 1) s` for all `k, m : ℕ` and all `z : ℂ`. -/
public theorem boxCP1_cp1Section (m k : ℕ) (z : ℂ) :
    boxCP1 m (fun w => cp1Section m k 1 w) z =
      (2 * k * (k + m + 1) : ℂ) * cp1Section m k 1 z := by
  set c : ℂ := (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ)
  let P : ℂ → ℂ := fun w => w ^ (k + m) - c * (1 + w) ^ (k + m) * (starRingEnd ℂ w - 1) ^ k
  let Pz : ℂ → ℂ := fun w =>
    ((k + m : ℕ) : ℂ) * w ^ (k + m - 1) -
    c * (((k + m : ℕ) : ℂ) * (1 + w) ^ (k + m - 1)) * (starRingEnd ℂ w - 1) ^ k
  let Pzb : ℂ → ℂ := fun w =>
    -c * (1 + w) ^ (k + m) * ((k : ℂ) * (starRingEnd ℂ w - 1) ^ (k - 1))
  let Pzzb : ℂ :=
    -c * (((k + m : ℕ) : ℂ) * (1 + z) ^ (k + m - 1)) * ((k : ℂ) * (starRingEnd ℂ z - 1) ^ (k - 1))
  have hP : ∀ w, HasWirtinger P (Pz w) (Pzb w) w := by
    intro w
    have h1 := (hasWirtinger_id w).pow (k + m)
    have h2 := ((hasWirtinger_const 1 w).add (hasWirtinger_id w)).pow (k + m)
    have h3 := ((hasWirtinger_conj w).sub (hasWirtinger_const 1 w)).pow k
    have h23 := (h2.const_mul c).mul h3
    convert h1.sub h23 using 1 <;> dsimp [Pz, Pzb] <;> ring
  have hPzb : HasWirtinger Pzb Pzzb (dzbar Pzb z) z := by
    have h2 := ((hasWirtinger_const 1 z).add (hasWirtinger_id z)).pow (k + m)
    have h3 := ((hasWirtinger_conj z).sub (hasWirtinger_const 1 z)).pow (k - 1)
    have hfull := (h2.const_mul (-c)).mul (h3.const_mul (k : ℂ))
    have hdzb := hfull.dzbar_eq
    have hfun : (fun w => -c * (1 + w) ^ (k + m) * ((k : ℂ) * (starRingEnd ℂ w - 1) ^ (k - 1))) = Pzb := rfl
    rw [hfun] at hdzb
    rw [hdzb]
    convert hfull using 1
    dsimp [Pzzb]; ring
  have hsec_eq : (fun w => cp1Section m k 1 w) =
      (fun w => P w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(k : ℤ))) := by
    ext w
    unfold cp1Section P
    dsimp only [c]
    simp only [map_one, one_pow, mul_one, norm_one, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hsec_pt : cp1Section m k 1 z = P z * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-(k : ℤ)) :=
    congrFun hsec_eq z
  rw [hsec_eq, hsec_pt, ← sub_eq_zero, boxCP1_div_pow_eq m k hP hPzb]
  suffices hzero : -((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * Pzzb + (k : ℂ) * z * Pz z +
      ((k + m : ℕ) : ℂ) * starRingEnd ℂ z * Pzb z - (k : ℂ) * ((k + m : ℕ) : ℂ) * P z = 0 by
    rw [hzero, mul_zero]
  dsimp only [P, Pz, Pzb, Pzzb]
  rw [ofReal_one_add_norm_sq]
  cases k with
  | zero => simp
  | succ k' =>
    have hkm : k' + 1 + m - 1 = k' + m := by omega
    have hkm_eq : k' + 1 + m = (k' + m) + 1 := by omega
    simp only [hkm, Nat.add_sub_cancel]
    rw [hkm_eq, pow_succ' z (k' + m), pow_succ' (1 + z) (k' + m), pow_succ' (starRingEnd ℂ z - 1) k']
    ring

/-! ### Zero Localization to the Two Disjoint Discs (Section 6, p. 7) -/

/-- **Zero localization (p. 7)**: when `‖Z₀‖ ≤ 4 ‖Z₁‖` and `‖Z₁‖ ≤ 4 ‖Z₀‖` (not both zero),
    the first term of `cp1Section` strictly dominates, so `cp1Section m k Z₀ Z₁ ≠ 0`. -/
public theorem cp1Section_ne_zero_middle {m k : ℕ} (hm : 1 ≤ m) {Z0 Z1 : ℂ}
    (hZ : Z0 ≠ 0 ∨ Z1 ≠ 0) (h01 : ‖Z0‖ ≤ 4 * ‖Z1‖) (h10 : ‖Z1‖ ≤ 4 * ‖Z0‖) :
    cp1Section m k Z0 Z1 ≠ 0 := by
  have hZ0_pos : 0 < ‖Z0‖ := by
    rcases hZ with h0 | h1
    · exact norm_pos_iff.mpr h0
    · have := norm_pos_iff.mpr h1; linarith
  have hZ1_pos : 0 < ‖Z1‖ := by
    rcases hZ with h0 | h1
    · have := norm_pos_iff.mpr h0; linarith
    · exact norm_pos_iff.mpr h1
  have hsum : ‖Z0 + Z1‖ ≤ 5 * ‖Z1‖ := by
    calc ‖Z0 + Z1‖ ≤ ‖Z0‖ + ‖Z1‖ := norm_add_le _ _
      _ ≤ 4 * ‖Z1‖ + ‖Z1‖ := by linarith
      _ = 5 * ‖Z1‖ := by ring
  have hdiff : ‖starRingEnd ℂ Z1 - starRingEnd ℂ Z0‖ ≤ 5 * ‖Z0‖ := by
    calc ‖starRingEnd ℂ Z1 - starRingEnd ℂ Z0‖
        ≤ ‖starRingEnd ℂ Z1‖ + ‖starRingEnd ℂ Z0‖ := norm_sub_le _ _
      _ = ‖Z1‖ + ‖Z0‖ := by rw [Complex.norm_conj, Complex.norm_conj]
      _ ≤ 4 * ‖Z0‖ + ‖Z0‖ := by linarith
      _ = 5 * ‖Z0‖ := by ring
  have hstrict :
      ‖(((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) * (Z0 + Z1) ^ (k + m) *
          (starRingEnd ℂ Z1 - starRingEnd ℂ Z0) ^ k‖ <
      ‖Z1 ^ (k + m) * (starRingEnd ℂ Z0) ^ k‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
      Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpow1 : ‖Z0 + Z1‖ ^ (k + m) ≤ (5 * ‖Z1‖) ^ (k + m) :=
      pow_le_pow_left₀ (norm_nonneg _) hsum _
    have hpow2 : ‖starRingEnd ℂ Z1 - starRingEnd ℂ Z0‖ ^ k ≤ (5 * ‖Z0‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff _
    have hle : (6 : ℝ) ^ (-(2 * k + m : ℤ)) * ‖Z0 + Z1‖ ^ (k + m) *
        ‖starRingEnd ℂ Z1 - starRingEnd ℂ Z0‖ ^ k ≤
        ((5 / 6 : ℝ) ^ (2 * k + m)) * (‖Z1‖ ^ (k + m) * ‖Z0‖ ^ k) := by
      calc (6 : ℝ) ^ (-(2 * k + m : ℤ)) * ‖Z0 + Z1‖ ^ (k + m) *
              ‖starRingEnd ℂ Z1 - starRingEnd ℂ Z0‖ ^ k
          ≤ (6 : ℝ) ^ (-(2 * k + m : ℤ)) * (5 * ‖Z1‖) ^ (k + m) * (5 * ‖Z0‖) ^ k := by gcongr
        _ = ((6 : ℝ) ^ (-(2 * k + m : ℤ)) * 5 ^ (k + m) * 5 ^ k) * (‖Z1‖ ^ (k + m) * ‖Z0‖ ^ k) := by
            rw [mul_pow, mul_pow]; ring
        _ = ((5 / 6 : ℝ) ^ (2 * k + m)) * (‖Z1‖ ^ (k + m) * ‖Z0‖ ^ k) := by
            congr 1
            rw [div_pow, show (-(2 * k + m : ℤ)) = -((2 * k + m : ℕ) : ℤ) by push_cast; ring,
              zpow_neg, zpow_natCast, mul_assoc, ← pow_add, show k + m + k = 2 * k + m by omega]
            ring
    have h56 : (5 / 6 : ℝ) ^ (2 * k + m) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hpos_rhs : 0 < ‖Z1‖ ^ (k + m) * ‖Z0‖ ^ k := by positivity
    calc _ ≤ (5 / 6 : ℝ) ^ (2 * k + m) * (‖Z1‖ ^ (k + m) * ‖Z0‖ ^ k) := hle
      _ < 1 * (‖Z1‖ ^ (k + m) * ‖Z0‖ ^ k) := mul_lt_mul_of_pos_right h56 hpos_rhs
      _ = ‖Z1‖ ^ (k + m) * ‖Z0‖ ^ k := one_mul _
  unfold cp1Section
  have hden : ((‖Z0‖ ^ 2 + ‖Z1‖ ^ 2 : ℝ) : ℂ) ^ k ≠ 0 :=
    pow_ne_zero k (Complex.ofReal_ne_zero.mpr (by positivity))
  apply div_ne_zero _ hden
  intro hsub
  have heq := sub_eq_zero.mp hsub
  rw [heq] at hstrict
  exact lt_irrefl _ hstrict

/-- Every zero of `cp1Section` on `ℂℙ¹` lies in one of the two disjoint open discs
    `[1 : z]` (`‖z‖ < 1/4`) or `[w : 1]` (`‖w‖ < 1/4`). -/
public theorem cp1Section_zero_in_discs {m k : ℕ} (hm : 1 ≤ m) {Z0 Z1 : ℂ}
    (hZ : Z0 ≠ 0 ∨ Z1 ≠ 0) (hzero : cp1Section m k Z0 Z1 = 0) :
    (Z0 ≠ 0 ∧ ‖Z1 / Z0‖ < 1 / 4) ∨ (Z1 ≠ 0 ∧ ‖Z0 / Z1‖ < 1 / 4) := by
  by_contra hnot
  push Not at hnot
  have h10 : ‖Z1‖ ≤ 4 * ‖Z0‖ := by
    by_cases h0 : Z0 = 0
    · rcases hZ with h0' | h1
      · exact absurd h0 h0'
      · have := hnot.2 h1
        rw [h0, zero_div, norm_zero] at this
        linarith
    · by_cases h1 : Z1 = 0
      · rw [h1, norm_zero]; positivity
      · have hge := hnot.2 h1
        rw [norm_div] at hge
        have := (le_div_iff₀ (norm_pos_iff.mpr h1)).mp hge
        linarith
  have h01 : ‖Z0‖ ≤ 4 * ‖Z1‖ := by
    by_cases h1 : Z1 = 0
    · rcases hZ with h0 | h1'
      · have := hnot.1 h0
        rw [h1, zero_div, norm_zero] at this
        linarith
      · exact absurd h1 h1'
    · by_cases h0 : Z0 = 0
      · rw [h0, norm_zero]; positivity
      · have hge := hnot.1 h0
        rw [norm_div] at hge
        have := (le_div_iff₀ (norm_pos_iff.mpr h0)).mp hge
        linarith
  exact cp1Section_ne_zero_middle hm hZ h01 h10 hzero

/-! ### Chart Numerators, Jacobians, and Indices `+1` / `-1` (Section 6, p. 8) -/

/-- Numerator of `s([1 : z])` in the first disc `|z| < 1/4`. -/
@[expose] public noncomputable def P_disc1 (m k : ℕ) (z : ℂ) : ℂ :=
  z ^ (k + m) - (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) * (1 + z) ^ (k + m) * (starRingEnd ℂ z - 1) ^ k

/-- Numerator of `s([w : 1])` in the second disc `|w| < 1/4`. -/
@[expose] public noncomputable def Q_disc2 (m k : ℕ) (w : ℂ) : ℂ :=
  (starRingEnd ℂ w) ^ k - (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) * (1 + w) ^ (k + m) * (1 - starRingEnd ℂ w) ^ k

public lemma cp1Section_chart1_zero_iff (m k : ℕ) (z : ℂ) :
    cp1Section m k 1 z = 0 ↔ P_disc1 m k z = 0 := by
  unfold cp1Section P_disc1
  have hden : ((‖(1 : ℂ)‖ ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ k ≠ 0 :=
    pow_ne_zero k (Complex.ofReal_ne_zero.mpr (by rw [norm_one]; positivity))
  simp only [map_one, one_pow, mul_one, div_eq_zero_iff, hden, or_false]

public lemma cp1Section_chart2_zero_iff (m k : ℕ) (w : ℂ) :
    cp1Section m k w 1 = 0 ↔ Q_disc2 m k w = 0 := by
  unfold cp1Section Q_disc2
  have hden : ((‖w‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ k ≠ 0 :=
    pow_ne_zero k (Complex.ofReal_ne_zero.mpr (by rw [norm_one]; positivity))
  simp only [map_one, one_pow, one_mul, div_eq_zero_iff, hden, or_false, add_comm w 1]

lemma P_disc1_zero_ne_zero {m k : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : P_disc1 m k z = 0) : z ≠ 0 := by
  intro h0
  unfold P_disc1 at hz
  simp only [h0, zero_pow (by omega : k + m ≠ 0), add_zero, one_pow, map_zero, zero_sub, mul_one,
    neg_eq_zero] at hz
  have hne : (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) * (-1 : ℂ) ^ k ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (pow_ne_zero k (by norm_num))
  exact hne hz

lemma Q_disc2_zero_ne_zero {m k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : Q_disc2 m k w = 0) : w ≠ 0 := by
  intro h0
  unfold Q_disc2 at hw
  rw [h0, map_zero, zero_pow (by omega), add_zero, one_pow, sub_zero, one_pow] at hw
  have hne : (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) * 1 * 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) one_ne_zero) one_ne_zero
  exact hne (sub_eq_zero.mp hw).symm

/-- **Index `+1` in disc 1 (p. 8)**: at every zero `z` with `‖z‖ < 1/4`,
    `‖P_{\bar z}‖ / ‖P_z‖ ≤ 5/12 < 1` and `0 < realJac (P_disc1 m k) z`. -/
public theorem disc1_zero_pos_jac {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) {z : ℂ}
    (hz_ball : ‖z‖ < 1 / 4) (hz : P_disc1 m k z = 0) :
    ‖dzbar (P_disc1 m k) z‖ / ‖dz (P_disc1 m k) z‖ ≤ 5 / 12 ∧ 0 < realJac (P_disc1 m k) z := by
  have hk1 : 1 ≤ k := le_trans hm hk
  have hz_ne : z ≠ 0 := P_disc1_zero_ne_zero hm hz
  set c : ℂ := (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ)
  have h1z_ne : 1 + z ≠ 0 := by
    intro h; have : ‖z‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    linarith
  have hzb1_ne : starRingEnd ℂ z - 1 ≠ 0 := by
    intro h
    have : ‖starRingEnd ℂ z‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    rw [Complex.norm_conj] at this; linarith
  have hwP : HasWirtinger (P_disc1 m k)
      (((k + m : ℕ) : ℂ) * z ^ (k + m - 1) -
        c * (((k + m : ℕ) : ℂ) * (1 + z) ^ (k + m - 1)) * (starRingEnd ℂ z - 1) ^ k)
      (-c * (1 + z) ^ (k + m) * ((k : ℂ) * (starRingEnd ℂ z - 1) ^ (k - 1))) z := by
    have h1 := (hasWirtinger_id z).pow (k + m)
    have h2 := ((hasWirtinger_const 1 z).add (hasWirtinger_id z)).pow (k + m)
    have h3 := ((hasWirtinger_conj z).sub (hasWirtinger_const 1 z)).pow k
    convert h1.sub ((h2.const_mul c).mul h3) using 1
    · ext w; unfold P_disc1; ring
    · ring
    · ring
  have hP_eq : c * (1 + z) ^ (k + m) * (starRingEnd ℂ z - 1) ^ k = z ^ (k + m) :=
    (sub_eq_zero.mp hz).symm
  have hPz : dz (P_disc1 m k) z = ((k + m : ℕ) : ℂ) * z ^ (k + m - 1) / (1 + z) := by
    rw [hwP.dz_eq]
    have hpow_z : z ^ (k + m) = z * z ^ (k + m - 1) := by
      rw [← pow_succ', show k + m - 1 + 1 = k + m by omega]
    have hpow_1z : (1 + z) ^ (k + m) = (1 + z) * (1 + z) ^ (k + m - 1) := by
      rw [← pow_succ', show k + m - 1 + 1 = k + m by omega]
    have hsub : c * (1 + z) ^ (k + m - 1) * (starRingEnd ℂ z - 1) ^ k = z ^ (k + m) / (1 + z) := by
      rw [eq_div_iff h1z_ne]
      calc c * (1 + z) ^ (k + m - 1) * (starRingEnd ℂ z - 1) ^ k * (1 + z)
          = c * ((1 + z) * (1 + z) ^ (k + m - 1)) * (starRingEnd ℂ z - 1) ^ k := by ring
        _ = c * (1 + z) ^ (k + m) * (starRingEnd ℂ z - 1) ^ k := by rw [← hpow_1z]
        _ = z ^ (k + m) := hP_eq
    have hrew : c * (((k + m : ℕ) : ℂ) * (1 + z) ^ (k + m - 1)) * (starRingEnd ℂ z - 1) ^ k =
        ((k + m : ℕ) : ℂ) * (z ^ (k + m) / (1 + z)) := by
      rw [← hsub]; ring
    rw [hrew, hpow_z]
    field_simp [h1z_ne]
    ring
  have hPzb : dzbar (P_disc1 m k) z = -(k : ℂ) * z ^ (k + m) / (starRingEnd ℂ z - 1) := by
    rw [hwP.dzbar_eq]
    have hpow_zb : (starRingEnd ℂ z - 1) ^ k = (starRingEnd ℂ z - 1) * (starRingEnd ℂ z - 1) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    rw [eq_div_iff hzb1_ne]
    calc -c * (1 + z) ^ (k + m) * ((k : ℂ) * (starRingEnd ℂ z - 1) ^ (k - 1)) * (starRingEnd ℂ z - 1)
        = -(k : ℂ) * (c * (1 + z) ^ (k + m) * ((starRingEnd ℂ z - 1) * (starRingEnd ℂ z - 1) ^ (k - 1))) := by ring
      _ = -(k : ℂ) * (c * (1 + z) ^ (k + m) * (starRingEnd ℂ z - 1) ^ k) := by rw [← hpow_zb]
      _ = -(k : ℂ) * z ^ (k + m) := by rw [hP_eq]
  have hPz_pos : 0 < ‖dz (P_disc1 m k) z‖ := by
    rw [hPz, norm_div, norm_mul, norm_pow]
    have hkm : 0 < ‖((k + m : ℕ) : ℂ)‖ := by rw [Complex.norm_natCast]; positivity
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have h1zn : 0 < ‖1 + z‖ := norm_pos_iff.mpr h1z_ne
    positivity
  have hratio : ‖dzbar (P_disc1 m k) z‖ / ‖dz (P_disc1 m k) z‖ ≤ 5 / 12 := by
    rw [hPz, hPzb, norm_div, norm_div, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast]
    have hpow_z : ‖z‖ ^ (k + m) = ‖z‖ * ‖z‖ ^ (k + m - 1) := by
      rw [← pow_succ', show k + m - 1 + 1 = k + m by omega]
    rw [hpow_z]
    have hkm_ne : ((k + m : ℕ) : ℝ) ≠ 0 := by positivity
    have hzm_ne : ‖z‖ ^ (k + m - 1) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz_ne)
    have h1zn_ne : ‖1 + z‖ ≠ 0 := norm_ne_zero_iff.mpr h1z_ne
    have hzbn_ne : ‖starRingEnd ℂ z - 1‖ ≠ 0 := norm_ne_zero_iff.mpr hzb1_ne
    have hsimp : (k : ℝ) * (‖z‖ * ‖z‖ ^ (k + m - 1)) / ‖starRingEnd ℂ z - 1‖ /
        (((k + m : ℕ) : ℝ) * ‖z‖ ^ (k + m - 1) / ‖1 + z‖) =
        ((k : ℝ) / ((k + m : ℕ) : ℝ)) * ‖z‖ * (‖1 + z‖ / ‖starRingEnd ℂ z - 1‖) := by
      field_simp [hkm_ne, hzm_ne, h1zn_ne, hzbn_ne]
    rw [hsimp]
    have hfrac1 : (k : ℝ) / ((k + m : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    have h1z_le : ‖1 + z‖ ≤ 5 / 4 := by
      calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 4 := by rw [norm_one]; linarith
        _ = 5 / 4 := by norm_num
    have hzb_ge : 3 / 4 ≤ ‖starRingEnd ℂ z - 1‖ := by
      have htri := norm_sub_le (starRingEnd ℂ z - 1) (starRingEnd ℂ z)
      rw [sub_sub_cancel_left, norm_neg, norm_one, Complex.norm_conj] at htri
      linarith
    have hfrac2 : ‖1 + z‖ / ‖starRingEnd ℂ z - 1‖ ≤ (5 / 4) / (3 / 4) :=
      div_le_div₀ (by norm_num) h1z_le (by norm_num) hzb_ge
    calc ((k : ℝ) / ((k + m : ℕ) : ℝ)) * ‖z‖ * (‖1 + z‖ / ‖starRingEnd ℂ z - 1‖)
        ≤ 1 * (1 / 4) * ((5 / 4) / (3 / 4)) := by gcongr
      _ = 5 / 12 := by norm_num
  refine ⟨hratio, ?_⟩
  rw [realJac_eq_norm_sq_sub]
  have hlt : ‖dzbar (P_disc1 m k) z‖ < ‖dz (P_disc1 m k) z‖ := by
    have h1 : ‖dzbar (P_disc1 m k) z‖ ≤ (5 / 12) * ‖dz (P_disc1 m k) z‖ :=
      (div_le_iff₀ hPz_pos).mp hratio
    linarith
  nlinarith [norm_nonneg (dzbar (P_disc1 m k) z)]

/-- **Index `-1` in disc 2 (p. 8)**: at every zero `w` with `‖w‖ < 1/4`,
    `‖Q_w‖ / ‖Q_{\bar w}‖ ≤ 5/6 < 1` and `realJac (Q_disc2 m k) w < 0`. -/
public theorem disc2_zero_neg_jac {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) {w : ℂ}
    (hw_ball : ‖w‖ < 1 / 4) (hw : Q_disc2 m k w = 0) :
    ‖dz (Q_disc2 m k) w‖ / ‖dzbar (Q_disc2 m k) w‖ ≤ 5 / 6 ∧ realJac (Q_disc2 m k) w < 0 := by
  have hk1 : 1 ≤ k := le_trans hm hk
  have hw_ne : w ≠ 0 := Q_disc2_zero_ne_zero hk1 hw
  set c : ℂ := (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ)
  have h1w_ne : 1 + w ≠ 0 := by
    intro h; have : ‖w‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    linarith
  have h1wb_ne : 1 - starRingEnd ℂ w ≠ 0 := by
    intro h
    have : ‖starRingEnd ℂ w‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [Complex.norm_conj] at this; linarith
  have hwQ : HasWirtinger (Q_disc2 m k)
      (-c * (((k + m : ℕ) : ℂ) * (1 + w) ^ (k + m - 1)) * (1 - starRingEnd ℂ w) ^ k)
      ((k : ℂ) * (starRingEnd ℂ w) ^ (k - 1) +
        c * (1 + w) ^ (k + m) * ((k : ℂ) * (1 - starRingEnd ℂ w) ^ (k - 1))) w := by
    have h1 := (hasWirtinger_conj w).pow k
    have h2 := ((hasWirtinger_const 1 w).add (hasWirtinger_id w)).pow (k + m)
    have h3 := ((hasWirtinger_const 1 w).sub (hasWirtinger_conj w)).pow k
    convert h1.sub ((h2.const_mul c).mul h3) using 1
    · ext u; unfold Q_disc2; ring
    · ring
    · ring
  have hQ_eq : c * (1 + w) ^ (k + m) * (1 - starRingEnd ℂ w) ^ k = (starRingEnd ℂ w) ^ k :=
    (sub_eq_zero.mp hw).symm
  have hQw : dz (Q_disc2 m k) w = -((k + m : ℕ) : ℂ) * (starRingEnd ℂ w) ^ k / (1 + w) := by
    rw [hwQ.dz_eq]
    have hpow_1w : (1 + w) ^ (k + m) = (1 + w) * (1 + w) ^ (k + m - 1) := by
      rw [← pow_succ', show k + m - 1 + 1 = k + m by omega]
    rw [eq_div_iff h1w_ne]
    calc -c * (((k + m : ℕ) : ℂ) * (1 + w) ^ (k + m - 1)) * (1 - starRingEnd ℂ w) ^ k * (1 + w)
        = -((k + m : ℕ) : ℂ) * (c * ((1 + w) * (1 + w) ^ (k + m - 1)) * (1 - starRingEnd ℂ w) ^ k) := by ring
      _ = -((k + m : ℕ) : ℂ) * (c * (1 + w) ^ (k + m) * (1 - starRingEnd ℂ w) ^ k) := by rw [← hpow_1w]
      _ = -((k + m : ℕ) : ℂ) * (starRingEnd ℂ w) ^ k := by rw [hQ_eq]
  have hQwb : dzbar (Q_disc2 m k) w = (k : ℂ) * (starRingEnd ℂ w) ^ (k - 1) / (1 - starRingEnd ℂ w) := by
    rw [hwQ.dzbar_eq]
    have hpow_wb : (starRingEnd ℂ w) ^ k = starRingEnd ℂ w * (starRingEnd ℂ w) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hpow_1wb : (1 - starRingEnd ℂ w) ^ k = (1 - starRingEnd ℂ w) * (1 - starRingEnd ℂ w) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hsub : c * (1 + w) ^ (k + m) * (1 - starRingEnd ℂ w) ^ (k - 1) =
        (starRingEnd ℂ w) ^ k / (1 - starRingEnd ℂ w) := by
      rw [eq_div_iff h1wb_ne]
      calc c * (1 + w) ^ (k + m) * (1 - starRingEnd ℂ w) ^ (k - 1) * (1 - starRingEnd ℂ w)
          = c * (1 + w) ^ (k + m) * ((1 - starRingEnd ℂ w) * (1 - starRingEnd ℂ w) ^ (k - 1)) := by ring
        _ = c * (1 + w) ^ (k + m) * (1 - starRingEnd ℂ w) ^ k := by rw [← hpow_1wb]
        _ = (starRingEnd ℂ w) ^ k := hQ_eq
    have hrew : c * (1 + w) ^ (k + m) * ((k : ℂ) * (1 - starRingEnd ℂ w) ^ (k - 1)) =
        (k : ℂ) * ((starRingEnd ℂ w) ^ k / (1 - starRingEnd ℂ w)) := by
      rw [← hsub]; ring
    rw [hrew, hpow_wb]
    field_simp [h1wb_ne]
    ring
  have hQwb_pos : 0 < ‖dzbar (Q_disc2 m k) w‖ := by
    rw [hQwb, norm_div, norm_mul, norm_pow, Complex.norm_conj]
    have hk_p : 0 < ‖(k : ℂ)‖ := by rw [Complex.norm_natCast]; positivity
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have h1wbn : 0 < ‖1 - starRingEnd ℂ w‖ := norm_pos_iff.mpr h1wb_ne
    positivity
  have hratio : ‖dz (Q_disc2 m k) w‖ / ‖dzbar (Q_disc2 m k) w‖ ≤ 5 / 6 := by
    rw [hQw, hQwb, norm_div, norm_div, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow,
      Complex.norm_conj, Complex.norm_natCast, Complex.norm_natCast]
    have hpow_w : ‖w‖ ^ k = ‖w‖ * ‖w‖ ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    rw [hpow_w]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hwm_ne : ‖w‖ ^ (k - 1) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hw_ne)
    have h1wn_ne : ‖1 + w‖ ≠ 0 := norm_ne_zero_iff.mpr h1w_ne
    have h1wbn_ne : ‖1 - starRingEnd ℂ w‖ ≠ 0 := norm_ne_zero_iff.mpr h1wb_ne
    have hsimp : ((k + m : ℕ) : ℝ) * (‖w‖ * ‖w‖ ^ (k - 1)) / ‖1 + w‖ /
        ((k : ℝ) * ‖w‖ ^ (k - 1) / ‖1 - starRingEnd ℂ w‖) =
        (((k + m : ℕ) : ℝ) / (k : ℝ)) * ‖w‖ * (‖1 - starRingEnd ℂ w‖ / ‖1 + w‖) := by
      field_simp [hk_ne, hwm_ne, h1wn_ne, h1wbn_ne]
    rw [hsimp]
    have hfrac1 : ((k + m : ℕ) : ℝ) / (k : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast; linarith
    have h1wb_le : ‖1 - starRingEnd ℂ w‖ ≤ 5 / 4 := by
      calc ‖1 - starRingEnd ℂ w‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w‖ := norm_sub_le _ _
        _ = 1 + ‖w‖ := by rw [norm_one, Complex.norm_conj]
        _ ≤ 5 / 4 := by linarith
    have h1w_ge : 3 / 4 ≤ ‖1 + w‖ := by
      have htri := norm_sub_le (1 + w) w
      rw [add_sub_cancel_right, norm_one] at htri
      linarith
    have hfrac2 : ‖1 - starRingEnd ℂ w‖ / ‖1 + w‖ ≤ (5 / 4) / (3 / 4) :=
      div_le_div₀ (by norm_num) h1wb_le (by norm_num) h1w_ge
    calc (((k + m : ℕ) : ℝ) / (k : ℝ)) * ‖w‖ * (‖1 - starRingEnd ℂ w‖ / ‖1 + w‖)
        ≤ 2 * (1 / 4) * ((5 / 4) / (3 / 4)) := by gcongr
      _ = 5 / 6 := by norm_num
  refine ⟨hratio, ?_⟩
  rw [realJac_eq_norm_sq_sub]
  have hlt : ‖dz (Q_disc2 m k) w‖ < ‖dzbar (Q_disc2 m k) w‖ := by
    have h1 : ‖dz (Q_disc2 m k) w‖ ≤ (5 / 6) * ‖dzbar (Q_disc2 m k) w‖ :=
      (div_le_iff₀ hQwb_pos).mp hratio
    linarith
  nlinarith [norm_nonneg (dz (Q_disc2 m k) w)]

/-! ### Exact Zero Counts via Banach Fixed Point Theorem -/

/-- The `n`-th root of unity `ζ_n(j) = exp(2π i j / n)`. -/
noncomputable def rootOfUnity (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (n : ℂ))

lemma norm_rootOfUnity (n : ℕ) (j : Fin n) : ‖rootOfUnity n j‖ = 1 := by
  unfold rootOfUnity
  have h : 2 * Real.pi * Complex.I * (j.val : ℂ) / (n : ℂ) =
      (((2 * Real.pi * (j.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma rootOfUnity_pow {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (rootOfUnity n j) ^ n = 1 := by
  unfold rootOfUnity
  rw [← Complex.exp_natCast_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (n : ℂ) * (2 * Real.pi * Complex.I * (j.val : ℂ) / (n : ℂ)) =
      (j.val : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hnC]
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

lemma rootOfUnity_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (rootOfUnity n) := by
  intro j1 j2 heq
  unfold rootOfUnity at heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨q, hq⟩ := heq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hre_eq : (j1.val : ℝ) / (n : ℝ) = (j2.val : ℝ) / (n : ℝ) + (q : ℝ) := by
    have h1 : 2 * Real.pi * Complex.I * (j1.val : ℂ) / (n : ℂ) =
        (((2 * Real.pi * ((j1.val : ℝ) / (n : ℝ))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : 2 * Real.pi * Complex.I * (j2.val : ℂ) / (n : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) =
        (((2 * Real.pi * ((j2.val : ℝ) / (n : ℝ) + (q : ℝ))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2] at hq
    have hcancel := mul_right_cancel₀ Complex.I_ne_zero hq
    have hr := Complex.ofReal_injective hcancel
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2pi hr
  have hmul : (j1.val : ℝ) = (j2.val : ℝ) + (q : ℝ) * (n : ℝ) := by
    have := congrArg (· * (n : ℝ)) hre_eq
    field_simp [ne_of_gt hn_pos] at this
    linarith
  have hint : (j1.val : ℤ) = (j2.val : ℤ) + q * (n : ℤ) := by exact_mod_cast hmul
  have hj1 : (j1.val : ℤ) < (n : ℤ) := by exact_mod_cast j1.isLt
  have hj2 : (j2.val : ℤ) < (n : ℤ) := by exact_mod_cast j2.isLt
  have hq0 : q = 0 := by nlinarith
  rw [hq0, zero_mul, add_zero] at hint
  have hval : j1.val = j2.val := by omega
  exact Fin.ext hval

lemma pow_eq_one_exists_rootOfUnity {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : u ^ n = 1) :
    ∃ j : Fin n, u = rootOfUnity n j := by
  have hu_norm : ‖u‖ = 1 := by
    have h1 : ‖u‖ ^ n = 1 := by rw [← norm_pow, hu, norm_one]
    have hnn : 0 ≤ ‖u‖ := norm_nonneg u
    have hle : ‖u‖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have := one_lt_pow₀ hgt (by omega : n ≠ 0)
      linarith
    have hge : 1 ≤ ‖u‖ := by
      by_contra hlt; push Not at hlt
      have := pow_lt_one₀ hnn hlt (by omega : n ≠ 0)
      linarith
    linarith
  -- Write u = exp (arg u * I), then exp(n * arg u * I) = 1 => n * arg u = 2π * q
  have hu_eq : u = Complex.exp ((Complex.arg u : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hexp1 : Complex.exp (((n : ℝ) * Complex.arg u : ℝ) * Complex.I) = 1 := by
    have h := congrArg (· ^ n) hu_eq
    rw [hu, ← Complex.exp_natCast_mul] at h
    convert h.symm using 2; push_cast; ring
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨q, hq⟩ := hexp1
  have harg : (n : ℝ) * Complex.arg u = 2 * Real.pi * (q : ℝ) := by
    have h1 : (((n : ℝ) * Complex.arg u : ℝ) : ℂ) * Complex.I =
        (((2 * Real.pi * (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
      convert hq using 1; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  set jval : ℕ := (q % (n : ℤ)).toNat
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hmod_nn : 0 ≤ q % (n : ℤ) := Int.emod_nonneg q (ne_of_gt hn_pos)
  have hmod_lt : q % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos q hn_pos
  have hj_lt : jval < n := by omega
  refine ⟨⟨jval, hj_lt⟩, ?_⟩
  rw [hu_eq]
  unfold rootOfUnity
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨q / (n : ℤ), ?_⟩
  have hdiv_mod : (q : ℝ) = (jval : ℝ) + ((q / (n : ℤ) : ℤ) : ℝ) * (n : ℝ) := by
    have h1 : q = q % (n : ℤ) + (q / (n : ℤ)) * (n : ℤ) := by
      have := Int.emod_add_mul_ediv q (n : ℤ); linarith
    have h2 : (jval : ℤ) = q % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
    rw [← h2] at h1
    exact_mod_cast h1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hargC : (Complex.arg u : ℂ) = 2 * Real.pi * (q : ℂ) / (n : ℂ) := by
    have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr : Complex.arg u = 2 * Real.pi * (q : ℝ) / (n : ℝ) := by
      field_simp [hn_r]; linarith
    rw [hr]; push_cast; rfl
  rw [hargC]
  have hqC : (q : ℂ) = (jval : ℂ) + ((q / (n : ℤ) : ℤ) : ℂ) * (n : ℂ) := by exact_mod_cast hdiv_mod
  rw [hqC]
  field_simp [hn_ne]

/-- Helper: 1D Mean Value Inequality on a segment `[0, 1]` for `g : ℂ → ℂ`. -/
lemma norm_sub_le_of_segment_deriv {g : ℂ → ℂ} {z₁ z₂ : ℂ} {K : ℝ} (_hK : 0 ≤ K)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d : ℂ,
      HasDerivAt (fun s : ℝ => g (z₁ + (s : ℂ) * (z₂ - z₁))) d t ∧ ‖d‖ ≤ K * ‖z₂ - z₁‖) :
    ‖g z₂ - g z₁‖ ≤ K * ‖z₂ - z₁‖ := by
  let γ : ℝ → ℂ := fun s => g (z₁ + (s : ℂ) * (z₂ - z₁))
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (deriv γ t) (Icc 0 1) t ∧ ‖deriv γ t‖ ≤ K * ‖z₂ - z₁‖ := by
    intro t ht
    obtain ⟨d, hd, hdn⟩ := hderiv t ht
    rw [hd.deriv]
    exact ⟨hd.hasDerivWithinAt, hdn⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ) (f' := deriv γ)
    (s := Icc (0 : ℝ) 1) (x := 0) (y := 1)
    (fun t ht => (h1 t ht).1) (fun t ht => (h1 t ht).2) (convex_Icc 0 1)
    ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl 1⟩
  have hγ0 : γ 0 = g z₁ := by simp [γ]
  have hγ1 : γ 1 = g z₂ := by simp [γ]
  rw [hγ1, hγ0, sub_zero, norm_one, mul_one] at hmv
  exact hmv

/-- Helper: `HasDerivAt` of `s ↦ (a + s * v)` and `s ↦ starRingEnd ℂ (a + s * v)` on `ℝ → ℂ`. -/
lemma hasDerivAt_segment (a v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a + (s : ℂ) * v) v t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v
  simpa using h.const_add a

lemma hasDerivAt_conj_segment (a v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => starRingEnd ℂ (a + (s : ℂ) * v)) (starRingEnd ℂ v) t := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (starRingEnd ℂ v)).const_add (starRingEnd ℂ a)
  convert h using 1
  · ext s; simp
  · simp

/-- Helper: norm of `Complex.exp (α * (Complex.log w + β * I))` equals `‖w‖ ^ α` for `w ≠ 0` and real `α, β`. -/
lemma norm_cexp_real_mul_log_add_I {α β : ℝ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp ((α : ℂ) * (Complex.log w + (β : ℂ) * Complex.I))‖ = ‖w‖ ^ α := by
  rw [Complex.norm_exp]
  have hre : ((α : ℂ) * (Complex.log w + (β : ℂ) * Complex.I)).re = α * Real.log ‖w‖ := by
    simp [Complex.log_re]
  rw [hre, Real.rpow_def_of_pos (norm_pos_iff.mpr hw), mul_comm]

/-- Helper: `1 - conj z` lies in `Complex.slitPlane` for `‖z‖ ≤ 1/4`. -/
lemma one_sub_conj_div_six_mem_slitPlane {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    (1 - starRingEnd ℂ z) / 6 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre_le : z.re ≤ 1 / 4 := le_trans (Complex.re_le_norm z) hz
  have hre : ((1 - starRingEnd ℂ z) / 6).re = (1 - z.re) / 6 := by
    simp
  rw [hre]; linarith

/-- Helper: `1 + conj w` lies in `Complex.slitPlane` for `‖w‖ ≤ 1/4`. -/
lemma one_add_conj_div_six_mem_slitPlane {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    (1 + starRingEnd ℂ w) / 6 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre_ge : -(1 / 4 : ℝ) ≤ w.re := by
    have := Complex.abs_re_le_norm w
    linarith [(abs_le.mp this).1]
  have hre : ((1 + starRingEnd ℂ w) / 6).re = (1 + w.re) / 6 := by
    simp
  rw [hre]; linarith

/-- **Exact zero count in disc 1 (`‖z‖ < 1/4`) via Banach Fixed Point Theorem**:
    For every `m ≥ 1` and `k : ℕ`, `{z : ℂ | ‖z‖ < 1/4 ∧ P_disc1 m k z = 0}.ncard = k + m`. -/
public theorem disc1_zeros_ncard {m k : ℕ} (hm : 1 ≤ m) :
    ({z : ℂ | ‖z‖ < 1 / 4 ∧ P_disc1 m k z = 0}).ncard = k + m := by
  have hkm_pos : 1 ≤ k + m := by omega
  set α : ℝ := (k : ℝ) / ((k + m : ℕ) : ℝ)
  have hα_nn : 0 ≤ α := by positivity
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one (by positivity)]; push_cast; linarith
  -- Base contraction map g1(z) = (1/6) (1 + z) exp(α (log((1 - conj z)/6) + π i)).
  let E1 : ℂ → ℂ := fun z =>
    Complex.exp ((α : ℂ) * (Complex.log ((1 - starRingEnd ℂ z) / 6) + (Real.pi : ℂ) * Complex.I))
  let g1 : ℂ → ℂ := fun z => ((1 / 6 : ℝ) : ℂ) * (1 + z) * E1 z
  -- Key algebraic identity: (g1 z)^(k+m) = 6^{-(2k+m)} (1+z)^(k+m) (conj z - 1)^k for ‖z‖ ≤ 1/4!
  have hg1_pow : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
      (g1 z) ^ (k + m) = (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) *
        (1 + z) ^ (k + m) * (starRingEnd ℂ z - 1) ^ k := by
    intro z hz
    have hslit := one_sub_conj_div_six_mem_slitPlane hz
    have hne : (1 - starRingEnd ℂ z) / 6 ≠ 0 := Complex.slitPlane_ne_zero hslit
    dsimp only [g1, E1]
    rw [mul_pow, mul_pow, ← Complex.exp_natCast_mul]
    have hexp_eq : ((k + m : ℕ) : ℂ) *
        ((α : ℂ) * (Complex.log ((1 - starRingEnd ℂ z) / 6) + (Real.pi : ℂ) * Complex.I)) =
        (k : ℂ) * Complex.log ((1 - starRingEnd ℂ z) / 6) + (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp only [α]
      have hkm_ne : ((k + m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at hkm_ne ⊢; field_simp [hkm_ne]
    rw [hexp_eq, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_natCast_mul,
      Complex.exp_log hne, Complex.exp_pi_mul_I]
    have hneg : ((1 - starRingEnd ℂ z) / 6) ^ k * (-1 : ℂ) ^ k =
        ((6 : ℂ) ^ k)⁻¹ * (starRingEnd ℂ z - 1) ^ k := by
      rw [← mul_pow, show ((1 - starRingEnd ℂ z) / 6) * (-1) = (6 : ℂ)⁻¹ * (starRingEnd ℂ z - 1) by ring,
        mul_pow, inv_pow]
    rw [hneg]
    have h6 : (((1 / 6 : ℝ) : ℂ) ^ (k + m)) * ((6 : ℂ) ^ k)⁻¹ =
        (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) := by
      rw [show (-(2 * k + m : ℤ)) = -((2 * k + m : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast]
      push_cast
      rw [one_div, inv_pow, ← mul_inv, ← pow_add, show k + m + k = 2 * k + m by omega]
    linear_combination (1 + z) ^ (k + m) * (starRingEnd ℂ z - 1) ^ k * h6
  -- Bounds on ‖E1 z‖ ≤ 1 and ‖g1 z‖ ≤ 5/24 < 1/4 for ‖z‖ ≤ 1/4:
  have hE1_le : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖E1 z‖ ≤ 1 := by
    intro z hz
    have hne : (1 - starRingEnd ℂ z) / 6 ≠ 0 := Complex.slitPlane_ne_zero (one_sub_conj_div_six_mem_slitPlane hz)
    dsimp only [E1]
    rw [norm_cexp_real_mul_log_add_I hne]
    have hle1 : ‖(1 - starRingEnd ℂ z) / 6‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 : ‖1 - starRingEnd ℂ z‖ ≤ 5 / 4 := by
        calc ‖1 - starRingEnd ℂ z‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ z‖ := norm_sub_le _ _
          _ = 1 + ‖z‖ := by rw [norm_one, Complex.norm_conj]
          _ ≤ 5 / 4 := by linarith
      linarith
    exact Real.rpow_le_one (norm_nonneg _) hle1 hα_nn
  have hg1_ball : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖g1 z‖ < 1 / 4 := by
    intro z hz
    dsimp only [g1]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h1z : ‖1 + z‖ ≤ 5 / 4 := by
      calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 5 / 4 := by rw [norm_one]; linarith
    have hE := hE1_le z hz
    have hprod : (1 / 6 : ℝ) * ‖1 + z‖ * ‖E1 z‖ ≤ (1 / 6) * (5 / 4) * 1 := by gcongr
    linarith
  -- Lipschitz contraction bound on closedBall 0 (1/4): ‖g1 z₂ - g1 z₁‖ ≤ (1/2) * ‖z₂ - z₁‖!
  have hg1_lip : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ 1 / 4 → ‖z₂‖ ≤ 1 / 4 →
      ‖g1 z₂ - g1 z₁‖ ≤ (1 / 2 : ℝ) * ‖z₂ - z₁‖ := by
    intro z₁ z₂ hz₁ hz₂
    refine norm_sub_le_of_segment_deriv (by norm_num) ?_
    intro t ht
    set z := z₁ + (t : ℂ) * (z₂ - z₁)
    set v := z₂ - z₁
    have hz_norm : ‖z‖ ≤ 1 / 4 := by
      have hz_eq : z = ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂ := by dsimp [z]; push_cast; ring
      rw [hz_eq]
      calc ‖((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂‖
          ≤ ‖((1 - t : ℝ) : ℂ) * z₁‖ + ‖(t : ℂ) * z₂‖ := norm_add_le _ _
        _ = (1 - t) * ‖z₁‖ + t * ‖z₂‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * (1 / 4) + t * (1 / 4) := by nlinarith [ht.1, ht.2]
        _ = 1 / 4 := by ring
    have hslit := one_sub_conj_div_six_mem_slitPlane hz_norm
    have hseg : HasDerivAt (fun s : ℝ => 1 + (z₁ + (s : ℂ) * v)) v t :=
      (hasDerivAt_segment z₁ v t).const_add 1
    have hconj : HasDerivAt (fun s : ℝ => (1 - starRingEnd ℂ (z₁ + (s : ℂ) * v)) / 6)
        (-(starRingEnd ℂ v) / 6) t :=
      ((hasDerivAt_conj_segment z₁ v t).const_sub 1).div_const 6
    have hlog : HasDerivAt (fun s : ℝ => Complex.log ((1 - starRingEnd ℂ (z₁ + (s : ℂ) * v)) / 6))
        ((-(starRingEnd ℂ v) / 6) / ((1 - starRingEnd ℂ z) / 6)) t := by
      have h := ((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hconj
      exact h.congr_deriv (by simp [div_eq_mul_inv])
    have hE_deriv : HasDerivAt (fun s : ℝ => E1 (z₁ + (s : ℂ) * v))
        (E1 z * ((α : ℂ) * ((-(starRingEnd ℂ v) / 6) / ((1 - starRingEnd ℂ z) / 6)))) t := by
      have h := ((hlog.add_const ((Real.pi : ℂ) * Complex.I)).const_mul (α : ℂ)).cexp
      exact h.congr_deriv (by ring)
    have hfull := ((hseg.const_mul ((1 / 6 : ℝ) : ℂ)).fun_mul hE_deriv)
    refine ⟨_, hfull, ?_⟩
    have h1zb_ge : 3 / 4 ≤ ‖1 - starRingEnd ℂ z‖ := by
      have htri := norm_sub_le (1 - starRingEnd ℂ z) (-starRingEnd ℂ z)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, Complex.norm_conj, norm_one] at htri
      linarith
    have h1zb_ne : 1 - starRingEnd ℂ z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hdiv_eq : (-(starRingEnd ℂ v) / 6) / ((1 - starRingEnd ℂ z) / 6) =
        -(starRingEnd ℂ v) / (1 - starRingEnd ℂ z) := by
      field_simp [h1zb_ne]
    rw [hdiv_eq]
    have h1z_le : ‖1 + z‖ ≤ 5 / 4 := by
      calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 5 / 4 := by rw [norm_one]; linarith
    have hE_norm := hE1_le z hz_norm
    calc ‖((1 / 6 : ℝ) : ℂ) * v * E1 z + ((1 / 6 : ℝ) : ℂ) * (1 + z) *
            (E1 z * ((α : ℂ) * (-(starRingEnd ℂ v) / (1 - starRingEnd ℂ z))))‖
        ≤ ‖((1 / 6 : ℝ) : ℂ) * v * E1 z‖ +
          ‖((1 / 6 : ℝ) : ℂ) * (1 + z) * (E1 z * ((α : ℂ) * (-(starRingEnd ℂ v) / (1 - starRingEnd ℂ z))))‖ :=
          norm_add_le _ _
      _ = (1 / 6) * ‖v‖ * ‖E1 z‖ +
          (1 / 6) * ‖1 + z‖ * (‖E1 z‖ * (α * (‖v‖ / ‖1 - starRingEnd ℂ z‖))) := by
          simp only [norm_mul, norm_div, norm_neg, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6), Real.norm_of_nonneg hα_nn]
      _ ≤ (1 / 6) * ‖v‖ * 1 + (1 / 6) * (5 / 4) * (1 * (1 * (‖v‖ / (3 / 4)))) := by
          gcongr
      _ = (4 / 9 : ℝ) * ‖v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := by nlinarith [norm_nonneg v]
  -- Now apply Banach's Fixed Point Theorem on the complete metric space closedBall (0 : ℂ) (1/4)!
  let B := Metric.closedBall (0 : ℂ) (1 / 4)
  have : CompleteSpace B := completeSpace_coe_iff_isComplete.mpr Metric.isClosed_closedBall.isComplete
  have : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  let T : Fin (k + m) → B → B := fun j z =>
    ⟨rootOfUnity (k + m) j * g1 z.val, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_rootOfUnity, one_mul]
      exact le_of_lt (hg1_ball z.val (by simpa [B, Metric.mem_closedBall, dist_zero_right] using z.property))⟩
  have hT_contr : ∀ j : Fin (k + m), ContractingWith (1 / 2 : NNReal) (T j) := by
    intro j
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    change dist (rootOfUnity (k + m) j * g1 z₁.val) (rootOfUnity (k + m) j * g1 z₂.val) ≤
      (1 / 2 : ℝ) * dist z₁.val z₂.val
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_rootOfUnity, one_mul]
    have hz₁ : ‖z₁.val‖ ≤ 1 / 4 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using z₁.property
    have hz₂ : ‖z₂.val‖ ≤ 1 / 4 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using z₂.property
    simpa [norm_sub_rev] using hg1_lip z₂.val z₁.val hz₂ hz₁
  -- Each j : Fin (k + m) gives a unique fixed point z_j ∈ B with ‖z_j‖ < 1/4 and P_disc1 m k z_j = 0!
  let fp : Fin (k + m) → ℂ := fun j => (ContractingWith.fixedPoint (T j) (hT_contr j)).val
  have hfp_eq : ∀ j, fp j = rootOfUnity (k + m) j * g1 (fp j) := fun j =>
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt (hT_contr j)).symm
  have hfp_ball : ∀ j, ‖fp j‖ < 1 / 4 := by
    intro j
    have hz_le : ‖fp j‖ ≤ 1 / 4 := by
      simpa [fp, B, Metric.mem_closedBall, dist_zero_right] using (ContractingWith.fixedPoint (T j) (hT_contr j)).property
    rw [hfp_eq j, norm_mul, norm_rootOfUnity, one_mul]
    exact hg1_ball (fp j) hz_le
  have hfp_zero : ∀ j, P_disc1 m k (fp j) = 0 := by
    intro j
    unfold P_disc1
    rw [sub_eq_zero]
    calc (fp j) ^ (k + m)
        = (rootOfUnity (k + m) j * g1 (fp j)) ^ (k + m) := by rw [← hfp_eq j]
      _ = (rootOfUnity (k + m) j) ^ (k + m) * (g1 (fp j)) ^ (k + m) := mul_pow _ _ _
      _ = 1 * (g1 (fp j)) ^ (k + m) := by rw [rootOfUnity_pow hkm_pos j]
      _ = (g1 (fp j)) ^ (k + m) := one_mul _
      _ = _ := hg1_pow (fp j) (le_of_lt (hfp_ball j))
  -- g1 z ≠ 0 for ‖z‖ ≤ 1/4:
  have hg1_ne : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → g1 z ≠ 0 := by
    intro z hz
    dsimp only [g1, E1]
    have h1z : 1 + z ≠ 0 := by
      intro h; have : ‖z‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
      linarith
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) h1z) (Complex.exp_ne_zero _)
  -- fp is injective:
  have hfp_inj : Function.Injective fp := by
    intro j1 j2 heq
    have h1 := hfp_eq j1
    have h2 := hfp_eq j2
    rw [heq] at h1
    have hne := hg1_ne (fp j2) (le_of_lt (hfp_ball j2))
    exact rootOfUnity_injective hkm_pos (mul_right_cancel₀ hne (h1.symm.trans h2))
  -- Every zero in ‖z‖ < 1/4 equals fp j for some j:
  have hrange : Set.range fp = {z : ℂ | ‖z‖ < 1 / 4 ∧ P_disc1 m k z = 0} := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨hfp_ball j, hfp_zero j⟩
    · rintro ⟨hz_ball, hz_zero⟩
      have hz_le : ‖z‖ ≤ 1 / 4 := le_of_lt hz_ball
      have hg_ne := hg1_ne z hz_le
      have hpow_eq : (z / g1 z) ^ (k + m) = 1 := by
        rw [div_pow, hg1_pow z hz_le]
        have hz_eq : z ^ (k + m) = (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) *
            (1 + z) ^ (k + m) * (starRingEnd ℂ z - 1) ^ k := sub_eq_zero.mp hz_zero
        rw [hz_eq, div_self (by rw [← hg1_pow z hz_le]; exact pow_ne_zero _ hg_ne)]
      obtain ⟨j, hj⟩ := pow_eq_one_exists_rootOfUnity hkm_pos hpow_eq
      have hz_fp : z = rootOfUnity (k + m) j * g1 z := by
        have := (div_eq_iff hg_ne).mp hj
        exact this
      have hsub_fp : Function.IsFixedPt (T j) ⟨z, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz_le⟩ := by
        apply Subtype.ext
        exact hz_fp.symm
      have heq_sub := (hT_contr j).fixedPoint_unique hsub_fp
      exact ⟨j, (congrArg Subtype.val heq_sub).symm⟩
  rw [← hrange, Set.ncard_range_of_injective hfp_inj]
  simp

/-- **Exact zero count in disc 2 (`‖w‖ < 1/4`) via Banach Fixed Point Theorem**:
    For every `k ≥ m ≥ 1`, `{w : ℂ | ‖w‖ < 1/4 ∧ Q_disc2 m k w = 0}.ncard = k`. -/
public theorem disc2_zeros_ncard {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    ({w : ℂ | ‖w‖ < 1 / 4 ∧ Q_disc2 m k w = 0}).ncard = k := by
  have hk1 : 1 ≤ k := le_trans hm hk
  set β : ℝ := ((k + m : ℕ) : ℝ) / (k : ℝ)
  have hβ_ge1 : 1 ≤ β := by
    dsimp [β]; rw [one_le_div (by positivity)]; push_cast; linarith
  have hβ_le2 : β ≤ 2 := by
    dsimp [β]; rw [div_le_iff₀ (by positivity)]
    have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; linarith
  -- Conjugate of Q_disc2 m k w = 0 is: w^k = 6^{-(2k+m)} (1 + conj w)^(k+m) (1 - w)^k!
  let E2 : ℂ → ℂ := fun w =>
    Complex.exp ((β : ℂ) * Complex.log ((1 + starRingEnd ℂ w) / 6))
  let g2 : ℂ → ℂ := fun w => ((1 / 6 : ℝ) : ℂ) * (1 - w) * E2 w
  have hg2_pow : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 →
      (g2 w) ^ k = (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) *
        (1 + starRingEnd ℂ w) ^ (k + m) * (1 - w) ^ k := by
    intro w hw
    have hslit := one_add_conj_div_six_mem_slitPlane hw
    have hne : (1 + starRingEnd ℂ w) / 6 ≠ 0 := Complex.slitPlane_ne_zero hslit
    dsimp only [g2, E2]
    rw [mul_pow, mul_pow, ← Complex.exp_natCast_mul]
    have hexp_eq : (k : ℂ) * ((β : ℂ) * Complex.log ((1 + starRingEnd ℂ w) / 6)) =
        ((k + m : ℕ) : ℂ) * Complex.log ((1 + starRingEnd ℂ w) / 6) := by
      dsimp only [β]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hk_ne]
    rw [hexp_eq, Complex.exp_natCast_mul, Complex.exp_log hne, div_pow]
    have h6 : (((1 / 6 : ℝ) : ℂ) ^ k) * ((6 : ℂ) ^ (k + m))⁻¹ =
        (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) := by
      rw [show (-(2 * k + m : ℤ)) = -((2 * k + m : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast]
      push_cast
      rw [one_div, inv_pow, ← mul_inv, ← pow_add, show k + (k + m) = 2 * k + m by omega]
    linear_combination (1 + starRingEnd ℂ w) ^ (k + m) * (1 - w) ^ k * h6
  have hE2_le : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖E2 w‖ ≤ 5 / 24 := by
    intro w hw
    have hne : (1 + starRingEnd ℂ w) / 6 ≠ 0 := Complex.slitPlane_ne_zero (one_add_conj_div_six_mem_slitPlane hw)
    dsimp only [E2]
    have hnorm : ‖Complex.exp ((β : ℂ) * Complex.log ((1 + starRingEnd ℂ w) / 6))‖ =
        ‖(1 + starRingEnd ℂ w) / 6‖ ^ β := by
      simpa using norm_cexp_real_mul_log_add_I (α := β) (β := 0) hne
    rw [hnorm]
    have hle : ‖(1 + starRingEnd ℂ w) / 6‖ ≤ 5 / 24 := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 : ‖1 + starRingEnd ℂ w‖ ≤ 5 / 4 := by
        calc ‖1 + starRingEnd ℂ w‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w‖ := norm_add_le _ _
          _ = 1 + ‖w‖ := by rw [norm_one, Complex.norm_conj]
          _ ≤ 5 / 4 := by linarith
      linarith
    calc ‖(1 + starRingEnd ℂ w) / 6‖ ^ β
        ≤ (5 / 24 : ℝ) ^ β := Real.rpow_le_rpow (norm_nonneg _) hle (by linarith)
      _ ≤ (5 / 24 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ_ge1
      _ = 5 / 24 := Real.rpow_one _
  have hg2_ball : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖g2 w‖ < 1 / 4 := by
    intro w hw
    dsimp only [g2]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h1w : ‖1 - w‖ ≤ 5 / 4 := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 5 / 4 := by rw [norm_one]; linarith
    have hE := hE2_le w hw
    have hprod : (1 / 6 : ℝ) * ‖1 - w‖ * ‖E2 w‖ ≤ (1 / 6) * (5 / 4) * (5 / 24) := by gcongr
    linarith
  have hg2_lip : ∀ w₁ w₂ : ℂ, ‖w₁‖ ≤ 1 / 4 → ‖w₂‖ ≤ 1 / 4 →
      ‖g2 w₂ - g2 w₁‖ ≤ (1 / 2 : ℝ) * ‖w₂ - w₁‖ := by
    intro w₁ w₂ hw₁ hw₂
    refine norm_sub_le_of_segment_deriv (by norm_num) ?_
    intro t ht
    set w := w₁ + (t : ℂ) * (w₂ - w₁)
    set v := w₂ - w₁
    have hw_norm : ‖w‖ ≤ 1 / 4 := by
      have hw_eq : w = ((1 - t : ℝ) : ℂ) * w₁ + (t : ℂ) * w₂ := by dsimp [w]; push_cast; ring
      rw [hw_eq]
      calc ‖((1 - t : ℝ) : ℂ) * w₁ + (t : ℂ) * w₂‖
          ≤ ‖((1 - t : ℝ) : ℂ) * w₁‖ + ‖(t : ℂ) * w₂‖ := norm_add_le _ _
        _ = (1 - t) * ‖w₁‖ + t * ‖w₂‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * (1 / 4) + t * (1 / 4) := by nlinarith [ht.1, ht.2]
        _ = 1 / 4 := by ring
    have hslit := one_add_conj_div_six_mem_slitPlane hw_norm
    have hseg : HasDerivAt (fun s : ℝ => 1 - (w₁ + (s : ℂ) * v)) (-v) t :=
      (hasDerivAt_segment w₁ v t).const_sub 1
    have hconj : HasDerivAt (fun s : ℝ => (1 + starRingEnd ℂ (w₁ + (s : ℂ) * v)) / 6)
        ((starRingEnd ℂ v) / 6) t :=
      ((hasDerivAt_conj_segment w₁ v t).const_add 1).div_const 6
    have hlog : HasDerivAt (fun s : ℝ => Complex.log ((1 + starRingEnd ℂ (w₁ + (s : ℂ) * v)) / 6))
        (((starRingEnd ℂ v) / 6) / ((1 + starRingEnd ℂ w) / 6)) t := by
      have h := ((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hconj
      exact h.congr_deriv (by simp [div_eq_mul_inv])
    have hE_deriv : HasDerivAt (fun s : ℝ => E2 (w₁ + (s : ℂ) * v))
        (E2 w * ((β : ℂ) * (((starRingEnd ℂ v) / 6) / ((1 + starRingEnd ℂ w) / 6)))) t := by
      have h := (hlog.const_mul (β : ℂ)).cexp
      exact h.congr_deriv (by ring)
    have hfull := ((hseg.const_mul ((1 / 6 : ℝ) : ℂ)).fun_mul hE_deriv)
    refine ⟨_, hfull, ?_⟩
    have h1wb_ge : 3 / 4 ≤ ‖1 + starRingEnd ℂ w‖ := by
      have htri := norm_sub_le (1 + starRingEnd ℂ w) (starRingEnd ℂ w)
      rw [add_sub_cancel_right, Complex.norm_conj, norm_one] at htri
      linarith
    have h1wb_ne : 1 + starRingEnd ℂ w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hdiv_eq : ((starRingEnd ℂ v) / 6) / ((1 + starRingEnd ℂ w) / 6) =
        starRingEnd ℂ v / (1 + starRingEnd ℂ w) := by
      field_simp [h1wb_ne]
    rw [hdiv_eq]
    have h1w_le : ‖1 - w‖ ≤ 5 / 4 := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 5 / 4 := by rw [norm_one]; linarith
    have hE_norm := hE2_le w hw_norm
    calc ‖((1 / 6 : ℝ) : ℂ) * (-v) * E2 w + ((1 / 6 : ℝ) : ℂ) * (1 - w) *
            (E2 w * ((β : ℂ) * (starRingEnd ℂ v / (1 + starRingEnd ℂ w))))‖
        ≤ ‖((1 / 6 : ℝ) : ℂ) * (-v) * E2 w‖ +
          ‖((1 / 6 : ℝ) : ℂ) * (1 - w) * (E2 w * ((β : ℂ) * (starRingEnd ℂ v / (1 + starRingEnd ℂ w))))‖ :=
          norm_add_le _ _
      _ = (1 / 6) * ‖v‖ * ‖E2 w‖ +
          (1 / 6) * ‖1 - w‖ * (‖E2 w‖ * (β * (‖v‖ / ‖1 + starRingEnd ℂ w‖))) := by
          simp only [norm_mul, norm_div, norm_neg, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6),
            Real.norm_of_nonneg (by linarith : 0 ≤ β)]
      _ ≤ (1 / 6) * ‖v‖ * (5 / 24) + (1 / 6) * (5 / 4) * ((5 / 24) * (2 * (‖v‖ / (3 / 4)))) := by
          gcongr
      _ = (65 / 432 : ℝ) * ‖v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := by nlinarith [norm_nonneg v]
  let B := Metric.closedBall (0 : ℂ) (1 / 4)
  have : CompleteSpace B := completeSpace_coe_iff_isComplete.mpr Metric.isClosed_closedBall.isComplete
  have : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  let S : Fin k → B → B := fun j w =>
    ⟨rootOfUnity k j * g2 w.val, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_rootOfUnity, one_mul]
      exact le_of_lt (hg2_ball w.val (by simpa [B, Metric.mem_closedBall, dist_zero_right] using w.property))⟩
  have hS_contr : ∀ j : Fin k, ContractingWith (1 / 2 : NNReal) (S j) := by
    intro j
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    change dist (rootOfUnity k j * g2 w₁.val) (rootOfUnity k j * g2 w₂.val) ≤ (1 / 2 : ℝ) * dist w₁.val w₂.val
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_rootOfUnity, one_mul]
    have hw₁ : ‖w₁.val‖ ≤ 1 / 4 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using w₁.property
    have hw₂ : ‖w₂.val‖ ≤ 1 / 4 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using w₂.property
    simpa [norm_sub_rev] using hg2_lip w₂.val w₁.val hw₂ hw₁
  let fp : Fin k → ℂ := fun j => (ContractingWith.fixedPoint (S j) (hS_contr j)).val
  have hfp_eq : ∀ j, fp j = rootOfUnity k j * g2 (fp j) := fun j =>
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt (hS_contr j)).symm
  have hfp_ball : ∀ j, ‖fp j‖ < 1 / 4 := by
    intro j
    have hw_le : ‖fp j‖ ≤ 1 / 4 := by
      simpa [fp, B, Metric.mem_closedBall, dist_zero_right] using (ContractingWith.fixedPoint (S j) (hS_contr j)).property
    rw [hfp_eq j, norm_mul, norm_rootOfUnity, one_mul]
    exact hg2_ball (fp j) hw_le
  have hQ_conj_iff : ∀ w : ℂ, Q_disc2 m k w = 0 ↔
      w ^ k = (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ) *
        (1 + starRingEnd ℂ w) ^ (k + m) * (1 - w) ^ k := by
    intro w
    unfold Q_disc2
    rw [sub_eq_zero]
    constructor
    · intro h
      have hc := congrArg (starRingEnd ℂ) h
      simp only [map_pow, map_mul, map_add, map_sub, map_one, Complex.conj_ofReal,
        starRingEnd_self_apply] at hc
      exact hc
    · intro h
      have hc := congrArg (starRingEnd ℂ) h
      simp only [map_pow, map_mul, map_add, map_sub, map_one, Complex.conj_ofReal,
        starRingEnd_self_apply] at hc
      exact hc
  have hfp_zero : ∀ j, Q_disc2 m k (fp j) = 0 := by
    intro j
    rw [hQ_conj_iff]
    calc (fp j) ^ k
        = (rootOfUnity k j * g2 (fp j)) ^ k := by rw [← hfp_eq j]
      _ = (rootOfUnity k j) ^ k * (g2 (fp j)) ^ k := mul_pow _ _ _
      _ = 1 * (g2 (fp j)) ^ k := by rw [rootOfUnity_pow hk1 j]
      _ = (g2 (fp j)) ^ k := one_mul _
      _ = _ := hg2_pow (fp j) (le_of_lt (hfp_ball j))
  have hg2_ne : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → g2 w ≠ 0 := by
    intro w hw
    dsimp only [g2, E2]
    have h1w : 1 - w ≠ 0 := by
      intro h; have : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
      linarith
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) h1w) (Complex.exp_ne_zero _)
  have hfp_inj : Function.Injective fp := by
    intro j1 j2 heq
    have h1 := hfp_eq j1
    have h2 := hfp_eq j2
    rw [heq] at h1
    have hne := hg2_ne (fp j2) (le_of_lt (hfp_ball j2))
    exact rootOfUnity_injective hk1 (mul_right_cancel₀ hne (h1.symm.trans h2))
  have hrange : Set.range fp = {w : ℂ | ‖w‖ < 1 / 4 ∧ Q_disc2 m k w = 0} := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨hfp_ball j, hfp_zero j⟩
    · rintro ⟨hw_ball, hw_zero⟩
      have hw_le : ‖w‖ ≤ 1 / 4 := le_of_lt hw_ball
      have hg_ne := hg2_ne w hw_le
      have hpow_eq : (w / g2 w) ^ k = 1 := by
        rw [div_pow, hg2_pow w hw_le, ← (hQ_conj_iff w).mp hw_zero,
          div_self (pow_ne_zero k (Q_disc2_zero_ne_zero hk1 hw_zero))]
      obtain ⟨j, hj⟩ := pow_eq_one_exists_rootOfUnity hk1 hpow_eq
      have hw_fp : w = rootOfUnity k j * g2 w := (div_eq_iff hg_ne).mp hj
      have hsub_fp : Function.IsFixedPt (S j) ⟨w, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hw_le⟩ := by
        apply Subtype.ext
        exact hw_fp.symm
      have heq_sub := (hS_contr j).fixedPoint_unique hsub_fp
      exact ⟨j, (congrArg Subtype.val heq_sub).symm⟩
  rw [← hrange, Set.ncard_range_of_injective hfp_inj]
  simp

/-- **Exact Dolbeault eigenvalue equation for `s` in the second chart `U₁ = {[w : 1]}` (including `[0 : 1]`)**:
    In the chart `[w : 1]` with holomorphic frame `Z₁^m`, `□_m (s([w : 1])) = 2k(k + m + 1) s([w : 1])`
    for all `k, m : ℕ` and all `w : ℂ` (in particular at `w = 0`, corresponding to `[0 : 1]`). -/
public theorem boxCP1_chart2_cp1Section (m k : ℕ) (w : ℂ) :
    boxCP1 m (fun u => cp1Section m k u 1) w =
      (2 * k * (k + m + 1) : ℂ) * cp1Section m k w 1 := by
  set c : ℂ := (((6 : ℝ) ^ (-(2 * k + m : ℤ)) : ℝ) : ℂ)
  let Q : ℂ → ℂ := fun u => (starRingEnd ℂ u) ^ k - c * (1 + u) ^ (k + m) * (1 - starRingEnd ℂ u) ^ k
  let Qw : ℂ → ℂ := fun u =>
    -c * (((k + m : ℕ) : ℂ) * (1 + u) ^ (k + m - 1)) * (1 - starRingEnd ℂ u) ^ k
  let Qwb : ℂ → ℂ := fun u =>
    (k : ℂ) * (starRingEnd ℂ u) ^ (k - 1) +
      c * (1 + u) ^ (k + m) * ((k : ℂ) * (1 - starRingEnd ℂ u) ^ (k - 1))
  let Qwwb : ℂ :=
    c * (((k + m : ℕ) : ℂ) * (1 + w) ^ (k + m - 1)) * ((k : ℂ) * (1 - starRingEnd ℂ w) ^ (k - 1))
  have hQ : ∀ u, HasWirtinger Q (Qw u) (Qwb u) u := by
    intro u
    have h1 := (hasWirtinger_conj u).pow k
    have h2 := ((hasWirtinger_const 1 u).add (hasWirtinger_id u)).pow (k + m)
    have h3 := ((hasWirtinger_const 1 u).sub (hasWirtinger_conj u)).pow k
    have h23 := (h2.const_mul c).mul h3
    convert h1.sub h23 using 1 <;> dsimp [Qw, Qwb] <;> ring
  have hQwb : HasWirtinger Qwb Qwwb (dzbar Qwb w) w := by
    have h1 := ((hasWirtinger_conj w).pow (k - 1)).const_mul (k : ℂ)
    have h2 := ((hasWirtinger_const 1 w).add (hasWirtinger_id w)).pow (k + m)
    have h3 := ((hasWirtinger_const 1 w).sub (hasWirtinger_conj w)).pow (k - 1)
    have h23 := (h2.const_mul c).mul (h3.const_mul (k : ℂ))
    have hfull := h1.add h23
    have hdzb := hfull.dzbar_eq
    have hfun : (fun u => (k : ℂ) * (starRingEnd ℂ u) ^ (k - 1) +
        c * (1 + u) ^ (k + m) * ((k : ℂ) * (1 - starRingEnd ℂ u) ^ (k - 1))) = Qwb := rfl
    rw [hfun] at hdzb
    rw [hdzb]
    convert hfull using 1
    dsimp [Qwwb]; ring
  have hsec_eq : (fun u => cp1Section m k u 1) =
      (fun u => Q u * ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) ^ (-(k : ℤ))) := by
    ext u
    unfold cp1Section Q
    dsimp only [c]
    simp only [map_one, one_pow, one_mul, norm_one, zpow_neg, zpow_natCast, div_eq_mul_inv,
      add_comm (‖u‖ ^ 2) 1, add_comm u 1]
  have hsec_pt : cp1Section m k w 1 = Q w * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ (-(k : ℤ)) :=
    congrFun hsec_eq w
  rw [hsec_eq, hsec_pt, ← sub_eq_zero, boxCP1_div_pow_eq m k hQ hQwb]
  suffices hzero : -((1 + ‖w‖ ^ 2 : ℝ) : ℂ) * Qwwb + (k : ℂ) * w * Qw w +
      ((k + m : ℕ) : ℂ) * starRingEnd ℂ w * Qwb w - (k : ℂ) * ((k + m : ℕ) : ℂ) * Q w = 0 by
    rw [hzero, mul_zero]
  dsimp only [Q, Qw, Qwb, Qwwb]
  rw [ofReal_one_add_norm_sq]
  cases k with
  | zero => simp
  | succ k' =>
    have hkm : k' + 1 + m - 1 = k' + m := by omega
    have hkm_eq : k' + 1 + m = (k' + m) + 1 := by omega
    simp only [hkm, Nat.add_sub_cancel]
    rw [hkm_eq, pow_succ' (starRingEnd ℂ w) k', pow_succ' (1 + w) (k' + m),
      pow_succ' (1 - starRingEnd ℂ w) k']
    ring

/-! ### Global Quotient Model of `ℂℙ¹` and Exact Zero Set Cardinality `2k + m` -/

/-- Nonzero complex pairs `(Z₀, Z₁) ∈ ℂ² \ {(0, 0)}`. -/
public abbrev NonzeroC2 : Type := {p : ℂ × ℂ // p.1 ≠ 0 ∨ p.2 ≠ 0}

/-- Projective equivalence `(Z₀, Z₁) ~ (W₀, W₁)` iff `(W₀, W₁) = (α Z₀, α Z₁)` for some `α ≠ 0`. -/
public def cp1Setoid : Setoid NonzeroC2 where
  r p q := ∃ α : ℂ, α ≠ 0 ∧ q.val.1 = α * p.val.1 ∧ q.val.2 = α * p.val.2
  iseqv := {
    refl := fun p => ⟨1, one_ne_zero, by simp, by simp⟩
    symm := by
      rintro p q ⟨α, hα, h1, h2⟩
      refine ⟨α⁻¹, inv_ne_zero hα, ?_, ?_⟩
      · rw [h1, inv_mul_cancel_left₀ hα]
      · rw [h2, inv_mul_cancel_left₀ hα]
    trans := by
      rintro p q r ⟨α, hα, h1, h2⟩ ⟨β, hβ, k1, k2⟩
      exact ⟨β * α, mul_ne_zero hβ hα, by rw [k1, h1, mul_assoc], by rw [k2, h2, mul_assoc]⟩
  }

/-- The complex projective line `ℂℙ¹ = (ℂ² \ {(0, 0)}) / ℂˣ` as an explicit quotient type. -/
public def CP1 : Type := Quotient cp1Setoid

/-- Homogeneous coordinates `[Z₀ : Z₁] ∈ ℂℙ¹`. -/
public def mkCP1 (Z0 Z1 : ℂ) (h : Z0 ≠ 0 ∨ Z1 ≠ 0) : CP1 :=
  Quotient.mk cp1Setoid ⟨(Z0, Z1), h⟩

/-- Chart 1 embedding `z ↦ [1 : z] ∈ ℂℙ¹`. -/
public def chart1CP1 (z : ℂ) : CP1 :=
  mkCP1 1 z (Or.inl one_ne_zero)

/-- Chart 2 embedding `w ↦ [w : 1] ∈ ℂℙ¹`. -/
public def chart2CP1 (w : ℂ) : CP1 :=
  mkCP1 w 1 (Or.inr one_ne_zero)

public lemma chart1CP1_injective : Function.Injective chart1CP1 := by
  intro z1 z2 h
  rcases Quotient.exact h with ⟨α, _, hα1, hαz⟩
  dsimp at hα1 hαz
  have h1 : α = 1 := by simpa using hα1.symm
  rw [h1, one_mul] at hαz
  exact hαz.symm

public lemma chart2CP1_injective : Function.Injective chart2CP1 := by
  intro w1 w2 h
  rcases Quotient.exact h with ⟨α, _, hαw, hα1⟩
  dsimp at hαw hα1
  have h1 : α = 1 := by simpa using hα1.symm
  rw [h1, one_mul] at hαw
  exact hαw.symm

/-- Every point of `ℂℙ¹` lies in `U₀ = {[1 : z]}` or `U₁ = {[w : 1]}` (open cover of `ℂℙ¹`). -/
public theorem cp1_cover (p : CP1) : (∃ z : ℂ, p = chart1CP1 z) ∨ (∃ w : ℂ, p = chart2CP1 w) := by
  refine Quotient.inductionOn p fun ⟨⟨Z0, Z1⟩, hZ⟩ => ?_
  rcases hZ with h0 | h1
  · left
    refine ⟨Z1 / Z0, Quotient.sound ⟨Z0⁻¹, inv_ne_zero h0, ?_, ?_⟩⟩
    · dsimp; exact (inv_mul_cancel₀ h0).symm
    · dsimp; rw [div_eq_inv_mul]
  · right
    refine ⟨Z0 / Z1, Quotient.sound ⟨Z1⁻¹, inv_ne_zero h1, ?_, ?_⟩⟩
    · dsimp; rw [div_eq_inv_mul]
    · dsimp; exact (inv_mul_cancel₀ h1).symm

/-- Well-defined zero predicate `[Z₀ : Z₁] ∈ Z(s)` on the quotient `ℂℙ¹`, lifted via homogeneity. -/
public def cp1IsZero (m k : ℕ) : CP1 → Prop :=
  Quotient.lift (fun p : NonzeroC2 => cp1Section m k p.val.1 p.val.2 = 0) (by
    intro p q ⟨α, hα, h1, h2⟩
    dsimp
    rw [h1, h2, cp1Section_homogeneous m k hα, mul_eq_zero]
    have hαm : α ^ m ≠ 0 := pow_ne_zero m hα
    simp [hαm])

/-- The global zero set `Z(s) ⊆ ℂℙ¹`. -/
public def cp1ZeroSet (m k : ℕ) : Set CP1 :=
  {p : CP1 | cp1IsZero m k p}

/-- Exact global decomposition and cardinality `#Z(s) = 2k + m` on the quotient `ℂℙ¹`! -/
public theorem cp1ZeroSet_ncard {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    cp1ZeroSet m k =
      chart1CP1 '' {z : ℂ | ‖z‖ < 1 / 4 ∧ P_disc1 m k z = 0} ∪
      chart2CP1 '' {w : ℂ | ‖w‖ < 1 / 4 ∧ Q_disc2 m k w = 0} ∧
    Disjoint (chart1CP1 '' {z : ℂ | ‖z‖ < 1 / 4 ∧ P_disc1 m k z = 0})
             (chart2CP1 '' {w : ℂ | ‖w‖ < 1 / 4 ∧ Q_disc2 m k w = 0}) ∧
    (cp1ZeroSet m k).Finite ∧
    (cp1ZeroSet m k).ncard = 2 * k + m := by
  set S1 := {z : ℂ | ‖z‖ < 1 / 4 ∧ P_disc1 m k z = 0}
  set S2 := {w : ℂ | ‖w‖ < 1 / 4 ∧ Q_disc2 m k w = 0}
  have hS1_card : S1.ncard = k + m := disc1_zeros_ncard hm
  have hS2_card : S2.ncard = k := disc2_zeros_ncard hm hk
  have hS1_fin : S1.Finite := by
    by_contra hinf
    have h0 := Set.Infinite.ncard hinf
    omega
  have hS2_fin : S2.Finite := by
    by_contra hinf
    have h0 := Set.Infinite.ncard hinf
    have hk1 : 1 ≤ k := le_trans hm hk
    omega
  have heq : cp1ZeroSet m k = chart1CP1 '' S1 ∪ chart2CP1 '' S2 := by
    ext p
    constructor
    · intro hp
      refine Quotient.inductionOn p (fun ⟨⟨Z0, Z1⟩, hZ⟩ hp' => ?_) hp
      change cp1Section m k Z0 Z1 = 0 at hp'
      rcases cp1Section_zero_in_discs hm hZ hp' with ⟨h0, hlt1⟩ | ⟨h1, hlt2⟩
      · left
        refine ⟨Z1 / Z0, ⟨hlt1, ?_⟩, ?_⟩
        · rw [← cp1Section_chart1_zero_iff]
          have hhom := cp1Section_homogeneous m k (inv_ne_zero h0) Z0 Z1
          rw [inv_mul_cancel₀ h0, ← div_eq_inv_mul, hp', mul_zero] at hhom
          exact hhom
        · exact Quotient.sound ⟨Z0, h0, by dsimp; rw [mul_one], by dsimp; exact (mul_div_cancel₀ Z1 h0).symm⟩
      · right
        refine ⟨Z0 / Z1, ⟨hlt2, ?_⟩, ?_⟩
        · rw [← cp1Section_chart2_zero_iff]
          have hhom := cp1Section_homogeneous m k (inv_ne_zero h1) Z0 Z1
          rw [inv_mul_cancel₀ h1, ← div_eq_inv_mul, hp', mul_zero] at hhom
          exact hhom
        · exact Quotient.sound ⟨Z1, h1, by dsimp; exact (mul_div_cancel₀ Z0 h1).symm, by dsimp; rw [mul_one]⟩
    · rintro (⟨z, ⟨_, hz0⟩, rfl⟩ | ⟨w, ⟨_, hw0⟩, rfl⟩)
      · change cp1Section m k 1 z = 0
        exact (cp1Section_chart1_zero_iff m k z).mpr hz0
      · change cp1Section m k w 1 = 0
        exact (cp1Section_chart2_zero_iff m k w).mpr hw0
  have hdisj : Disjoint (chart1CP1 '' S1) (chart2CP1 '' S2) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hz_lt, _⟩, rfl⟩ ⟨w, ⟨hw_lt, _⟩, heq_pt⟩
    rcases Quotient.exact heq_pt with ⟨α, _, hαw, hα1⟩
    dsimp at hαw hα1
    have h1 : 1 = α * w := hαw
    have hz : z = α := by simpa using hα1
    have hprod : ‖z‖ * ‖w‖ = 1 := by
      rw [← norm_mul, hz, ← h1, norm_one]
    have hlt : ‖z‖ * ‖w‖ < (1 / 4) * (1 / 4) :=
      mul_lt_mul'' hz_lt hw_lt (norm_nonneg z) (norm_nonneg w)
    linarith
  have hfin1 : (chart1CP1 '' S1).Finite := hS1_fin.image _
  have hfin2 : (chart2CP1 '' S2).Finite := hS2_fin.image _
  have hfin : (cp1ZeroSet m k).Finite := by rw [heq]; exact hfin1.union hfin2
  refine ⟨heq, hdisj, hfin, ?_⟩
  rw [heq, Set.ncard_union_eq hdisj hfin1 hfin2,
    Set.ncard_image_of_injective S1 chart1CP1_injective,
    Set.ncard_image_of_injective S2 chart2CP1_injective, hS1_card, hS2_card]
  omega

/-! ### Theorem 2 and Disproof of Linear Lower Bound on `ℂℙ¹` -/

/-- **Theorem 2** of *Counterexamples to Eigenvalue Bounds on Zero-Set Volumes of Dolbeault Eigensections*:
    On `ℂℙ¹ = (ℂ² \ {0}) / ℂˣ` with Fubini-Study metric `g = |dz|²/(1+|z|²)²` and the standard positive
    Hermitian metric `h = (1+|z|²)^{-m}` on `𝒪(m)`, for every pair of integers `k ≥ m ≥ 1`, the section
    `cp1Section m k` satisfies:
    1. Homogeneity of degree `m` (`s(α Z₀, α Z₁) = α^m s(Z₀, Z₁)`);
    2. Exact eigenvalue equation `□_m s = 2k(k + m + 1) s` on BOTH standard affine charts `U₀ = {[1 : z]}`
       and `U₁ = {[w : 1]}` (which cover `ℂℙ¹`, including `[0 : 1]`);
    3. All zeros lie inside the two disjoint discs `D₀ = {[1 : z] | |z| < 1/4}` and `D₁ = {[w : 1] | |w| < 1/4}`;
    4. Exactly `k + m` zeros in `D₀` (each simple with positive real Jacobian, index `+1`) and
       `k` zeros in `D₁` (each simple with negative real Jacobian, index `-1`), so the global zero set
       `cp1ZeroSet m k ⊆ CP1` is finite of exact cardinality `(cp1ZeroSet m k).ncard = 2k + m`. -/
public theorem theorem2_projective_line {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    (∀ α : ℂ, α ≠ 0 → ∀ Z0 Z1 : ℂ, cp1Section m k (α * Z0) (α * Z1) = α ^ m * cp1Section m k Z0 Z1) ∧
    (∀ z : ℂ, boxCP1 m (fun w => cp1Section m k 1 w) z =
      (2 * k * (k + m + 1) : ℂ) * cp1Section m k 1 z) ∧
    (∀ w : ℂ, boxCP1 m (fun u => cp1Section m k u 1) w =
      (2 * k * (k + m + 1) : ℂ) * cp1Section m k w 1) ∧
    (∀ Z0 Z1 : ℂ, (Z0 ≠ 0 ∨ Z1 ≠ 0) → cp1Section m k Z0 Z1 = 0 →
      (Z0 ≠ 0 ∧ ‖Z1 / Z0‖ < 1 / 4) ∨ (Z1 ≠ 0 ∧ ‖Z0 / Z1‖ < 1 / 4)) ∧
    ({z : ℂ | ‖z‖ < 1 / 4 ∧ P_disc1 m k z = 0}.ncard = k + m ∧
      ∀ z, ‖z‖ < 1 / 4 → P_disc1 m k z = 0 → 0 < realJac (P_disc1 m k) z) ∧
    ({w : ℂ | ‖w‖ < 1 / 4 ∧ Q_disc2 m k w = 0}.ncard = k ∧
      ∀ w, ‖w‖ < 1 / 4 → Q_disc2 m k w = 0 → realJac (Q_disc2 m k) w < 0) ∧
    (cp1ZeroSet m k).ncard = 2 * k + m := by
  refine ⟨fun α hα Z0 Z1 => cp1Section_homogeneous m k hα Z0 Z1,
    fun z => boxCP1_cp1Section m k z,
    fun w => boxCP1_chart2_cp1Section m k w,
    fun Z0 Z1 hZ hz => cp1Section_zero_in_discs hm hZ hz,
    ⟨disc1_zeros_ncard hm, fun z hzb hzz => (disc1_zero_pos_jac hm hk hzb hzz).2⟩,
    ⟨disc2_zeros_ncard hm hk, fun w hwb hwz => (disc2_zero_neg_jac hm hk hwb hwz).2⟩,
    (cp1ZeroSet_ncard hm hk).2.2.2⟩

/-- **Disproof of the lower bound on `ℂℙ¹` even with `λ` in place of `λ²` (p. 8)**:
    For every `k ≥ m ≥ 1`, `#Z(s) / (2k(k + m + 1)) = (2k + m) / (2k(k + m + 1)) ≤ 3 / (2k) → 0`. -/
public theorem cp1_zero_count_ratio_le {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    ((2 * k + m : ℕ) : ℝ) / ((2 * k * (k + m + 1) : ℕ) : ℝ) ≤ 3 / (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (le_trans hm hk)
  have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

public theorem disproof_lower_bound_linear_CP1 {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, m ≤ k ∧
      ((2 * k + m : ℕ) : ℝ) < c * ((2 * k * (k + m + 1) : ℕ) : ℝ) := by
  obtain ⟨k0, hk0⟩ := exists_nat_gt (3 / (2 * c))
  set k := max m k0
  have hmk : m ≤ k := le_max_left m k0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (le_trans hm hmk)
  have hk_gt : 3 / (2 * c) < (k : ℝ) := lt_of_lt_of_le hk0 (Nat.cast_le.mpr (le_max_right m k0))
  have h3c : 3 / (2 * (k : ℝ)) < c := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 3 < (k : ℝ) * (2 * c) := (div_lt_iff₀ (by positivity)).mp hk_gt
    linarith
  have hrat := cp1_zero_count_ratio_le hm hmk
  have hlt : ((2 * k + m : ℕ) : ℝ) / ((2 * k * (k + m + 1) : ℕ) : ℝ) < c :=
    lt_of_le_of_lt hrat h3c
  refine ⟨k, hmk, ?_⟩
  have hden : (0 : ℝ) < ((2 * k * (k + m + 1) : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hden] at hlt
  linarith

end YauEigenZero
