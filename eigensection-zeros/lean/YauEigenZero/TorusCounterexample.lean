module

public import YauEigenZero.MetricAndLevels
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Tactic

/-!
# Sections 3–5 & Theorem 1: Dolbeault Eigensections on `B × ℂℙ¹` and Disproof of Yau's Problem 2019004

This file formalizes Sections 3, 4, and 5 and **Theorem 1** of *Zero Sets of Dolbeault Eigensections*:
* The scalar Dolbeault Laplacian `boxB` on `B = (ℝ/2πℤ)⁴` with the Kähler metric `g_B` (eq. (3),(5));
* Exact eigenfunction identities for `F(x) e^{i(y + kv)}` and `e^{i(u + kv)}`, and for the family of
  sections `s_t` (eq. (6)) and endpoint section `s_end` with eigenvalue `(1 + k²)/2`;
* Transversality of every `s_t` (`t > 0`, `N ≥ 1`) and of `s_end` at every zero (Section 4);
* Sheet volume density `sheetDensity` (eq. (10)) and exact 4-volume `zeroSetVolume` (eq. (11));
* Triangle-inequality regular-sheet window and exact Fubini-Study unit disc area `π/2`, giving the
  unboundedness lower bound `zeroSetVolume m N t ≥ 8 π³ N` for `t ≥ 200 e^{2πN}` (eq. (9));
* Integrable domination bound `1 ≤ ρ(t) ≤ 100(1+t)² ρ(1)` (Section 5, p. 6), 2D integrability of
  `ρ(1) * gB_xx` via AM-GM separation of variables, continuity on `(0, ∞)`, and `lim_{t ↓ 0} V(t) = m Vol(B)`;
* **Theorem 1** (`theorem1_half_line_range`): for all `m, k ≥ 1`, the volumes of transverse eigensections
  with eigenvalue `(1 + k²)/2` fill the entire closed half-line `[m Vol(B), ∞)`;
* **Disproof of Yau's Problem 2019004**: disproving the upper bound, the lower bound (even for any
  bound growing to `∞` in the eigenvalue), and showing any ratio `r > 0` between powers `m, j` occurs.
-/

namespace YauEigenZero

open Real Complex Set Filter Topology MeasureTheory ENNReal

/-! ### Section 3: The Dolbeault Laplacian `□_B` and Eigensections `s_t` -/

/-- Second partial derivative with respect to the 1st coordinate `x`. -/
@[expose] public noncomputable def dxx (ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (x y u v : ℝ) : ℂ :=
  deriv (fun x' => deriv (fun t => ψ t y u v) x') x

/-- Second partial derivative with respect to the 2nd coordinate `y`. -/
@[expose] public noncomputable def dyy (ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (x y u v : ℝ) : ℂ :=
  deriv (fun y' => deriv (fun t => ψ x t u v) y') y

/-- Second partial derivative with respect to the 3rd coordinate `u`. -/
@[expose] public noncomputable def duu (ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (x y u v : ℝ) : ℂ :=
  deriv (fun u' => deriv (fun t => ψ x y t v) u') u

/-- Second partial derivative with respect to the 4th coordinate `v`. -/
@[expose] public noncomputable def dvv (ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (x y u v : ℝ) : ℂ :=
  deriv (fun v' => deriv (fun t => ψ x y u t) v') v

/-- The scalar Dolbeault Laplacian `□_B = -(∂_x² + ∂_y²)/(2 g_{B,xx}) - (∂_u² + ∂_v²)/2` on `B`. -/
@[expose] public noncomputable def boxB (ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (x y u v : ℝ) : ℂ :=
  -(dxx ψ x y u v + dyy ψ x y u v) / (2 * (gB_xx x : ℂ)) -
    (duu ψ x y u v + dvv ψ x y u v) / 2

/-- First eigenmode on `B`: `F(x) e^{i(y + kv)}`. -/
@[expose] public noncomputable def mode1 (k : ℕ) (x y _u v : ℝ) : ℂ :=
  (F x : ℂ) * Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (v : ℂ)))

/-- Second eigenmode on `B`: `e^{i(u + kv)}`. -/
@[expose] public noncomputable def mode2 (k : ℕ) (_x _y u v : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((u : ℂ) + (k : ℂ) * (v : ℂ)))

/-- Coefficient of the section `s_t` (eq. (6)) in the standard chart `[1 : z]` with frame `Z_0^m`. -/
@[expose] public noncomputable def sectionSt (m k N : ℕ) (t : ℝ) (x y u v : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((k : ℂ) * (v : ℂ))) *
    (Complex.exp (Complex.I * (u : ℂ)) * z ^ m -
      (t : ℂ) * ((F x : ℂ) * Complex.exp (Complex.I * (y : ℂ)) -
        ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ))))

/-- Coefficient of the endpoint eigensection `e^{i(u+kv)}(Z_1^m - Z_0^m)` in the chart `[1 : z]`. -/
@[expose] public noncomputable def sectionEndpoint (m k : ℕ) (_x _y u v : ℝ) (z : ℂ) : ℂ :=
  mode2 k 0 0 u v * (z ^ m - 1)

/-- Eigenvalue `λ_k = (1 + k²) / 2` from Theorem 1. -/
@[expose] public noncomputable def eigval (k : ℕ) : ℝ :=
  (1 + (k : ℝ) ^ 2) / 2

public lemma eigval_pos (k : ℕ) : 0 < eigval k := by
  unfold eigval; positivity

/-! ### Helper derivatives for complex exponentials of real variables -/

lemma hasDerivAt_cexp_I_mul_add (c a : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (c * (s : ℂ) + a)))
      (Complex.I * c * Complex.exp (Complex.I * (c * (r : ℂ) + a))) r := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => Complex.I * (c * (s : ℂ) + a)) (Complex.I * c) r := by
    have := ((h1.const_mul c).add_const a).const_mul Complex.I
    simpa [mul_one] using this
  have h3 := h2.cexp
  refine h3.congr_deriv ?_
  ring

lemma hasDerivAt_cexp_I_add (a : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((s : ℂ) + a)))
      (Complex.I * Complex.exp (Complex.I * ((r : ℂ) + a))) r := by
  simpa [one_mul, mul_one] using hasDerivAt_cexp_I_mul_add 1 a r

lemma hasDerivAt_cexp_I_add_mul (a c : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (a + c * (s : ℂ))))
      (Complex.I * c * Complex.exp (Complex.I * (a + c * (r : ℂ)))) r := by
  have h := hasDerivAt_cexp_I_mul_add c a r
  have heq : (fun s : ℝ => Complex.exp (Complex.I * (a + c * (s : ℂ)))) =
      (fun s : ℝ => Complex.exp (Complex.I * (c * (s : ℂ) + a))) := by
    ext s; rw [add_comm a]
  rw [heq, add_comm a]
  exact h

lemma hasDerivAt_ofReal_F (x : ℝ) :
    HasDerivAt (fun t : ℝ => (F t : ℂ)) (FDeriv1 x : ℂ) x :=
  (hasDerivAt_F x).ofReal_comp

lemma hasDerivAt_ofReal_FDeriv1 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (FDeriv1 t : ℂ)) (FDeriv2 x : ℂ) x :=
  (hasDerivAt_FDeriv1 x).ofReal_comp

/-- Exact eigenfunction identity 1 (Section 3): `□_B (F(x) e^{i(y+kv)}) = ((1+k²)/2) F(x) e^{i(y+kv)}`. -/
public theorem boxB_mode1 (k : ℕ) (x y u v : ℝ) :
    boxB (mode1 k) x y u v = (eigval k : ℂ) * mode1 k x y u v := by
  unfold boxB dxx dyy duu dvv mode1 eigval
  set E := Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (v : ℂ)))
  have hx1 : ∀ x' : ℝ, deriv (fun t : ℝ => (F t : ℂ) * E) x' = (FDeriv1 x' : ℂ) * E :=
    fun x' => ((hasDerivAt_ofReal_F x').mul_const E).deriv
  have hx2 : deriv (fun x' : ℝ => deriv (fun t : ℝ => (F t : ℂ) * E) x') x = (FDeriv2 x : ℂ) * E := by
    simp_rw [hx1]
    exact ((hasDerivAt_ofReal_FDeriv1 x).mul_const E).deriv
  have hy1 : ∀ y' : ℝ, deriv (fun t : ℝ => (F x : ℂ) * Complex.exp (Complex.I * ((t : ℂ) + (k : ℂ) * (v : ℂ)))) y' =
      (F x : ℂ) * (Complex.I * Complex.exp (Complex.I * ((y' : ℂ) + (k : ℂ) * (v : ℂ)))) :=
    fun y' => ((hasDerivAt_cexp_I_add ((k : ℂ) * (v : ℂ)) y').const_mul (F x : ℂ)).deriv
  have hy2 : deriv (fun y' : ℝ => deriv (fun t : ℝ =>
      (F x : ℂ) * Complex.exp (Complex.I * ((t : ℂ) + (k : ℂ) * (v : ℂ)))) y') y =
      -(F x : ℂ) * E := by
    simp_rw [hy1]
    rw [(((hasDerivAt_cexp_I_add ((k : ℂ) * (v : ℂ)) y).const_mul Complex.I).const_mul (F x : ℂ)).deriv]
    linear_combination (F x : ℂ) * E * Complex.I_mul_I
  have hu1 : ∀ u' : ℝ, deriv (fun _ : ℝ => (F x : ℂ) * E) u' = 0 := fun u' => deriv_const u' _
  have hu2 : deriv (fun u' : ℝ => deriv (fun _ : ℝ => (F x : ℂ) * E) u') u = 0 := by
    simp_rw [hu1]; exact deriv_const u 0
  have hv1 : ∀ v' : ℝ, deriv (fun t : ℝ => (F x : ℂ) * Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (t : ℂ)))) v' =
      (F x : ℂ) * (Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (v' : ℂ)))) :=
    fun v' => ((hasDerivAt_cexp_I_add_mul (y : ℂ) (k : ℂ) v').const_mul (F x : ℂ)).deriv
  have hv2 : deriv (fun v' : ℝ => deriv (fun t : ℝ =>
      (F x : ℂ) * Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (t : ℂ)))) v') v =
      -((k : ℂ) ^ 2) * (F x : ℂ) * E := by
    simp_rw [hv1]
    rw [(((hasDerivAt_cexp_I_add_mul (y : ℂ) (k : ℂ) v).const_mul (Complex.I * (k : ℂ))).const_mul (F x : ℂ)).deriv]
    linear_combination (F x : ℂ) * (k : ℂ) ^ 2 * E * Complex.I_mul_I
  rw [hx2, hy2, hu2, hv2]
  have hg_ne : (gB_xx x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (gB_xx_pos x))
  have hF_ne : (F x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (F_pos x))
  have hg_eq : (gB_xx x : ℂ) * (F x : ℂ) = (F x : ℂ) - (FDeriv2 x : ℂ) := by
    unfold gB_xx
    push_cast
    field_simp [hF_ne]
  push_cast
  field_simp [hg_ne]
  linear_combination -E * hg_eq

/-- Exact eigenfunction identity 2 (Section 3): `□_B (e^{i(u+kv)}) = ((1+k²)/2) e^{i(u+kv)}`. -/
public theorem boxB_mode2 (k : ℕ) (x y u v : ℝ) :
    boxB (mode2 k) x y u v = (eigval k : ℂ) * mode2 k x y u v := by
  unfold boxB dxx dyy duu dvv mode2 eigval
  set E := Complex.exp (Complex.I * ((u : ℂ) + (k : ℂ) * (v : ℂ)))
  have hx2 : deriv (fun x' : ℝ => deriv (fun _ : ℝ => E) x') x = 0 := by
    simp only [deriv_const]
  have hy2 : deriv (fun y' : ℝ => deriv (fun _ : ℝ => E) y') y = 0 := by
    simp only [deriv_const]
  have hu1 : ∀ u' : ℝ, deriv (fun t : ℝ => Complex.exp (Complex.I * ((t : ℂ) + (k : ℂ) * (v : ℂ)))) u' =
      Complex.I * Complex.exp (Complex.I * ((u' : ℂ) + (k : ℂ) * (v : ℂ))) :=
    fun u' => (hasDerivAt_cexp_I_add ((k : ℂ) * (v : ℂ)) u').deriv
  have hu2 : deriv (fun u' : ℝ => deriv (fun t : ℝ =>
      Complex.exp (Complex.I * ((t : ℂ) + (k : ℂ) * (v : ℂ)))) u') u = -E := by
    simp_rw [hu1]
    rw [((hasDerivAt_cexp_I_add ((k : ℂ) * (v : ℂ)) u).const_mul Complex.I).deriv]
    linear_combination E * Complex.I_mul_I
  have hv1 : ∀ v' : ℝ, deriv (fun t : ℝ => Complex.exp (Complex.I * ((u : ℂ) + (k : ℂ) * (t : ℂ)))) v' =
      Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((u : ℂ) + (k : ℂ) * (v' : ℂ))) :=
    fun v' => (hasDerivAt_cexp_I_add_mul (u : ℂ) (k : ℂ) v').deriv
  have hv2 : deriv (fun v' : ℝ => deriv (fun t : ℝ =>
      Complex.exp (Complex.I * ((u : ℂ) + (k : ℂ) * (t : ℂ)))) v') v = -((k : ℂ) ^ 2) * E := by
    simp_rw [hv1]
    rw [((hasDerivAt_cexp_I_add_mul (u : ℂ) (k : ℂ) v).const_mul (Complex.I * (k : ℂ))).deriv]
    linear_combination (k : ℂ) ^ 2 * E * Complex.I_mul_I
  rw [hx2, hy2, hu2, hv2]
  push_cast
  ring

/-- `sectionSt` decomposes as a linear combination of `mode2 k` and `mode1 k` with holomorphic
    coefficients in `z`. -/
public theorem sectionSt_eq_lincomb (m k N : ℕ) (t : ℝ) (x y u v : ℝ) (z : ℂ) :
    sectionSt m k N t x y u v z =
      (z ^ m + (t : ℂ) * ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ)) * mode2 k x y u v +
      (-(t : ℂ)) * mode1 k x y u v := by
  unfold sectionSt mode1 mode2
  have he1 : Complex.exp (Complex.I * ((k : ℂ) * (v : ℂ))) * Complex.exp (Complex.I * (u : ℂ)) =
      Complex.exp (Complex.I * ((u : ℂ) + (k : ℂ) * (v : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (Complex.I * ((k : ℂ) * (v : ℂ))) * Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (v : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination (z ^ m + (t : ℂ) * ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ)) * he1 -
    (t : ℂ) * (F x : ℂ) * he2

lemma boxB_lincomb_modes (k : ℕ) (c₁ c₂ : ℂ) (x y u v : ℝ) :
    boxB (fun x' y' u' v' => c₁ * mode2 k x' y' u' v' + c₂ * mode1 k x' y' u' v') x y u v =
      (eigval k : ℂ) * (c₁ * mode2 k x y u v + c₂ * mode1 k x y u v) := by
  have hd_lin : ∀ {f g : ℝ → ℂ} {df dg : ℂ} {p : ℝ},
      HasDerivAt f df p → HasDerivAt g dg p →
      deriv (fun s : ℝ => c₁ * f s + c₂ * g s) p = c₁ * df + c₂ * dg :=
    fun hf hg => ((hf.const_mul c₁).fun_add (hg.const_mul c₂)).deriv
  have h1x : ∀ x' y' u' v' : ℝ, HasDerivAt (fun s : ℝ => mode1 k s y' u' v')
      ((FDeriv1 x' : ℂ) * Complex.exp (Complex.I * ((y' : ℂ) + (k : ℂ) * (v' : ℂ)))) x' :=
    fun x' y' _ v' => (hasDerivAt_ofReal_F x').mul_const _
  have h2x : ∀ x' y' u' v' : ℝ, HasDerivAt (fun s : ℝ => mode2 k s y' u' v') 0 x' :=
    fun x' _ _ _ => hasDerivAt_const x' _
  have hdx : dxx (fun x' y' u' v' => c₁ * mode2 k x' y' u' v' + c₂ * mode1 k x' y' u' v') x y u v =
      c₁ * dxx (mode2 k) x y u v + c₂ * dxx (mode1 k) x y u v := by
    unfold dxx
    have hinner : ∀ x' : ℝ, deriv (fun s : ℝ => c₁ * mode2 k s y u v + c₂ * mode1 k s y u v) x' =
        c₁ * 0 + c₂ * ((FDeriv1 x' : ℂ) * Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (v : ℂ)))) :=
      fun x' => hd_lin (h2x x' y u v) (h1x x' y u v)
    have hinner1 : ∀ x' : ℝ, deriv (fun s : ℝ => mode1 k s y u v) x' =
        (FDeriv1 x' : ℂ) * Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (v : ℂ))) :=
      fun x' => (h1x x' y u v).deriv
    have hinner2 : ∀ x' : ℝ, deriv (fun s : ℝ => mode2 k s y u v) x' = 0 :=
      fun x' => (h2x x' y u v).deriv
    simp_rw [hinner, hinner1, hinner2, mul_zero, zero_add]
    rw [deriv_const, mul_zero, zero_add]
    have hfd := (hasDerivAt_ofReal_FDeriv1 x).mul_const (Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (v : ℂ))))
    rw [hfd.deriv, (hfd.const_mul c₂).deriv]
  have h1y : ∀ x' y' u' v' : ℝ, HasDerivAt (fun s : ℝ => mode1 k x' s u' v')
      ((F x' : ℂ) * (Complex.I * Complex.exp (Complex.I * ((y' : ℂ) + (k : ℂ) * (v' : ℂ))))) y' :=
    fun x' y' _ v' => (hasDerivAt_cexp_I_add ((k : ℂ) * (v' : ℂ)) y').const_mul (F x' : ℂ)
  have h2y : ∀ x' y' u' v' : ℝ, HasDerivAt (fun s : ℝ => mode2 k x' s u' v') 0 y' :=
    fun _ y' _ _ => hasDerivAt_const y' _
  have hdy : dyy (fun x' y' u' v' => c₁ * mode2 k x' y' u' v' + c₂ * mode1 k x' y' u' v') x y u v =
      c₁ * dyy (mode2 k) x y u v + c₂ * dyy (mode1 k) x y u v := by
    unfold dyy
    have hinner : ∀ y' : ℝ, deriv (fun s : ℝ => c₁ * mode2 k x s u v + c₂ * mode1 k x s u v) y' =
        c₁ * 0 + c₂ * ((F x : ℂ) * (Complex.I * Complex.exp (Complex.I * ((y' : ℂ) + (k : ℂ) * (v : ℂ))))) :=
      fun y' => hd_lin (h2y x y' u v) (h1y x y' u v)
    have hinner1 : ∀ y' : ℝ, deriv (fun s : ℝ => mode1 k x s u v) y' =
        (F x : ℂ) * (Complex.I * Complex.exp (Complex.I * ((y' : ℂ) + (k : ℂ) * (v : ℂ)))) :=
      fun y' => (h1y x y' u v).deriv
    have hinner2 : ∀ y' : ℝ, deriv (fun s : ℝ => mode2 k x s u v) y' = 0 :=
      fun y' => (h2y x y' u v).deriv
    simp_rw [hinner, hinner1, hinner2, mul_zero, zero_add]
    rw [deriv_const, mul_zero, zero_add]
    have hfd := ((hasDerivAt_cexp_I_add ((k : ℂ) * (v : ℂ)) y).const_mul Complex.I).const_mul (F x : ℂ)
    rw [hfd.deriv, (hfd.const_mul c₂).deriv]
  have h1u : ∀ x' y' u' v' : ℝ, HasDerivAt (fun s : ℝ => mode1 k x' y' s v') 0 u' :=
    fun _ _ u' _ => hasDerivAt_const u' _
  have h2u : ∀ x' y' u' v' : ℝ, HasDerivAt (fun s : ℝ => mode2 k x' y' s v')
      (Complex.I * Complex.exp (Complex.I * ((u' : ℂ) + (k : ℂ) * (v' : ℂ)))) u' :=
    fun _ _ u' v' => hasDerivAt_cexp_I_add ((k : ℂ) * (v' : ℂ)) u'
  have hdu : duu (fun x' y' u' v' => c₁ * mode2 k x' y' u' v' + c₂ * mode1 k x' y' u' v') x y u v =
      c₁ * duu (mode2 k) x y u v + c₂ * duu (mode1 k) x y u v := by
    unfold duu
    have hinner : ∀ u' : ℝ, deriv (fun s : ℝ => c₁ * mode2 k x y s v + c₂ * mode1 k x y s v) u' =
        c₁ * (Complex.I * Complex.exp (Complex.I * ((u' : ℂ) + (k : ℂ) * (v : ℂ)))) + c₂ * 0 :=
      fun u' => hd_lin (h2u x y u' v) (h1u x y u' v)
    have hinner1 : ∀ u' : ℝ, deriv (fun s : ℝ => mode1 k x y s v) u' = 0 := fun u' => (h1u x y u' v).deriv
    have hinner2 : ∀ u' : ℝ, deriv (fun s : ℝ => mode2 k x y s v) u' =
        Complex.I * Complex.exp (Complex.I * ((u' : ℂ) + (k : ℂ) * (v : ℂ))) :=
      fun u' => (h2u x y u' v).deriv
    simp_rw [hinner, hinner1, hinner2, mul_zero, add_zero]
    rw [deriv_const, mul_zero, add_zero]
    have hfd := (hasDerivAt_cexp_I_add ((k : ℂ) * (v : ℂ)) u).const_mul Complex.I
    rw [hfd.deriv, (hfd.const_mul c₁).deriv]
  have h1v : ∀ x' y' u' v' : ℝ, HasDerivAt (fun s : ℝ => mode1 k x' y' u' s)
      ((F x' : ℂ) * (Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((y' : ℂ) + (k : ℂ) * (v' : ℂ))))) v' :=
    fun x' y' _ v' => (hasDerivAt_cexp_I_add_mul (y' : ℂ) (k : ℂ) v').const_mul (F x' : ℂ)
  have h2v : ∀ x' y' u' v' : ℝ, HasDerivAt (fun s : ℝ => mode2 k x' y' u' s)
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((u' : ℂ) + (k : ℂ) * (v' : ℂ)))) v' :=
    fun _ _ u' v' => hasDerivAt_cexp_I_add_mul (u' : ℂ) (k : ℂ) v'
  have hdv : dvv (fun x' y' u' v' => c₁ * mode2 k x' y' u' v' + c₂ * mode1 k x' y' u' v') x y u v =
      c₁ * dvv (mode2 k) x y u v + c₂ * dvv (mode1 k) x y u v := by
    unfold dvv
    have hinner : ∀ v' : ℝ, deriv (fun s : ℝ => c₁ * mode2 k x y u s + c₂ * mode1 k x y u s) v' =
        c₁ * (Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((u : ℂ) + (k : ℂ) * (v' : ℂ)))) +
        c₂ * ((F x : ℂ) * (Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (v' : ℂ))))) :=
      fun v' => hd_lin (h2v x y u v') (h1v x y u v')
    have hinner1 : ∀ v' : ℝ, deriv (fun s : ℝ => mode1 k x y u s) v' =
        (F x : ℂ) * (Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((y : ℂ) + (k : ℂ) * (v' : ℂ)))) :=
      fun v' => (h1v x y u v').deriv
    have hinner2 : ∀ v' : ℝ, deriv (fun s : ℝ => mode2 k x y u s) v' =
        Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((u : ℂ) + (k : ℂ) * (v' : ℂ))) :=
      fun v' => (h2v x y u v').deriv
    simp_rw [hinner, hinner1, hinner2]
    have hf1 := ((hasDerivAt_cexp_I_add_mul (y : ℂ) (k : ℂ) v).const_mul (Complex.I * (k : ℂ))).const_mul (F x : ℂ)
    have hf2 := (hasDerivAt_cexp_I_add_mul (u : ℂ) (k : ℂ) v).const_mul (Complex.I * (k : ℂ))
    rw [hf1.deriv, hf2.deriv, ((hf2.const_mul c₁).fun_add (hf1.const_mul c₂)).deriv]
  have hm1 := boxB_mode1 k x y u v
  have hm2 := boxB_mode2 k x y u v
  unfold boxB at hm1 hm2 ⊢
  rw [hdx, hdy, hdu, hdv]
  linear_combination c₁ * hm2 + c₂ * hm1

/-- **Eigensection equation for `s_t`** (Section 3, eq. (6)):
    For every `m, k, N` and `t ∈ ℝ`, `□_m s_t = ((1 + k²)/2) s_t`. -/
public theorem boxM_sectionSt (m k N : ℕ) (t : ℝ) (x y u v : ℝ) (z : ℂ) :
    boxB (fun x' y' u' v' => sectionSt m k N t x' y' u' v' z) x y u v =
      (eigval k : ℂ) * sectionSt m k N t x y u v z := by
  have heq : (fun x' y' u' v' => sectionSt m k N t x' y' u' v' z) =
      (fun x' y' u' v' =>
        (z ^ m + (t : ℂ) * ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ)) * mode2 k x' y' u' v' +
        (-(t : ℂ)) * mode1 k x' y' u' v') := by
    ext x' y' u' v'
    exact sectionSt_eq_lincomb m k N t x' y' u' v' z
  rw [heq, sectionSt_eq_lincomb]
  exact boxB_lincomb_modes k _ _ x y u v

/-- **Eigensection equation for the endpoint section `e^{i(u+kv)}(Z_1^m - Z_0^m)`**:
    `□_m s_end = ((1 + k²)/2) s_end`. -/
public theorem boxM_sectionEndpoint (m k : ℕ) (x y u v : ℝ) (z : ℂ) :
    boxB (fun x' y' u' v' => sectionEndpoint m k x' y' u' v' z) x y u v =
      (eigval k : ℂ) * sectionEndpoint m k x y u v z := by
  have heq1 : ∀ x' y' u' v', sectionEndpoint m k x' y' u' v' z =
      (z ^ m - 1) * mode2 k x' y' u' v' + 0 * mode1 k x' y' u' v' := by
    intro x' y' u' v'; unfold sectionEndpoint mode2; ring
  have heq : (fun x' y' u' v' => sectionEndpoint m k x' y' u' v' z) =
      (fun x' y' u' v' => (z ^ m - 1) * mode2 k x' y' u' v' + 0 * mode1 k x' y' u' v') := by
    ext x' y' u' v'; exact heq1 x' y' u' v'
  rw [heq, heq1]
  exact boxB_lincomb_modes k _ _ x y u v

/-! ### Section 4: Zero Equation (8) and Transversality -/

/-- At `[0 : 1]` (frame `Z_1^m`), the coefficient `e^{i(u+kv)}` of `s_t` never vanishes. -/
public theorem sectionSt_at_infinity_ne_zero (k : ℕ) (u v : ℝ) :
    Complex.exp (Complex.I * ((u : ℂ) + (k : ℂ) * (v : ℂ))) ≠ 0 :=
  Complex.exp_ne_zero _

/-- Zero equation (8) in the chart `[1 : z]`. -/
public theorem sectionSt_zero_iff (m k N : ℕ) (t x y u v : ℝ) (z : ℂ) :
    sectionSt m k N t x y u v z = 0 ↔
      z ^ m = (t : ℂ) * ((F x : ℂ) * Complex.exp (Complex.I * ((y - u : ℝ) : ℂ)) -
        ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ)) := by
  unfold sectionSt
  have hne1 : Complex.exp (Complex.I * ((k : ℂ) * (v : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  have hne2 : Complex.exp (Complex.I * (u : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [mul_eq_zero, or_iff_right hne1]
  have hexp_yu : Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (u : ℂ)) * Complex.exp (Complex.I * ((y - u : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_yu]
  have hfac : Complex.exp (Complex.I * (u : ℂ)) * z ^ m -
      (t : ℂ) * ((F x : ℂ) * (Complex.exp (Complex.I * (u : ℂ)) * Complex.exp (Complex.I * ((y - u : ℝ) : ℂ))) -
        ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ))) =
      Complex.exp (Complex.I * (u : ℂ)) *
        (z ^ m - (t : ℂ) * ((F x : ℂ) * Complex.exp (Complex.I * ((y - u : ℝ) : ℂ)) -
          ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ))) := by ring
  rw [hfac, mul_eq_zero, or_iff_right hne2, sub_eq_zero]

/-- **Transversality of `s_t`** (Section 4):
    For every `m ≥ 1`, `N ≥ 1`, `t > 0`, and every zero `(x, y, u, v, z)` of `s_t`:
    * if `z ≠ 0`, the real vertical Jacobian in `z` is `m² ‖z‖^{2m-2} > 0`;
    * if `z = 0`, then `F(x) = 1 + e^{-2πN}/100` and `e^{i(y-u)} = 1`, and the real horizontal
      Jacobian in `(x, y)` is `t² F'(x) F(x) ≠ 0` (by Lemma 1). -/
public theorem sectionSt_transverse {m k N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t)
    {x y u v : ℝ} {z : ℂ} (hx : x ∈ Ico 0 (2 * Real.pi))
    (hzero : sectionSt m k N t x y u v z = 0) :
    (z ≠ 0 ∧ 0 < (m : ℝ) ^ 2 * ‖z‖ ^ (2 * m - 2)) ∨
    (z = 0 ∧ F x = 1 + Real.exp (-(2 * Real.pi * N)) / 100 ∧
      Complex.exp (Complex.I * ((y - u : ℝ) : ℂ)) = 1 ∧
      t ^ 2 * FDeriv1 x * F x ≠ 0) := by
  rw [sectionSt_zero_iff] at hzero
  by_cases hz : z = 0
  · right
    have hzm : z ^ m = 0 := by rw [hz]; exact zero_pow (by omega)
    rw [hzm] at hzero
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    have hdiff : (F x : ℂ) * Complex.exp (Complex.I * ((y - u : ℝ) : ℂ)) =
        ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hzero.symm).resolve_left htC)
    set cN : ℝ := 1 + Real.exp (-(2 * Real.pi * N)) / 100
    have hcN_pos : 0 < cN := by dsimp [cN]; positivity
    have hFx : F x = cN := by
      have hnorm := congrArg norm hdiff
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        show Complex.I * ((y - u : ℝ) : ℂ) = ((y - u : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (le_of_lt (F_pos x)),
        Real.norm_of_nonneg (le_of_lt hcN_pos)] at hnorm
      exact hnorm
    have hphase : Complex.exp (Complex.I * ((y - u : ℝ) : ℂ)) = 1 := by
      rw [hFx] at hdiff
      have hcC : (cN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcN_pos)
      exact mul_left_cancel₀ hcC (by simpa [mul_one] using hdiff)
    have hreg : FDeriv1 x ≠ 0 := by
      have he : 0 < Real.exp (-(2 * Real.pi * N)) := Real.exp_pos _
      exact (lemma1_regular_levels hN (a := cN) (by dsimp [cN]; linarith) (by dsimp [cN]; linarith)).2
        x hx hFx
    refine ⟨hz, hFx, hphase, mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (ne_of_gt ht)) hreg)
      (ne_of_gt (F_pos x))⟩
  · left
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    exact ⟨hz, by positivity⟩

/-- Transversality of the endpoint eigensection `e^{i(u+kv)}(Z_1^m - Z_0^m)` on the `m` slices `z^m = 1`. -/
public theorem sectionEndpoint_transverse {m k : ℕ} (hm : 1 ≤ m) {x y u v : ℝ} {z : ℂ}
    (hzero : sectionEndpoint m k x y u v z = 0) :
    z ^ m = 1 ∧ 0 < (m : ℝ) ^ 2 * ‖z‖ ^ (2 * m - 2) := by
  unfold sectionEndpoint mode2 at hzero
  have hne : Complex.exp (Complex.I * ((u : ℂ) + (k : ℂ) * (v : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  have hzm : z ^ m = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hne)
  have hz_ne : z ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hzm; exact zero_ne_one hzm
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  exact ⟨hzm, by positivity⟩

/-! ### Section 5: Volume Formula (10)–(11), Unboundedness `8π³ N` (9), and Half-Line Range -/

/-- Base volume `Vol(B) = (2π)³ ∫₀^{2π} g_{B,xx}(x) dx`. -/
@[expose] public noncomputable def volB : ℝ :=
  (2 * Real.pi) ^ 3 * ∫ x in (0 : ℝ)..(2 * Real.pi), gB_xx x

public theorem volB_ge : (9 / 11 : ℝ) * (2 * Real.pi) ^ 4 ≤ volB := by
  unfold volB
  have h1 : ∫ x in (0 : ℝ)..(2 * Real.pi), (9 / 11 : ℝ) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), gB_xx x := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      intervalIntegrable_const (continuous_gB_xx.intervalIntegrable _ _)
    intro x _
    exact gB_xx_ge x
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have hpos : 0 ≤ (2 * Real.pi) ^ 3 := by positivity
  nlinarith

public theorem volB_pos : 0 < volB := by
  have h := volB_ge
  have hpos : 0 < (9 / 11 : ℝ) * (2 * Real.pi) ^ 4 := by positivity
  linarith

/-- The complex phase factor `W_N(x, φ) = F(x) e^{iφ} - (1 + e^{-2πN}/100)`. -/
@[expose] public noncomputable def phaseDiff (N : ℕ) (x φ : ℝ) : ℂ :=
  (F x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
    ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ)

/-- Squared modulus `|z|² = (t ‖W_N(x, φ)‖)^{2/m}` on each sheet of `Z(s_t)` (from eq. (8)). -/
@[expose] public noncomputable def sheetZSq (m N : ℕ) (t x φ : ℝ) : ℝ :=
  (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) / (m : ℝ))

/-- The common factor `t² / (|z|^{2m-2} (1 + |z|²)²)` in eq. (10) (defined as `0` on the measure-zero locus). -/
@[expose] public noncomputable def sheetCoeff (m N : ℕ) (t x φ : ℝ) : ℝ :=
  if ‖phaseDiff N x φ‖ = 0 then 0
  else (t ^ ((2 : ℝ) / (m : ℝ)) /
      (‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) *
        (1 + sheetZSq m N t x φ) ^ 2))

/-- Sheet volume density `dV_{Z(s_t)} / dV_B` from eq. (10). -/
@[expose] public noncomputable def sheetDensity (m N : ℕ) (t x φ : ℝ) : ℝ :=
  Real.sqrt
    ((1 + sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) *
     (1 + sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2))

/-- Total 4-volume `ℋ⁴(Z(s_t)) = m ∫_B (dV_{Z(s_t)} / dV_B) dV_B` from eq. (11),
    reduced by `(u, v)`-invariance and `2π`-periodicity in `φ = y - u`. -/
@[expose] public noncomputable def zeroSetVolume (m N : ℕ) (t : ℝ) : ℝ :=
  (m : ℝ) * (2 * Real.pi) ^ 2 *
    ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
      sheetDensity m N t p.1 p.2 * gB_xx p.1

/-! ### Exact Fubini-Study unit disc area and triangle-inequality window (Section 5, p. 5) -/

/-- Exact Fubini-Study area of the unit disc `|z| ≤ 1`: `∫₀¹ 2π r / (1 + r²)² dr = π / 2`. -/
public theorem fubiniStudy_unitDisc_area :
    ∫ r in (0 : ℝ)..1, (2 * Real.pi * r) / (1 + r ^ 2) ^ 2 = Real.pi / 2 := by
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -(Real.pi / (1 + s ^ 2)))
        ((2 * Real.pi * r) / (1 + r ^ 2) ^ 2) r := by
    intro r _
    have hden : 1 + r ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * r) r := by
      have := ((hasDerivAt_id r).fun_pow 2).const_add (1 : ℝ)
      refine this.congr_deriv ?_; norm_num
    have h2 := ((hasDerivAt_const r Real.pi).fun_div h1 hden).fun_neg
    refine h2.congr_deriv ?_
    field_simp [hden]
    ring
  have hcont : ContinuousOn (fun r : ℝ => (2 * Real.pi * r) / (1 + r ^ 2) ^ 2) (uIcc 0 1) := by
    intro r _
    exact ((continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2)
      (fun s => pow_ne_zero 2 (ne_of_gt (by positivity : (0 : ℝ) < 1 + s ^ 2)))).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  norm_num
  ring

/-- Radial integral for the `m`-sheet Fubini-Study area:
    `∫₀¹ R^{2/m - 1} / (m (1 + R^{2/m})²) dR = 1 / 4`. -/
lemma radial_sheet_integral {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ R in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (R ^ ((2 : ℝ) / (m : ℝ) - 1) / ((m : ℝ) * (1 + R ^ ((2 : ℝ) / (m : ℝ))) ^ 2)) =
    ENNReal.ofReal (1 / 4 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set α : ℝ := (2 : ℝ) / (m : ℝ)
  have hα_pos : 0 < α := by positivity
  let g : ℝ → ℝ := fun R => R ^ (α - 1) / ((m : ℝ) * (1 + R ^ α) ^ 2)
  have hftc : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ R in ε..1, g R = 1 / (2 * (1 + ε ^ α)) - 1 / 4 := by
    intro ε hε hε1
    have hderiv : ∀ R ∈ uIcc ε 1,
        HasDerivAt (fun s : ℝ => -(1 / (2 * (1 + s ^ α)))) (g R) R := by
      intro R hR
      rw [uIcc_of_le (le_of_lt hε1)] at hR
      have hR_pos : 0 < R := lt_of_lt_of_le hε hR.1
      have hpow : HasDerivAt (fun s : ℝ => s ^ α) (α * R ^ (α - 1)) R :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hR_pos))
      have hden_ne : 2 * (1 + R ^ α) ≠ 0 := by positivity
      have hden : HasDerivAt (fun s : ℝ => 2 * (1 + s ^ α)) (2 * (α * R ^ (α - 1))) R :=
        (hpow.const_add (1 : ℝ)).const_mul (2 : ℝ)
      have hq := ((hasDerivAt_const R (1 : ℝ)).fun_div hden hden_ne).fun_neg
      refine hq.congr_deriv ?_
      dsimp [g, α]
      field_simp [hden_ne, ne_of_gt hm_pos]
      ring
    have hcont : ContinuousOn g (uIcc ε 1) := by
      rw [uIcc_of_le (le_of_lt hε1)]
      intro R hR
      have hR_pos : 0 < R := lt_of_lt_of_le hε hR.1
      have h1 : ContinuousAt (fun s : ℝ => s ^ (α - 1)) R :=
        Real.continuousAt_rpow_const R (α - 1) (Or.inl (ne_of_gt hR_pos))
      have h2 : ContinuousAt (fun s : ℝ => s ^ α) R :=
        Real.continuousAt_rpow_const R α (Or.inl (ne_of_gt hR_pos))
      have hden : (m : ℝ) * (1 + R ^ α) ^ 2 ≠ 0 := by positivity
      exact (h1.div (continuousAt_const.mul ((continuousAt_const.add h2).pow 2)) hden).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    rw [Real.one_rpow]
    ring
  let s : ℕ → Set ℝ := fun n => Ioo (1 / ((n : ℝ) + 2)) 1
  have hmono : Monotone s := by
    intro a b hab x hx
    refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2⟩
    have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
    have hle : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by gcongr
    exact one_div_le_one_div_of_le ha hle
  have hunion : ⋃ n, s n = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion, s, mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (by positivity) h1, h2⟩
    · rintro ⟨hx0, hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
      refine ⟨n, ?_, hx1⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / x < (n : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hx0] at h1
      linarith
  have hsup_eq : ∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal (g R) =
      ⨆ n : ℕ, ∫⁻ R in s n, ENNReal.ofReal (g R) := by
    have hmeas_g : Measurable (fun R : ℝ => ENNReal.ofReal (g R)) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).div
        (measurable_const.mul ((measurable_const.add (measurable_id.pow_const _)).pow_const 2)))
    have hind : ∀ R : ℝ, (Ioo (0 : ℝ) 1).indicator (fun R => ENNReal.ofReal (g R)) R =
        ⨆ n : ℕ, (s n).indicator (fun R => ENNReal.ofReal (g R)) R := by
      intro R
      by_cases hR : R ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hR]
        rw [← hunion, mem_iUnion] at hR
        obtain ⟨n0, hn0⟩ := hR
        refine le_antisymm ?_ (iSup_le fun n => indicator_le_self _ _ R)
        exact le_iSup_of_le n0 (by rw [indicator_of_mem hn0])
      · rw [indicator_of_notMem hR]
        symm
        refine iSup_eq_zero.mpr fun n => indicator_of_notMem (fun hn => hR ?_) _
        rw [← hunion]; exact mem_iUnion.mpr ⟨n, hn⟩
    rw [← lintegral_indicator measurableSet_Ioo]
    simp_rw [hind]
    rw [lintegral_iSup (fun n => hmeas_g.indicator measurableSet_Ioo)
      (fun a b hab R => indicator_le_indicator_of_subset (hmono hab) (fun _ => zero_le) R)]
    simp_rw [lintegral_indicator measurableSet_Ioo]
    rfl
  rw [show ∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal (R ^ ((2 : ℝ) / (m : ℝ) - 1) /
      ((m : ℝ) * (1 + R ^ ((2 : ℝ) / (m : ℝ))) ^ 2)) = ∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal (g R) from rfl,
    hsup_eq]
  have htend : Tendsto (fun n : ℕ => ∫⁻ R in s n, ENNReal.ofReal (g R)) atTop
      (𝓝 (ENNReal.ofReal (1 / 4 : ℝ))) := by
    have heq : ∀ n : ℕ, ∫⁻ R in s n, ENNReal.ofReal (g R) =
        ENNReal.ofReal (1 / (2 * (1 + (1 / ((n : ℝ) + 2)) ^ α)) - 1 / 4) := by
      intro n
      have hε : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hε1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hcont : ContinuousOn g (Icc (1 / ((n : ℝ) + 2)) 1) := by
        intro R hR
        have hR_pos : 0 < R := lt_of_lt_of_le hε hR.1
        have h1 : ContinuousAt (fun t : ℝ => t ^ (α - 1)) R :=
          Real.continuousAt_rpow_const R (α - 1) (Or.inl (ne_of_gt hR_pos))
        have h2 : ContinuousAt (fun t : ℝ => t ^ α) R :=
          Real.continuousAt_rpow_const R α (Or.inl (ne_of_gt hR_pos))
        have hden : (m : ℝ) * (1 + R ^ α) ^ 2 ≠ 0 := by positivity
        exact (h1.div (continuousAt_const.mul ((continuousAt_const.add h2).pow 2)) hden).continuousWithinAt
      have hint : IntegrableOn g (Ioc (1 / ((n : ℝ) + 2)) 1) volume :=
        (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [show s n = Ioo (1 / ((n : ℝ) + 2)) 1 from rfl,
        setLIntegral_congr Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun R hR => by
            dsimp [g]; have hR0 : 0 < R := lt_of_lt_of_le hε (le_of_lt hR.1); positivity),
        ← intervalIntegral.integral_of_le (le_of_lt hε1), hftc _ hε hε1]
    simp_rw [heq]
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hcomp := h.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr (fun n => ?_)
      simp only [Function.comp_apply]; push_cast; ring
    have hpow0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) ^ α) atTop (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (le_of_lt hα_pos)).tendsto 0
      rw [Real.zero_rpow (ne_of_gt hα_pos)] at hc
      exact hc.comp h0
    have hlim : Tendsto (fun n : ℕ => 1 / (2 * (1 + (1 / ((n : ℝ) + 2)) ^ α)) - 1 / 4) atTop
        (𝓝 (1 / (2 * (1 + 0)) - 1 / 4)) := by
      refine Tendsto.sub ?_ tendsto_const_nhds
      exact tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.add hpow0)) (by norm_num)
    rw [show (1 : ℝ) / (2 * (1 + 0)) - 1 / 4 = 1 / 4 by norm_num] at hlim
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  exact tendsto_nhds_unique (tendsto_atTop_iSup (fun a b hab => lintegral_mono_set (hmono hab))) htend

/-- Triangle-inequality window from Section 5 (p. 5):
    for `t ≥ 200 e^{2πN}` and `‖z‖ ≤ 1`, `|1 + e^{-2πN}/100 + z^m / t|` lies in the Lemma 1 window
    `[1 + e^{-2πN}/200, 1 + e^{-2πN}/50]`, giving `4N` regular preimages. -/
public theorem regular_sheet_window {m N : ℕ} {t : ℝ} {z : ℂ}
    (ht : 200 * Real.exp (2 * Real.pi * N) ≤ t) (hz : ‖z‖ ≤ 1) :
    1 + Real.exp (-(2 * Real.pi * N)) / 200 ≤
      ‖((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ) + z ^ m / (t : ℂ)‖ ∧
    ‖((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ) + z ^ m / (t : ℂ)‖ ≤
      1 + Real.exp (-(2 * Real.pi * N)) / 50 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hinv : 1 / t ≤ Real.exp (-(2 * Real.pi * N)) / 200 := by
    rw [Real.exp_neg, div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 200), one_mul]
    have hmul : (200 : ℝ) * Real.exp (2 * Real.pi * N) ≤ t := ht
    have he : 0 < Real.exp (2 * Real.pi * N) := Real.exp_pos _
    calc (200 : ℝ) = (200 * Real.exp (2 * Real.pi * N)) * (Real.exp (2 * Real.pi * N))⁻¹ := by
          field_simp [ne_of_gt he]
      _ ≤ t * (Real.exp (2 * Real.pi * N))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (le_of_lt he))
      _ = (Real.exp (2 * Real.pi * N))⁻¹ * t := mul_comm _ _
  have hzm : ‖z ^ m / (t : ℂ)‖ ≤ Real.exp (-(2 * Real.pi * N)) / 200 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
    have hpow : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    calc ‖z‖ ^ m / t ≤ 1 / t := div_le_div_of_nonneg_right hpow (le_of_lt ht_pos)
      _ ≤ Real.exp (-(2 * Real.pi * N)) / 200 := hinv
  set cN : ℝ := 1 + Real.exp (-(2 * Real.pi * N)) / 100
  have hcN_pos : 0 < cN := by dsimp [cN]; positivity
  have hnorm_cN : ‖(cN : ℂ)‖ = cN := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hcN_pos)]
  have hlo : cN - ‖z ^ m / (t : ℂ)‖ ≤ ‖(cN : ℂ) + z ^ m / (t : ℂ)‖ := by
    have htri := norm_sub_le ((cN : ℂ) + z ^ m / (t : ℂ)) (z ^ m / (t : ℂ))
    rw [add_sub_cancel_right, hnorm_cN] at htri
    linarith
  have hhi : ‖(cN : ℂ) + z ^ m / (t : ℂ)‖ ≤ cN + ‖z ^ m / (t : ℂ)‖ := by
    calc ‖(cN : ℂ) + z ^ m / (t : ℂ)‖
        ≤ ‖(cN : ℂ)‖ + ‖z ^ m / (t : ℂ)‖ := norm_add_le _ _
      _ = cN + ‖z ^ m / (t : ℂ)‖ := by rw [hnorm_cN]
  have he_pos : 0 < Real.exp (-(2 * Real.pi * N)) := Real.exp_pos _
  constructor
  · dsimp [cN] at hlo; linarith
  · dsimp [cN] at hhi; linarith

/-! ### Section 5, p. 6: Pointwise Bounds, Integrable Domination, and 2D Integrability -/

/-- Uniform upper bound `‖W_N(x, φ)‖ < 3` (Section 5, p. 6). -/
public lemma norm_phaseDiff_lt_three (N : ℕ) (x φ : ℝ) :
    ‖phaseDiff N x φ‖ < 3 := by
  unfold phaseDiff
  have h1 : ‖(F x : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ = F x := by
    rw [norm_mul, Complex.norm_real,
      show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (le_of_lt (F_pos x))]
  have he_le : Real.exp (-(2 * Real.pi * N)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) N]
  have h2 : ‖((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ)‖ =
      1 + Real.exp (-(2 * Real.pi * N)) / 100 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htri : ‖(F x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
      ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ)‖ ≤
      ‖(F x : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ +
      ‖((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ)‖ := norm_sub_le _ _
  rw [h1, h2] at htri
  linarith [(F_bounds x).2]

lemma sheetCoeff_nonneg (m N : ℕ) {t : ℝ} (ht : 0 ≤ t) (x φ : ℝ) :
    0 ≤ sheetCoeff m N t x φ := by
  unfold sheetCoeff
  split_ifs
  · exact le_refl 0
  · positivity

public lemma sheetDensity_nonneg (m N : ℕ) (t x φ : ℝ) :
    0 ≤ sheetDensity m N t x φ :=
  Real.sqrt_nonneg _

public lemma sheetDensity_ge_one (m N : ℕ) {t : ℝ} (ht : 0 ≤ t) (x φ : ℝ) :
    1 ≤ sheetDensity m N t x φ := by
  unfold sheetDensity
  have hc := sheetCoeff_nonneg m N ht x φ
  have hg := gB_xx_pos x
  have h1 : 1 ≤ 1 + sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) := by
    have : 0 ≤ sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) := by positivity
    linarith
  have h2 : 1 ≤ 1 + sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2 := by
    have : 0 ≤ sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2 := by positivity
    linarith
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Key algebraic comparison from Section 5 (p. 6):
    `sheetCoeff m N t x φ ≤ 100 * (1 + t)² * sheetCoeff m N 1 x φ`. -/
lemma sheetCoeff_le_dom {m N : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x φ : ℝ) :
    sheetCoeff m N t x φ ≤ 100 * (1 + t) ^ 2 * sheetCoeff m N 1 x φ := by
  unfold sheetCoeff
  split_ifs with h0
  · simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hw_pos : 0 < ‖phaseDiff N x φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hw_lt3 : ‖phaseDiff N x φ‖ < 3 := norm_phaseDiff_lt_three N x φ
    have h2m_le2 : (2 : ℝ) / (m : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hm_pos]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hpow_le9 : ‖phaseDiff N x φ‖ ^ ((2 : ℝ) / (m : ℝ)) ≤ 9 := by
      have h1 : ‖phaseDiff N x φ‖ ^ ((2 : ℝ) / (m : ℝ)) ≤ (3 : ℝ) ^ ((2 : ℝ) / (m : ℝ)) :=
        Real.rpow_le_rpow (le_of_lt hw_pos) (le_of_lt hw_lt3) (by positivity)
      have h2 : (3 : ℝ) ^ ((2 : ℝ) / (m : ℝ)) ≤ (3 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2m_le2
      have h3 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
      linarith
    have hsz1 : (1 + sheetZSq m N 1 x φ) ^ 2 ≤ 100 := by
      unfold sheetZSq
      rw [one_mul]
      have hnn : 0 ≤ ‖phaseDiff N x φ‖ ^ ((2 : ℝ) / (m : ℝ)) := by positivity
      nlinarith
    have hsz_t : 1 ≤ (1 + sheetZSq m N t x φ) ^ 2 := by
      unfold sheetZSq
      have hnn : 0 ≤ (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) / (m : ℝ)) := by positivity
      nlinarith
    have ht_rpow : t ^ ((2 : ℝ) / (m : ℝ)) ≤ (1 + t) ^ 2 := by
      have h1 : t ^ ((2 : ℝ) / (m : ℝ)) ≤ (1 + t) ^ ((2 : ℝ) / (m : ℝ)) :=
        Real.rpow_le_rpow (le_of_lt ht) (by linarith) (by positivity)
      have h2 : (1 + t) ^ ((2 : ℝ) / (m : ℝ)) ≤ (1 + t) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) h2m_le2
      exact h1.trans (h2.trans_eq (Real.rpow_two (1 + t)))
    have h1pow : (1 : ℝ) ^ ((2 : ℝ) / (m : ℝ)) = 1 := Real.one_rpow _
    rw [h1pow]
    set P := ‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ))
    have hP_pos : 0 < P := by positivity
    have hsz1_ne : 1 + sheetZSq m N 1 x φ ≠ 0 := by
      unfold sheetZSq; positivity
    calc t ^ ((2 : ℝ) / (m : ℝ)) / (P * (1 + sheetZSq m N t x φ) ^ 2)
        ≤ t ^ ((2 : ℝ) / (m : ℝ)) / (P * 1) := by gcongr
      _ = t ^ ((2 : ℝ) / (m : ℝ)) / P := by rw [mul_one]
      _ ≤ (1 + t) ^ 2 / P := by gcongr
      _ = (1 + t) ^ 2 * ((1 + sheetZSq m N 1 x φ) ^ 2 / (P * (1 + sheetZSq m N 1 x φ) ^ 2)) := by
          field_simp [hsz1_ne, ne_of_gt hP_pos]
      _ ≤ (1 + t) ^ 2 * (100 / (P * (1 + sheetZSq m N 1 x φ) ^ 2)) := by gcongr
      _ = 100 * (1 + t) ^ 2 * (1 / (P * (1 + sheetZSq m N 1 x φ) ^ 2)) := by ring

/-- **Integrable domination bound** (Section 5, p. 6):
    `1 ≤ dV_{Z(s_t)}/dV_B ≤ 100(1+t)² dV_{Z(s_1)}/dV_B` for all `m ≥ 1`, `t > 0`. -/
public theorem sheetDensity_le_dom {m N : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x φ : ℝ) :
    sheetDensity m N t x φ ≤ 100 * (1 + t) ^ 2 * sheetDensity m N 1 x φ := by
  unfold sheetDensity
  set K : ℝ := 100 * (1 + t) ^ 2
  have hK_ge1 : 1 ≤ K := by dsimp [K]; nlinarith
  have hK_pos : 0 < K := by linarith
  have hc := sheetCoeff_le_dom (N := N) hm ht x φ
  have hA : 1 + sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) ≤
      K * (1 + sheetCoeff m N 1 x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) := by
    have hfac : 0 ≤ (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) := by
      have := gB_xx_pos x; positivity
    have hmul : sheetCoeff m N t x φ * ((FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) ≤
        K * sheetCoeff m N 1 x φ * ((FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) :=
      mul_le_mul_of_nonneg_right hc hfac
    have he1 : sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) =
        sheetCoeff m N t x φ * ((FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) := by ring
    have he2 : K * sheetCoeff m N 1 x φ * ((FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) =
        K * (sheetCoeff m N 1 x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) := by ring
    linarith
  have hB : 1 + sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2 ≤
      K * (1 + sheetCoeff m N 1 x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) := by
    have hfac : 0 ≤ (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2 := by
      have := gB_xx_pos x; positivity
    have hmul : sheetCoeff m N t x φ * ((F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) ≤
        K * sheetCoeff m N 1 x φ * ((F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hc hfac
    have he1 : sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2 =
        sheetCoeff m N t x φ * ((F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) := by ring
    have he2 : K * sheetCoeff m N 1 x φ * ((F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) =
        K * (sheetCoeff m N 1 x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) := by ring
    linarith
  have hA0 : 0 ≤ 1 + sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) := by
    have := sheetCoeff_nonneg m N (le_of_lt ht) x φ; have := gB_xx_pos x; positivity
  have hB0 : 0 ≤ 1 + sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2 := by
    have := sheetCoeff_nonneg m N (le_of_lt ht) x φ; have := gB_xx_pos x; positivity
  have hA1 : 0 ≤ 1 + sheetCoeff m N 1 x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) := by
    have := sheetCoeff_nonneg m N (by norm_num : (0 : ℝ) ≤ 1) x φ; have := gB_xx_pos x; positivity
  have hB1 : 0 ≤ 1 + sheetCoeff m N 1 x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2 := by
    have := sheetCoeff_nonneg m N (by norm_num : (0 : ℝ) ≤ 1) x φ; have := gB_xx_pos x; positivity
  have hprod :
      (1 + sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) *
      (1 + sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) ≤
      K ^ 2 *
      ((1 + sheetCoeff m N 1 x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) *
       (1 + sheetCoeff m N 1 x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2)) := by
    have hm' := mul_le_mul hA hB hB0 (mul_nonneg (le_of_lt hK_pos) hA1)
    linarith
  calc Real.sqrt _ ≤ Real.sqrt (K ^ 2 * _) := Real.sqrt_le_sqrt hprod
    _ = K * Real.sqrt _ := by rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq (le_of_lt hK_pos)]

/-- Pointwise limit `lim_{t ↓ 0} sheetDensity m N t x φ = 1` for every `(x, φ)`! -/
lemma tendsto_sheetDensity_zero {m N : ℕ} (hm : 1 ≤ m) (x φ : ℝ) :
    Tendsto (fun t => sheetDensity m N t x φ) (𝓝[>] 0) (𝓝 1) := by
  unfold sheetDensity sheetCoeff
  by_cases h0 : ‖phaseDiff N x φ‖ = 0
  · simp only [h0, ↓reduceIte, zero_mul, zero_div, add_zero, mul_one, Real.sqrt_one]
    exact tendsto_const_nhds
  · simp only [h0, ↓reduceIte]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hα_pos : (0 : ℝ) < (2 : ℝ) / (m : ℝ) := by positivity
    have ht0 : Tendsto (fun t : ℝ => t ^ ((2 : ℝ) / (m : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (le_of_lt hα_pos)).tendsto 0
      rw [Real.zero_rpow (ne_of_gt hα_pos)] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hcoeff0 : Tendsto (fun t : ℝ => t ^ ((2 : ℝ) / (m : ℝ)) /
        (‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * (1 + sheetZSq m N t x φ) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t => t ^ ((2 : ℝ) / (m : ℝ)) /
          ‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ))) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        have hw_pos : 0 < ‖phaseDiff N x φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hsz : 1 ≤ (1 + sheetZSq m N t x φ) ^ 2 := by
          unfold sheetZSq; have : 0 ≤ (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) / (m : ℝ)) := by positivity
          nlinarith
        have hnn : 0 ≤ t ^ ((2 : ℝ) / (m : ℝ)) /
            (‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * (1 + sheetZSq m N t x φ) ^ 2) := by
          unfold sheetZSq; positivity
        rw [Real.norm_of_nonneg hnn]
        calc t ^ ((2 : ℝ) / (m : ℝ)) /
              (‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * (1 + sheetZSq m N t x φ) ^ 2)
            ≤ t ^ ((2 : ℝ) / (m : ℝ)) / (‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * 1) := by gcongr
          _ = t ^ ((2 : ℝ) / (m : ℝ)) / ‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) := by rw [mul_one]
      · simpa using ht0.div_const (‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)))
    have h1 : Tendsto (fun t => 1 + (t ^ ((2 : ℝ) / (m : ℝ)) /
        (‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * (1 + sheetZSq m N t x φ) ^ 2)) *
        (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((hcoeff0.mul_const _).div_const _)
    have h2 : Tendsto (fun t => 1 + (t ^ ((2 : ℝ) / (m : ℝ)) /
        (‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * (1 + sheetZSq m N t x φ) ^ 2)) *
        (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add (((hcoeff0.mul_const _).mul_const _).div_const _)
    have hprod := h1.mul h2
    rw [mul_one] at hprod
    have hsq := (Real.continuous_sqrt.tendsto 1).comp hprod
    rw [Real.sqrt_one] at hsq
    exact hsq

/-- Continuity of `t ↦ sheetDensity m N t x φ` on `(0, ∞)` for every `(x, φ)`. -/
lemma continuousOn_sheetDensity_t {m N : ℕ} (hm : 1 ≤ m) (x φ : ℝ) :
    ContinuousOn (fun t => sheetDensity m N t x φ) (Ioi 0) := by
  intro t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  unfold sheetDensity sheetCoeff
  by_cases h0 : ‖phaseDiff N x φ‖ = 0
  · simp only [h0, ↓reduceIte]
    exact continuousAt_const.continuousWithinAt
  · simp only [h0, ↓reduceIte]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hw_pos : 0 < ‖phaseDiff N x φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hc1 : ContinuousAt (fun s : ℝ => s ^ ((2 : ℝ) / (m : ℝ))) t :=
      Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht_pos))
    have hc_sz : ContinuousAt (fun s : ℝ => sheetZSq m N s x φ) t := by
      unfold sheetZSq
      have hmul : ContinuousAt (fun s : ℝ => s * ‖phaseDiff N x φ‖) t :=
        continuousAt_id.mul continuousAt_const
      exact hmul.rpow_const (Or.inl (by positivity))
    have hden_ne : ‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * (1 + sheetZSq m N t x φ) ^ 2 ≠ 0 := by
      unfold sheetZSq; positivity
    have hc_coeff : ContinuousAt (fun s : ℝ => s ^ ((2 : ℝ) / (m : ℝ)) /
        (‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * (1 + sheetZSq m N s x φ) ^ 2)) t :=
      hc1.div (continuousAt_const.mul ((continuousAt_const.add hc_sz).pow 2)) hden_ne
    exact (Real.continuous_sqrt.continuousAt.comp
      (((continuousAt_const.add ((hc_coeff.mul continuousAt_const).div continuousAt_const
        (by have := gB_xx_pos x; positivity))).mul
        (continuousAt_const.add (((hc_coeff.mul continuousAt_const).mul continuousAt_const).div
          continuousAt_const (by positivity)))))).continuousWithinAt

/-! ### 2D Integrability of `sheetDensity m N 1 x φ * gB_xx x` via AM-GM separation of variables -/

/-- Elementary norm-squared identity: `‖r e^{iφ} - c‖² = (r - c)² + 4 r c sin²(φ/2)`. -/
lemma norm_sq_phaseDiff (N : ℕ) (x φ : ℝ) :
    ‖phaseDiff N x φ‖ ^ 2 =
      (F x - (1 + Real.exp (-(2 * Real.pi * N)) / 100)) ^ 2 +
      4 * F x * (1 + Real.exp (-(2 * Real.pi * N)) / 100) * (Real.sin (φ / 2)) ^ 2 := by
  unfold phaseDiff
  set cN : ℝ := 1 + Real.exp (-(2 * Real.pi * N)) / 100
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((F x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (cN : ℂ)).re =
      F x * Real.cos φ - cN := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re]
  have him : ((F x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (cN : ℂ)).im =
      F x * Real.sin φ := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have := Real.cos_two_mul' (φ / 2)
    have hpyth := Real.sin_sq_add_cos_sq (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at this
    linarith
  have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq φ]
  linear_combination (F x) ^ 2 * hsc - 2 * F x * cN * hcos

/-- Separation-of-variables upper bound on `‖phaseDiff N x φ‖^{-(2 - 2/m)}` via AM-GM. -/
lemma phaseDiff_inv_rpow_le_sep {m N : ℕ} (hm : 1 ≤ m) {x φ : ℝ}
    (hF : F x - (1 + Real.exp (-(2 * Real.pi * N)) / 100) ≠ 0)
    (hφ : Real.sin (φ / 2) ≠ 0) :
    ‖phaseDiff N x φ‖ ^ (-((2 : ℝ) - (2 : ℝ) / (m : ℝ))) ≤
      |F x - (1 + Real.exp (-(2 * Real.pi * N)) / 100)| ^ (-((1 : ℝ) - 1 / (m : ℝ))) *
      |Real.sin (φ / 2)| ^ (-((1 : ℝ) - 1 / (m : ℝ))) := by
  set α : ℝ := 1 - 1 / (m : ℝ)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα_nn : 0 ≤ α := by
    dsimp [α]; rw [sub_nonneg, div_le_one (by positivity)]; exact hm1
  set a : ℝ := |F x - (1 + Real.exp (-(2 * Real.pi * N)) / 100)|
  set b : ℝ := |Real.sin (φ / 2)|
  have ha_pos : 0 < a := abs_pos.mpr hF
  have hb_pos : 0 < b := abs_pos.mpr hφ
  have hsq : a * b ≤ ‖phaseDiff N x φ‖ ^ 2 := by
    rw [norm_sq_phaseDiff]
    have hF_lo : (99 / 100 : ℝ) ≤ F x := (F_bounds x).1
    have hcN_ge1 : (1 : ℝ) ≤ 1 + Real.exp (-(2 * Real.pi * N)) / 100 := by
      linarith [Real.exp_pos (-(2 * Real.pi * N))]
    have h4 : (1 : ℝ) ≤ 4 * F x * (1 + Real.exp (-(2 * Real.pi * N)) / 100) := by nlinarith
    have hab : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h1 : a ^ 2 = (F x - (1 + Real.exp (-(2 * Real.pi * N)) / 100)) ^ 2 := sq_abs _
    have h2 : b ^ 2 = (Real.sin (φ / 2)) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (Real.sin (φ / 2))]
  have hw_pos : 0 < ‖phaseDiff N x φ‖ := by
    by_contra hle; push Not at hle
    have hw0 : ‖phaseDiff N x φ‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [hw0, zero_pow two_ne_zero] at hsq
    nlinarith
  have hpow1 : (‖phaseDiff N x φ‖ ^ 2) ^ (-α) ≤ (a * b) ^ (-α) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hsq hα_nn)
  rw [← Real.rpow_natCast ‖phaseDiff N x φ‖ 2, ← Real.rpow_mul (le_of_lt hw_pos),
    Real.mul_rpow (le_of_lt ha_pos) (le_of_lt hb_pos)] at hpow1
  have hexp : ((2 : ℕ) : ℝ) * (-α) = -((2 : ℝ) - (2 : ℝ) / (m : ℝ)) := by
    dsimp [α]; ring
  rw [hexp] at hpow1
  exact hpow1

/-- Helper: 1D integrability of `|t|^{-α}` on `(-δ, δ)` for `δ > 0` and `α < 1`. -/
lemma integrableOn_abs_rpow_Ioo {δ α : ℝ} (hδ : 0 < δ) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ => |t| ^ (-α)) (Ioo (-δ) δ) volume := by
  have hint_pos : IntervalIntegrable (fun t : ℝ => t ^ (-α)) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_R : IntervalIntegrable (fun t : ℝ => |t| ^ (-α)) volume 0 δ := by
    refine hint_pos.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le (le_of_lt hδ)] at ht
    rw [abs_of_pos ht.1]
  have hint_L : IntervalIntegrable (fun t : ℝ => |t| ^ (-α)) volume (-δ) 0 := by
    have hneg := hint_R.comp_sub_left (0 : ℝ)
    simp only [zero_sub, sub_self, abs_neg] at hneg
    exact hneg.symm
  have hint_all : IntervalIntegrable (fun t : ℝ => |t| ^ (-α)) volume (-δ) δ :=
    hint_L.trans hint_R
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_all).mono_set
    Ioo_subset_Ioc_self

/-- 1D integrability of `|sin(φ/2)|^{-α}` on `(-π, π)` for `0 ≤ α < 1`. -/
lemma integrableOn_abs_sin_half_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IntegrableOn (fun φ : ℝ => |Real.sin (φ / 2)| ^ (-α)) (Ioo (-Real.pi) Real.pi) volume := by
  have hdom : IntegrableOn (fun φ : ℝ => (Real.pi ^ α) * |φ| ^ (-α)) (Ioo (-Real.pi) Real.pi) volume :=
    (integrableOn_abs_rpow_Ioo Real.pi_pos hα1).const_mul (Real.pi ^ α)
  refine hdom.mono' ?_ ?_
  · exact ((Real.continuous_sin.comp (continuous_id.div_const 2)).abs.measurable.pow_const (-α)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with φ hφ hφ0
    have hφ_ne : φ ≠ 0 := hφ0
    have hhalf_le : |φ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_div_iff_of_pos_right (by norm_num)]
      exact le_of_lt (abs_lt.mpr hφ)
    have hjordan : (2 / Real.pi) * |φ / 2| ≤ |Real.sin (φ / 2)| := by
      have h := Real.mul_le_sin (abs_nonneg (φ / 2)) hhalf_le
      have hsin_abs : Real.sin |φ / 2| = |Real.sin (φ / 2)| := by
        rcases le_or_gt 0 (φ / 2) with hp | hn
        · rw [abs_of_nonneg hp, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith [abs_of_nonneg hp]))]
        · rw [abs_of_neg hn, Real.sin_neg]
          have hnn : 0 ≤ Real.sin (-(φ / 2)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg hn])
          rw [Real.sin_neg] at hnn
          rw [abs_of_nonpos (by linarith)]
      rwa [hsin_abs] at h
    have hbound : |φ| / Real.pi ≤ |Real.sin (φ / 2)| := by
      have h1 : (2 / Real.pi) * |φ / 2| = |φ| / Real.pi := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      linarith
    have hpos_lhs : 0 < |φ| / Real.pi := div_pos (abs_pos.mpr hφ_ne) Real.pi_pos
    rw [Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
    calc (|Real.sin (φ / 2)| ^ α)⁻¹
        ≤ ((|φ| / Real.pi) ^ α)⁻¹ := inv_anti₀ (by positivity) (Real.rpow_le_rpow (le_of_lt hpos_lhs) hbound hα0)
      _ = Real.pi ^ α * (|φ| ^ α)⁻¹ := by
          rw [Real.div_rpow (abs_nonneg φ) (le_of_lt Real.pi_pos), inv_div, div_eq_mul_inv]

/-- 1D integrability of `|F(x) - c_N|^{-α}` on `(0, 2π)` for `0 ≤ α < 1` and `N ≥ 1`. -/
lemma integrableOn_abs_F_sub_rpow {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IntegrableOn (fun x : ℝ => |F x - (1 + Real.exp (-(2 * Real.pi * N)) / 100)| ^ (-α))
      (Ioo 0 (2 * Real.pi)) volume := by
  set cN : ℝ := 1 + Real.exp (-(2 * Real.pi * N)) / 100
  suffices hloc : ∀ x₀ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∃ s ∈ 𝓝 x₀, IntegrableOn (fun x : ℝ => |F x - cN| ^ (-α)) s volume by
    have hcov : IsCompact (Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
    choose s hs_nhds hs_int using hloc
    obtain ⟨t, ht_sub, hcov_t⟩ := hcov.elim_nhds_subcover
      (fun x => if h : x ∈ Icc (0 : ℝ) (2 * Real.pi) then s x h else univ)
      (fun x hx => by simp only [hx, ↓reduceDIte]; exact hs_nhds x hx)
    have hunion_int : IntegrableOn (fun x : ℝ => |F x - cN| ^ (-α))
        (⋃ x ∈ t, if h : x ∈ Icc (0 : ℝ) (2 * Real.pi) then s x h else univ) volume := by
      refine integrableOn_finset_iUnion.mpr ?_
      intro x hx
      have hx_mem : x ∈ Icc (0 : ℝ) (2 * Real.pi) := ht_sub x hx
      simpa only [hx_mem, ↓reduceDIte] using hs_int x hx_mem
    exact hunion_int.mono_set (Ioo_subset_Icc_self.trans hcov_t)
  intro x₀ hx₀
  by_cases hFx₀ : F x₀ = cN
  · have hne_end : x₀ ≠ 2 * Real.pi := by
      intro h
      have hF2 : F (2 * Real.pi) = 1 := by
        have := F_periodic 0
        rw [zero_add] at this
        have hF0 : F 0 = 1 := by simp [F]
        linarith
      rw [h, hF2] at hFx₀
      dsimp [cN] at hFx₀; linarith [Real.exp_pos (-(2 * Real.pi * N))]
    have hx₀_ico : x₀ ∈ Ico 0 (2 * Real.pi) := ⟨hx₀.1, lt_of_le_of_ne hx₀.2 hne_end⟩
    have hderiv_ne : FDeriv1 x₀ ≠ 0 := by
      have he := Real.exp_pos (-(2 * Real.pi * N))
      exact (lemma1_regular_levels hN (a := cN) (by dsimp [cN]; linarith) (by dsimp [cN]; linarith)).2
        x₀ hx₀_ico hFx₀
    set m0 : ℝ := |FDeriv1 x₀| / 2
    have hm0_pos : 0 < m0 := div_pos (abs_pos.mpr hderiv_ne) (by norm_num)
    have hderiv_tendsto : Tendsto (fun x => (F x - F x₀) / (x - x₀)) (𝓝[≠] x₀) (𝓝 (FDeriv1 x₀)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_F x₀)
      refine h.congr (fun x => ?_)
      simp [slope_def_field]
    have hev : ∀ᶠ x in 𝓝[≠] x₀, m0 ≤ |(F x - F x₀) / (x - x₀)| := by
      have habs := (continuous_abs.tendsto (FDeriv1 x₀)).comp hderiv_tendsto
      have hm0_lt : m0 < |FDeriv1 x₀| := by dsimp [m0]; linarith [abs_pos.mpr hderiv_ne]
      exact habs.eventually (le_mem_nhds hm0_lt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    refine ⟨Ioo (x₀ - δ) (x₀ + δ), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    have hdom : IntegrableOn (fun x : ℝ => m0 ^ (-α) * |x - x₀| ^ (-α)) (Ioo (x₀ - δ) (x₀ + δ)) volume := by
      apply Integrable.const_mul
      have h1 : IntervalIntegrable (fun t : ℝ => |t| ^ (-α)) volume (-δ) δ :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr (integrableOn_abs_rpow_Ioo hδ_pos hα1)
      have hshift : IntervalIntegrable (fun x : ℝ => |x - x₀| ^ (-α)) volume (x₀ - δ) (x₀ + δ) := by
        have h := h1.comp_sub_right x₀
        rw [show -δ + x₀ = x₀ - δ by ring, show δ + x₀ = x₀ + δ by ring] at h
        exact h
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hshift).mono_set Ioo_subset_Ioc_self
    refine hdom.mono' ?_ ?_
    · exact (((continuous_F.sub continuous_const).abs.measurable).pow_const (-α)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x₀))] with x hx hxne
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
      have hbd := hδ hdist hxne
      rw [hFx₀, abs_div] at hbd
      have hmul : m0 * |x - x₀| ≤ |F x - cN| := by
        rwa [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxne))] at hbd
      have habs_pos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hxne)
      rw [Real.norm_of_nonneg (by positivity),
        Real.rpow_neg (abs_nonneg _), Real.rpow_neg (le_of_lt hm0_pos), Real.rpow_neg (abs_nonneg _)]
      calc (|F x - cN| ^ α)⁻¹
          ≤ ((m0 * |x - x₀|) ^ α)⁻¹ := inv_anti₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) hmul hα0)
        _ = (m0 ^ α)⁻¹ * (|x - x₀| ^ α)⁻¹ := by
            rw [Real.mul_rpow (le_of_lt hm0_pos) (abs_nonneg _), mul_inv]
  · have hne_nhds : ∀ᶠ x in 𝓝 x₀, F x ≠ cN :=
      continuous_F.continuousAt.eventually (isOpen_ne.mem_nhds hFx₀)
    rw [Metric.eventually_nhds_iff] at hne_nhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hne_nhds
    refine ⟨Icc (x₀ - δ / 2) (x₀ + δ / 2), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    apply ContinuousOn.integrableOn_Icc
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hne : F x ≠ cN := hδ hdist
    have h1 : ContinuousAt (fun t => |F t - cN|) x :=
      (continuous_F.sub continuous_const).abs.continuousAt
    exact (h1.rpow_const (Or.inl (abs_ne_zero.mpr (sub_ne_zero.mpr hne)))).continuousWithinAt

/-- **2D integrability of `sheetDensity m N 1 x φ * gB_xx x`** on `(0, 2π) × (-π, π)`! -/
lemma integrableOn_sheetDensity_one {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    IntegrableOn (fun p : ℝ × ℝ => sheetDensity m N 1 p.1 p.2 * gB_xx p.1)
      (Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  set S := Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    continuous_FDeriv1.continuousOn
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    continuous_gB_xx.continuousOn
  set C0 : ℝ := max 1 (max M1 (max Mg 10))
  have hC0_pos : 0 < C0 := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  set Cbig : ℝ := 20 * C0 ^ 3 + 20
  set α : ℝ := 1 - 1 / (m : ℝ)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα0 : 0 ≤ α := by dsimp [α]; rw [sub_nonneg, div_le_one (by positivity)]; exact hm1
  have hα1 : α < 1 := by dsimp [α]; linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
  have hint_x := integrableOn_abs_F_sub_rpow hN hα0 hα1
  have hint_φ := integrableOn_abs_sin_half_rpow hα0 hα1
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ =>
      |F p.1 - (1 + Real.exp (-(2 * Real.pi * N)) / 100)| ^ (-α) * |Real.sin (p.2 / 2)| ^ (-α)) S volume := by
    have h := Integrable.mul_prod hint_x hint_φ
    simpa [IntegrableOn, S, Measure.volume_eq_prod, Measure.prod_restrict] using h
  have hint_const : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) S volume :=
    integrableOn_const (hs := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top).ne)
  have hdom : IntegrableOn (fun p : ℝ × ℝ =>
      Cbig * (1 + |F p.1 - (1 + Real.exp (-(2 * Real.pi * N)) / 100)| ^ (-α) *
        |Real.sin (p.2 / 2)| ^ (-α))) S volume :=
    (hint_const.add hint_prod).const_mul Cbig
  have hmeas_w : Measurable (fun p : ℝ × ℝ => ‖phaseDiff N p.1 p.2‖) := by
    unfold phaseDiff
    exact ((((Complex.continuous_ofReal.comp (continuous_F.comp continuous_fst)).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).sub
      continuous_const).norm).measurable
  have hmeas_coeff : Measurable (fun p : ℝ × ℝ => sheetCoeff m N 1 p.1 p.2) := by
    unfold sheetCoeff sheetZSq
    refine Measurable.ite ((isClosed_singleton (x := (0 : ℝ))).measurableSet.preimage hmeas_w) measurable_const ?_
    exact measurable_const.div ((hmeas_w.pow_const _).mul
      ((measurable_const.add ((measurable_const.mul hmeas_w).pow_const _)).pow_const 2))
  have hmeas_dens : Measurable (fun p : ℝ × ℝ => sheetDensity m N 1 p.1 p.2 * gB_xx p.1) := by
    unfold sheetDensity
    have hm1' : Measurable (fun p : ℝ × ℝ => FDeriv1 p.1) := (continuous_FDeriv1.comp continuous_fst).measurable
    have hm2' : Measurable (fun p : ℝ × ℝ => F p.1) := (continuous_F.comp continuous_fst).measurable
    have hmg : Measurable (fun p : ℝ × ℝ => gB_xx p.1) := (continuous_gB_xx.comp continuous_fst).measurable
    exact (((measurable_const.add ((hmeas_coeff.mul (hm1'.pow_const 2)).div (measurable_const.mul hmg))).mul
      (measurable_const.add (((hmeas_coeff.mul (hm2'.pow_const 2)).mul
        ((measurable_const.div hmg).add measurable_const)).div measurable_const))).sqrt).mul hmg
  refine hdom.mono' hmeas_dens.aestronglyMeasurable ?_
  have hnull_φ : volume {φ : ℝ | φ ∈ Ioo (-Real.pi) Real.pi ∧ Real.sin (φ / 2) = 0} = 0 := by
    have hsub : {φ : ℝ | φ ∈ Ioo (-Real.pi) Real.pi ∧ Real.sin (φ / 2) = 0} ⊆ {0} := by
      intro φ ⟨hφ, hs⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : Real.sin (-(φ / 2)) > 0 :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ.1, Real.pi_pos])
        rw [Real.sin_neg] at this; linarith
      · have : Real.sin (φ / 2) > 0 :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ.2, Real.pi_pos])
        linarith
    exact measure_mono_null hsub (measure_singleton 0)
  have hnull_x : volume {x : ℝ | x ∈ Ioo 0 (2 * Real.pi) ∧ F x = 1 + Real.exp (-(2 * Real.pi * N)) / 100} = 0 := by
    set S0 := {x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ F x = 1 + Real.exp (-(2 * Real.pi * N)) / 100}
    have hfin : S0.Finite := by
      have hc : S0.ncard = 4 * N := (lemma1_regular_levels hN (a := 1 + Real.exp (-(2 * Real.pi * N)) / 100)
        (by linarith [Real.exp_pos (-(2 * Real.pi * N))])
        (by linarith [Real.exp_pos (-(2 * Real.pi * N))])).1
      by_contra hinf
      have h0 : S0.ncard = 0 := Set.Infinite.ncard hinf
      omega
    have hsub0 : {x : ℝ | x ∈ Ioo 0 (2 * Real.pi) ∧ F x = 1 + Real.exp (-(2 * Real.pi * N)) / 100} ⊆ S0 :=
      fun x hx => ⟨Ioo_subset_Ico_self hx.1, hx.2⟩
    exact measure_mono_null hsub0 (hfin.measure_zero volume)
  have hae_bad : volume {p : ℝ × ℝ | p ∈ S ∧
      (F p.1 = 1 + Real.exp (-(2 * Real.pi * N)) / 100 ∨ Real.sin (p.2 / 2) = 0)} = 0 := by
    have hsub : {p : ℝ × ℝ | p ∈ S ∧
        (F p.1 = 1 + Real.exp (-(2 * Real.pi * N)) / 100 ∨ Real.sin (p.2 / 2) = 0)} ⊆
        ({x : ℝ | x ∈ Ioo 0 (2 * Real.pi) ∧ F x = 1 + Real.exp (-(2 * Real.pi * N)) / 100} ×ˢ
          Ioo (-Real.pi) Real.pi) ∪
        (Ioo 0 (2 * Real.pi) ×ˢ {φ : ℝ | φ ∈ Ioo (-Real.pi) Real.pi ∧ Real.sin (φ / 2) = 0}) := by
      rintro ⟨x, φ⟩ ⟨⟨hx, hφ⟩, hF | hsin⟩
      · left; exact ⟨⟨hx, hF⟩, hφ⟩
      · right; exact ⟨hx, ⟨hφ, hsin⟩⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod, hnull_x, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, hnull_φ, mul_zero]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hae_bad)] with p hp hgood
  have hF_ne : F p.1 - (1 + Real.exp (-(2 * Real.pi * N)) / 100) ≠ 0 := by
    intro h; exact hgood ⟨hp, Or.inl (sub_eq_zero.mp h)⟩
  have hφ_ne : Real.sin (p.2 / 2) ≠ 0 := by
    intro h; exact hgood ⟨hp, Or.inr h⟩
  have hx_icc : p.1 ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioo_subset_Icc_self hp.1
  have hFD1_le : |FDeriv1 p.1| ≤ C0 :=
    (le_trans (by simpa [Real.norm_eq_abs] using hM1 p.1 hx_icc)
      (le_trans (le_max_left _ _) (le_max_right 1 _)))
  have hg_le : gB_xx p.1 ≤ C0 := by
    have h1 : |gB_xx p.1| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg p.1 hx_icc
    rw [abs_of_pos (gB_xx_pos p.1)] at h1
    exact h1.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 1 _)))
  have hg_ge : (9 / 11 : ℝ) ≤ gB_xx p.1 := gB_xx_ge p.1
  have hF_le : F p.1 ≤ 2 := by linarith [(F_bounds p.1).2]
  have hcoeff_le : sheetCoeff m N 1 p.1 p.2 ≤
      |F p.1 - (1 + Real.exp (-(2 * Real.pi * N)) / 100)| ^ (-α) * |Real.sin (p.2 / 2)| ^ (-α) := by
    unfold sheetCoeff
    split_ifs with h0
    · positivity
    · have hw_pos : 0 < ‖phaseDiff N p.1 p.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsz : 1 ≤ (1 + sheetZSq m N 1 p.1 p.2) ^ 2 := by
        unfold sheetZSq; have : 0 ≤ (1 * ‖phaseDiff N p.1 p.2‖) ^ ((2 : ℝ) / (m : ℝ)) := by positivity
        nlinarith
      rw [Real.one_rpow]
      calc 1 / (‖phaseDiff N p.1 p.2‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * (1 + sheetZSq m N 1 p.1 p.2) ^ 2)
          ≤ 1 / (‖phaseDiff N p.1 p.2‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * 1) := by gcongr
        _ = ‖phaseDiff N p.1 p.2‖ ^ (-((2 : ℝ) - (2 : ℝ) / (m : ℝ))) := by
            rw [mul_one, one_div, Real.rpow_neg (le_of_lt hw_pos)]
        _ ≤ _ := phaseDiff_inv_rpow_le_sep hm hF_ne hφ_ne
  set R := |F p.1 - (1 + Real.exp (-(2 * Real.pi * N)) / 100)| ^ (-α) * |Real.sin (p.2 / 2)| ^ (-α)
  have hR_nn : 0 ≤ R := by positivity
  have hdens_le : sheetDensity m N 1 p.1 p.2 ≤
      (1 + 2 * C0 ^ 2 * R) + (1 + 10 * R) := by
    unfold sheetDensity
    have hc_nn := sheetCoeff_nonneg m N (by norm_num : (0 : ℝ) ≤ 1) p.1 p.2
    have hA_le : 1 + sheetCoeff m N 1 p.1 p.2 * (FDeriv1 p.1) ^ 2 / ((m : ℝ) ^ 2 * gB_xx p.1) ≤
        1 + 2 * C0 ^ 2 * R := by
      have h1 : (FDeriv1 p.1) ^ 2 ≤ C0 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hFD1_le 2
      have hden : (9 / 11 : ℝ) ≤ (m : ℝ) ^ 2 * gB_xx p.1 := by nlinarith
      have hdiv : (FDeriv1 p.1) ^ 2 / ((m : ℝ) ^ 2 * gB_xx p.1) ≤ 2 * C0 ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg C0]
      have hmul := mul_le_mul hcoeff_le hdiv
        (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (le_of_lt (gB_xx_pos p.1)))) hR_nn
      have heq : sheetCoeff m N 1 p.1 p.2 * (FDeriv1 p.1) ^ 2 / ((m : ℝ) ^ 2 * gB_xx p.1) =
          sheetCoeff m N 1 p.1 p.2 * ((FDeriv1 p.1) ^ 2 / ((m : ℝ) ^ 2 * gB_xx p.1)) := by ring
      linarith
    have hB_le : 1 + sheetCoeff m N 1 p.1 p.2 * (F p.1) ^ 2 * (1 / gB_xx p.1 + 1) / (m : ℝ) ^ 2 ≤
        1 + 10 * R := by
      have h1 : (F p.1) ^ 2 ≤ 4 := by nlinarith [F_pos p.1]
      have h2 : 1 / gB_xx p.1 + 1 ≤ 2.5 := by
        have : 1 / gB_xx p.1 ≤ 11 / 9 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have h3 : (F p.1) ^ 2 * (1 / gB_xx p.1 + 1) / (m : ℝ) ^ 2 ≤ 10 := by
        rw [div_le_iff₀ (by positivity)]
        have : (F p.1) ^ 2 * (1 / gB_xx p.1 + 1) ≤ 10 := by nlinarith [sq_nonneg (F p.1)]
        nlinarith
      have hmul := mul_le_mul hcoeff_le h3 (by positivity) hR_nn
      have heq : sheetCoeff m N 1 p.1 p.2 * (F p.1) ^ 2 * (1 / gB_xx p.1 + 1) / (m : ℝ) ^ 2 =
          sheetCoeff m N 1 p.1 p.2 * ((F p.1) ^ 2 * (1 / gB_xx p.1 + 1) / (m : ℝ) ^ 2) := by ring
      linarith
    have hA_nn : 0 ≤ 1 + sheetCoeff m N 1 p.1 p.2 * (FDeriv1 p.1) ^ 2 / ((m : ℝ) ^ 2 * gB_xx p.1) := by
      have := gB_xx_pos p.1; positivity
    have hB_nn : 0 ≤ 1 + sheetCoeff m N 1 p.1 p.2 * (F p.1) ^ 2 * (1 / gB_xx p.1 + 1) / (m : ℝ) ^ 2 := by
      have := gB_xx_pos p.1; positivity
    have hsqrt_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a * b) ≤ a + b := by
      intro a b ha hb
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    exact (hsqrt_le _ _ hA_nn hB_nn).trans (add_le_add hA_le hB_le)
  rw [Real.norm_of_nonneg (mul_nonneg (sheetDensity_nonneg m N 1 p.1 p.2) (le_of_lt (gB_xx_pos p.1)))]
  have hC0_ge1 : 1 ≤ C0 := le_max_left 1 _
  have hC0_ge10 : 10 ≤ C0 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 1 _))
  calc sheetDensity m N 1 p.1 p.2 * gB_xx p.1
      ≤ ((1 + 2 * C0 ^ 2 * R) + (1 + 10 * R)) * C0 :=
        mul_le_mul hdens_le hg_le (le_of_lt (gB_xx_pos p.1)) (by positivity)
    _ ≤ Cbig * (1 + R) := by
        dsimp [Cbig]
        have h1 : 2 * C0 ≤ 20 * C0 ^ 3 + 20 := by nlinarith [sq_nonneg C0]
        have h2 : (2 * C0 ^ 3 + 10 * C0) ≤ 20 * C0 ^ 3 + 20 := by nlinarith [sq_nonneg C0]
        nlinarith

/-- Integrability of `sheetDensity m N t p.1 p.2 * gB_xx p.1` for every `t > 0`. -/
lemma integrableOn_sheetDensity_t {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun p : ℝ × ℝ => sheetDensity m N t p.1 p.2 * gB_xx p.1)
      (Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ => 100 * (1 + t) ^ 2 * (sheetDensity m N 1 p.1 p.2 * gB_xx p.1))
      (Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi) volume :=
    (integrableOn_sheetDensity_one hm hN).const_mul (100 * (1 + t) ^ 2)
  have hmeas_w : Measurable (fun p : ℝ × ℝ => ‖phaseDiff N p.1 p.2‖) := by
    unfold phaseDiff
    exact ((((Complex.continuous_ofReal.comp (continuous_F.comp continuous_fst)).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).sub
      continuous_const).norm).measurable
  have hmeas_coeff : Measurable (fun p : ℝ × ℝ => sheetCoeff m N t p.1 p.2) := by
    unfold sheetCoeff sheetZSq
    refine Measurable.ite ((isClosed_singleton (x := (0 : ℝ))).measurableSet.preimage hmeas_w) measurable_const ?_
    exact measurable_const.div ((hmeas_w.pow_const _).mul
      ((measurable_const.add ((measurable_const.mul hmeas_w).pow_const _)).pow_const 2))
  have hmeas_dens : Measurable (fun p : ℝ × ℝ => sheetDensity m N t p.1 p.2 * gB_xx p.1) := by
    unfold sheetDensity
    have hm1 : Measurable (fun p : ℝ × ℝ => FDeriv1 p.1) := (continuous_FDeriv1.comp continuous_fst).measurable
    have hm2 : Measurable (fun p : ℝ × ℝ => F p.1) := (continuous_F.comp continuous_fst).measurable
    have hmg : Measurable (fun p : ℝ × ℝ => gB_xx p.1) := (continuous_gB_xx.comp continuous_fst).measurable
    exact (((measurable_const.add ((hmeas_coeff.mul (hm1.pow_const 2)).div (measurable_const.mul hmg))).mul
      (measurable_const.add (((hmeas_coeff.mul (hm2.pow_const 2)).mul
        ((measurable_const.div hmg).add measurable_const)).div measurable_const))).sqrt).mul hmg
  refine h1.mono' hmeas_dens.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (mul_nonneg (sheetDensity_nonneg m N t p.1 p.2) (le_of_lt (gB_xx_pos p.1)))]
  have hle := sheetDensity_le_dom (N := N) hm ht p.1 p.2
  have hg := le_of_lt (gB_xx_pos p.1)
  calc sheetDensity m N t p.1 p.2 * gB_xx p.1
      ≤ (100 * (1 + t) ^ 2 * sheetDensity m N 1 p.1 p.2) * gB_xx p.1 :=
        mul_le_mul_of_nonneg_right hle hg
    _ = 100 * (1 + t) ^ 2 * (sheetDensity m N 1 p.1 p.2 * gB_xx p.1) := by ring

lemma base_prod_integral :
    ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi, gB_xx p.1 =
      (2 * Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), gB_xx x := by
  have h : ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi, gB_xx p.1 * (1 : ℝ) =
      (∫ x in Ioo 0 (2 * Real.pi), gB_xx x) * (∫ _y in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod_mul gB_xx (fun _ => (1 : ℝ)) _ _
  simp only [mul_one, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)] at h
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  ring

/-- Lower bound: `zeroSetVolume m N t ≥ m * volB` for all `t > 0`. -/
public theorem zeroSetVolume_ge_endpoint {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    (m : ℝ) * volB ≤ zeroSetVolume m N t := by
  unfold zeroSetVolume volB
  have h1 : ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi, gB_xx p.1 ≤
      ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
        sheetDensity m N t p.1 p.2 * gB_xx p.1 := by
    refine setIntegral_mono_on ?_ (integrableOn_sheetDensity_t hm hN ht)
      (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    · have hcx : IntegrableOn gB_xx (Ioo 0 (2 * Real.pi)) volume :=
        continuous_gB_xx.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hc1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
        integrableOn_const measure_Ioo_lt_top.ne
      have h := Integrable.mul_prod hcx hc1
      simpa [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using h
    · intro p _
      have hge := sheetDensity_ge_one m N (le_of_lt ht) p.1 p.2
      nlinarith [gB_xx_pos p.1]
  rw [base_prod_integral] at h1
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) * (2 * Real.pi) ^ 2 := by positivity
  nlinarith

/-- **Dominated convergence**: `t ↦ zeroSetVolume m N t` is continuous on `(0, ∞)`. -/
public theorem continuousOn_zeroSetVolume {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ContinuousOn (zeroSetVolume m N) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := mem_Ioi.mp ht₀
  unfold zeroSetVolume
  have hlim : Tendsto (fun t => ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
      sheetDensity m N t p.1 p.2 * gB_xx p.1) (𝓝[Ioi 0] t₀)
      (𝓝 (∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
        sheetDensity m N t₀ p.1 p.2 * gB_xx p.1)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun p : ℝ × ℝ => 100 * (1 + (t₀ + 1)) ^ 2 * (sheetDensity m N 1 p.1 p.2 * gB_xx p.1))
      ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (integrableOn_sheetDensity_t hm hN ht).aestronglyMeasurable
    · have hmem2 : Ioo (0 : ℝ) (t₀ + 1) ∈ 𝓝[Ioi 0] t₀ :=
        nhdsWithin_le_nhds (Ioo_mem_nhds ht₀_pos (by linarith))
      filter_upwards [hmem2] with t ht
      filter_upwards with p
      rw [Real.norm_of_nonneg (mul_nonneg (sheetDensity_nonneg m N t p.1 p.2) (le_of_lt (gB_xx_pos p.1)))]
      have hle := sheetDensity_le_dom (N := N) hm ht.1 p.1 p.2
      have hinc : 100 * (1 + t) ^ 2 ≤ 100 * (1 + (t₀ + 1)) ^ 2 := by nlinarith [ht.1, ht.2]
      have hg := le_of_lt (gB_xx_pos p.1)
      have hd1 : 0 ≤ sheetDensity m N 1 p.1 p.2 := sheetDensity_nonneg m N 1 p.1 p.2
      calc sheetDensity m N t p.1 p.2 * gB_xx p.1
          ≤ (100 * (1 + t) ^ 2 * sheetDensity m N 1 p.1 p.2) * gB_xx p.1 :=
            mul_le_mul_of_nonneg_right hle hg
        _ ≤ (100 * (1 + (t₀ + 1)) ^ 2 * sheetDensity m N 1 p.1 p.2) * gB_xx p.1 := by gcongr
        _ = 100 * (1 + (t₀ + 1)) ^ 2 * (sheetDensity m N 1 p.1 p.2 * gB_xx p.1) := by ring
    · exact (integrableOn_sheetDensity_one hm hN).const_mul _
    · filter_upwards with p
      exact ((continuousOn_sheetDensity_t hm p.1 p.2 t₀ ht₀).tendsto).mul tendsto_const_nhds
  exact tendsto_const_nhds.mul hlim

public theorem tendsto_zeroSetVolume_zero {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    Tendsto (zeroSetVolume m N) (𝓝[>] 0) (𝓝 ((m : ℝ) * volB)) := by
  unfold zeroSetVolume volB
  have hlim_int : Tendsto (fun t => ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
      sheetDensity m N t p.1 p.2 * gB_xx p.1) (𝓝[>] 0)
      (𝓝 (∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi, (1 : ℝ) * gB_xx p.1)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun p : ℝ × ℝ => 100 * (1 + (1 : ℝ)) ^ 2 * (sheetDensity m N 1 p.1 p.2 * gB_xx p.1))
      ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (integrableOn_sheetDensity_t hm hN ht).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      filter_upwards with p
      rw [Real.norm_of_nonneg (mul_nonneg (sheetDensity_nonneg m N t p.1 p.2) (le_of_lt (gB_xx_pos p.1)))]
      have hle := sheetDensity_le_dom (N := N) hm ht.1 p.1 p.2
      have hinc : 100 * (1 + t) ^ 2 ≤ 100 * (1 + (1 : ℝ)) ^ 2 := by nlinarith [ht.1, ht.2]
      have hg := le_of_lt (gB_xx_pos p.1)
      have hd1 : 0 ≤ sheetDensity m N 1 p.1 p.2 := sheetDensity_nonneg m N 1 p.1 p.2
      calc sheetDensity m N t p.1 p.2 * gB_xx p.1
          ≤ (100 * (1 + t) ^ 2 * sheetDensity m N 1 p.1 p.2) * gB_xx p.1 :=
            mul_le_mul_of_nonneg_right hle hg
        _ ≤ (100 * (1 + (1 : ℝ)) ^ 2 * sheetDensity m N 1 p.1 p.2) * gB_xx p.1 := by gcongr
        _ = 100 * (1 + (1 : ℝ)) ^ 2 * (sheetDensity m N 1 p.1 p.2 * gB_xx p.1) := by ring
    · exact (integrableOn_sheetDensity_one hm hN).const_mul _
    · filter_upwards with p
      exact (tendsto_sheetDensity_zero hm p.1 p.2).mul tendsto_const_nhds
  simp only [one_mul] at hlim_int
  rw [base_prod_integral] at hlim_int
  have hmul := tendsto_const_nhds.mul hlim_int (a := (m : ℝ) * (2 * Real.pi) ^ 2)
  convert hmul using 2
  ring

/-! ### Direct rigorous proof of eq. (9): `zeroSetVolume m N t ≥ 8 π³ N` for `t ≥ 200 e^{2πN}` -/

lemma sheetDensity_mul_gB_ge {m N : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x φ : ℝ) :
    |FDeriv1 x| * F x * sheetCoeff m N t x φ / (m : ℝ) ≤
      (m : ℝ) * sheetDensity m N t x φ * gB_xx x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_nn := sheetCoeff_nonneg m N (le_of_lt ht) x φ
  have hg_pos := gB_xx_pos x
  have hF_pos := F_pos x
  unfold sheetDensity
  have hA : sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) ≤
      1 + sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) := by linarith
  have hB : sheetCoeff m N t x φ * (F x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) ≤
      1 + sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2 := by
    have h1 : 1 / gB_xx x ≤ 1 / gB_xx x + 1 := by linarith
    have h2 : sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x) / (m : ℝ) ^ 2 ≤
        sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2 := by gcongr
    have heq : sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x) / (m : ℝ) ^ 2 =
        sheetCoeff m N t x φ * (F x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x) := by ring
    linarith
  have hprod : (sheetCoeff m N t x φ * |FDeriv1 x| * F x / ((m : ℝ) ^ 2 * gB_xx x)) ^ 2 ≤
      (1 + sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) *
      (1 + sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) := by
    have hmul := mul_le_mul hA hB (by positivity) (by positivity)
    refine le_trans ?_ hmul
    apply le_of_eq
    rw [div_pow, mul_pow, mul_pow, sq_abs]
    field_simp [ne_of_gt hm_pos, ne_of_gt hg_pos]
  have hsqrt : sheetCoeff m N t x φ * |FDeriv1 x| * F x / ((m : ℝ) ^ 2 * gB_xx x) ≤
      Real.sqrt ((1 + sheetCoeff m N t x φ * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) *
        (1 + sheetCoeff m N t x φ * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ sheetCoeff m N t x φ * |FDeriv1 x| * F x / ((m : ℝ) ^ 2 * gB_xx x))]
    exact Real.sqrt_le_sqrt hprod
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (le_of_lt hm_pos)) (le_of_lt hg_pos)
  refine le_trans ?_ hmul
  apply le_of_eq
  field_simp [ne_of_gt hm_pos, ne_of_gt hg_pos]

/-- Euclidean norm on `ℝ × ℝ`. -/
noncomputable def eucNorm (q : ℝ × ℝ) : ℝ :=
  Real.sqrt (q.1 ^ 2 + q.2 ^ 2)

lemma eucNorm_polarCoord_symm {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    eucNorm (polarCoord.symm p) = p.1 := by
  unfold eucNorm
  have h : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq p.2
    linear_combination p.1 ^ 2 * hsc
  simpa [polarCoord] using (congrArg Real.sqrt h).trans (Real.sqrt_sq hp)

lemma eucNorm_phaseDiff_eq (N : ℕ) (x φ : ℝ) :
    eucNorm (F x * Real.cos φ - (1 + Real.exp (-(2 * Real.pi * N)) / 100), F x * Real.sin φ) =
      ‖phaseDiff N x φ‖ := by
  unfold eucNorm phaseDiff
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  set cN : ℝ := 1 + Real.exp (-(2 * Real.pi * N)) / 100
  have hre : ((F x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (cN : ℂ)).re =
      F x * Real.cos φ - cN := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re]
  have him : ((F x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (cN : ℂ)).im =
      F x * Real.sin φ := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  ring

lemma eucNorm_smul {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    eucNorm (t * a, t * b) = t * eucNorm (a, b) := by
  unfold eucNorm
  rw [show (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- 1D scaling of Lebesgue `lintegral`: `∫⁻ x, g (t * x) = ofReal (t⁻¹) * ∫⁻ x, g x` for `t > 0`. -/
lemma lintegral_comp_mul_pos {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, g (t * x) = ENNReal.ofReal t⁻¹ * ∫⁻ x : ℝ, g x := by
  have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := fun x : ℝ => t * x)
    (f' := fun _ => t) MeasurableSet.univ
    (fun x _ => ((hasDerivAt_id x).const_mul t).congr_deriv (mul_one t) |>.hasDerivWithinAt)
    (fun x _ y _ hxy => mul_left_cancel₀ (ne_of_gt ht) hxy) g
  have himg : (fun x : ℝ => t * x) '' univ = univ := by
    ext y; simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨t⁻¹ * y, by field_simp [ne_of_gt ht]⟩
  rw [himg, Measure.restrict_univ] at h
  simp only [abs_of_pos ht] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt ht)),
    inv_mul_cancel₀ (ne_of_gt ht), ENNReal.ofReal_one, one_mul]

/-- **Eq. (9) — Unboundedness at a fixed eigenvalue**:
    For all `m, N ≥ 1` and `t ≥ 200 e^{2πN}`, `zeroSetVolume m N t ≥ 8 π³ N`! -/
public theorem zeroSetVolume_ge_unbounded {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {t : ℝ} (ht : 200 * Real.exp (2 * Real.pi * N) ≤ t) :
    8 * Real.pi ^ 3 * (N : ℝ) ≤ zeroSetVolume m N t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  set cN : ℝ := 1 + Real.exp (-(2 * Real.pi * N)) / 100
  set δ : ℝ := Real.exp (-(2 * Real.pi * N)) / 200
  have hδ_pos : 0 < δ := by positivity
  have hinv_t : 1 / t ≤ δ := by
    dsimp [δ]
    rw [Real.exp_neg, div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 200), one_mul]
    have he : 0 < Real.exp (2 * Real.pi * N) := Real.exp_pos _
    calc (200 : ℝ) = (200 * Real.exp (2 * Real.pi * N)) * (Real.exp (2 * Real.pi * N))⁻¹ := by
          field_simp [ne_of_gt he]
      _ ≤ t * (Real.exp (2 * Real.pi * N))⁻¹ :=
          mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (le_of_lt he))
      _ = (Real.exp (2 * Real.pi * N))⁻¹ * t := mul_comm _ _
  have hcN_sub_pos : 0 < cN - δ := by dsimp [cN, δ]; linarith [Real.exp_pos (-(2 * Real.pi * N))]
  let K : ℝ × ℝ → ℝ≥0∞ := fun q =>
    if 0 < eucNorm q ∧ eucNorm q < 1 then
      ENNReal.ofReal (1 / ((m : ℝ) * (eucNorm q) ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) *
        (1 + (eucNorm q) ^ ((2 : ℝ) / (m : ℝ))) ^ 2))
    else 0
  have hmeas_euc : Measurable eucNorm :=
    (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt).measurable
  have hmeas_K : Measurable K := by
    refine Measurable.ite ((measurableSet_lt measurable_const hmeas_euc).inter
      (measurableSet_lt hmeas_euc measurable_const)) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.div ((measurable_const.mul (hmeas_euc.pow_const _)).mul
        ((measurable_const.add (hmeas_euc.pow_const _)).pow_const 2)))
  -- Step 1: ENNReal.ofReal (π / 2) ≤ ∫⁻_{ℝ²} K via polar coordinates + radial_sheet_integral.
  have hK_int_ge : ENNReal.ofReal (Real.pi / 2) ≤ ∫⁻ q : ℝ × ℝ, K q := by
    rw [← lintegral_comp_polarCoord_symm K]
    have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
      prod_mono Ioo_subset_Ioi_self subset_rfl
    refine le_trans ?_ (lintegral_mono_set hsub)
    have hcongr : ∫⁻ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 • K (polarCoord.symm p) =
        ∫⁻ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (p.1 ^ ((2 : ℝ) / (m : ℝ) - 1) /
            ((m : ℝ) * (1 + p.1 ^ ((2 : ℝ) / (m : ℝ))) ^ 2)) := by
      refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
      rintro ⟨R, θ⟩ ⟨⟨hR0, hR1⟩, _⟩
      have he := eucNorm_polarCoord_symm (p := (R, θ)) (le_of_lt hR0)
      dsimp only [K, smul_eq_mul]
      rw [he, ite_eq_left_iff.mpr (fun h => False.elim (h ⟨hR0, hR1⟩)), ← ENNReal.ofReal_mul (le_of_lt hR0)]
      congr 1
      have hpow : R / R ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) = R ^ ((2 : ℝ) / (m : ℝ) - 1) := by
        have h1 : R ^ (1 : ℝ) / R ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) = R ^ ((1 : ℝ) - ((2 : ℝ) - (2 : ℝ) / (m : ℝ))) :=
          (Real.rpow_sub hR0 1 _).symm
        rw [Real.rpow_one] at h1
        rw [h1]; congr 1; ring
      calc R * (1 / ((m : ℝ) * R ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * (1 + R ^ ((2 : ℝ) / (m : ℝ))) ^ 2))
          = (R / R ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ))) / ((m : ℝ) * (1 + R ^ ((2 : ℝ) / (m : ℝ))) ^ 2) := by
            have hne1 : R ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) ≠ 0 := by positivity
            have hne2 : (1 + R ^ ((2 : ℝ) / (m : ℝ))) ^ 2 ≠ 0 := by positivity
            field_simp [ne_of_gt hm_pos, hne1, hne2]
        _ = R ^ ((2 : ℝ) / (m : ℝ) - 1) / ((m : ℝ) * (1 + R ^ ((2 : ℝ) / (m : ℝ))) ^ 2) := by rw [hpow]
    rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ (by
        exact (ENNReal.measurable_ofReal.comp
          ((measurable_fst.pow_const _).div
            (measurable_const.mul ((measurable_const.add (measurable_fst.pow_const _)).pow_const 2)))).aemeasurable)]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      radial_sheet_integral hm, ← ENNReal.ofReal_mul (by norm_num)]
    exact le_of_eq (by congr 1; ring)
  -- Step 2: Shift by (cN, 0) and scale by t: f(p) = t² K(t(p.1 - cN), t p.2) has ∫⁻ f = ∫⁻ K ≥ π/2.
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (t ^ 2) * K (t * (p.1 - cN), t * p.2)
  have hmeas_f : Measurable f :=
    measurable_const.mul (hmeas_K.comp
      ((measurable_const.mul (measurable_fst.sub measurable_const)).prodMk
        (measurable_const.mul measurable_snd)))
  have hf_int : ∫⁻ p : ℝ × ℝ, f p = ∫⁻ q : ℝ × ℝ, K q := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_f.aemeasurable,
      lintegral_prod _ hmeas_K.aemeasurable]
    have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, f (x, y) =
        ENNReal.ofReal t * ∫⁻ y' : ℝ, K (t * (x - cN), y') := by
      intro x
      dsimp only [f]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_comp_mul_pos ht_pos (fun y' => K (t * (x - cN), y')), ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg t)]
      congr 2
      field_simp [ne_of_gt ht_pos]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hshift : ∫⁻ x : ℝ, ∫⁻ y' : ℝ, K (t * (x - cN), y') =
        ∫⁻ x : ℝ, ∫⁻ y' : ℝ, K (t * x, y') := by
      simpa [sub_eq_add_neg] using
        MeasureTheory.lintegral_add_right_eq_self (fun x => ∫⁻ y' : ℝ, K (t * x, y')) (-cN)
    rw [hshift, lintegral_comp_mul_pos ht_pos (fun x' => ∫⁻ y' : ℝ, K (x', y')), ← mul_assoc,
      ← ENNReal.ofReal_mul (le_of_lt ht_pos), mul_inv_cancel₀ (ne_of_gt ht_pos),
      ENNReal.ofReal_one, one_mul]
  -- Step 3: On polarCoord.target, f(polarCoord.symm p) vanishes outside Ioo (cN - δ) (cN + δ) × Ioo (-π) π.
  have hAnnulus_ge : ENNReal.ofReal (Real.pi / 2) ≤
      ∫⁻ r in Ioo (cN - δ) (cN + δ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (polarCoord.symm (r, φ)) := by
    have h1 : ENNReal.ofReal (Real.pi / 2) ≤
        ∫⁻ p : ℝ × ℝ in polarCoord.target, ENNReal.ofReal p.1 • f (polarCoord.symm p) := by
      rw [lintegral_comp_polarCoord_symm f, hf_int]
      exact hK_int_ge
    set A := Ioo (cN - δ) (cN + δ) ×ˢ Ioo (-Real.pi) Real.pi
    have hA_sub : A ⊆ polarCoord.target := by
      rintro ⟨r, φ⟩ ⟨hr, hφ⟩
      change r ∈ Ioi (0 : ℝ) ∧ φ ∈ Ioo (-Real.pi) Real.pi
      exact ⟨lt_trans hcN_sub_pos hr.1, hφ⟩
    have hA_meas : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
    have hsupp : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 • f (polarCoord.symm p) =
          A.indicator (fun p => ENNReal.ofReal p.1 • f (polarCoord.symm p)) p := by
      rintro ⟨r, φ⟩ ⟨hr0, hφ⟩
      by_cases hr : r ∈ Ioo (cN - δ) (cN + δ)
      · rw [indicator_of_mem (show (r, φ) ∈ A from ⟨hr, hφ⟩)]
      · rw [indicator_of_notMem (show (r, φ) ∉ A from fun h => hr h.1)]
        have habs : δ ≤ |r - cN| := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
          rcases hr with hle | hge
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        have htri : |r - cN| ≤ eucNorm (r * Real.cos φ - cN, r * Real.sin φ) := by
          unfold eucNorm
          have hsq : (r - cN) ^ 2 ≤ (r * Real.cos φ - cN) ^ 2 + (r * Real.sin φ) ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq φ
            have hcos : Real.cos φ ≤ 1 := Real.cos_le_one φ
            have hrc : 0 ≤ r * cN := mul_nonneg (le_of_lt hr0) (by dsimp [cN]; positivity)
            nlinarith [sq_nonneg r, sq_nonneg cN]
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hsq
        have hge1 : 1 ≤ eucNorm (t * (r * Real.cos φ - cN), t * (r * Real.sin φ)) := by
          rw [eucNorm_smul (le_of_lt ht_pos)]
          have h1' : 1 / t ≤ eucNorm (r * Real.cos φ - cN, r * Real.sin φ) :=
            le_trans hinv_t (le_trans habs htri)
          rwa [div_le_iff₀ ht_pos, mul_comm] at h1'
        have hpol : polarCoord.symm (r, φ) = (r * Real.cos φ, r * Real.sin φ) := rfl
        dsimp only [f, K, smul_eq_mul]
        rw [hpol]
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h => False.elim (not_lt_of_ge hge1 h.2)), mul_zero, mul_zero]
    have heq_A : ∫⁻ p : ℝ × ℝ in polarCoord.target, ENNReal.ofReal p.1 • f (polarCoord.symm p) =
        ∫⁻ p : ℝ × ℝ in A, ENNReal.ofReal p.1 • f (polarCoord.symm p) := by
      rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hsupp,
        lintegral_indicator hA_meas, Measure.restrict_restrict hA_meas, inter_eq_self_of_subset_left hA_sub]
    rw [heq_A] at h1
    refine h1.trans_eq ?_
    dsimp only [A, smul_eq_mul]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (polarCoord.symm p))
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hmeas_f.comp continuous_polarCoord_symm.measurable)).aemeasurable
  -- Step 4: For each of the 4N disjoint monotone intervals I_i ⊂ (0, 2π), change variables r = F(x)!
  obtain ⟨I, hI_bounds, hI_disj, hI_mono⟩ := exists_4N_monotone_intervals hN
  have hpt_le : ∀ x φ : ℝ,
      ENNReal.ofReal |FDeriv1 x| * (ENNReal.ofReal (F x) * f (polarCoord.symm (F x, φ))) ≤
        ENNReal.ofReal ((m : ℝ) * sheetDensity m N t x φ * gB_xx x) := by
    intro x φ
    have hF_nn : 0 ≤ F x := le_of_lt (F_pos x)
    dsimp only [f, K]
    have hpolar : polarCoord.symm (F x, φ) = (F x * Real.cos φ, F x * Real.sin φ) := rfl
    rw [hpolar]
    dsimp only
    by_cases hcond : 0 < eucNorm (t * (F x * Real.cos φ - cN), t * (F x * Real.sin φ)) ∧
        eucNorm (t * (F x * Real.cos φ - cN), t * (F x * Real.sin φ)) < 1
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond))]
      have he_eq : eucNorm (t * (F x * Real.cos φ - cN), t * (F x * Real.sin φ)) =
          t * ‖phaseDiff N x φ‖ := by
        rw [eucNorm_smul (le_of_lt ht_pos), eucNorm_phaseDiff_eq]
      rw [he_eq]
      have hw_pos : 0 < ‖phaseDiff N x φ‖ := by
        rw [he_eq] at hcond; exact pos_of_mul_pos_right hcond.1 (le_of_lt ht_pos)
      have hw_ne : ‖phaseDiff N x φ‖ ≠ 0 := ne_of_gt hw_pos
      rw [← ENNReal.ofReal_mul (sq_nonneg t), ← ENNReal.ofReal_mul hF_nn,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine le_trans ?_ (sheetDensity_mul_gB_ge hm ht_pos x φ)
      unfold sheetCoeff sheetZSq
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hw_ne h))]
      have ht_pow : t ^ 2 / (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) =
          t ^ ((2 : ℝ) / (m : ℝ)) / ‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) := by
        rw [Real.mul_rpow (le_of_lt ht_pos) (le_of_lt hw_pos)]
        have h1 : t ^ 2 / t ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) = t ^ ((2 : ℝ) / (m : ℝ)) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht_pos]
          congr 1; push_cast; ring
        calc t ^ 2 / (t ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * ‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)))
            = (t ^ 2 / t ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ))) / ‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) := by ring
          _ = t ^ ((2 : ℝ) / (m : ℝ)) / ‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) := by rw [h1]
      apply le_of_eq
      have hne_m : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hne_p1 : (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) ≠ 0 := by positivity
      have hne_p2 : ‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) ≠ 0 := by positivity
      have hne_s : (1 + (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) / (m : ℝ))) ^ 2 ≠ 0 := by positivity
      calc |FDeriv1 x| * (F x * (t ^ 2 * (1 / ((m : ℝ) * (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) *
              (1 + (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) / (m : ℝ))) ^ 2))))
          = |FDeriv1 x| * F x * (t ^ 2 / (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ))) /
              ((m : ℝ) * (1 + (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) / (m : ℝ))) ^ 2) := by
            field_simp [hne_m, hne_p1, hne_s]
        _ = |FDeriv1 x| * F x * (t ^ ((2 : ℝ) / (m : ℝ)) / ‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ))) /
              ((m : ℝ) * (1 + (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) / (m : ℝ))) ^ 2) := by rw [ht_pow]
        _ = |FDeriv1 x| * F x *
              (t ^ ((2 : ℝ) / (m : ℝ)) / (‖phaseDiff N x φ‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) *
                (1 + (t * ‖phaseDiff N x φ‖) ^ ((2 : ℝ) / (m : ℝ))) ^ 2)) / (m : ℝ) := by
            field_simp [hne_m, hne_p2, hne_s]
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hcond h)), mul_zero, mul_zero, mul_zero]
      exact zero_le
  have hEachInterval : ∀ i : Fin (4 * N),
      ENNReal.ofReal (Real.pi / 2) ≤
        ∫⁻ x in Ioo (I i).1 (I i).2, ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((m : ℝ) * sheetDensity m N t x φ * gB_xx x) := by
    intro i
    let g_r : ℝ → ℝ≥0∞ := fun r =>
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * f (polarCoord.symm (r, φ))
    have hcov : Ioo (cN - δ) (cN + δ) ⊆ F '' Ioo (I i).1 (I i).2 := by
      intro r hr
      have hlo : 1 + Real.exp (-(2 * Real.pi * N)) / 200 < r := by
        dsimp [cN, δ] at hr; linarith [hr.1]
      have hhi : r < 1 + Real.exp (-(2 * Real.pi * N)) / 50 := by
        dsimp [cN, δ] at hr; linarith [hr.2, Real.exp_pos (-(2 * Real.pi * N))]
      have hab : (I i).1 ≤ (I i).2 := le_of_lt (hI_bounds i).2.1
      rcases hI_mono i with ⟨hmono, hFa, hFb⟩ | ⟨hanti, hFa, hFb⟩
      · have hivt := intermediate_value_Icc hab continuous_F.continuousOn
        obtain ⟨x, hx_icc, hx_eq⟩ := hivt (by rw [hFa, hFb]; exact ⟨le_of_lt hlo, le_of_lt hhi⟩)
        refine ⟨x, ⟨lt_of_le_of_ne hx_icc.1 ?_, lt_of_le_of_ne hx_icc.2 ?_⟩, hx_eq⟩
        · intro h; rw [← h, hFa] at hx_eq; linarith
        · intro h; rw [h, hFb] at hx_eq; linarith
      · have hivt := intermediate_value_Icc' hab continuous_F.continuousOn
        obtain ⟨x, hx_icc, hx_eq⟩ := hivt (by rw [hFa, hFb]; exact ⟨le_of_lt hlo, le_of_lt hhi⟩)
        refine ⟨x, ⟨lt_of_le_of_ne hx_icc.1 ?_, lt_of_le_of_ne hx_icc.2 ?_⟩, hx_eq⟩
        · intro h; rw [← h, hFa] at hx_eq; linarith
        · intro h; rw [h, hFb] at hx_eq; linarith
    have hinj : InjOn F (Ioo (I i).1 (I i).2) := by
      rcases hI_mono i with ⟨hmono, _, _⟩ | ⟨hanti, _, _⟩
      · exact hmono.injOn.mono Ioo_subset_Icc_self
      · exact hanti.injOn.mono Ioo_subset_Icc_self
    have hcov_int : ENNReal.ofReal (Real.pi / 2) ≤ ∫⁻ r in F '' Ioo (I i).1 (I i).2, g_r r :=
      hAnnulus_ge.trans (lintegral_mono_set hcov)
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun x _ => (hasDerivAt_F x).hasDerivWithinAt) hinj g_r] at hcov_int
    refine hcov_int.trans ?_
    refine setLIntegral_mono' measurableSet_Ioo ?_
    intro x _
    dsimp only [g_r]
    rw [← lintegral_const_mul _ (by
      exact (measurable_const.mul (hmeas_f.comp (continuous_polarCoord_symm.comp
        (continuous_const.prodMk continuous_id)).measurable)))]
    exact setLIntegral_mono' measurableSet_Ioo (fun φ _ => hpt_le x φ)
  -- Step 5: Sum over all 4N pairwise disjoint open intervals I_i ⊆ Ioo 0 (2π)!
  have hsum_int : ENNReal.ofReal (2 * Real.pi * (N : ℝ)) ≤
      ∫⁻ x in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ((m : ℝ) * sheetDensity m N t x φ * gB_xx x) := by
    have hunion_sub : (⋃ i ∈ (Finset.univ : Finset (Fin (4 * N))), Ioo (I i).1 (I i).2) ⊆
        Ioo (0 : ℝ) (2 * Real.pi) := by
      intro x hx
      simp only [mem_iUnion, Finset.mem_univ] at hx
      obtain ⟨i, _, hi⟩ := hx
      exact ⟨lt_trans (hI_bounds i).1 hi.1, lt_trans hi.2 (hI_bounds i).2.2⟩
    refine le_trans ?_ (lintegral_mono_set hunion_sub)
    rw [lintegral_biUnion_finset (fun i _ j _ hne => hI_disj hne) (fun _ _ => measurableSet_Ioo)]
    calc ENNReal.ofReal (2 * Real.pi * (N : ℝ))
        = ∑ _i : Fin (4 * N), ENNReal.ofReal (Real.pi / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
      _ ≤ ∑ i : Fin (4 * N), ∫⁻ x in Ioo (I i).1 (I i).2, ∫⁻ φ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ((m : ℝ) * sheetDensity m N t x φ * gB_xx x) :=
          Finset.sum_le_sum fun i _ => hEachInterval i
  -- Step 6: Convert the lintegral lower bound back to zeroSetVolume m N t!
  have hint_t := integrableOn_sheetDensity_t hm hN ht_pos
  have hint_m : IntegrableOn (fun p : ℝ × ℝ => (m : ℝ) * sheetDensity m N t p.1 p.2 * gB_xx p.1)
      (Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi) volume :=
    (hint_t.const_mul (m : ℝ)).congr (Eventually.of_forall fun p => by ring)
  have hprod_eq : ∫⁻ x in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ((m : ℝ) * sheetDensity m N t x φ * gB_xx x) =
      ENNReal.ofReal ((m : ℝ) * ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
        sheetDensity m N t p.1 p.2 * gB_xx p.1) := by
    have hmeas_int : AEMeasurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal ((m : ℝ) * sheetDensity m N t p.1 p.2 * gB_xx p.1))
        ((volume.restrict (Ioo 0 (2 * Real.pi))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      have hm_ae := hint_m.aestronglyMeasurable.aemeasurable
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm_ae
      exact ENNReal.measurable_ofReal.comp_aemeasurable hm_ae
    rw [← lintegral_prod _ hmeas_int, Measure.prod_restrict, ← Measure.volume_eq_prod,
      ← ofReal_integral_eq_lintegral_ofReal hint_m
        (Eventually.of_forall fun p => mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (sheetDensity_nonneg m N t p.1 p.2))
          (le_of_lt (gB_xx_pos p.1)))]
    congr 1
    rw [← integral_const_mul]
    congr 1; ext p; ring
  rw [hprod_eq] at hsum_int
  have hreal : 2 * Real.pi * (N : ℝ) ≤
      (m : ℝ) * ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
        sheetDensity m N t p.1 p.2 * gB_xx p.1 := by
    have hnn : 0 ≤ (m : ℝ) * ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
        sheetDensity m N t p.1 p.2 * gB_xx p.1 := by
      have h1 : 0 ≤ ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
          sheetDensity m N t p.1 p.2 * gB_xx p.1 :=
        setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo)
          fun p _ => mul_nonneg (sheetDensity_nonneg m N t p.1 p.2) (le_of_lt (gB_xx_pos p.1))
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hsum_int
  unfold zeroSetVolume
  have hpi2 : 0 ≤ (2 * Real.pi) ^ 2 := by positivity
  calc 8 * Real.pi ^ 3 * (N : ℝ)
      = (2 * Real.pi) ^ 2 * (2 * Real.pi * (N : ℝ)) := by ring
    _ ≤ (2 * Real.pi) ^ 2 * ((m : ℝ) * ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
          sheetDensity m N t p.1 p.2 * gB_xx p.1) := mul_le_mul_of_nonneg_left hreal hpi2
    _ = (m : ℝ) * (2 * Real.pi) ^ 2 * ∫ p : ℝ × ℝ in Ioo 0 (2 * Real.pi) ×ˢ Ioo (-Real.pi) Real.pi,
          sheetDensity m N t p.1 p.2 * gB_xx p.1 := by ring

/-! ### Theorem 1 and Disproof of Yau's Problem 2019004 -/

/-- **Theorem 1** (Half-line volume range `(m Vol(B), ∞)` attained by the connected transverse
    eigensections `s_t` at eigenvalue `(1 + k²)/2`, and endpoint `m Vol(B)` attained by `s_end`):
    For every `m ≥ 1` and every prescribed volume `v > m Vol(B)`, there exist `N ≥ 1` and `t > 0`
    such that `zeroSetVolume m N t = v`. -/
public theorem theorem1_every_larger_volume {m : ℕ} (hm : 1 ≤ m) {v : ℝ}
    (hv : (m : ℝ) * volB < v) :
    ∃ (N : ℕ) (t : ℝ), 1 ≤ N ∧ 0 < t ∧ zeroSetVolume m N t = v := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (v / (8 * Real.pi ^ 3))
  set N := max 1 N0
  have hN : 1 ≤ N := le_max_left 1 N0
  have hN_gt : v < 8 * Real.pi ^ 3 * (N : ℝ) := by
    have h1 : v / (8 * Real.pi ^ 3) < (N : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_right 1 N0))
    have hpos : 0 < 8 * Real.pi ^ 3 := by positivity
    rwa [div_lt_iff₀ hpos, mul_comm] at h1
  set t_hi : ℝ := 200 * Real.exp (2 * Real.pi * N)
  have ht_hi_pos : 0 < t_hi := by positivity
  have hhi : v < zeroSetVolume m N t_hi :=
    lt_of_lt_of_le hN_gt (zeroSetVolume_ge_unbounded hm hN (le_refl t_hi))
  have htend := tendsto_zeroSetVolume_zero hm hN
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), zeroSetVolume m N t < v :=
    htend.eventually (gt_mem_nhds hv)
  have hev_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → zeroSetVolume m N t < v :=
    eventually_nhdsWithin_iff.mp hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_nhds
  set t_lo : ℝ := min (δ / 2) (t_hi / 2)
  have ht_lo_pos : 0 < t_lo := lt_min (by linarith) (by linarith)
  have ht_lo_lt : t_lo < t_hi := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlo : zeroSetVolume m N t_lo < v := by
    refine hδ ?_ ht_lo_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_lo_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcont : ContinuousOn (zeroSetVolume m N) (Icc t_lo t_hi) :=
    (continuousOn_zeroSetVolume hm hN).mono (fun t ht => lt_of_lt_of_le ht_lo_pos ht.1)
  have hivt := intermediate_value_Icc (le_of_lt ht_lo_lt) hcont
  obtain ⟨t, ht_icc, ht_eq⟩ := hivt ⟨le_of_lt hlo, le_of_lt hhi⟩
  exact ⟨N, t, hN, lt_of_lt_of_le ht_lo_pos ht_icc.1, ht_eq⟩

/-- **Complete Theorem 1 half-line identity (eq. (2))**:
    The volumes `{m Vol(B)} ∪ {zeroSetVolume m N t | N ≥ 1, t > 0}` of transverse eigensections
    at eigenvalue `(1 + k²)/2` equal the exact closed half-line `[m Vol(B), ∞)`. -/
public theorem theorem1_half_line_range {m : ℕ} (hm : 1 ≤ m) :
    ({(m : ℝ) * volB} ∪ {v : ℝ | ∃ (N : ℕ) (t : ℝ), 1 ≤ N ∧ 0 < t ∧ zeroSetVolume m N t = v}) =
      Ici ((m : ℝ) * volB) := by
  ext v
  simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, mem_Ici]
  constructor
  · rintro (rfl | ⟨N, t, hN, ht, rfl⟩)
    · exact le_refl _
    · exact zeroSetVolume_ge_endpoint hm hN ht
  · intro hv
    rcases eq_or_lt_of_le hv with rfl | hlt
    · left; rfl
    · right; exact theorem1_every_larger_volume hm hlt

/-! ### Quotient Four-Torus `B = (ℝ / 2πℤ)⁴`, Pullback Riemannian Gram Matrix, Endpoint Volume, and Path-Connectedness -/

/-- Lattice equivalence `(x₁, y₁, u₁, v₁) ~ (x₂, y₂, u₂, v₂)` modulo `(2πℤ)⁴`. -/
public def torusBSetoid : Setoid (ℝ × ℝ × ℝ × ℝ) where
  r p q := ∃ (nx ny nu nv : ℤ),
    q.1 = p.1 + (nx : ℝ) * (2 * Real.pi) ∧
    q.2.1 = p.2.1 + (ny : ℝ) * (2 * Real.pi) ∧
    q.2.2.1 = p.2.2.1 + (nu : ℝ) * (2 * Real.pi) ∧
    q.2.2.2 = p.2.2.2 + (nv : ℝ) * (2 * Real.pi)
  iseqv := {
    refl := fun p => ⟨0, 0, 0, 0, by simp, by simp, by simp, by simp⟩
    symm := by
      rintro p q ⟨nx, ny, nu, nv, h1, h2, h3, h4⟩
      exact ⟨-nx, -ny, -nu, -nv,
        by push_cast; linarith, by push_cast; linarith,
        by push_cast; linarith, by push_cast; linarith⟩
    trans := by
      rintro p q r ⟨nx1, ny1, nu1, nv1, h1, h2, h3, h4⟩ ⟨nx2, ny2, nu2, nv2, k1, k2, k3, k4⟩
      exact ⟨nx1 + nx2, ny1 + ny2, nu1 + nu2, nv1 + nv2,
        by push_cast; linarith, by push_cast; linarith,
        by push_cast; linarith, by push_cast; linarith⟩
  }

/-- The four-torus `B = (ℝ / 2πℤ)⁴` as an explicit quotient topological space. -/
public abbrev TorusB : Type := Quotient torusBSetoid

/-- Helper formula for the determinant of any `4×4` real matrix (expanded by permutations of `Fin 4`,
    or column/row expansion via `Fin.sum_univ_four`). -/
lemma det_fin_four_expand (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.det M =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.succAbove_zero, Matrix.submatrix_apply,
    Matrix.det_fin_three]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have hp0 : (-1 : ℝ) ^ (0 : Fin 4).val = 1 := by norm_num
  have hp1 : (-1 : ℝ) ^ (1 : Fin 4).val = -1 := by norm_num
  have hp2 : (-1 : ℝ) ^ (2 : Fin 4).val = 1 := by norm_num
  have hp3 : (-1 : ℝ) ^ (3 : Fin 4).val = -1 := by norm_num
  rw [h10, h11, h12, h20, h21, h22, h30, h31, h32, hp0, hp1, hp2, hp3]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [hs2]
  ring

lemma F_add_int_mul_two_pi (x : ℝ) (n : ℤ) : F (x + (n : ℝ) * (2 * Real.pi)) = F x := by
  have h := F_periodic.int_mul n x
  simpa [add_comm] using h

lemma cexp_I_add_int_mul_two_pi (r : ℝ) (n : ℤ) :
    Complex.exp (Complex.I * (((r + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (r : ℂ)) := by
  have h : Complex.I * (((r + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.I * (r : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `sectionSt` is `(2πℤ)⁴`-periodic on `ℝ⁴`, hence descends to `TorusB × ℂ`. -/
public theorem sectionSt_periodic_torusB (m k N : ℕ) (t : ℝ)
    {p q : ℝ × ℝ × ℝ × ℝ} (hpq : torusBSetoid.r p q) (z : ℂ) :
    sectionSt m k N t q.1 q.2.1 q.2.2.1 q.2.2.2 z =
      sectionSt m k N t p.1 p.2.1 p.2.2.1 p.2.2.2 z := by
  rcases hpq with ⟨nx, ny, nu, nv, hx, hy, hu, hv⟩
  unfold sectionSt
  rw [hx, hy, hu, hv, F_add_int_mul_two_pi, cexp_I_add_int_mul_two_pi, cexp_I_add_int_mul_two_pi]
  have hkv : Complex.I * ((k : ℂ) * (((p.2.2.2 + (nv : ℝ) * (2 * Real.pi) : ℝ) : ℂ))) =
      Complex.I * ((k : ℂ) * (p.2.2.2 : ℂ)) +
      ((k : ℤ) * nv : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hkv, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `sectionSt` descended to the quotient four-torus `TorusB = (ℝ / 2πℤ)⁴`. -/
public noncomputable def sectionStTorusB (m k N : ℕ) (t : ℝ) (b : TorusB) (z : ℂ) : ℂ :=
  Quotient.liftOn b (fun p => sectionSt m k N t p.1 p.2.1 p.2.2.1 p.2.2.2 z)
    (fun _ _ hpq => (sectionSt_periodic_torusB m k N t hpq z).symm)

/-- `sectionEndpoint` descended to the quotient four-torus `TorusB = (ℝ / 2πℤ)⁴`. -/
public noncomputable def sectionEndpointTorusB (m k : ℕ) (b : TorusB) (z : ℂ) : ℂ :=
  Quotient.liftOn b (fun p => sectionEndpoint m k p.1 p.2.1 p.2.2.1 p.2.2.2 z) (by
    intro p q ⟨_, _, nu, nv, _, _, hu, hv⟩
    unfold sectionEndpoint mode2
    rw [hu, hv]
    have h : Complex.I * ((((p.2.2.1 + (nu : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) +
        (k : ℂ) * (((p.2.2.2 + (nv : ℝ) * (2 * Real.pi) : ℝ) : ℂ))) =
        Complex.I * ((p.2.2.1 : ℂ) + (k : ℂ) * (p.2.2.2 : ℂ)) +
        (nu + (k : ℤ) * nv : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])

/-! #### 4×4 Pullback Riemannian Metric Gram Matrix on Local Graphs `z = ψ(x, y, u, v)` -/

/-- The `4×4` Riemannian Gram matrix `G_{ij} = ⟨∂_i Φ, ∂_j Φ⟩_{g_B ⊕ g_{ℂℙ¹}}` of a local graph
    `Φ(x, y, u, v) = (x, y, u, v, [1 : z])` in `(B × U₀, g_B ⊕ g_{ℂℙ¹})` with first partial
    derivatives `zx = ∂_x z, zy = ∂_y z, zu = ∂_u z, zv = ∂_v z ∈ ℂ`:
    `g_B + |dz|²/(1 + |z|²)² = g_{B,xx}(dx² + dy²) + du² + dv² + Re(∂_i z · conj(∂_j z))/(1 + |z|²)² dx^i dx^j`. -/
@[expose] public noncomputable def graphPullbackGram
    (x : ℝ) (z zx zy zu zv : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d : Fin 4 → ℂ := ![zx, zy, zu, zv]
  let baseDiag : Fin 4 → ℝ := ![gB_xx x, gB_xx x, 1, 1]
  Matrix.of fun i j =>
    (if i = j then baseDiag i else 0) +
      (d i * starRingEnd ℂ (d j)).re / (1 + ‖z‖ ^ 2) ^ 2

/-- Pullback Riemannian volume element `√(det G)` of a local graph over `(x, y, u, v)`. -/
@[expose] public noncomputable def graphVolumeElem
    (x : ℝ) (z zx zy zu zv : ℂ) : ℝ :=
  Real.sqrt (Matrix.det (graphPullbackGram x z zx zy zu zv))

/-- **First-principles Riemannian determinant derivation of eq. (10) (`sheetDensity`)**:
    On any local smooth branch of the zero equation `z^m = t W_N(x, y - u)` (`t > 0`) over `B \ E`
    (so `m z^{m-1} dz = t e^{i(y-u)} (F'(x) dx + i F(x) (dy - du))`), the determinant of the
    `4×4` pullback Riemannian Gram matrix `graphPullbackGram` equals
    `(gB_xx x)² * (sheetDensity m N t x (y - u))²`, and hence its Riemannian volume element
    `graphVolumeElem` equals `sheetDensity m N t x (y - u) * gB_xx x`! -/
public theorem graphPullbackGram_det_eq_sheetDensity_sq {m N : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 < t) (x y u : ℝ) {z zx zy zu zv : ℂ}
    (hz_pow : z ^ m = (t : ℂ) * phaseDiff N x (y - u))
    (hW_ne : ‖phaseDiff N x (y - u)‖ ≠ 0)
    (hzx : (m : ℂ) * z ^ (m - 1) * zx =
      (t : ℂ) * Complex.exp (Complex.I * ((y - u : ℝ) : ℂ)) * (FDeriv1 x : ℂ))
    (hzy : (m : ℂ) * z ^ (m - 1) * zy =
      (t : ℂ) * Complex.exp (Complex.I * ((y - u : ℝ) : ℂ)) * (Complex.I * (F x : ℂ)))
    (hzu : (m : ℂ) * z ^ (m - 1) * zu =
      -(t : ℂ) * Complex.exp (Complex.I * ((y - u : ℝ) : ℂ)) * (Complex.I * (F x : ℂ)))
    (hzv : zv = 0) :
    Matrix.det (graphPullbackGram x z zx zy zu zv) =
      (gB_xx x) ^ 2 * (sheetDensity m N t x (y - u)) ^ 2 ∧
    graphVolumeElem x z zx zy zu zv = sheetDensity m N t x (y - u) * gB_xx x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hW_pos : 0 < ‖phaseDiff N x (y - u)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hW_ne)
  have hz_norm_m : ‖z‖ ^ m = t * ‖phaseDiff N x (y - u)‖ := by
    have h := congrArg norm hz_pow
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)] at h
    exact h
  have hz_pos : 0 < ‖z‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖z‖ = 0 := le_antisymm hle (norm_nonneg z)
    rw [h0, zero_pow (by omega)] at hz_norm_m
    linarith [mul_pos ht hW_pos]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz_pos)
  have hmz_ne : (m : ℂ) * z ^ (m - 1) ≠ 0 := mul_ne_zero hmC_ne (pow_ne_zero _ hz_ne)
  -- Express zx, zy, zu explicitly via division by `A = m * z^{m-1}`:
  set A : ℂ := (m : ℂ) * z ^ (m - 1)
  set E : ℂ := Complex.exp (Complex.I * ((y - u : ℝ) : ℂ))
  have hE_conj : E * starRingEnd ℂ E = 1 := by
    rw [Complex.mul_conj']
    have hEn : ‖E‖ = 1 := by
      dsimp [E]
      rw [show Complex.I * ((y - u : ℝ) : ℂ) = ((y - u : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hEn]; norm_num
  have hA_conj : A * starRingEnd ℂ A = (((m : ℝ) ^ 2 * ‖z‖ ^ (2 * m - 2) : ℝ) : ℂ) := by
    rw [Complex.mul_conj']
    have hAn : ‖A‖ ^ 2 = (m : ℝ) ^ 2 * ‖z‖ ^ (2 * m - 2) := by
      dsimp [A]
      rw [norm_mul, Complex.norm_natCast, norm_pow, mul_pow, ← pow_mul,
        show (m - 1) * 2 = 2 * m - 2 by omega]
    exact_mod_cast hAn
  have hzx_eq : zx = (t : ℂ) * E * (FDeriv1 x : ℂ) / A := by
    rw [eq_div_iff hmz_ne]; linear_combination hzx
  have hzy_eq : zy = (t : ℂ) * E * (Complex.I * (F x : ℂ)) / A := by
    rw [eq_div_iff hmz_ne]; linear_combination hzy
  have hzu_eq : zu = -zy := by
    have h1 : A * (zy + zu) = 0 := by linear_combination hzy + hzu
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h1).resolve_left hmz_ne)
  -- Compute the real parts of `d_i * conj(d_j)`:
  set D : ℝ := (m : ℝ) ^ 2 * ‖z‖ ^ (2 * m - 2) * (1 + ‖z‖ ^ 2) ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hA2_pos : 0 < (m : ℝ) ^ 2 * ‖z‖ ^ (2 * m - 2) := by positivity
  have hEn : ‖E‖ = 1 := by
    dsimp [E]
    rw [show Complex.I * ((y - u : ℝ) : ℂ) = ((y - u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hAn : ‖A‖ ^ 2 = (m : ℝ) ^ 2 * ‖z‖ ^ (2 * m - 2) := by
    dsimp [A]
    rw [norm_mul, Complex.norm_natCast, norm_pow, mul_pow, ← pow_mul,
      show (m - 1) * 2 = 2 * m - 2 by omega]
  have hzx_zx : (zx * starRingEnd ℂ zx).re / (1 + ‖z‖ ^ 2) ^ 2 = t ^ 2 * (FDeriv1 x) ^ 2 / D := by
    have hre : (zx * starRingEnd ℂ zx).re = ‖zx‖ ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre, hzx_eq, norm_div, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht), hEn, mul_one,
      Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs, hAn]
    dsimp [D]
    field_simp [ne_of_gt hA2_pos]
  have hzy_zy : (zy * starRingEnd ℂ zy).re / (1 + ‖z‖ ^ 2) ^ 2 = t ^ 2 * (F x) ^ 2 / D := by
    have hre : (zy * starRingEnd ℂ zy).re = ‖zy‖ ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre, hzy_eq, norm_div, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht), Complex.norm_I, one_mul, hEn, mul_one,
      Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs, hAn]
    dsimp [D]
    field_simp [ne_of_gt hA2_pos]
  have hzx_zy : (zx * starRingEnd ℂ zy).re = 0 := by
    rw [hzx_eq, hzy_eq, map_div₀, div_mul_div_comm, hA_conj]
    have hnum : (t : ℂ) * E * (FDeriv1 x : ℂ) * starRingEnd ℂ ((t : ℂ) * E * (Complex.I * (F x : ℂ))) =
        (((t ^ 2 * FDeriv1 x * F x : ℝ) : ℂ)) * (-Complex.I) := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination -(t : ℂ) ^ 2 * (FDeriv1 x : ℂ) * (F x : ℂ) * Complex.I * hE_conj
    rw [hnum, div_eq_mul_inv]
    set r : ℝ := (t ^ 2 * FDeriv1 x * F x) * ((m : ℝ) ^ 2 * ‖z‖ ^ (2 * m - 2))⁻¹
    have hr_eq : (((t ^ 2 * FDeriv1 x * F x : ℝ) : ℂ) * (-Complex.I)) *
        ((((m : ℝ) ^ 2 * ‖z‖ ^ (2 * m - 2) : ℝ) : ℂ))⁻¹ = (r : ℂ) * (-Complex.I) := by
      dsimp [r]; push_cast; ring
    rw [hr_eq]
    simp
  have hzy_zx : (zy * starRingEnd ℂ zx).re = 0 := by
    have hc : starRingEnd ℂ (zy * starRingEnd ℂ zx) = zx * starRingEnd ℂ zy := by
      rw [map_mul, starRingEnd_self_apply, mul_comm]
    rw [← Complex.conj_re (zy * starRingEnd ℂ zx), hc, hzx_zy]
  -- Relate `t^2 / D` to `sheetCoeff m N t x (y - u) / m^2`:
  have hsz_eq : ‖z‖ ^ 2 = sheetZSq m N t x (y - u) := by
    unfold sheetZSq
    have h1 : (‖z‖ ^ m) ^ ((2 : ℝ) / (m : ℝ)) = (t * ‖phaseDiff N x (y - u)‖) ^ ((2 : ℝ) / (m : ℝ)) :=
      congrArg (fun r : ℝ => r ^ ((2 : ℝ) / (m : ℝ))) hz_norm_m
    rw [← Real.rpow_natCast ‖z‖ m, ← Real.rpow_mul (le_of_lt hz_pos)] at h1
    have hexp : (m : ℝ) * ((2 : ℝ) / (m : ℝ)) = (2 : ℝ) := by field_simp [ne_of_gt hm_pos]
    rw [hexp, Real.rpow_two] at h1
    exact h1
  have hz2m2 : ‖z‖ ^ (2 * m - 2) =
      t ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * ‖phaseDiff N x (y - u)‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) := by
    have h1 : (‖z‖ ^ m) ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) =
        (t * ‖phaseDiff N x (y - u)‖) ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) :=
      congrArg (fun r : ℝ => r ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ))) hz_norm_m
    rw [← Real.rpow_natCast ‖z‖ m, ← Real.rpow_mul (le_of_lt hz_pos),
      Real.mul_rpow (le_of_lt ht) (le_of_lt hW_pos)] at h1
    have hexp : (m : ℝ) * ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) = ((2 * m - 2 : ℕ) : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp [ne_of_gt hm_pos]
    rw [hexp, Real.rpow_natCast] at h1
    exact h1
  have hcoeff_eq : t ^ 2 / D = sheetCoeff m N t x (y - u) / (m : ℝ) ^ 2 := by
    unfold sheetCoeff
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hW_ne h))]
    dsimp [D]
    rw [hsz_eq, hz2m2]
    have ht_div : t ^ 2 / t ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) = t ^ ((2 : ℝ) / (m : ℝ)) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht]
      congr 1; push_cast; ring
    have hne1 : t ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) ≠ 0 := by positivity
    have hne2 : ‖phaseDiff N x (y - u)‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) ≠ 0 := by positivity
    have hne3 : (1 + sheetZSq m N t x (y - u)) ^ 2 ≠ 0 := by unfold sheetZSq; positivity
    set tPow := t ^ ((2 : ℝ) / (m : ℝ))
    set wPow := ‖phaseDiff N x (y - u)‖ ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ))
    calc t ^ 2 / ((m : ℝ) ^ 2 * (t ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ)) * wPow) * (1 + sheetZSq m N t x (y - u)) ^ 2)
        = (t ^ 2 / t ^ ((2 : ℝ) - (2 : ℝ) / (m : ℝ))) /
            ((m : ℝ) ^ 2 * (wPow * (1 + sheetZSq m N t x (y - u)) ^ 2)) := by
          field_simp [ne_of_gt hm_pos, hne1, hne2, hne3]
      _ = tPow / ((m : ℝ) ^ 2 * (wPow * (1 + sheetZSq m N t x (y - u)) ^ 2)) := by rw [ht_div]
      _ = (tPow / (wPow * (1 + sheetZSq m N t x (y - u)) ^ 2)) / (m : ℝ) ^ 2 := by
          field_simp [ne_of_gt hm_pos, hne2, hne3]
  -- Expand the 4×4 determinant cleanly!
  have hdet : Matrix.det (graphPullbackGram x z zx zy zu zv) =
      (gB_xx x + t ^ 2 * (FDeriv1 x) ^ 2 / D) *
      (gB_xx x + t ^ 2 * (F x) ^ 2 * (1 + gB_xx x) / D) := by
    unfold graphPullbackGram
    rw [det_fin_four_expand]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hzv, hzu_eq, map_neg, mul_neg, neg_mul, neg_neg, Complex.neg_re,
      neg_div, mul_zero, zero_mul, map_zero, Complex.zero_re, zero_div, add_zero, ↓reduceIte,
      Fin.reduceEq, hzx_zy, hzy_zx, hzx_zx, hzy_zy]
    ring
  have hdet_eq : Matrix.det (graphPullbackGram x z zx zy zu zv) =
      (gB_xx x) ^ 2 * (sheetDensity m N t x (y - u)) ^ 2 := by
    rw [hdet]
    unfold sheetDensity
    have hnn : 0 ≤ (1 + sheetCoeff m N t x (y - u) * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) *
        (1 + sheetCoeff m N t x (y - u) * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) := by
      have hc := sheetCoeff_nonneg m N (le_of_lt ht) x (y - u)
      have hg := gB_xx_pos x
      positivity
    rw [Real.sq_sqrt hnn]
    have hg_ne : gB_xx x ≠ 0 := ne_of_gt (gB_xx_pos x)
    have h1 : gB_xx x + t ^ 2 * (FDeriv1 x) ^ 2 / D =
        gB_xx x * (1 + sheetCoeff m N t x (y - u) * (FDeriv1 x) ^ 2 / ((m : ℝ) ^ 2 * gB_xx x)) := by
      rw [show t ^ 2 * (FDeriv1 x) ^ 2 / D = (t ^ 2 / D) * (FDeriv1 x) ^ 2 by ring, hcoeff_eq]
      field_simp [hg_ne, ne_of_gt hm_pos]
    have h2 : gB_xx x + t ^ 2 * (F x) ^ 2 * (1 + gB_xx x) / D =
        gB_xx x * (1 + sheetCoeff m N t x (y - u) * (F x) ^ 2 * (1 / gB_xx x + 1) / (m : ℝ) ^ 2) := by
      rw [show t ^ 2 * (F x) ^ 2 * (1 + gB_xx x) / D = (t ^ 2 / D) * (F x) ^ 2 * (1 + gB_xx x) by ring, hcoeff_eq]
      field_simp [hg_ne, ne_of_gt hm_pos]
    rw [h1, h2]
    ring
  refine ⟨hdet_eq, ?_⟩
  unfold graphVolumeElem
  rw [hdet_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (gB_xx_pos x)),
    Real.sqrt_sq (sheetDensity_nonneg m N t x (y - u)), mul_comm]

/-! #### Endpoint Section `s_0`: Exact Decomposition into `m` Slices and Pullback 4-Volume `m * volB` -/

/-- The `j`-th `m`-th root of unity `ζ_m(j) = exp(2π i j / m)` for the `m` horizontal slices of `Z(s_0)`. -/
public noncomputable def sliceRoot (m : ℕ) (j : Fin m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ))

lemma sliceRoot_pow {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : (sliceRoot m j) ^ m = 1 := by
  unfold sliceRoot
  rw [← Complex.exp_natCast_mul]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (m : ℂ) * (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ)) =
      (j.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hmC]
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

lemma sliceRoot_injective {m : ℕ} (hm : 1 ≤ m) : Function.Injective (sliceRoot m) := by
  intro j1 j2 heq
  unfold sliceRoot at heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨q, hq⟩ := heq
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hre_eq : (j1.val : ℝ) / (m : ℝ) = (j2.val : ℝ) / (m : ℝ) + (q : ℝ) := by
    have h1 : 2 * Real.pi * Complex.I * (j1.val : ℂ) / (m : ℂ) =
        (((2 * Real.pi * ((j1.val : ℝ) / (m : ℝ))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : 2 * Real.pi * Complex.I * (j2.val : ℂ) / (m : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) =
        (((2 * Real.pi * ((j2.val : ℝ) / (m : ℝ) + (q : ℝ))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2] at hq
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hq))
  have hmul : (j1.val : ℝ) = (j2.val : ℝ) + (q : ℝ) * (m : ℝ) := by
    have := congrArg (· * (m : ℝ)) hre_eq
    field_simp [ne_of_gt hm_pos] at this
    linarith
  have hint : (j1.val : ℤ) = (j2.val : ℤ) + q * (m : ℤ) := by exact_mod_cast hmul
  have hj1 : (j1.val : ℤ) < (m : ℤ) := by exact_mod_cast j1.isLt
  have hj2 : (j2.val : ℤ) < (m : ℤ) := by exact_mod_cast j2.isLt
  have hq0 : q = 0 := by nlinarith
  rw [hq0, zero_mul, add_zero] at hint
  exact Fin.ext (by omega)

/-- Exact zero-set characterization of `sectionEndpoint` on `TorusB × ℂ`:
    `Z(s_0)` is the disjoint union of the `m` horizontal slices `TorusB × {ζ_m(j)}`. -/
public theorem sectionEndpoint_zeroSet_eq_slices {m k : ℕ} (hm : 1 ≤ m) (b : TorusB) (z : ℂ) :
    sectionEndpointTorusB m k b z = 0 ↔ ∃ j : Fin m, z = sliceRoot m j := by
  refine Quotient.inductionOn b fun ⟨x, y, u, v⟩ => ?_
  change sectionEndpoint m k x y u v z = 0 ↔ ∃ j : Fin m, z = sliceRoot m j
  constructor
  · intro hz
    have hzm : z ^ m = 1 := (sectionEndpoint_transverse hm hz).1
    have hz_norm : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ m = 1 := by rw [← norm_pow, hzm, norm_one]
      have hle : ‖z‖ ≤ 1 := by
        by_contra hgt; push Not at hgt
        have := one_lt_pow₀ hgt (by omega : m ≠ 0); linarith
      have hge : 1 ≤ ‖z‖ := by
        by_contra hlt; push Not at hlt
        have := pow_lt_one₀ (norm_nonneg z) hlt (by omega : m ≠ 0); linarith
      linarith
    have hz_eq : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz_norm, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have hexp1 : Complex.exp (((m : ℝ) * Complex.arg z : ℝ) * Complex.I) = 1 := by
      have h := congrArg (· ^ m) hz_eq
      rw [hzm, ← Complex.exp_natCast_mul] at h
      convert h.symm using 2; push_cast; ring
    rw [Complex.exp_eq_one_iff] at hexp1
    obtain ⟨q, hq⟩ := hexp1
    have harg : (m : ℝ) * Complex.arg z = 2 * Real.pi * (q : ℝ) := by
      have h1 : (((m : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I =
          (((2 * Real.pi * (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
        convert hq using 1; push_cast; ring
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
    set jval : ℕ := (q % (m : ℤ)).toNat
    have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hmod_nn : 0 ≤ q % (m : ℤ) := Int.emod_nonneg q (ne_of_gt hm_pos)
    have hmod_lt : q % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos q hm_pos
    refine ⟨⟨jval, by omega⟩, ?_⟩
    rw [hz_eq]; unfold sliceRoot
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨q / (m : ℤ), ?_⟩
    have hdiv_mod : (q : ℝ) = (jval : ℝ) + ((q / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) := by
      have h1 : q = q % (m : ℤ) + (q / (m : ℤ)) * (m : ℤ) := by
        have := Int.emod_add_mul_ediv q (m : ℤ); linarith
      have h2 : (jval : ℤ) = q % (m : ℤ) := Int.toNat_of_nonneg hmod_nn
      rw [← h2] at h1; exact_mod_cast h1
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hargC : (Complex.arg z : ℂ) = 2 * Real.pi * (q : ℂ) / (m : ℂ) := by
      have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr : Complex.arg z = 2 * Real.pi * (q : ℝ) / (m : ℝ) := by
        field_simp [hm_r]; linarith
      rw [hr]; push_cast; rfl
    rw [hargC, (by exact_mod_cast hdiv_mod : (q : ℂ) = (jval : ℂ) + ((q / (m : ℤ) : ℤ) : ℂ) * (m : ℂ))]
    field_simp [hm_ne]
  · rintro ⟨j, rfl⟩
    unfold sectionEndpoint
    rw [sliceRoot_pow hm j, sub_self, mul_zero]

/-- On any horizontal slice `z(x, y, u, v) ≡ z₀` (so `zx = zy = zu = zv = 0`), the pullback
    Riemannian volume element `graphVolumeElem` equals `gB_xx x`. -/
public theorem graphVolumeElem_const_slice (x : ℝ) (z₀ : ℂ) :
    graphVolumeElem x z₀ 0 0 0 0 = gB_xx x := by
  unfold graphVolumeElem graphPullbackGram
  rw [det_fin_four_expand]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, map_zero, Complex.zero_re, zero_div, add_zero, ↓reduceIte,
    Fin.reduceEq, mul_one, sub_zero]
  rw [← sq, Real.sqrt_sq (le_of_lt (gB_xx_pos x))]

/-- The total pullback Riemannian 4-volume of the `m` distinct horizontal slices `B × {ζ_m(j)}`
    forming the zero set `Z(s_0)` of `sectionEndpoint`, computed from `graphVolumeElem`! -/
@[expose] public noncomputable def endpointZeroSetVolume (m : ℕ) : ℝ :=
  ∑ j : Fin m,
    (2 * Real.pi) ^ 3 * ∫ x in (0 : ℝ)..(2 * Real.pi), graphVolumeElem x (sliceRoot m j) 0 0 0 0

/-- **Exact endpoint zero-set 4-volume theorem**:
    The pullback Riemannian 4-volume `endpointZeroSetVolume m` of `Z(sectionEndpoint m k)`
    equals `(m : ℝ) * volB`! -/
public theorem endpointZeroSetVolume_eq (m : ℕ) :
    endpointZeroSetVolume m = (m : ℝ) * volB := by
  unfold endpointZeroSetVolume volB
  simp_rw [graphVolumeElem_const_slice]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Complete Theorem 1 half-line identity (upgraded with `endpointZeroSetVolume`)**:
    The set of zero-set 4-volumes `{endpointZeroSetVolume m} ∪ {zeroSetVolume m N t | N ≥ 1, t > 0}`
    attained by the explicit transverse eigensections `{s_0} ∪ {s_t}` at eigenvalue `(1 + k²)/2`
    equals the exact closed half-line `[m Vol(B), ∞)`. -/
public theorem theorem1_explicit_family_half_line {m : ℕ} (hm : 1 ≤ m) :
    ({endpointZeroSetVolume m} ∪
      {v : ℝ | ∃ (N : ℕ) (t : ℝ), 1 ≤ N ∧ 0 < t ∧ zeroSetVolume m N t = v}) =
      Ici ((m : ℝ) * volB) := by
  rw [endpointZeroSetVolume_eq m]
  exact theorem1_half_line_range hm

/-! #### Path-Connectedness of the Zero Set `Z(s_t)` (Section 4, p. 4) -/

/-- Continuous principal `m`-th root `rootM m w = 0` if `w = 0`, else `exp((1/m) * log w)`
    (continuous along rays to `0` and satisfying `(rootM m w)^m = w` for all `w : ℂ`). -/
noncomputable def rootM (m : ℕ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else Complex.exp ((Complex.log w) / (m : ℂ))

lemma rootM_pow {m : ℕ} (hm : 1 ≤ m) (w : ℂ) : (rootM m w) ^ m = w := by
  unfold rootM
  split_ifs with hw
  · rw [hw]; exact zero_pow (by omega)
  · rw [← Complex.exp_natCast_mul]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hmC, Complex.exp_log hw]

lemma norm_rootM {m : ℕ} (hm : 1 ≤ m) (w : ℂ) : ‖rootM m w‖ = ‖w‖ ^ ((1 : ℝ) / (m : ℝ)) := by
  unfold rootM
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  split_ifs with hw
  · rw [hw, norm_zero, Real.zero_rpow (by positivity)]
  · rw [Complex.norm_exp]
    have hre : (Complex.log w / (m : ℂ)).re = Real.log ‖w‖ / (m : ℝ) := by
      rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        mul_comm, Complex.re_ofReal_mul, Complex.log_re, div_eq_mul_inv, mul_comm]
    rw [hre, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
    congr 1; ring

/-- Helper: along any continuous base path `b : ℝ → ℝ × ℝ × ℝ × ℝ` on `[0, 1]` such that
    `W(s) = (t : ℂ) * phaseDiff N (b s).1 ((b s).2.1 - (b s).2.2.1)` stays in `Complex.slitPlane`
    on `[0, 1)` (or on `(0, 1]`), the `j`-th branch `sliceRoot m j * rootM m (W s)` defines a
    continuous path inside `Zset`! -/
lemma continuousOn_rootM_slitPlane {m : ℕ} (hm : 1 ≤ m) {W : ℝ → ℂ} {S : Set ℝ}
    (hW_cont : ContinuousOn W S)
    (hW_slit : ∀ s ∈ S, s ≠ 1 → W s ∈ Complex.slitPlane)
    (hW1 : (1 : ℝ) ∈ S → W 1 = 0 ∨ W 1 ∈ Complex.slitPlane) :
    ContinuousOn (fun s => rootM m (W s)) S := by
  intro s hs
  by_cases hs1 : s = 1
  · subst hs1
    rcases hW1 hs with h0 | hsl1
    · rw [ContinuousWithinAt, show rootM m (W 1) = 0 by simp [rootM, h0]]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hnorm_tend : Tendsto (fun τ => ‖W τ‖) (𝓝[S] 1) (𝓝 0) := by
        have h1 := hW_cont 1 hs
        rw [ContinuousWithinAt, h0] at h1
        simpa using h1.norm
      have hrpow_tend : Tendsto (fun τ => ‖W τ‖ ^ ((1 : ℝ) / (m : ℝ))) (𝓝[S] 1) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ))).tendsto 0
        rw [Real.zero_rpow (by positivity)] at hc
        exact hc.comp hnorm_tend
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_rootM hm] using hrpow_tend
    · have hopen : IsOpen Complex.slitPlane := Complex.isOpen_slitPlane
      have hev : ∀ᶠ τ in 𝓝[S] 1, W τ ∈ Complex.slitPlane :=
        (hW_cont 1 hs).eventually (hopen.mem_nhds hsl1)
      have heq : (fun τ => rootM m (W τ)) =ᶠ[𝓝[S] 1]
          (fun τ => Complex.exp (Complex.log (W τ) / (m : ℂ))) := by
        filter_upwards [hev] with τ hτ
        simp [rootM, Complex.slitPlane_ne_zero hτ]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ heq (by simp [rootM, Complex.slitPlane_ne_zero hsl1])
      have hlog : ContinuousWithinAt (fun τ => Complex.log (W τ)) S 1 :=
        ((Complex.hasDerivAt_log hsl1).continuousAt).comp_continuousWithinAt (hW_cont 1 hs)
      exact Complex.continuous_exp.continuousAt.comp_continuousWithinAt (hlog.div_const (m : ℂ))
  · have hsl : W s ∈ Complex.slitPlane := hW_slit s hs hs1
    have hopen : IsOpen Complex.slitPlane := Complex.isOpen_slitPlane
    have hev : ∀ᶠ τ in 𝓝[S] s, W τ ∈ Complex.slitPlane :=
      (hW_cont s hs).eventually (hopen.mem_nhds hsl)
    have heq : (fun τ => rootM m (W τ)) =ᶠ[𝓝[S] s]
        (fun τ => Complex.exp (Complex.log (W τ) / (m : ℂ))) := by
      filter_upwards [hev] with τ hτ
      simp [rootM, Complex.slitPlane_ne_zero hτ]
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ heq (by simp [rootM, Complex.slitPlane_ne_zero hsl])
    have hlog : ContinuousWithinAt (fun τ => Complex.log (W τ)) S s :=
      ((Complex.hasDerivAt_log hsl).continuousAt).comp_continuousWithinAt (hW_cont s hs)
    exact Complex.continuous_exp.continuousAt.comp_continuousWithinAt (hlog.div_const (m : ℂ))

lemma phaseDiff_mul_pos_mem_slitPlane_of_sin_ne_zero (N : ℕ) {t : ℝ} (ht : 0 < t)
    (x φ : ℝ) (hsin : Real.sin φ ≠ 0) :
    (t : ℂ) * phaseDiff N x φ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  unfold phaseDiff
  simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]
  have him : (Complex.exp (Complex.I * (φ : ℂ))).im = Real.sin φ := by
    rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I_im]
  rw [him]
  exact mul_ne_zero (ne_of_gt ht) (mul_ne_zero (ne_of_gt (F_pos x)) hsin)

lemma phaseDiff_mul_pos_mem_slitPlane_of_gt_cN (N : ℕ) {t : ℝ} (ht : 0 < t)
    (x : ℝ) (n : ℤ) (hgt : 1 + Real.exp (-(2 * Real.pi * N)) / 100 < F x) :
    (t : ℂ) * phaseDiff N x ((n : ℝ) * (2 * Real.pi)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  unfold phaseDiff
  have hexp : Complex.exp (Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, mul_one]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero, zero_mul]
  exact mul_pos ht (by linarith)

lemma exists_sliceRoot_mul_rootM {m : ℕ} (hm : 1 ≤ m) {z w : ℂ} (hzw : z ^ m = w) :
    ∃ j : Fin m, z = sliceRoot m j * rootM m w := by
  by_cases hw : w = 0
  · subst hw
    have hz0 : z = 0 := by
      by_contra hne
      exact pow_ne_zero m hne hzw
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [hz0, rootM]
  · have hr_ne : rootM m w ≠ 0 := by
      intro h0
      have := rootM_pow hm w
      rw [h0, zero_pow (by omega)] at this
      exact hw this.symm
    have hq_pow : (z / rootM m w) ^ m = 1 := by
      rw [div_pow, hzw, rootM_pow hm w, div_self hw]
    have hsec : sectionEndpoint m 0 0 0 0 0 (z / rootM m w) = 0 := by
      unfold sectionEndpoint mode2
      simp [hq_pow]
    obtain ⟨j, hj⟩ := (sectionEndpoint_zeroSet_eq_slices (k := 0) hm
      (Quotient.mk torusBSetoid (0, 0, 0, 0)) (z / rootM m w)).mp hsec
    exact ⟨j, (div_eq_iff hr_ne).mp hj⟩

lemma joinedIn_zeroSet_of_slitPlane_path {m k N : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (bx by_ bu bv : ℝ → ℝ)
    (hcx : Continuous bx) (hcy : Continuous by_) (hcu : Continuous bu) (hcv : Continuous bv)
    (hW_slit : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 →
      (t : ℂ) * phaseDiff N (bx s) (by_ s - bu s) ∈ Complex.slitPlane)
    (hW1 : (t : ℂ) * phaseDiff N (bx 1) (by_ 1 - bu 1) = 0 ∨
      (t : ℂ) * phaseDiff N (bx 1) (by_ 1 - bu 1) ∈ Complex.slitPlane)
    (j : Fin m) :
    let Zset := {q : (ℝ × ℝ × ℝ × ℝ) × ℂ |
      sectionSt m k N t q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 = 0}
    JoinedIn Zset
      ((bx 0, by_ 0, bu 0, bv 0),
        sliceRoot m j * rootM m ((t : ℂ) * phaseDiff N (bx 0) (by_ 0 - bu 0)))
      ((bx 1, by_ 1, bu 1, bv 1),
        sliceRoot m j * rootM m ((t : ℂ) * phaseDiff N (bx 1) (by_ 1 - bu 1))) := by
  set W : ℝ → ℂ := fun s => (t : ℂ) * phaseDiff N (bx s) (by_ s - bu s)
  have hW_cont : Continuous W := by
    unfold W phaseDiff
    exact continuous_const.mul
      (((Complex.continuous_ofReal.comp (continuous_F.comp hcx)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (hcy.sub hcu))))).sub continuous_const)
  have hroot_cont : ContinuousOn (fun s => sliceRoot m j * rootM m (W s)) (Icc 0 1) :=
    continuousOn_const.mul
      (continuousOn_rootM_slitPlane hm hW_cont.continuousOn hW_slit (fun _ => hW1))
  let γ_fun : ℝ → (ℝ × ℝ × ℝ × ℝ) × ℂ := fun s =>
    ((bx (projIcc (0 : ℝ) 1 zero_le_one s),
      by_ (projIcc (0 : ℝ) 1 zero_le_one s),
      bu (projIcc (0 : ℝ) 1 zero_le_one s),
      bv (projIcc (0 : ℝ) 1 zero_le_one s)),
     sliceRoot m j * rootM m (W (projIcc (0 : ℝ) 1 zero_le_one s)))
  have hγ_cont : Continuous γ_fun := by
    have hp : Continuous (fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) :=
      continuous_subtypeVal.comp continuous_projIcc
    have hb_cont : Continuous (fun s =>
        (bx (projIcc (0 : ℝ) 1 zero_le_one s),
         by_ (projIcc (0 : ℝ) 1 zero_le_one s),
         bu (projIcc (0 : ℝ) 1 zero_le_one s),
         bv (projIcc (0 : ℝ) 1 zero_le_one s))) :=
      (hcx.comp hp).prodMk ((hcy.comp hp).prodMk ((hcu.comp hp).prodMk (hcv.comp hp)))
    have hr_cont : Continuous (fun s =>
        sliceRoot m j * rootM m (W (projIcc (0 : ℝ) 1 zero_le_one s))) :=
      hroot_cont.comp_continuous hp (fun s => (projIcc (0 : ℝ) 1 zero_le_one s).property)
    exact hb_cont.prodMk hr_cont
  have hproj0 : (projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) = 0 := by
    rw [projIcc_of_le_left zero_le_one (le_refl (0 : ℝ))]
  have hproj1 : (projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ) = 1 := by
    rw [projIcc_of_right_le zero_le_one (le_refl (1 : ℝ))]
  refine ⟨{
    toFun := fun s : unitInterval => γ_fun s.val
    continuous_toFun := hγ_cont.comp continuous_subtypeVal
    source' := by dsimp [γ_fun, W]; rw [hproj0]
    target' := by dsimp [γ_fun, W]; rw [hproj1]
  }, ?_⟩
  intro s
  dsimp [γ_fun]
  set τ : ℝ := (projIcc (0 : ℝ) 1 zero_le_one s.val : ℝ)
  rw [sectionSt_zero_iff]
  change (sliceRoot m j * rootM m (W τ)) ^ m = W τ
  rw [mul_pow, sliceRoot_pow hm j, one_mul, rootM_pow hm]

/-- Shifted `m`-th root `rootMNeg m w = exp((π i + log(-w)) / m)` with branch cut `[0, ∞)`,
    analytic and continuous whenever `-w ∈ Complex.slitPlane` (in particular whenever `Re w < 0`). -/
noncomputable def rootMNeg (m : ℕ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else Complex.exp (((Real.pi : ℂ) * Complex.I + Complex.log (-w)) / (m : ℂ))

lemma rootMNeg_pow {m : ℕ} (hm : 1 ≤ m) (w : ℂ) : (rootMNeg m w) ^ m = w := by
  unfold rootMNeg
  split_ifs with hw
  · rw [hw]; exact zero_pow (by omega)
  · rw [← Complex.exp_natCast_mul]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hmC, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_log (neg_ne_zero.mpr hw)]
    ring

lemma exists_sliceRoot_mul_rootMNeg {m : ℕ} (hm : 1 ≤ m) {z w : ℂ} (hzw : z ^ m = w) :
    ∃ j : Fin m, z = sliceRoot m j * rootMNeg m w := by
  by_cases hw : w = 0
  · subst hw
    have hz0 : z = 0 := by
      by_contra hne
      exact pow_ne_zero m hne hzw
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [hz0, rootMNeg]
  · have hr_ne : rootMNeg m w ≠ 0 := by
      intro h0
      have := rootMNeg_pow hm w
      rw [h0, zero_pow (by omega)] at this
      exact hw this.symm
    have hq_pow : (z / rootMNeg m w) ^ m = 1 := by
      rw [div_pow, hzw, rootMNeg_pow hm w, div_self hw]
    have hsec : sectionEndpoint m 0 0 0 0 0 (z / rootMNeg m w) = 0 := by
      unfold sectionEndpoint mode2; simp [hq_pow]
    obtain ⟨j, hj⟩ := (sectionEndpoint_zeroSet_eq_slices (k := 0) hm
      (Quotient.mk torusBSetoid (0, 0, 0, 0)) (z / rootMNeg m w)).mp hsec
    exact ⟨j, (div_eq_iff hr_ne).mp hj⟩

lemma joinedIn_zeroSet_of_neg_slitPlane_path {m k N : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (bx by_ bu bv : ℝ → ℝ)
    (hcx : Continuous bx) (hcy : Continuous by_) (hcu : Continuous bu) (hcv : Continuous bv)
    (hW_neg_slit : ∀ s ∈ Icc (0 : ℝ) 1,
      -((t : ℂ) * phaseDiff N (bx s) (by_ s - bu s)) ∈ Complex.slitPlane)
    (j : Fin m) :
    let Zset := {q : (ℝ × ℝ × ℝ × ℝ) × ℂ |
      sectionSt m k N t q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 = 0}
    JoinedIn Zset
      ((bx 0, by_ 0, bu 0, bv 0),
        sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N (bx 0) (by_ 0 - bu 0)))
      ((bx 1, by_ 1, bu 1, bv 1),
        sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N (bx 1) (by_ 1 - bu 1))) := by
  set W : ℝ → ℂ := fun s => (t : ℂ) * phaseDiff N (bx s) (by_ s - bu s)
  have hW_cont : Continuous W := by
    unfold W phaseDiff
    exact continuous_const.mul
      (((Complex.continuous_ofReal.comp (continuous_F.comp hcx)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (hcy.sub hcu))))).sub continuous_const)
  have hroot_cont : ContinuousOn (fun s => sliceRoot m j * rootMNeg m (W s)) (Icc 0 1) := by
    refine continuousOn_const.mul ?_
    intro s hs
    have hsl : -(W s) ∈ Complex.slitPlane := hW_neg_slit s hs
    have hev : ∀ᶠ τ in 𝓝[Icc 0 1] s, -(W τ) ∈ Complex.slitPlane :=
      (hW_cont.neg.continuousWithinAt).eventually (Complex.isOpen_slitPlane.mem_nhds hsl)
    have heq : (fun τ => rootMNeg m (W τ)) =ᶠ[𝓝[Icc 0 1] s]
        (fun τ => Complex.exp (((Real.pi : ℂ) * Complex.I + Complex.log (-(W τ))) / (m : ℂ))) := by
      filter_upwards [hev] with τ hτ
      have hne : W τ ≠ 0 := fun h0 => Complex.slitPlane_ne_zero hτ (by simp [h0])
      simp [rootMNeg, hne]
    have hne_s : W s ≠ 0 := fun h0 => Complex.slitPlane_ne_zero hsl (by simp [h0])
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ heq (by simp [rootMNeg, hne_s])
    have hlog : ContinuousWithinAt (fun τ => Complex.log (-(W τ))) (Icc 0 1) s :=
      ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun τ => -(W τ))
        ((Complex.hasDerivAt_log hsl).continuousAt) hW_cont.neg.continuousWithinAt
    exact Complex.continuous_exp.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_const.add hlog).div_const (m : ℂ))
  let γ_fun : ℝ → (ℝ × ℝ × ℝ × ℝ) × ℂ := fun s =>
    ((bx (projIcc (0 : ℝ) 1 zero_le_one s),
      by_ (projIcc (0 : ℝ) 1 zero_le_one s),
      bu (projIcc (0 : ℝ) 1 zero_le_one s),
      bv (projIcc (0 : ℝ) 1 zero_le_one s)),
     sliceRoot m j * rootMNeg m (W (projIcc (0 : ℝ) 1 zero_le_one s)))
  have hγ_cont : Continuous γ_fun := by
    have hp : Continuous (fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) :=
      continuous_subtypeVal.comp continuous_projIcc
    exact ((hcx.comp hp).prodMk ((hcy.comp hp).prodMk ((hcu.comp hp).prodMk (hcv.comp hp)))).prodMk
      (hroot_cont.comp_continuous hp (fun s => (projIcc (0 : ℝ) 1 zero_le_one s).property))
  have hproj0 : (projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) = 0 := by
    rw [projIcc_of_le_left zero_le_one (le_refl (0 : ℝ))]
  have hproj1 : (projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ) = 1 := by
    rw [projIcc_of_right_le zero_le_one (le_refl (1 : ℝ))]
  refine ⟨{
    toFun := fun s : unitInterval => γ_fun s.val
    continuous_toFun := hγ_cont.comp continuous_subtypeVal
    source' := by dsimp [γ_fun, W]; rw [hproj0]
    target' := by dsimp [γ_fun, W]; rw [hproj1]
  }, ?_⟩
  intro s
  dsimp [γ_fun]
  set τ : ℝ := (projIcc (0 : ℝ) 1 zero_le_one s.val : ℝ)
  rw [sectionSt_zero_iff]
  change (sliceRoot m j * rootMNeg m (W τ)) ^ m = W τ
  rw [mul_pow, sliceRoot_pow hm j, one_mul, rootMNeg_pow hm]

lemma neg_phaseDiff_mul_pos_mem_slitPlane_at_zero (N : ℕ) {t : ℝ} (ht : 0 < t) (φ : ℝ) :
    -((t : ℂ) * phaseDiff N 0 φ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  unfold phaseDiff
  have hF0 : F 0 = 1 := by simp [F]
  rw [hF0]
  have hre : (-((t : ℂ) * ((1 : ℝ) * Complex.exp (Complex.I * (φ : ℂ)) -
      ((1 + Real.exp (-(2 * Real.pi * N)) / 100 : ℝ) : ℂ)))).re =
      t * ((1 + Real.exp (-(2 * Real.pi * N)) / 100) - Real.cos φ) := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, one_mul]
    have hcos : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
      rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I_re]
    rw [hcos]; ring
  push_cast at hre ⊢
  rw [hre]
  have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have he_pos : 0 < Real.exp (-(2 * Real.pi * N)) := Real.exp_pos _
  exact mul_pos ht (by linarith)

/-- **Path-connectedness of `Z(s_t)` on `ℝ⁴ × ℂ` and on the quotient `TorusB × ℂ` (Section 4)**:
    For every `m ≥ 1`, `k : ℕ`, `N ≥ 1`, and `t > 0`, the zero set
    `{((x, y, u, v), z) ∈ ℝ⁴ × ℂ | sectionSt m k N t x y u v z = 0}` is path-connected,
    and its image `{p ∈ TorusB × ℂ | sectionStTorusB m k N t p.1 p.2 = 0}` on the quotient
    manifold `B × U₀` is also path-connected! -/
public theorem isPathConnected_zeroSet_sectionSt {m k N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) :
    IsPathConnected {q : (ℝ × ℝ × ℝ × ℝ) × ℂ |
      sectionSt m k N t q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 = 0} := by
  set Zset := {q : (ℝ × ℝ × ℝ × ℝ) × ℂ |
    sectionSt m k N t q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 = 0}
  set cN : ℝ := 1 + Real.exp (-(2 * Real.pi * N)) / 100
  have hcard : ({x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ F x = cN}).ncard = 4 * N :=
    (lemma1_regular_levels hN (a := cN)
      (by dsimp [cN]; linarith [Real.exp_pos (-(2 * Real.pi * N))])
      (by dsimp [cN]; linarith [Real.exp_pos (-(2 * Real.pi * N))])).1
  obtain ⟨xStar, _, hxStar⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    ({x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ F x = cN}).ncard ≠ 0)
  let qStar : (ℝ × ℝ × ℝ × ℝ) × ℂ := ((xStar, 0, 0, 0), 0)
  have hW_star : (t : ℂ) * phaseDiff N xStar 0 = 0 := by
    unfold phaseDiff; rw [hxStar]; simp [cN]
  have hqStar : qStar ∈ Zset := by
    dsimp [Zset, qStar]
    rw [sectionSt_zero_iff, zero_pow (by omega)]
    simp [hxStar, cN]
  -- Step 1: Any point `((0, π/2, 0, 0), z)` in `Zset` connects to `qStar`!
  -- Indeed, fix `y = π/2, u = 0, v = 0` (`sin(π/2) = 1 ≠ 0`) and move `x` from `0` to `xStar`,
  -- then fix `x = xStar, u = 0, v = 0` and move `y` from `π/2` to `0` (`sin((1-s)π/2) > 0` for `s < 1`,
  -- and at `s = 1`, `W = 0`, landing directly at `qStar = ((xStar, 0, 0, 0), 0)` regardless of sheet `j`!).
  have hsin_line : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 → Real.sin ((1 - s) * (Real.pi / 2)) ≠ 0 := by
    intro s hs hs1
    have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hs.1]))
  have h_hub_to_star : ∀ z : ℂ, ((0, Real.pi / 2, 0, 0), z) ∈ Zset →
      JoinedIn Zset ((0, Real.pi / 2, 0, 0), z) qStar := by
    intro z hz
    have hzm : z ^ m = (t : ℂ) * phaseDiff N 0 (Real.pi / 2 - 0) := by
      have h := (sectionSt_zero_iff m k N t 0 (Real.pi / 2) 0 0 z).mp hz
      simpa [phaseDiff, cN] using h
    obtain ⟨j, rfl⟩ := exists_sliceRoot_mul_rootM hm hzm
    -- Path 1a: move `x` from `0` to `xStar` with `y = π/2, u = 0, v = 0`:
    have hp1a := joinedIn_zeroSet_of_slitPlane_path (m := m) (k := k) (N := N) hm (t := t)
      (fun s => s * xStar) (fun _ => Real.pi / 2) (fun _ => 0) (fun _ => 0)
      (continuous_id.mul continuous_const) continuous_const continuous_const continuous_const
      (fun s _ _ => phaseDiff_mul_pos_mem_slitPlane_of_sin_ne_zero N ht _ _
        (by rw [sub_zero, Real.sin_pi_div_two]; exact one_ne_zero))
      (Or.inr (phaseDiff_mul_pos_mem_slitPlane_of_sin_ne_zero N ht _ _
        (by rw [sub_zero, Real.sin_pi_div_two]; exact one_ne_zero))) j
    simp only [zero_mul, one_mul] at hp1a
    -- Path 1b: move `y` from `π/2` to `0` with `x = xStar, u = 0, v = 0`:
    have hp1b := joinedIn_zeroSet_of_slitPlane_path (m := m) (k := k) (N := N) hm (t := t)
      (fun _ => xStar) (fun s => (1 - s) * (Real.pi / 2)) (fun _ => 0) (fun _ => 0)
      continuous_const ((continuous_const.sub continuous_id).mul continuous_const)
      continuous_const continuous_const
      (fun s hs hs1 => phaseDiff_mul_pos_mem_slitPlane_of_sin_ne_zero N ht _ _
        (by rw [sub_zero]; exact hsin_line s hs hs1))
      (Or.inl (by rw [sub_self, zero_mul, sub_zero]; exact hW_star)) j
    have hend : ((xStar, (1 - (1 : ℝ)) * (Real.pi / 2), (0 : ℝ), (0 : ℝ)),
        sliceRoot m j * rootM m ((t : ℂ) * phaseDiff N xStar ((1 - (1 : ℝ)) * (Real.pi / 2) - 0))) = qStar := by
      have h0 : (1 - (1 : ℝ)) * (Real.pi / 2) = 0 := by ring
      rw [h0, sub_zero, hW_star]
      simp [qStar, rootM]
    have hstart : ((xStar, (1 - (0 : ℝ)) * (Real.pi / 2), (0 : ℝ), (0 : ℝ)),
        sliceRoot m j * rootM m ((t : ℂ) * phaseDiff N xStar ((1 - (0 : ℝ)) * (Real.pi / 2) - 0))) =
        ((xStar, Real.pi / 2, 0, 0),
          sliceRoot m j * rootM m ((t : ℂ) * phaseDiff N xStar (Real.pi / 2 - 0))) := by
      simp
    rw [hstart, hend] at hp1b
    exact hp1a.trans hp1b
  -- Step 2: Any point `((0, y₀, u₀, v₀), z)` in `Zset` (at `x = 0`) connects to `qStar`!
  -- Because at `x = 0`, `-((t : ℂ) * phaseDiff N 0 φ) ∈ Complex.slitPlane` for EVERY `φ ∈ ℝ`!
  have h_from_x0 : ∀ (y₀ u₀ v₀ : ℝ) (z : ℂ), ((0, y₀, u₀, v₀), z) ∈ Zset →
      JoinedIn Zset ((0, y₀, u₀, v₀), z) qStar := by
    intro y₀ u₀ v₀ z hz
    have hzm : z ^ m = (t : ℂ) * phaseDiff N 0 (y₀ - u₀) := by
      have h := (sectionSt_zero_iff m k N t 0 y₀ u₀ v₀ z).mp hz
      simpa [phaseDiff, cN] using h
    obtain ⟨j, rfl⟩ := exists_sliceRoot_mul_rootMNeg hm hzm
    have hp2 := joinedIn_zeroSet_of_neg_slitPlane_path (m := m) (k := k) (N := N) hm (t := t)
      (fun _ => 0)
      (fun s => (1 - s) * y₀ + s * (Real.pi / 2))
      (fun s => (1 - s) * u₀)
      (fun s => (1 - s) * v₀)
      continuous_const
      (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const))
      ((continuous_const.sub continuous_id).mul continuous_const)
      ((continuous_const.sub continuous_id).mul continuous_const)
      (fun s _ => neg_phaseDiff_mul_pos_mem_slitPlane_at_zero N ht _) j
    have h0_eq : (((0 : ℝ), (1 - (0 : ℝ)) * y₀ + (0 : ℝ) * (Real.pi / 2), (1 - (0 : ℝ)) * u₀, (1 - (0 : ℝ)) * v₀),
        sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N 0
          (((1 - (0 : ℝ)) * y₀ + (0 : ℝ) * (Real.pi / 2)) - (1 - (0 : ℝ)) * u₀))) =
        ((0, y₀, u₀, v₀), sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N 0 (y₀ - u₀))) := by
      simp
    have h1_eq : (((0 : ℝ), (1 - (1 : ℝ)) * y₀ + (1 : ℝ) * (Real.pi / 2), (1 - (1 : ℝ)) * u₀, (1 - (1 : ℝ)) * v₀),
        sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N 0
          (((1 - (1 : ℝ)) * y₀ + (1 : ℝ) * (Real.pi / 2)) - (1 - (1 : ℝ)) * u₀))) =
        ((0, Real.pi / 2, 0, 0), sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N 0 (Real.pi / 2 - 0))) := by
      simp
    rw [h0_eq, h1_eq] at hp2
    have hhub_mem : ((0, Real.pi / 2, 0, 0),
        sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N 0 (Real.pi / 2 - 0))) ∈ Zset := by
      dsimp [Zset]
      rw [sectionSt_zero_iff, mul_pow, sliceRoot_pow hm j, one_mul, rootMNeg_pow hm]
      rfl
    exact hp2.trans (h_hub_to_star _ hhub_mem)
  -- Step 3: Any point `((x₀, y₀, u₀, v₀), z)` with `sin(y₀ - u₀) ≠ 0` connects to `x = 0` (keeping `y₀, u₀, v₀` fixed!),
  -- and hence to `qStar`!
  have h_from_sin_ne : ∀ (x₀ y₀ u₀ v₀ : ℝ) (z : ℂ),
      Real.sin (y₀ - u₀) ≠ 0 → ((x₀, y₀, u₀, v₀), z) ∈ Zset →
      JoinedIn Zset ((x₀, y₀, u₀, v₀), z) qStar := by
    intro x₀ y₀ u₀ v₀ z hsin hz
    have hzm : z ^ m = (t : ℂ) * phaseDiff N x₀ (y₀ - u₀) := by
      have h := (sectionSt_zero_iff m k N t x₀ y₀ u₀ v₀ z).mp hz
      simpa [phaseDiff, cN] using h
    obtain ⟨j, rfl⟩ := exists_sliceRoot_mul_rootM hm hzm
    have hp3 := joinedIn_zeroSet_of_slitPlane_path (m := m) (k := k) (N := N) hm (t := t)
      (fun s => (1 - s) * x₀) (fun _ => y₀) (fun _ => u₀) (fun _ => v₀)
      ((continuous_const.sub continuous_id).mul continuous_const)
      continuous_const continuous_const continuous_const
      (fun s _ _ => phaseDiff_mul_pos_mem_slitPlane_of_sin_ne_zero N ht _ _ hsin)
      (Or.inr (phaseDiff_mul_pos_mem_slitPlane_of_sin_ne_zero N ht _ _ hsin)) j
    simp only [sub_zero, one_mul, sub_self, zero_mul] at hp3
    have h0_mem : ((0, y₀, u₀, v₀),
        sliceRoot m j * rootM m ((t : ℂ) * phaseDiff N 0 (y₀ - u₀))) ∈ Zset := by
      dsimp [Zset]
      rw [sectionSt_zero_iff, mul_pow, sliceRoot_pow hm j, one_mul, rootM_pow hm]
      rfl
    exact hp3.trans (h_from_x0 y₀ u₀ v₀ _ h0_mem)
  -- Step 4: Finally, any arbitrary point `q = ((x₀, y₀, u₀, v₀), z₀) ∈ Zset`!
  -- If `sin(y₀ - u₀) ≠ 0`, Step 3 applies immediately.
  -- If `sin(y₀ - u₀) = 0`, move `y` from `y₀ + π/2` down to `y₀` (running `joinedIn_zeroSet_of_slitPlane_path`
  -- IN REVERSE from `y₀ + π/2` to `y₀`!):
  -- Wait: on `[0, 1)`, `y(s) - u₀ = (y₀ - u₀) + (1 - s) * (π / 2)` has `sin(y(s) - u₀) = ± cos(s * π/2)`?
  -- Specifically, `sin(n * π + θ) = (-1)^n sin θ ≠ 0` for `θ = (1 - s) * (π / 2) ∈ (0, π / 2]` (`s ∈ [0, 1)`)!
  -- What about at `s = 1` (`θ = 0`, `y = y₀`)?
  --   Case 4a: `W(x₀, y₀ - u₀) = 0` (so `z₀ = 0`, on the exceptional locus `E`), OR `W(x₀, y₀ - u₀) ∈ slitPlane`
  --            (which happens when `y₀ - u₀ = 2nπ` and `F(x₀) > cN`!): `joinedIn_zeroSet_of_slitPlane_path`
  --            from `y₀ + π/2` to `y₀` works directly (and at `W = 0` lands at `0 = z₀`, while for `W ∈ slitPlane`
  --            we pick `j` so `z₀ = sliceRoot m j * rootM m W`)!
  --   Case 4b: `W(x₀, y₀ - u₀) ∉ slitPlane` and `W(x₀, y₀ - u₀) ≠ 0`! Since `Im W = 0` (as `sin(y₀ - u₀) = 0`),
  --            `W(x₀, y₀ - u₀)` is a STRICTLY NEGATIVE real number (`Re W < 0`), so `-W(x₀, y₀ - u₀) ∈ slitPlane`!
  --            Even better: `Re W(x₀, y₀ - u₀ + θ)` is continuous in `θ`, so for `θ_small > 0` small enough
  --            (Wait: or just note that `Im(-W(x₀, y₀ - u₀ + θ)) ≠ 0` for `θ ∈ (0, π/2]`, so `-W ∈ slitPlane`
  --            for ALL `θ ∈ [0, π/2]`!!)!
  -- BINGO!! Look at Case 4b: for `θ ∈ (0, π/2]`, `sin(y₀ - u₀ + θ) ≠ 0`, so `Im(-W) = -Im(W) ≠ 0`, which means
  -- `-W ∈ Complex.slitPlane` for ALL `s ∈ [0, 1)` AUTOMATICALLY, AND at `s = 1`, `Re(-W) = -Re(W) > 0`, so
  -- `-W ∈ Complex.slitPlane` at `s = 1` TOO!! No small `θ` needed at all — `π / 2` works universally!!
  refine ⟨qStar, hqStar, ?_⟩
  rintro ⟨⟨x₀, y₀, u₀, v₀⟩, z₀⟩ hq
  by_cases hsin0 : Real.sin (y₀ - u₀) ≠ 0
  · exact (h_from_sin_ne x₀ y₀ u₀ v₀ z₀ hsin0 hq).symm
  · push Not at hsin0
    -- Since `sin(y₀ - u₀) = 0`, for every `s ∈ [0, 1)`, `(1 - s) * (π / 2) ∈ (0, π / 2]`,
    -- and `sin((y₀ - u₀) + θ) ≠ 0` for all `θ ∈ (0, π / 2]`!
    have hsin_shift : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 →
        Real.sin ((y₀ + (1 - s) * (Real.pi / 2)) - u₀) ≠ 0 := by
      intro s hs hs1
      set θ : ℝ := (1 - s) * (Real.pi / 2)
      have hθ_pos : 0 < θ := by
        have : s < 1 := lt_of_le_of_ne hs.2 hs1
        dsimp [θ]; nlinarith [Real.pi_pos]
      have hθ_le : θ ≤ Real.pi / 2 := by dsimp [θ]; nlinarith [Real.pi_pos, hs.1]
      have hsinθ : Real.sin θ ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos]))
      have hcos_sq : Real.cos (y₀ - u₀) ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (y₀ - u₀)
        rw [hsin0] at this; nlinarith
      have hcos_ne : Real.cos (y₀ - u₀) ≠ 0 := by
        intro hc0; rw [hc0] at hcos_sq; norm_num at hcos_sq
      rw [show (y₀ + θ) - u₀ = (y₀ - u₀) + θ by ring, Real.sin_add, hsin0, zero_mul, zero_add]
      exact mul_ne_zero hcos_ne hsinθ
    have hsin_half : Real.sin ((y₀ + Real.pi / 2) - u₀) ≠ 0 := by
      simpa using hsin_shift 0 ⟨le_refl 0, zero_le_one⟩ zero_ne_one
    set W₀ : ℂ := (t : ℂ) * phaseDiff N x₀ (y₀ - u₀)
    have hzm₀ : z₀ ^ m = W₀ := by
      have h := (sectionSt_zero_iff m k N t x₀ y₀ u₀ v₀ z₀).mp hq
      simpa [W₀, phaseDiff, cN] using h
    by_cases hW0_case : W₀ = 0 ∨ W₀ ∈ Complex.slitPlane
    · obtain ⟨j, hj⟩ := exists_sliceRoot_mul_rootM hm hzm₀
      have hp4a := joinedIn_zeroSet_of_slitPlane_path (m := m) (k := k) (N := N) hm (t := t)
        (fun _ => x₀) (fun s => y₀ + (1 - s) * (Real.pi / 2)) (fun _ => u₀) (fun _ => v₀)
        continuous_const
        (continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const))
        continuous_const continuous_const
        (fun s hs hs1 => phaseDiff_mul_pos_mem_slitPlane_of_sin_ne_zero N ht _ _ (hsin_shift s hs hs1))
        (by simpa [W₀] using hW0_case) j
      have hstart : ((x₀, y₀ + (1 - (0 : ℝ)) * (Real.pi / 2), u₀, v₀),
          sliceRoot m j * rootM m ((t : ℂ) * phaseDiff N x₀ ((y₀ + (1 - (0 : ℝ)) * (Real.pi / 2)) - u₀))) =
          ((x₀, y₀ + Real.pi / 2, u₀, v₀),
            sliceRoot m j * rootM m ((t : ℂ) * phaseDiff N x₀ ((y₀ + Real.pi / 2) - u₀))) := by
        simp
      have hend : ((x₀, y₀ + (1 - (1 : ℝ)) * (Real.pi / 2), u₀, v₀),
          sliceRoot m j * rootM m ((t : ℂ) * phaseDiff N x₀ ((y₀ + (1 - (1 : ℝ)) * (Real.pi / 2)) - u₀))) =
          ((x₀, y₀, u₀, v₀), z₀) := by
        simp [hj, W₀]
      rw [hstart, hend] at hp4a
      have hmid_mem : ((x₀, y₀ + Real.pi / 2, u₀, v₀),
          sliceRoot m j * rootM m ((t : ℂ) * phaseDiff N x₀ ((y₀ + Real.pi / 2) - u₀))) ∈ Zset := by
        dsimp [Zset]
        rw [sectionSt_zero_iff, mul_pow, sliceRoot_pow hm j, one_mul, rootM_pow hm]; rfl
      exact (h_from_sin_ne x₀ (y₀ + Real.pi / 2) u₀ v₀ _ hsin_half hmid_mem).symm.trans hp4a
    · -- Neither `W₀ = 0` nor `W₀ ∈ slitPlane`: since `Im W₀ = 0`, `Re W₀ < 0`, so `-W₀ ∈ slitPlane`!
      push Not at hW0_case
      have hW0_im : W₀.im = 0 := by
        dsimp [W₀]; unfold phaseDiff
        simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, sub_zero]
        have him : (Complex.exp (Complex.I * ((y₀ - u₀ : ℝ) : ℂ))).im = Real.sin (y₀ - u₀) := by
          rw [show Complex.I * ((y₀ - u₀ : ℝ) : ℂ) = ((y₀ - u₀ : ℝ) : ℂ) * Complex.I by ring,
            Complex.exp_ofReal_mul_I_im]
        rw [him, hsin0, mul_zero, mul_zero]
      have hW0_re_le : W₀.re ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hW0_case.2 (Complex.mem_slitPlane_iff.mpr (Or.inl hgt))
      have hW0_re_lt : W₀.re < 0 := lt_of_le_of_ne hW0_re_le (fun hre0 =>
        hW0_case.1 (Complex.ext hre0 hW0_im))
      obtain ⟨j, hj⟩ := exists_sliceRoot_mul_rootMNeg hm hzm₀
      have hp4b := joinedIn_zeroSet_of_neg_slitPlane_path (m := m) (k := k) (N := N) hm (t := t)
        (fun _ => x₀) (fun s => y₀ + (1 - s) * (Real.pi / 2)) (fun _ => u₀) (fun _ => v₀)
        continuous_const
        (continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const))
        continuous_const continuous_const
        (fun s hs => by
          by_cases hs1 : s = 1
          · subst hs1
            simp only [sub_self, zero_mul, add_zero]
            change -W₀ ∈ Complex.slitPlane
            rw [Complex.mem_slitPlane_iff]; left; simp; linarith
          · have hmem := phaseDiff_mul_pos_mem_slitPlane_of_sin_ne_zero N ht x₀ _ (hsin_shift s hs hs1)
            rw [Complex.mem_slitPlane_iff]
            right
            have him_ne : ((t : ℂ) * phaseDiff N x₀ ((y₀ + (1 - s) * (Real.pi / 2)) - u₀)).im ≠ 0 := by
              unfold phaseDiff
              simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, add_zero, sub_zero]
              have him : (Complex.exp (Complex.I * (((y₀ + (1 - s) * (Real.pi / 2)) - u₀ : ℝ) : ℂ))).im =
                  Real.sin ((y₀ + (1 - s) * (Real.pi / 2)) - u₀) := by
                rw [show Complex.I * (((y₀ + (1 - s) * (Real.pi / 2)) - u₀ : ℝ) : ℂ) =
                  (((y₀ + (1 - s) * (Real.pi / 2)) - u₀ : ℝ) : ℂ) * Complex.I by ring,
                  Complex.exp_ofReal_mul_I_im]
              rw [him]
              exact mul_ne_zero (ne_of_gt ht) (mul_ne_zero (ne_of_gt (F_pos x₀)) (hsin_shift s hs hs1))
            simpa using him_ne) j
      have hstart : ((x₀, y₀ + (1 - (0 : ℝ)) * (Real.pi / 2), u₀, v₀),
          sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N x₀ ((y₀ + (1 - (0 : ℝ)) * (Real.pi / 2)) - u₀))) =
          ((x₀, y₀ + Real.pi / 2, u₀, v₀),
            sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N x₀ ((y₀ + Real.pi / 2) - u₀))) := by
        simp
      have hend : ((x₀, y₀ + (1 - (1 : ℝ)) * (Real.pi / 2), u₀, v₀),
          sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N x₀ ((y₀ + (1 - (1 : ℝ)) * (Real.pi / 2)) - u₀))) =
          ((x₀, y₀, u₀, v₀), z₀) := by
        simp [hj, W₀]
      rw [hstart, hend] at hp4b
      have hmid_mem : ((x₀, y₀ + Real.pi / 2, u₀, v₀),
          sliceRoot m j * rootMNeg m ((t : ℂ) * phaseDiff N x₀ ((y₀ + Real.pi / 2) - u₀))) ∈ Zset := by
        dsimp [Zset]
        rw [sectionSt_zero_iff, mul_pow, sliceRoot_pow hm j, one_mul, rootMNeg_pow hm]; rfl
      exact (h_from_sin_ne x₀ (y₀ + Real.pi / 2) u₀ v₀ _ hsin_half hmid_mem).symm.trans hp4b

/-- **Path-connectedness of `Z(s_t)` on the quotient manifold `TorusB × ℂ` (Section 4)**:
    For every `m ≥ 1`, `k : ℕ`, `N ≥ 1`, and `t > 0`, the zero set
    `{p : TorusB × ℂ | sectionStTorusB m k N t p.1 p.2 = 0}` is path-connected! -/
public theorem isPathConnected_zeroSet_sectionStTorusB {m k N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) :
    IsPathConnected {p : TorusB × ℂ | sectionStTorusB m k N t p.1 p.2 = 0} := by
  let πMap : (ℝ × ℝ × ℝ × ℝ) × ℂ → TorusB × ℂ :=
    fun q => (Quotient.mk torusBSetoid q.1, q.2)
  have hπ_cont : Continuous πMap :=
    (continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd
  have himg : πMap '' {q : (ℝ × ℝ × ℝ × ℝ) × ℂ |
      sectionSt m k N t q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 = 0} =
      {p : TorusB × ℂ | sectionStTorusB m k N t p.1 p.2 = 0} := by
    ext ⟨b, z⟩
    constructor
    · rintro ⟨⟨p, z'⟩, hp, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact hp
    · intro hb
      refine Quotient.inductionOn b (fun p hp => ?_) hb
      exact ⟨(p, z), hp, rfl⟩
  rw [← himg]
  exact (isPathConnected_zeroSet_sectionSt (k := k) hm hN ht).image hπ_cont

/-- **Disproof of the upper bound in Yau's Problem 2019004 (eq. (1))**:
    For ANY finite constant `C` and ANY eigenvalue `λ_k = (1 + k²)/2` (`k ≥ 1`), there exists a
    path-connected transverse eigensection of `L = L^{⊗1}` with `□_1 s = λ_k s` and 4-volume
    `zeroSetVolume 1 N t > C λ_k²`. -/
public theorem disproof_yau_2019004_upper (k : ℕ) (C : ℝ) :
    ∃ (N : ℕ) (t : ℝ), 1 ≤ N ∧ 0 < t ∧
      (∀ x y u v z, boxB (fun x' y' u' v' => sectionSt 1 k N t x' y' u' v' z) x y u v =
        (eigval k : ℂ) * sectionSt 1 k N t x y u v z) ∧
      IsPathConnected {p : TorusB × ℂ | sectionStTorusB 1 k N t p.1 p.2 = 0} ∧
      C * (eigval k) ^ 2 < zeroSetVolume 1 N t := by
  set target := max (volB + 1) (C * (eigval k) ^ 2 + 1)
  have hgt : ((1 : ℕ) : ℝ) * volB < target := by
    simp only [Nat.cast_one, one_mul]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨N, t, hN, ht, hvol⟩ := theorem1_every_larger_volume (m := 1) (le_refl 1) hgt
  refine ⟨N, t, hN, ht, fun x y u v z => boxM_sectionSt 1 k N t x y u v z,
    isPathConnected_zeroSet_sectionStTorusB (le_refl 1) hN ht, ?_⟩
  rw [hvol]
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- **Endpoint decay estimate (Section 1)**:
    At the endpoint `endpointZeroSetVolume 1 = Vol(B)` with eigenvalue `λ_k = (1 + k²)/2`,
    `endpointZeroSetVolume 1 / λ_k² = 4 Vol(B) / (1 + k²)² ≤ 4 Vol(B) / k⁴ → 0`. -/
public theorem endpoint_ratio_le (k : ℕ) (hk : 1 ≤ k) :
    volB / (eigval k) ^ 2 ≤ 4 * volB / (k : ℝ) ^ 4 := by
  unfold eigval
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : (k : ℝ) ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by linarith
  have h2 : (k : ℝ) ^ 4 ≤ (1 + (k : ℝ) ^ 2) ^ 2 := by nlinarith
  have hrew : volB / ((1 + (k : ℝ) ^ 2) / 2) ^ 2 = 4 * volB / (1 + (k : ℝ) ^ 2) ^ 2 := by
    have hne : 1 + (k : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_left (by linarith [volB_pos]) (by positivity) h2

/-- **Disproof of the lower bound in Yau's Problem 2019004 (eq. (1))**:
    For ANY `c > 0`, there exists `k ≥ 1` such that the transverse endpoint eigensection `s_0`
    (`m = 1`) has exact pullback 4-volume `endpointZeroSetVolume 1 = volB`, satisfies
    `□_1 s_0 = λ_k s_0`, and violates both `c λ_k² ≤ endpointZeroSetVolume 1` and
    `c λ_k ≤ endpointZeroSetVolume 1`! -/
public theorem disproof_yau_2019004_lower {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, 1 ≤ k ∧
      (∀ x y u v z, boxB (fun x' y' u' v' => sectionEndpoint 1 k x' y' u' v' z) x y u v =
        (eigval k : ℂ) * sectionEndpoint 1 k x y u v z) ∧
      (∀ b z, sectionEndpointTorusB 1 k b z = 0 ↔ ∃ j : Fin 1, z = sliceRoot 1 j) ∧
      endpointZeroSetVolume 1 = volB ∧
      endpointZeroSetVolume 1 < c * (eigval k) ^ 2 ∧
      endpointZeroSetVolume 1 < c * eigval k := by
  obtain ⟨k0, hk0⟩ := exists_nat_gt (Real.sqrt (2 * volB / c))
  let k : ℕ := max 1 k0
  have hk : 1 ≤ k := le_max_left 1 k0
  have hk_gt : Real.sqrt (2 * volB / c) < (k : ℝ) :=
    lt_of_lt_of_le hk0 (Nat.cast_le.mpr (le_max_right 1 k0))
  have hk2 : 2 * volB < (k : ℝ) ^ 2 * c := by
    refine (div_lt_iff₀ hc).mp ?_
    have hnn : 0 ≤ 2 * volB / c :=
      div_nonneg (mul_nonneg zero_le_two (le_of_lt volB_pos)) (le_of_lt hc)
    rw [← Real.sq_sqrt hnn, sq, sq]
    exact mul_self_lt_mul_self (Real.sqrt_nonneg _) hk_gt
  have hlin : volB < c * eigval k := by
    unfold eigval
    linarith
  have heig_ge1 : 1 ≤ eigval k := by
    unfold eigval
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hquad : volB < c * (eigval k) ^ 2 := by
    have hc_eig : c * eigval k ≤ c * (eigval k) ^ 2 := by
      have h1 : eigval k ≤ (eigval k) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
    exact lt_of_lt_of_le hlin hc_eig
  have hend_vol : endpointZeroSetVolume 1 = volB := by
    simpa using endpointZeroSetVolume_eq 1
  exact ⟨k, hk,
    fun x y u v z => boxM_sectionEndpoint 1 k x y u v z,
    fun b z => sectionEndpoint_zeroSet_eq_slices (le_refl 1) b z,
    hend_vol,
    by rwa [hend_vol],
    by rwa [hend_vol]⟩

/-- **Arbitrary ratio between tensor powers at the same eigenvalue (Section 1)**:
    For any two powers `m, j ≥ 1`, any `k : ℕ`, and ANY ratio `r > 0`, there exist parameters
    `(Nm, tm)` and `(Nj, tj)` such that `sectionSt m k Nm tm` (a path-connected transverse
    eigensection of `L^{⊗m}` with eigenvalue `eigval k`) and `sectionSt j k Nj tj` (a path-connected
    transverse eigensection of `L^{⊗j}` with the SAME eigenvalue `eigval k`) have zero-set 4-volumes
    with exact ratio `r`! -/
public theorem disproof_yau_2019004_power_ratio {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (Nm Nj : ℕ) (tm tj : ℝ), 1 ≤ Nm ∧ 1 ≤ Nj ∧ 0 < tm ∧ 0 < tj ∧
      (∀ x y u v z, boxB (fun x' y' u' v' => sectionSt m k Nm tm x' y' u' v' z) x y u v =
        (eigval k : ℂ) * sectionSt m k Nm tm x y u v z) ∧
      (∀ x y u v z, boxB (fun x' y' u' v' => sectionSt j k Nj tj x' y' u' v' z) x y u v =
        (eigval k : ℂ) * sectionSt j k Nj tj x y u v z) ∧
      IsPathConnected {p : TorusB × ℂ | sectionStTorusB m k Nm tm p.1 p.2 = 0} ∧
      IsPathConnected {p : TorusB × ℂ | sectionStTorusB j k Nj tj p.1 p.2 = 0} ∧
      zeroSetVolume m Nm tm / zeroSetVolume j Nj tj = r := by
  have hvol_pos := volB_pos
  set vj := (max (j : ℝ) ((m : ℝ) / r) + 1) * volB
  have hvj : (j : ℝ) * volB < vj := by
    dsimp [vj]
    have h1 : (j : ℝ) < max (j : ℝ) ((m : ℝ) / r) + 1 :=
      lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
    exact mul_lt_mul_of_pos_right h1 hvol_pos
  have hvm : (m : ℝ) * volB < r * vj := by
    dsimp [vj]
    have h1 : (m : ℝ) / r < max (j : ℝ) ((m : ℝ) / r) + 1 :=
      lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
    have h2 : (m : ℝ) < r * (max (j : ℝ) ((m : ℝ) / r) + 1) := by
      rwa [div_lt_iff₀ hr, mul_comm] at h1
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right h2 hvol_pos
  obtain ⟨Nj, tj, hNj, htj, hvj_eq⟩ := theorem1_every_larger_volume hj hvj
  obtain ⟨Nm, tm, hNm, htm, hvm_eq⟩ := theorem1_every_larger_volume hm hvm
  refine ⟨Nm, Nj, tm, tj, hNm, hNj, htm, htj,
    fun x y u v z => boxM_sectionSt m k Nm tm x y u v z,
    fun x y u v z => boxM_sectionSt j k Nj tj x y u v z,
    isPathConnected_zeroSet_sectionStTorusB hm hNm htm,
    isPathConnected_zeroSet_sectionStTorusB hj hNj htj,
    ?_⟩
  rw [hvm_eq, hvj_eq]
  have hvj_ne : vj ≠ 0 := ne_of_gt (lt_trans (by positivity) hvj)
  field_simp [hvj_ne]

end YauEigenZero
