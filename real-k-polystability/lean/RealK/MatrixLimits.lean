module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Limits of solutions of finite real linear systems. -/

public section
open Filter Topology
namespace Playground

theorem inv_tendsto {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ}
    (h : Tendsto A atTop (𝓝 M)) (hd : M.det ≠ 0) :
    Tendsto (fun n => (A n)⁻¹) atTop (𝓝 M⁻¹) := by
  have hi : ContinuousAt Inv.inv M := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  exact hi.tendsto.comp h

theorem mv_tendsto {ι : Type} [Fintype ι]
    {A : ℕ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} {b : ℕ → ι → ℝ} {u : ι → ℝ}
    (hA : Tendsto A atTop (𝓝 M)) (hb : Tendsto b atTop (𝓝 u)) :
    Tendsto (fun n => (A n).mulVec (b n)) atTop (𝓝 (M.mulVec u)) := by
  have hm : Continuous (fun z : Matrix ι ι ℝ × (ι → ℝ) => z.1.mulVec z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (hm.continuousAt (x := (M,u))).tendsto.comp (hA.prodMk_nhds hb)

theorem solve_cont {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} {b : ℕ → ι → ℝ} {u w : ι → ℝ}
    (hA : Tendsto A atTop (𝓝 M)) (hb : Tendsto b atTop (𝓝 u)) (hd : M.det ≠ 0)
    (hw : M.mulVec w = u) :
    Tendsto (fun n => (A n)⁻¹.mulVec (b n)) atTop (𝓝 w) := by
  have ht := mv_tendsto (inv_tendsto hA hd) hb
  rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec] at ht
  exact ht

end Playground
