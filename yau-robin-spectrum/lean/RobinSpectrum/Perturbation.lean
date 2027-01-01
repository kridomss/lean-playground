module

public import RobinSpectrum.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import YauSpectral.Estimates

/-! Spectral variations and the countable argument for simultaneous simplicity. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum

open Filter Topology

section SpectralMatrix
theorem spectralMatrix_deriv_formula
    {lam B_dot q_dot m_dot q_ui_dot q_uj_dot m_ui_dot m_uj_dot : ℝ}
    (hB : B_dot = q_dot + q_ui_dot + q_uj_dot)
    (hm : m_dot + m_ui_dot + m_uj_dot = 0)
    (heig_i : q_ui_dot = lam * m_ui_dot)
    (heig_j : q_uj_dot = lam * m_uj_dot) :
    B_dot = q_dot - lam * m_dot := by
  rw [hB, heig_i, heig_j]
  linear_combination lam * hm
def CoincidenceEqs {m0 : ℕ} (h : 2 ≤ m0) (B : Fin m0 → Fin m0 → ℝ) : Prop :=
  B ⟨0, by omega⟩ ⟨0, by omega⟩ - B ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 ∧
  2 * B ⟨0, by omega⟩ ⟨1, by omega⟩ = 0
end SpectralMatrix
section InteriorLinearAlgebra
theorem linearMap_sq_eq_imp_eq_or_eq_neg
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α β : V →ₗ[ℝ] ℝ)
    (hsq : ∀ x : V, (α x) ^ 2 = (β x) ^ 2) :
    β = α ∨ β = -α := by
  by_contra h
  push Not at h
  obtain ⟨hne1, hne2⟩ := h
  have hx : ∃ x : V, β x ≠ α x := by
    by_contra hall
    push Not at hall
    exact hne1 (LinearMap.ext hall)
  have hy : ∃ y : V, β y ≠ -α y := by
    by_contra hall
    push Not at hall
    exact hne2 (LinearMap.ext hall)
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  have h1 : (α x - β x) * (α x + β x) = 0 := by
    have := hsq x; nlinarith
  have hx_sum : α x + β x = 0 := by
    rcases mul_eq_zero.mp h1 with hsub | hadd
    · exact absurd (by linarith) hx
    · exact hadd
  have h2 : (α y - β y) * (α y + β y) = 0 := by
    have := hsq y; nlinarith
  have hy_sub : α y - β y = 0 := by
    rcases mul_eq_zero.mp h2 with hsub | hadd
    · exact hsub
    · exact absurd (by linarith) hy
  have hxy : (α (x + y) - β (x + y)) * (α (x + y) + β (x + y)) = 0 := by
    have := hsq (x + y); nlinarith
  rw [map_add, map_add] at hxy
  rcases mul_eq_zero.mp hxy with hsub | hadd
  · have : α x = β x := by linarith
    exact hx this.symm
  · have : β y = -α y := by linarith
    exact hy this
theorem eq_2_5_rank_two_core
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → V → ℝ)
    (hg_pos : ∀ v : V, v ≠ 0 → 0 < g v v)
    (du dv : V →ₗ[ℝ] ℝ)
    (hker_u : ∃ v : V, v ≠ 0 ∧ du v = 0)
    (hker_v : ∃ w : V, w ≠ 0 ∧ dv w = 0)
    (c : ℝ)
    (htensor : ∀ x y : V, du x * du y - dv x * dv y = c * g x y) :
    c = 0 ∧ (dv = du ∨ dv = -du) := by
  obtain ⟨v, hv_ne, hv_ker⟩ := hker_u
  obtain ⟨w, hw_ne, hw_ker⟩ := hker_v
  have hc_le : c ≤ 0 := by
    have h1 := htensor v v
    rw [hv_ker] at h1
    have hgv : 0 < g v v := hg_pos v hv_ne
    have hdv_nonneg : 0 ≤ dv v * dv v := mul_self_nonneg (dv v)
    nlinarith
  have hc_ge : 0 ≤ c := by
    have h2 := htensor w w
    rw [hw_ker] at h2
    have hgw : 0 < g w w := hg_pos w hw_ne
    have hdu_nonneg : 0 ≤ du w * du w := mul_self_nonneg (du w)
    nlinarith
  have hc : c = 0 := le_antisymm hc_le hc_ge
  refine ⟨hc, ?_⟩
  apply linearMap_sq_eq_imp_eq_or_eq_neg
  intro x
  have hx := htensor x x
  rw [hc, zero_mul] at hx
  nlinarith
end InteriorLinearAlgebra

/-- The high-frequency test contradicts norm comparison on a finite-dimensional range.
The Sobolev estimate and the nonzero oscillatory limit are analytic inputs. -/
theorem infinite_rank_test {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W)
    {p b : ℕ → ℝ} {L : ℝ} (hp : Tendsto p atTop (𝓝 L)) (hne : L ≠ 0)
    (hb : Tendsto b atTop (𝓝 0))
    (bound : Module.Finite ℝ (LinearMap.range T) → ∃ C : ℝ, ∀ n, |p n| ≤ C*b n) :
    ¬ Module.Finite ℝ (LinearMap.range T) := by
  intro fin
  obtain ⟨C,hC⟩ := bound fin
  have lim : Tendsto (fun n => C*b n) atTop (𝓝 0) := by simpa using hb.const_mul C
  exact hne (tendsto_nhds_unique hp (Playground.tendsto_zero_of_abs_bound lim
    (Eventually.of_forall hC)))

/-- Projected exceptional sets, one per rank class and cluster.
The natural-number label can also enumerate the local charts. -/
theorem simultaneous_simplicity {X : Type*} [TopologicalSpace X]
    (R : X → RobinLaplacian) (bad : ℕ → Set X)
    (avoid : ∀ n, IsMeagre (bad n))
    (dir : ∀ x k, (R x).D k = (R x).D (k+1) → ∃ n, x ∈ bad n)
    (rob : ∀ x a k, (R x).eig a k = (R x).eig a (k+1) → ∃ n, x ∈ bad n) :
    {x | SimultaneouslySimple (R x)} ∈ residual X := by
  have h : (⋃ n, bad n)ᶜ ∈ residual X := isMeagre_iUnion avoid
  apply mem_of_superset h
  intro x hx
  have good : ¬ ∃ n, x ∈ bad n := fun hn => hx (Set.mem_iUnion.mpr hn)
  constructor
  · apply strictMono_nat_of_lt_succ
    intro k
    exact lt_of_le_of_ne ((R x).Dmono (Nat.le_succ k)) (fun he => good (dir x k he))
  · intro a
    apply strictMono_nat_of_lt_succ
    intro k
    exact lt_of_le_of_ne ((R x).ordered a (Nat.le_succ k)) (fun he => good (rob x a k he))

end RobinSpectrum
