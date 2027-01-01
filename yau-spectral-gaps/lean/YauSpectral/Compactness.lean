module

public import YauSpectral.Local

/-! The uniform lower bound of Lemma 3.2. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

/-- Normalized linear combinations in the moment kernel. Index k corresponds
to k+1 basis functions. The bound K comes from test functions off the ball.
The extraction hypothesis is the analytic Rellich step with energy pairing
and orthonormality in the limit. It does not assert a spectral limit. -/
structure Frame (s : ℕ → Levels) (base : Levels) (μ : ℝ) (k : ℕ) where
  V : Type
  q : ℕ → V → ℝ
  scaledMass : ℕ → V → ℝ
  dirichlet : ℕ → V → ℝ
  K : ℝ
  P : ℝ
  C : ℝ
  hP : 0 ≤ P
  hC : 0 ≤ C
  modes : ∀ j v, q j v ≤ s j (k+1)
  exterior : ∀ j, s j (k+1) ≤ K
  moment : ∀ j v, scaledMass j v ≤ P * (q j v - μ)
  coercive : ∀ j v, dirichlet j v / 2 - C - C * scaledMass j v ≤ q j v
  extract : ∀ B D : ℝ, (∀ j v, scaledMass j v ≤ B ∧ dirichlet j v ≤ D) →
    ∃ (φ : ℕ → ℕ) (limitQ : V → ℝ), StrictMono φ ∧
      (∀ v, Tendsto (fun i => q (φ i) v) atTop (𝓝 (limitQ v))) ∧
      (∃ v, base k ≤ limitQ v)

theorem Frame.no_deficit {s : ℕ → Levels} {base : Levels} {μ : ℝ} {k : ℕ}
    (F : Frame s base μ k) {ε : ℝ} (he : 0 < ε)
    (bad : ∀ j, s j (k+1) < base k - ε) : False := by
  obtain ⟨φ,L,_,hlim,v,hv⟩ := F.extract (F.P*(F.K-μ))
    (2*(F.K+F.C+F.C*F.P*(F.K-μ))) (fun j w =>
      compact_bounds F.hP F.hC ((F.modes j w).trans (F.exterior j))
        (F.moment j w) (F.coercive j w))
  have hL : L v ≤ base k - ε := le_of_tendsto (hlim v)
    (Eventually.of_forall fun i => (F.modes (φ i) v).trans (bad (φ i)).le)
  linarith

/-- t = r⁻², N is the excess frequency above N₀ and a = A/A*.
M may be the type of metrics in the prescribed class. The local support and
the realization of the quadratic form data belong to the geometric input. -/
structure Patch (M : Type*) where
  base : Levels
  level : M → Levels
  h : ℝ → ℕ → ℝ → M
  κ : ℝ
  pos : 0 < κ
  start : ∀ t N, level (h t N 0) 0 = base 0
  cont : ∀ t N, 1 ≤ t → ContinuousOn (fun a => level (h t N a) 0) (Set.Icc 0 1)
  test : ∀ t N, 1 ≤ t → ∃ q mass B : ℝ,
    0 < mass ∧ mass ≤ B ∧ q ≤ -(κ*t)*B ∧ level (h t N 1) 0 * mass ≤ q
  frames : ∀ μ < base 0, ∀ k : ℕ, ∀ (t : ℕ → ℝ) (N : ℕ → ℕ) (a : ℕ → ℝ),
    Tendsto t atTop atTop → (∀ j, 1 ≤ t j) → (∀ j, a j ∈ Set.Icc (0:ℝ) 1) →
    (∀ j, level (h (t j) (N j) (a j)) 0 = μ) →
    Nonempty (Frame (fun j => level (h (t j) (N j) (a j))) base μ k)

namespace Patch
variable {M : Type*} (p : Patch M)

theorem prescribe {μ : ℝ} (hμ : μ < p.base 0) :
    ∀ᶠ t in atTop, ∀ N, ∃ a ∈ Set.Icc (0:ℝ) 1, p.level (p.h t N a) 0 = μ := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (-μ / p.κ)] with t ht ht'
  intro N
  obtain ⟨q,m,B,hm,hb,hq,hr⟩ := p.test t N ht
  have he := negative_test hm hb p.pos (by linarith : 0 < t) hq hr
  have hle := (div_le_iff₀ p.pos).mp ht'
  exact intermediate_value_Icc' zero_le_one (p.cont t N ht)
    (show μ ∈ Set.Icc (p.level (p.h t N 1) 0) (p.level (p.h t N 0) 0) from
      ⟨by linarith, (p.start t N).symm ▸ hμ.le⟩)

theorem uniform_lower {μ : ℝ} (hμ : μ < p.base 0) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ N, ∀ a ∈ Set.Icc (0:ℝ) 1, p.level (p.h t N a) 0 = μ →
      p.base k - ε ≤ p.level (p.h t N a) (k+1) := by
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose t ht N a ha heq hlt using fun j : ℕ => hbad (j+1 : ℝ)
  have htop : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans (by linarith : (j:ℝ) ≤ j+1) (ht j))
      tendsto_natCast_atTop_atTop
  obtain ⟨F⟩ := p.frames μ hμ k t N a htop (fun j => by linarith [ht j]) ha heq
  exact F.no_deficit he hlt

end Patch

end YauSpectral
