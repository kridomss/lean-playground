module

public import YauSpectral.Compactness
public import YauSpectral.Projection

/-! Diagonal selection and the two spectral conclusions of Theorem 1.1. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

namespace Patch
variable {M : Type*} (p : Patch M)

/-- A sequence of legal parameters shrinking to the specified point. -/
structure Path (_p : Patch M) where
  t : ℕ → ℝ
  N : ℕ → ℕ
  a : ℕ → ℝ
  radii : Tendsto t atTop atTop
  freq : Tendsto N atTop atTop
  valid : ∀ j, 1 ≤ t j ∧ a j ∈ Set.Icc (0:ℝ) 1

variable {p}

def Path.metrics (z : Path p) (j : ℕ) : M := p.h (z.t j) (z.N j) (z.a j)
def Path.levels (z : Path p) (j : ℕ) : Levels := p.level (z.metrics j)

/-- Allows extra restrictions to be imposed after choosing the lower cutoff
on t. In particular N may be a fast or slow function of t. -/
def Cofinal (R : ℕ → ℝ → ℕ → Prop) : Prop :=
  ∀ (j : ℕ) (T : ℝ), ∃ t N, T ≤ t ∧ j ≤ N ∧ R j t N

theorem cofinal_graph (f : ℝ → ℕ) (hf : Tendsto f atTop atTop) :
    Cofinal (fun _ t N => N = f t) := by
  intro j T
  obtain ⟨t,ht,hf'⟩ := ((eventually_ge_atTop T).and
    (hf.eventually (eventually_ge_atTop j))).exists
  exact ⟨t, f t, ht, hf', rfl⟩

theorem diagonal (p : Patch M) (μ : ℕ → ℝ) (hμ : ∀ j, μ j < p.base 0)
    {R : ℕ → ℝ → ℕ → Prop} (hr : Cofinal R) :
    ∃ z : Path p, (∀ j, R j (z.t j) (z.N j)) ∧ (∀ j, z.levels j 0 = μ j) ∧
      ∀ k, ∀ᶠ j in atTop, p.base k - err j ≤ z.levels j (k+1) := by
  have step (j : ℕ) :
      ∃ (t : ℝ) (N : ℕ) (a : ℝ), (j:ℝ)+1 ≤ t ∧ j ≤ N ∧ a ∈ Set.Icc (0:ℝ) 1 ∧
        R j t N ∧ p.level (p.h t N a) 0 = μ j ∧
        ∀ k ≤ j, p.base k - err j ≤ p.level (p.h t N a) (k+1) := by
    have hall : ∀ᶠ t in atTop, ∀ k ∈ Finset.range (j+1), ∀ N,
        ∀ a ∈ Set.Icc (0:ℝ) 1, p.level (p.h t N a) 0 = μ j →
          p.base k - err j ≤ p.level (p.h t N a) (k+1) :=
      (Finset.eventually_all _).mpr fun k _ => p.uniform_lower (hμ j) k (err_pos j)
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((p.prescribe (hμ j)).and hall)
    obtain ⟨t,N,ht,hn,hR⟩ := hr j (max T ((j:ℝ)+1))
    obtain ⟨ht',hj⟩ := max_le_iff.mp ht
    obtain ⟨a,ha,he⟩ := (hT t ht').1 N
    exact ⟨t,N,a,hj,hn,ha,hR,he,fun k hk =>
      (hT t ht').2 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) N a ha he⟩
  choose t N a ht hn ha hR he hl using step
  have ht' : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans (by linarith : (j:ℝ) ≤ j+1) (ht j))
      tendsto_natCast_atTop_atTop
  have hn' : Tendsto N atTop atTop := tendsto_atTop_mono hn tendsto_id
  exact ⟨⟨t,N,a,ht',hn',fun j => ⟨by linarith [ht j],ha j⟩⟩, hR, he,
    fun k => (eventually_ge_atTop k).mono fun j hj => hl j k hj⟩

/-- Cutoff/min--max input only for paths on which the first level diverges. -/
def EscapeTests (p : Patch M) : Prop :=
  ∀ z : Path p, Tendsto (fun j => z.levels j 0) atTop atBot → Projection z.levels p.base

theorem escape (p : Patch M) (tests : EscapeTests p)
    {R : ℕ → ℝ → ℕ → Prop} (hr : Cofinal R) :
    ∃ z : Path p, (∀ j, R j (z.t j) (z.N j)) ∧ Escape z.levels p.base := by
  let μ (j : ℕ) := p.base 0 - 1 + -(j : ℝ)
  obtain ⟨z,hR,he,hl⟩ := p.diagonal μ (fun j => by unfold μ; linarith) hr
  have hμ : Tendsto μ atTop atBot :=
    tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hg : Tendsto (fun j => z.levels j 0) atTop atBot := by
    exact hμ.congr' (Eventually.of_forall fun j => (he j).symm)
  exact ⟨z,hR,hg,shifted_of_bounds (tests z hg).upper hl⟩

/-- In the manuscript, the fixed-energy projection input requires n ≥ 2. -/
theorem fixed (p : Patch M) {μ : ℝ} (hμ : μ < p.base 0)
    (tests : ∀ z : Path p, (∀ j, z.levels j 0 = μ) → Projection z.levels p.base)
    {R : ℕ → ℝ → ℕ → Prop} (hr : Cofinal R) :
    ∃ z : Path p, (∀ j, R j (z.t j) (z.N j)) ∧ (∀ j, z.levels j 0 = μ) ∧
      Shifted z.levels p.base := by
  obtain ⟨z,hR,he,hl⟩ := p.diagonal (fun _ => μ) (fun _ => hμ) hr
  exact ⟨z,hR,he,shifted_of_bounds (tests z he).upper hl⟩

end Patch

end YauSpectral
