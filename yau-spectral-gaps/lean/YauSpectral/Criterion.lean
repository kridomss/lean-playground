module

public import YauSpectral.Surface
public import YauSpectral.Endpoint

/-! One-sided bounds and the growth criterion in Theorem 1.2. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

def Dominates (W gauge : ℝ → ℝ) : Prop :=
  ∃ T ε : ℝ, 0 < ε ∧ ∀ x ≥ T, ε * gauge x ≤ W x

theorem dominates_iff (W gauge : ℝ → ℝ)
    (pos : ∀ᶠ x in atTop, 0 < gauge x) :
    Dominates W gauge ↔ ¬ Weak W gauge := by
  constructor
  · rintro ⟨T,ε,he,h⟩ weak
    obtain ⟨R,hR⟩ := eventually_atTop.mp pos
    obtain ⟨x,hx,hx'⟩ := weak (max R T) (ε/2) (by linarith)
    obtain ⟨hxR,hxT⟩ := max_le_iff.mp hx
    nlinarith [h x hxT, mul_pos he (hR x hxR)]
  · intro h
    unfold Weak at h
    push Not at h
    obtain ⟨T,ε,he,h'⟩ := h
    exact ⟨T,ε,he,fun x hx => (h' x hx).le⟩

theorem Escape.not_convergent {s : ℕ → Levels} {base : Levels}
    (h : Escape s base) : ¬ Tendsto (fun j => s j 0) atTop (𝓝 (base 0)) := by
  intro hc
  obtain ⟨j,hj,hj'⟩ := ((hc.eventually (lt_mem_nhds (by linarith : base 0-1 < base 0))).and
    (h.1.eventually (eventually_lt_atBot (base 0-1)))).exists
  exact (lt_asymm hj hj')

variable {M : Type*}

/-- d is uniform distance to g, I is the full weighted integral and
one is the fixed-sign weighted integral. The bridge from domination
to Comparisons uses the analytic endpoint inequalities, for each sequence. -/
def EndpointInput (S : M → Levels) (base : Levels) (d one : M → ℝ)
    (W gauge : ℝ → ℝ) : Prop :=
  Dominates W gauge → ∀ u : ℕ → M, Tendsto (d ∘ u) atTop (𝓝 0) →
    BddAbove (Set.range (one ∘ u)) →
    ∃ (δ : ℕ → ℝ) (C B : ℝ), 0 ≤ C ∧ (∀ j, 0 ≤ δ j) ∧ Tendsto δ atTop (𝓝 0) ∧
      Comparisons (S ∘ u) base δ C B

def Guarantees (S : M → Levels) (base : Levels) (d one : M → ℝ) : Prop :=
  ∀ u : ℕ → M, Tendsto (d ∘ u) atTop (𝓝 0) → BddAbove (Set.range (one ∘ u)) →
    ∀ k, Tendsto (fun j => S (u j) k) atTop (𝓝 (base k))

theorem criterion {S : M → Levels} {base : Levels} {d one I J : M → ℝ}
    {W gauge : ℝ → ℝ} (pos : ∀ᶠ x in atTop, 0 < gauge x)
    (part : ∀ m, one m ≤ I m) (input : EndpointInput S base d one W gauge)
    (examples : Weak W gauge → ∃ u : ℕ → M, Escape (S ∘ u) base ∧
      Tendsto (d ∘ u) atTop (𝓝 0) ∧ IntegralBounds (I ∘ u) (J ∘ u)) :
    Guarantees S base d one ↔ Dominates W gauge := by
  constructor
  · intro hyp
    apply (dominates_iff W gauge pos).mpr
    intro weak
    obtain ⟨u,esc,hd,⟨B,hB⟩,_⟩ := examples weak
    apply esc.not_convergent
    apply hyp u hd _ 0
    refine ⟨B,?_⟩
    rintro _ ⟨j,rfl⟩
    exact (part (u j)).trans (hB j)
  · intro dom u hd hb
    obtain ⟨δ,C,B,hc,hδ,lim,tests⟩ := input dom u hd hb
    exact spectral_convergence hc hδ lim tests

theorem surface_criterion {W : ℝ → ℝ} (p : Surface M W) (one : M → ℝ)
    (part : ∀ m, one m ≤ p.I m)
    (input : EndpointInput p.level p.base p.d one W (fun x => Real.log (2+x))) :
    Guarantees p.level p.base p.d one ↔ Dominates W (fun x => Real.log (2+x)) := by
  apply criterion (J := p.J) _ part input (fun hw => surface_examples hw p)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact Real.log_pos (by linarith)

theorem power_criterion (p : Patch M) (tests : p.EscapeTests)
    (n : ℕ) (hn : 2 ≤ n) (W : ℝ → ℝ) (F : ℕ → ℝ) (hf : ∀ j : ℕ, 0 < F j)
    (I J d one : M → ℝ) (B C : ℝ)
    (metric : ∀ z : p.Path, ∀ j, |d (z.metrics j)| ≤ C * err (z.N j))
    (volume : ∀ z : p.Path, ∀ j, let x := F (z.N j)*z.t j
                               let e := F (z.N j)^n * W x / x^(n-1)
                               I (z.metrics j) ≤ B + e ∧ |J (z.metrics j)| ≤ e)
    (part : ∀ m, one m ≤ I m)
    (input : EndpointInput p.level p.base d one W (fun x => x^(n-1))) :
    Guarantees p.level p.base d one ↔ Dominates W (fun x => x^(n-1)) := by
  refine criterion (J := J) ?_ part input ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact pow_pos hx _
  · intro hw
    obtain ⟨z,he,hd,hb⟩ := power_examples p tests n hn W hw F hf I J d B C
      metric volume
    exact ⟨z.metrics,he,hd,hb⟩

end YauSpectral
