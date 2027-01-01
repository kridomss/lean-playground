module

public import YauSpectral.Prelude

/-! The projection argument in Lemma 3.1, for both choices of the ground energy. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

/-- In the fixed-energy case the removable-singularity argument supplies
weak convergence of the first eigenfunctions against cutoff tests. -/
def GroundCase (s : ℕ → Levels) (a : ℕ → ℝ) : Prop :=
  Tendsto (fun j => s j 0) atTop atBot ∨ Tendsto a atTop (𝓝 0)

/-- Scalar data of a worst Rayleigh test on a normalized cutoff space.
The last inequality is min--max after projection, in cross-multiplied form.
The bound on the product comes from testing the eigenfunction equation. -/
def Projection (s : ℕ → Levels) (base : Levels) : Prop :=
  ∀ k, ∀ δ : ℝ, 0 < δ → ∃ (a : ℕ → ℝ) (C : ℝ), 0 < C ∧ GroundCase s a ∧
    (∀ᶠ j in atTop, |s j 0 * a j| ≤ C) ∧
    (∀ᶠ j in atTop, s j (k+1) * (1 - (a j)^2) ≤ base k + δ - s j 0 * (a j)^2)

theorem overlap_zero {s : ℕ → Levels} {a : ℕ → ℝ} {C : ℝ}
    (mode : GroundCase s a) (test : ∀ᶠ j in atTop, |s j 0 * a j| ≤ C) :
    Tendsto a atTop (𝓝 0) := by
  rcases mode with h | h
  · refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [test, h.eventually (eventually_lt_atBot (-(C/ε)))] with j ht hj
    rw [Real.dist_eq, sub_zero]
    rw [abs_mul] at ht
    have hl : C / ε < |s j 0| := lt_of_lt_of_le (by linarith : C/ε < -s j 0) (neg_le_abs _)
    by_contra! he
    exact (not_lt_of_ge ht) (((div_lt_iff₀ hε).mp hl).trans_le
      (mul_le_mul_of_nonneg_left he (abs_nonneg _)))
  · exact h

theorem Projection.upper {s : ℕ → Levels} {base : Levels}
    (p : Projection s base) : Upper s base := by
  intro k b hb
  let δ := (b - base k)/2
  obtain ⟨a,C,_hc,mode,ht,hr⟩ := p k δ (by unfold δ; linarith)
  have ha := overlap_zero mode ht
  have hs : Tendsto (fun j => b * (1 - (a j)^2) - C * |a j|) atTop (𝓝 b) := by
    simpa using ((tendsto_const_nhds (x := b)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub (ha.pow 2))).sub
        ((tendsto_const_nhds (x := C)).mul ha.abs)
  have hδ : base k + δ < b := by unfold δ; linarith
  have hsq : Tendsto (fun j => (a j)^2) atTop (𝓝 0) := by simpa using ha.pow 2
  filter_upwards [ht,hr,hs.eventually (lt_mem_nhds hδ),
    hsq.eventually (gt_mem_nhds zero_lt_one)] with j htj hrj hsj hsmall
  have he : -(s j 0 * (a j)^2) ≤ C * |a j| := by
    rw [sq, ← mul_assoc]
    exact (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hsmall.le : 0 ≤ 1 - (a j)^2)
  linarith

end YauSpectral
