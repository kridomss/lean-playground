module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

/-! Spectra are indexed from zero. All limits below are sequential. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

abbrev Levels := ℕ → ℝ

def gap (s : Levels) : ℝ := s 1 - s 0

def Shifted (s : ℕ → Levels) (base : Levels) : Prop :=
  ∀ k, Tendsto (fun j => s j (k + 1)) atTop (𝓝 (base k))

def Escape (s : ℕ → Levels) (base : Levels) : Prop :=
  Tendsto (fun j => s j 0) atTop atBot ∧ Shifted s base

theorem Escape.gap_tendsto {s : ℕ → Levels} {base : Levels} (h : Escape s base) :
    Tendsto (fun j => gap (s j)) atTop atTop := by
  have ht : Tendsto (fun j => -s j 0) atTop atTop := tendsto_neg_atBot_atTop.comp h.1
  simpa only [gap, sub_eq_add_neg, add_comm] using ht.atTop_add (h.2 0)

def err (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)

theorem err_pos (j : ℕ) : 0 < err j := by unfold err; positivity

theorem err_zero : Tendsto err atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Upper tests need only approximate the background energy to arbitrary accuracy. -/
def Upper (s : ℕ → Levels) (base : Levels) : Prop :=
  ∀ k, ∀ b > base k, ∀ᶠ j in atTop, s j (k + 1) < b

theorem shifted_of_bounds {s : ℕ → Levels} {base : Levels} (hu : Upper s base)
    (hl : ∀ k, ∀ᶠ j in atTop, base k - err j ≤ s j (k+1)) : Shifted s base := by
  intro k
  refine tendsto_order.2 ⟨?_, hu k⟩
  intro a ha
  filter_upwards [hl k, err_zero.eventually (gt_mem_nhds (sub_pos.mpr ha))] with j hj he
  linarith

end YauSpectral
