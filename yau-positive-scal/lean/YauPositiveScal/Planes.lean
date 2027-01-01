module

public import YauPositiveScal.Power
public import Mathlib.Analysis.Complex.Basic

/-! Dimension of separated planes indexed by disjoint arcs. -/

@[expose] public section
noncomputable section
namespace YauPositiveScal


open Module Finset
abbrev Space (d : ℕ) := Fin d → ℂ

/-- The images of the odd-indexed operators have bases v. Each operator
kills the other images and is injective on its own image. -/
def Separated (k d : ℕ) : Prop :=
  ∃ (v : Fin k × Fin 2 → Space d) (T : Fin k → End ℂ (Space d)),
    (∀ i, LinearIndependent ℂ (fun j => T i (v (i,j)))) ∧
    ∀ i a, a ≠ i → ∀ j, T i (v (a,j)) = 0

theorem separated_dimension {k d : ℕ} (h : Separated k d) : k*2 ≤ d := by
  obtain ⟨v,T,ind,kill⟩ := h
  have hl : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc x
    obtain ⟨i,j⟩ := x
    have e := congrArg (T i) hc
    rw [map_sum,map_zero,Fintype.sum_prod_type, sum_eq_single i] at e
    · simp only [map_smul] at e
      exact Fintype.linearIndependent_iff.mp (ind i) (fun b => c (i,b)) e j
    · intro a _ ha
      simp [kill i a ha]
    · simp
  simpa [Space] using hl.fintype_card_le_finrank

def LineCase (n d : ℕ) (P : Prop) : Prop :=
  ∃ (z : ℂ) (u : ℕ → Space d) (f : ℕ → Space d →ₗ[ℂ] ℂ),
    LineFamily (n-1) z u f ∧ NoFixed (u 0) (u 1) (f 0) (f 1) ∧
    (pairOp (u 0) (u 1) (f 0) (f 1) ^ (3*n) = 1 → P)

def Bound (n d : ℕ) (P : Prop) := n-2 ≤ d ∧ (d = n-2 → P)

theorem from_lines {n d : ℕ} {P : Prop} (hn : 6 ≤ n) (h : LineCase n d P) :
    Bound n d P := by
  obtain ⟨z,u,f,hf,hp,ht⟩ := h
  obtain ⟨hd,he⟩ := rank_one (by omega) hf hp
  have dim : finrank ℂ (Space d) = d := by simp [Space]
  rw [dim] at hd
  rw [dim, Nat.sub_add_cancel (by omega : 1 ≤ n)] at he
  exact ⟨by omega,fun h' => ht (he (by omega))⟩

end YauPositiveScal
