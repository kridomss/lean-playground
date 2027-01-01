module

public import YauPositiveScal.Planes
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases

/-! The two-dimensional anticommuting branch in the induction. -/

@[expose] public section
noncomputable section
namespace YauPositiveScal


open Module Matrix
def block (x : Space 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![x 0, x 1; x 2, -x 0]

def pairing : LinearMap.BilinForm ℂ (Space 3) :=
  LinearMap.mk₂ ℂ (fun x y => 2*x 0*y 0+x 1*y 2+x 2*y 1)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

theorem pairing_eq (x y : Space 3) :
    pairing x y = (block x * block y).trace := by
  simp [pairing,block,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem pairing_nondegenerate : pairing.Nondegenerate := by
  have left : ∀ x, (∀ y, pairing x y = 0) → x = 0 := by
    intro x h
    have h₀ := h ![1,0,0]
    have h₁ := h ![0,0,1]
    have h₂ := h ![0,1,0]
    simp [pairing] at h₀ h₁ h₂
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  refine ⟨left,fun x h => left x (fun y => ?_)⟩
  rw [pairing_eq,trace_mul_comm,← pairing_eq]
  exact h y

theorem anti_orthogonal {x y : Space 3} (e : block x * block y = -(block y * block x)) :
    pairing x y = 0 := by
  have he := congrArg Matrix.trace e
  rw [trace_neg,trace_mul_comm (block y)] at he
  rw [pairing_eq]
  apply (mul_eq_zero.mp (show (2:ℂ) * (block x * block y).trace = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left
  norm_num

def AntiPlanes : Prop :=
  ∃ x y : Fin 2 → Space 3, LinearIndependent ℂ x ∧ LinearIndependent ℂ y ∧
    ∀ i j, block (x i) * block (y j) = -(block (y j) * block (x i))

theorem no_anti_planes : ¬ AntiPlanes := by
  rintro ⟨x,y,hx,hy,e⟩
  have sub : Submodule.span ℂ (Set.range y) ≤
      pairing.orthogonal (Submodule.span ℂ (Set.range x)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    have h : Submodule.span ℂ (Set.range x) ≤ LinearMap.ker (pairing (y j)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,pairing_eq,trace_mul_comm,← pairing_eq]
      exact anti_orthogonal (e i j)
    intro z hz
    rw [pairing_eq,trace_mul_comm,← pairing_eq]
    exact h hz
  have bad := Submodule.finrank_mono sub
  rw [LinearMap.BilinForm.finrank_orthogonal pairing_nondegenerate,
    finrank_span_eq_card hx,finrank_span_eq_card hy] at bad
  simp [Space] at bad

end YauPositiveScal
