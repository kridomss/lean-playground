module

public import YauPositiveScal.Geometry

/-! The sphere and the Dirac obstruction, conditional on geometric inputs. -/

@[expose] public section
noncomputable section
namespace YauPositiveScal


def Admissible (p q n : ℕ) : Prop :=
  (p = 2 ∨ p = 3) ∧ 6 ≤ q ∧ n = p+q+1 ∧ (n%8 = 1 ∨ n%8 = 2)

/-- S indexes spheres, G indexes metric choices on a given sphere.
The strata predicate includes the smooth Whitney, product and totally
geodesic unit round conditions of the manuscript. -/
structure Model (S G I : Type*) where
  sphere : ℕ → S → Prop
  nonzeroIndex : S → Prop
  positive : S → G → Prop
  strata : ℕ → ℕ → S → G → Prop
  lo : S → G → I → ℝ
  hi : S → G → I → ℝ
  scalar : S → G → I → ℝ
  closedScalar : S → G → ℝ

variable {S G I : Type*} (M : Model S G I)

structure GeometricInputs : Prop where
  gluing : ∀ p q n, Admissible p q n → ∃ s, M.sphere n s ∧ M.nonzeroIndex s ∧
    Nonempty (Family G I (M.strata p q s) (M.lo s) (M.hi s))
  trace : ∀ p q s g, M.strata p q s g →
    M.closedScalar s g = (q:ℝ)*(q-1:ℝ) ∧
    ∀ i, (p:ℝ)*(p-1:ℝ)*M.lo s g i ≤ M.scalar s g i
  /-- Integrated spinor identity with a uniform lower bound b for scalar
  curvature, evaluated on a nonzero harmonic spinor. -/
  dirac : ∀ n s g, 3 ≤ n → M.sphere n s → M.nonzeroIndex s → M.positive s g →
    ∃ b mass grad : ℝ, 0 < b ∧ 0 < mass ∧ 0 ≤ grad ∧ grad + b*mass/4 ≤ 0

theorem no_psc (H : GeometricInputs M) {n : ℕ} {s : S} (hn : 3 ≤ n)
    (hs : M.sphere n s) (ha : M.nonzeroIndex s) : ¬ ∃ g, M.positive s g := by
  rintro ⟨g,hg⟩
  obtain ⟨b,m,a,hb,hm,ha',h⟩ := H.dirac n s g hn hs ha hg
  linarith [mul_pos hb hm]

theorem stratified_sphere (H : GeometricInputs M) {p q n : ℕ} (h : Admissible p q n) :
    ∃ s, M.sphere n s ∧ M.nonzeroIndex s ∧ (¬ ∃ g, M.positive s g) ∧
      ∀ η : ℝ, 0 < η → η < 1 → ∃ g, M.strata p q s g ∧
        M.closedScalar s g = (q:ℝ)*(q-1:ℝ) ∧
        ∀ i, Pinched η (M.lo s g i) (M.hi s g i) ∧
          0 < (p:ℝ)*(p-1:ℝ)/3 ∧ (p:ℝ)*(p-1:ℝ)/3 ≤ M.scalar s g i := by
  obtain ⟨s,hs,ha,⟨F⟩⟩ := H.gluing p q n h
  unfold Admissible at h
  refine ⟨s,hs,ha,no_psc M H (by omega) hs ha,fun η hp ht => ?_⟩
  obtain ⟨g,hg,hb⟩ := uniform_pinching F hp ht
  obtain ⟨hc,hl⟩ := H.trace p q s g hg
  refine ⟨g,hg,hc,fun i => ⟨hb i,?_,le_trans ?_ (hl i)⟩⟩
  · rcases h.1 with rfl|rfl <;> norm_num
  · have he := (hb i).1
    rcases h.1 with rfl|rfl <;> norm_num <;> linarith

theorem dimension_nine (H : GeometricInputs M) :
    ∃ s, M.sphere 9 s ∧ M.nonzeroIndex s ∧ (¬ ∃ g, M.positive s g) ∧
      ∀ η : ℝ, 0 < η → η < 1 → ∃ g, M.strata 2 6 s g ∧ M.closedScalar s g = 30 ∧
        ∀ i, Pinched η (M.lo s g i) (M.hi s g i) ∧ 2/3 ≤ M.scalar s g i := by
  have h := stratified_sphere M H (show Admissible 2 6 9 by unfold Admissible; decide)
  norm_num at h ⊢
  exact h

end YauPositiveScal
