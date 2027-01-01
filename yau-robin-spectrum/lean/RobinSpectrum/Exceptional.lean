module

public import RobinSpectrum.Perturbation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The rank-one correction and projection along a compact interval. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum


open Filter Topology

/-- The differentiated boundary determinant acts on a field z by
ℓ(w) z - ℓ(z) w, with w the difference of the two diagonal fields. -/
def correction {W : Type*} [AddCommGroup W] [Module ℝ W] (w : W) (ℓ : W →ₗ[ℝ] ℝ) :
    W →ₗ[ℝ] W := ℓ w • LinearMap.id - ℓ.smulRight w

theorem correction_infinite_rank {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) (w : W) (ℓ : W →ₗ[ℝ] ℝ)
    (nonzero : ℓ w ≠ 0) (inf : ¬ Module.Finite ℝ (LinearMap.range T)) :
    ¬ Module.Finite ℝ (LinearMap.range ((correction w ℓ).comp T)) := by
  intro fin
  let C := correction w ℓ
  let U := LinearMap.range (C.comp T)
  let F : LinearMap.range T →ₗ[ℝ] U :=
    (C.comp (LinearMap.range T).subtype).codRestrict U (by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩)
  let J := F.prod (ℓ.comp (LinearMap.range T).subtype)
  have hi : Function.Injective J := by
    intro x y h
    have h₁ : C x.val = C y.val := congrArg (fun z : U × ℝ => z.1.val) h
    have h₂ : ℓ x.val = ℓ y.val := congrArg Prod.snd h
    change ℓ w • x.val - ℓ x.val • w = ℓ w • y.val - ℓ y.val • w at h₁
    rw [h₂] at h₁
    exact Subtype.ext (smul_right_injective W nonzero (sub_left_inj.mp h₁))
  let : Module.Finite ℝ U := fin
  exact inf (Module.Finite.of_injective J hi)

/-- Closed local pieces can be obtained by shrinking charts before taking a
countable cover. Avoidance in every neighborhood is the geometric input. -/
theorem meagre_projection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (Z : Set (X × Y)) (cl : IsClosed Z)
    (avoid : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ y ∈ U, ∀ t, (y,t) ∉ Z) :
    IsMeagre (Prod.fst '' Z) := by
  have closed := isClosedMap_fst_of_compactSpace Z cl
  apply residual_of_dense_open closed.isOpen_compl
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  obtain ⟨y,hy,ht⟩ := avoid x U (hU.mem_nhds hx)
  refine ⟨y,hy,?_⟩
  rintro ⟨⟨z,t⟩,he,eq⟩
  change z = y at eq
  subst z
  exact ht t he

end RobinSpectrum
