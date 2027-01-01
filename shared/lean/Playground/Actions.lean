module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! Fixed sets and finite kernels under equivariance and descent. -/

@[expose] public section
noncomputable section
namespace Playground

theorem fixed_image {X Y : Type*} {F : X → Y} (hi : Function.Injective F)
    {s : X → X} {t : Y → Y} (he : ∀ x, F (s x) = t (F x)) :
    F '' {x | s x = x} = Set.range F ∩ {y | t y = y} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,(he x).symm.trans (congrArg F hx)⟩
  · rintro ⟨⟨x,rfl⟩,hy⟩
    exact ⟨x,hi ((he x).trans hy),rfl⟩

variable {G H Q : Type*} [Group G] [Group H] [Group Q]

theorem finite_kernel {X Y : Type*} [MulAction G X] [MulAction H Y] (ρ : G →* H)
    (x : X) (finite : Set.Finite {g : G | g • x = x})
    {F : X → Y} (hi : Function.Injective F) (he : ∀ g : G, F (g • x) = ρ g • F x) :
    Set.Finite {g | ρ g = 1} := by
  apply finite.subset
  intro g hg
  apply hi
  rw [he,show ρ g = 1 from hg,one_smul]

theorem descend_finite (π : G →* Q) (onto : Function.Surjective π)
    (ρ : G →* H) (σ : Q →* H) (fac : ∀ g, σ (π g) = ρ g)
    (finite : Set.Finite {g | ρ g = 1}) : Set.Finite {q | σ q = 1} := by
  apply (finite.image π).subset
  intro q hq
  obtain ⟨g,rfl⟩ := onto q
  exact ⟨g,(fac g).symm.trans hq,rfl⟩

/-- An element with a nonzero additive exponent cannot be killed by a map
with finite kernel. The exponent need only be defined on the subgroup. -/
theorem exponent_survives (ρ : G →* H) (finite : Set.Finite {g | ρ g = 1})
    (ι : Q →* G) (hi : Function.Injective ι) (e : Q → ℤ)
    (power : ∀ q : Q, ∀ k : ℕ, e (q^k) = k * e q) {q : Q} (hne : e q ≠ 0) :
    ρ (ι q) ≠ 1 := by
  intro h
  have hp : Set.Finite (Set.range (fun k : ℕ => ι (q^k))) := by
    apply finite.subset
    rintro _ ⟨k,rfl⟩
    change ρ (ι (q^k)) = 1
    rw [map_pow,map_pow,h,one_pow]
  have hinj : Function.Injective (fun k : ℕ => ι (q^k)) := by
    intro a b hab
    have eq := congrArg e (hi hab)
    rw [power,power] at eq
    exact_mod_cast mul_right_cancel₀ hne eq
  exact (Set.infinite_range_of_injective hinj) hp

/-- Finite kernels restrict trivially to torsion-free subgroups. -/
theorem injective_restriction [IsMulTorsionFree Q] (ρ : G →* H)
    (finite : Set.Finite {g | ρ g = 1}) (ι : Q →* G) (hi : Function.Injective ι) :
    Function.Injective (ρ.comp ι) := by
  apply (injective_iff_map_eq_one _).mpr
  intro q h
  have hp : Set.Finite (Set.range (fun k : ℕ => ι (q^k))) := by
    apply finite.subset
    rintro _ ⟨k,rfl⟩
    change ρ (ι (q^k)) = 1
    change ρ (ι q) = 1 at h
    rw [map_pow,map_pow,h,one_pow]
  by_contra bad
  have hn : ¬ IsOfFinOrder q := fun hf => bad hf.eq_one'
  exact Set.infinite_range_of_injective (hi.comp (injective_pow_iff_not_isOfFinOrder.mpr hn)) hp

theorem quotient_action (π : G →* Q) (onto : Function.Surjective π)
    (ρ : G →* H) (kills : π.ker ≤ ρ.ker) (finite : Set.Finite {g | ρ g = 1}) :
    ∃ σ : Q →* H, (∀ g, σ (π g) = ρ g) ∧ Set.Finite {q | σ q = 1} := by
  obtain ⟨s,hs⟩ := onto.hasRightInverse
  let σ := π.liftOfRightInverse s hs ⟨ρ,kills⟩
  have fac : ∀ g, σ (π g) = ρ g := π.liftOfRightInverse_comp_apply s hs ⟨ρ,kills⟩
  exact ⟨σ,fac,descend_finite π onto ρ σ fac finite⟩

end Playground
