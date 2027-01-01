module

public import YauPositiveScal.Braid
public import Playground.Actions
public import Mathlib.Topology.Defs.Basic

/-! From disk braids to marked spheres and the fixed component. -/

@[expose] public section
noncomputable section
namespace YauPositiveScal


variable {B H L : Type*} [Group B] [IsMulTorsionFree B] [Group H] [Group L]

/-- B models the embedded three-strand subgroup, H the marked sphere
group and L the degree-d projective group. The restriction input uses
nonsolvability of B and extension of disk braids to the sphere. -/
structure DiskData (B H L : Type*) [Group B] [Group H] [Group L]
    (R : Occurs) (n d : ℕ) where
  incl : B →* H
  embedding : Function.Injective incl
  expSum : B → ℤ
  power : ∀ x : B, ∀ k : ℕ, expSum (x^k) = k * expSum x
  pair : B
  degree : expSum pair = 2
  restrict : ∀ σ : H →* L, Function.Injective (σ.comp incl) →
    R n d (σ (incl (pair^(3*n))) = 1)

variable {R : Occurs}

theorem sphere_degree {n d : ℕ} (D : DiskData B H L R n d)
    (A : Reductions R) (hn : 6 ≤ n) (even : Even n) (σ : H →* L)
    (finite : Set.Finite {q | σ q = 1}) : n-1 ≤ d := by
  have hi := Playground.injective_restriction σ finite D.incl D.embedding
  obtain ⟨lower,eq⟩ := braid_degree A hn even (D.restrict σ hi)
  have hnz : D.expSum (D.pair^(3*n)) ≠ 0 := by
    rw [D.power,D.degree]
    omega
  have hne := Playground.exponent_survives σ finite D.incl D.embedding D.expSum D.power hnz
  have : d ≠ n-2 := fun e => hne (eq e)
  omega

variable {Γ X Y : Type*} [Group Γ] [MulAction Γ X]

/-- The point lies in the fixed component. Its image under γ is unchanged
whenever γ lies in the kernel of the restricted projective action. -/
theorem restricted_finite (ρ : Γ →* L) (x : X) (finite : Set.Finite {γ : Γ | γ • x = x})
    (F : X → Y) (hi : Function.Injective F)
    (acts : ∀ γ : Γ, ρ γ = 1 → F (γ • x) = F x) : Set.Finite {γ | ρ γ = 1} := by
  exact finite.subset (fun γ h => hi (acts γ h))

/-- The projective group in degree d is represented by P d. -/
theorem no_equivariant_injection {g : ℕ} (hg : 2 ≤ g)
    {P : ℕ → Type*} [∀ d, Group (P d)] [MulAction (P (3*g-2)) Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Reductions R) (disk : ∀ d, DiskData B H (P d) R (2*g+2) d)
    (π : Γ →* H) (onto : Function.Surjective π)
    (ι : Γ) (x : X) (fixed : ι • x = x) (finite : Set.Finite {γ : Γ | γ • x = x})
    (ρ : Γ →* P (3*g-2))
    (component : ∀ F : X → Y, Continuous F → Function.Injective F →
      (∀ γ : Γ, ∀ t, F (γ • t) = ρ γ • F t) →
      F '' {t | ι • t = t} = Set.range F ∩ {y | ρ ι • y = y} →
      F x ∈ F '' {t | ι • t = t} →
      ∃ d, ∃ τ : Γ →* P d, 2*(d-1) = 4*g-2 ∧ π.ker ≤ τ.ker ∧
        ∀ γ : Γ, τ γ = 1 → F (γ • x) = F x) :
    ¬ ∃ F : X → Y, Continuous F ∧ Function.Injective F ∧
      ∀ γ : Γ, ∀ t, F (γ • t) = ρ γ • F t := by
  rintro ⟨F,hc,hi,he⟩
  obtain ⟨d,τ,dimension,kills,acts⟩ :=
    component F hc hi he (Playground.fixed_image hi (he ι)) ⟨x,fixed,rfl⟩
  have hf := restricted_finite τ x finite F hi acts
  obtain ⟨σ,_,hs⟩ := Playground.quotient_action π onto τ kills hf
  have h := sphere_degree (disk d) A (by omega) ⟨g+1,by omega⟩ σ hs
  omega

end YauPositiveScal
