module

public import Playground.Comparison
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Baire.Lemmas

/-! Ordered spectral data. Index k represents the (k+1)-st mode throughout. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum


open Filter Topology

/-- Scalar spectral data, with the form-theoretic input kept separate. -/
structure RobinLaplacian where
  D : ℕ → ℝ
  Dmono : Monotone D
  eig : ℝ → ℕ → ℝ
  ordered : ∀ a, Monotone (eig a)
  discrete : ∀ a, Tendsto (eig a) atTop atTop

def SimultaneouslySimple (R : RobinLaplacian) :=
  StrictMono R.D ∧ ∀ a, StrictMono (R.eig a)

def Branch (R : RobinLaplacian) (I : Set ℝ) (f : ℝ → ℝ) :=
  ContinuousOn f I ∧ ∀ a ∈ I, ∃ k, f a = R.eig a k

/-- The ordered conclusions of Proposition 4.1 used below. -/
structure Motion (R : RobinLaplacian) : Prop where
  cont : ∀ k, Continuous (fun a => R.eig a k)
  strict : ∀ k, StrictMono (fun a => R.eig a k)
  below : ∀ a k, R.eig a k < R.D k
  pos : ∀ k, Tendsto (fun a => R.eig a k) atTop (𝓝 (R.D k))
  neg : ∀ k, Tendsto (fun a => R.eig a k) atBot atBot

/-- p k a denotes the mass in the first k+1 modes, including mode k. -/
def window (p : ℕ → ℝ → ℝ) (k : ℕ) (ε : ℝ) : Set ℝ :=
  {a | a ≤ 0 ∧ ε ≤ p k a ∧ p k a ≤ 1-ε}

end RobinSpectrum
