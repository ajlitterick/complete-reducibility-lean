import AlgGroups.Structure.RootDatum.RootDatumBridge
import ReductiveReps.Weights.Rational

/-! # Height of a rational representation

Height bounds in Serre's criterion for semisimplicity.
-/
open CategoryTheory AlgebraicGeometry
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] (T : Ideal A) [T.IsHopfIdeal k]
    [IsDomain (A ⧸ T)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A T)
    (b : (reductiveRootDatum T hred hT).Base)

open Classical in
/-- Pairing with the sum of the positive coroots. -/
noncomputable def serreHeight (μ : CharLattice k T) : ℤ :=
  haveI := finite_rootSet_subtype T hT
  letI := Fintype.ofFinite (rootSet T hT.isTorus)
  ∑ i : rootSet T hT.isTorus with b.IsPos i, (weylRootDatum T hred hT).coroot i.1 μ

@[simp] theorem serreHeight_zero : serreHeight T hred hT b 0 = 0 := by
  simp [serreHeight]

/-- The condition `n(V) < p`, stated pointwise to allow also the zero module. -/
def BelowSerreBound {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (p : ℕ) : Prop :=
  ∀ μ, wt T ρ μ ≠ ⊥ → serreHeight T hred hT b μ < (p : ℤ)

/-- The condition `2 h - 2 < p` in root form. The greatest root height in each
irreducible component is its Coxeter number minus one. For a torus the
condition is vacuous. -/
def AboveTwiceCoxeter (p : ℕ) : Prop :=
  ∀ i : rootSet T hT.isTorus, serreHeight T hred hT b i.val < (p : ℤ)

end AlgebraicGeometry.GroupScheme
