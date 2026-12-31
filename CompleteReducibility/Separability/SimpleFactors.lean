import ReductiveReps.Separability.SimpleGroup
import CompleteReducibility.SimpleFactorIrreducible

/-! # Restricting very good characteristic to each simple factor -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

theorem separable_factor (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hvg : IsVeryGoodCharGroup I hred hT p) (C : GroupRootComponent I hred hT)
    (X : Subgroup (WithConv ((A ⧸ simpleFactorIdeal I hred hT C) →ₐ[k] k))) :
    IsSeparablePts X := by
  classical
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have : (reductiveRootDatum I hred hT).IsReduced := isReduced_reductiveRootDatum I hred hT
  obtain ⟨b⟩ := nonempty_base_of_rootDatum (reductiveRootDatum I hred hT)
  obtain ⟨hr,J,_,_,hJ,hss,hc,ht⟩ := exists_isSemisimpleGroup_simpleFactor I hred hT b C
  refine separable_simple p hss hc ht ?_ X
  obtain ⟨α,hα,rfl⟩ := rootCompOf_surjective C
  rw [simpleFactorType_rootCompOf]
  exact isVeryGoodChar_comp_of_isVeryGoodCharRootDatum hp.1 hvg b _

end AlgebraicGeometry.GroupScheme
