import AlgGroups.Structure.Lie.Separability.IsogenyDescent
import ReductiveReps.Isomorphism.SimplyConnectedCover
import ReductiveReps.Separability.CoverDifferential
import ReductiveReps.Separability.SimplyConnected

/-! # Separability for simple groups in very good characteristic -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

theorem separable_simple (p : ℕ) [Fact p.Prime] [CharP k p]
    (hss : IsSemisimpleGroup I hred hT) {t : SimpleDynkinType} (hc : t.IsCanonical)
    (ht : IsOfDynkinType I hred hT t) (hvg : t.IsVeryGoodChar p)
    (H : Subgroup (WithConv (A →ₐ[k] k))) : IsSeparablePts H := by
  obtain ⟨B,_,_,_,_,hred',J,_,_,hT',f,hle,hf⟩ :=
    centralIsogenyFromSimplyConnected k A hred I hT hss
  exact separable_descent f (kPointsPullHom_surjective_of_injective f hf.2.1)
    (bijective_covering p hc ht hvg hf)
    (separable_simplyConnected p hf.2.2.1 hc (hf.isOfDynkinType ht) hvg) H

end AlgebraicGeometry.GroupScheme
