import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.Statements

/-! # Existence of both characteristic-two counterexamples -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

/-- The same example witnesses failure of descent of separability and failure
of the very-good-characteristic criterion for disconnected groups. -/
theorem exists_remarks_5_2_5_3 (k : Type u) [Field k] [IsAlgClosed k] [CharP k 2] :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : IsDomain B) (q : B →ₐc[k] GLHopf k (Fin 2)) (_ : IsCentreQuotient q),
      let D := glTorusIdeal k 2
      let I := pushIdeal q D
      let N := normaliserPoints k I
      let A := B ⧸ vanishingIdeal k B N
      IsMaxTorusIdeal k B I ∧ IsSeparablePts (normaliserPoints k D) ∧
      (normaliserPoints k D).map (kPointsPullHom q) = N ∧ ¬ IsSeparablePts N ∧
      IsReductive k (Spec[k] A) ∧ ¬ ConnectedSpace (PrimeSpectrum A) ∧
      VeryGoodCharacteristic k A ∧ ¬ IsSeparablePts (⊤ : Subgroup (WithConv (A →ₐ[k] k))) := by
  obtain ⟨B,iB,hB,hf,hdB,q,hq⟩ := exists_isCentreQuotient (k := k) (GLHopf k (Fin 2))
  obtain ⟨ht,hs,he,hn⟩ := remark_5_2 hq
  obtain ⟨hr,hd,_,_,_,_,hv,_,_,_,hx⟩ := remark_5_3 hq
  exact ⟨B,iB,hB,hf,hdB,q,hq,ht,hs,he,hn,hr,hd,hv,hx⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
