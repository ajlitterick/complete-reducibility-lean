import AlgGroups.Structure.Levi.LeviConjugacy
import AlgGroups.Structure.Lie.Separability.VeryGoodCriterion
import AlgGroups.Structure.RootDatum.DimRootBound

/-! # The root system and very good characteristic of a group with toral identity component -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

private theorem toral_very_good [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] (hr : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (hd : algDim (A ⧸ I) = algDim A) : IsVeryGoodCharGroup I hr hT (ringChar k) := by
  have h := algDim_add_ncard_rootSet_le I hr hT
  rw [hd] at h
  have hempty : rootSet I hT.isTorus = ∅ :=
    (Set.ncard_eq_zero (finite_rootSet I hT.isTorus)).mp (by omega)
  have he : ∀ i : rootSet I hT.isTorus, False := by
    rintro ⟨i,hi⟩
    rw [hempty] at hi
    exact hi
  constructor
  · rintro ⟨_,b,C,_⟩
    obtain ⟨i,_⟩ := Quotient.exists_rep C
    exact he i.val
  · right
    intro b C _
    obtain ⟨i,_⟩ := Quotient.exists_rep C
    exact he i.val

theorem very_good_of_torus_component [_root_.IsReduced A] (hr : IsReductive k (Spec[k] A))
    (ht : IsTorus k (Spec[k] (A ⧸ identityComponentIdeal k A))) :
    VeryGoodCharacteristic k A := by
  let B := A ⧸ identityComponentIdeal k A
  have : (⊥ : Ideal B).IsHopfIdeal k := by
    convert isHopfIdeal_ker_bialgHom (BialgHom.id k B); ext x; simp
  let f := Bialgebra.Quotient.mkBialgHom (R := k) (⊥ : Ideal B)
  have hbij : Function.Bijective f := by
    refine ⟨?_,Ideal.Quotient.mk_surjective⟩
    rw [injective_iff_map_eq_zero]
    exact fun _ h => Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let e := BialgEquiv.ofBijective f hbij
  have : IsDomain (B ⧸ (⊥ : Ideal B)) := isDomain_of_bialgEquiv e.symm
  have hT : IsMaxTorusIdeal k B ⊥ :=
    ⟨⟨inferInstance,inferInstance,isTorus_of_bialgEquiv e.symm ht⟩,fun _ _ h => bot_unique h⟩
  refine ⟨isReductive_quotient_identityComponentIdeal hr,⊥,inferInstance,inferInstance,hT,?_⟩
  exact toral_very_good _ _ _ (algDim_eq_of_ringEquiv e.symm.toAlgEquiv.toRingEquiv)

end AlgebraicGeometry.GroupScheme
