/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.Classification

/-!
# Rank bounds for closed subgroups

`k` is an algebraically closed field and `G = Spec B` a connected linear algebraic group with a
maximal torus `T_G = Spec (B ⧸ I_G)`.

## Main results

* `finrank_charLattice_eq_algDim`, `finrank_cocharLattice_eq_algDim`: the character and
  cocharacter lattices of a torus `S` have rank `dim S`.
* `finrank_cocharLattice_le_of_isTorusIdeal`: a torus `S` of a connected closed subgroup
  `H = Spec (B ⧸ J)` of `G` has `rank Y(S) ≤ rank Y(T_G)` (a torus of `H` lies in a maximal torus of
  `G`, and maximal tori of `G` are conjugate).
* `rank_compDynkinType_le_finrank`: the rank of an irreducible component of a root datum is at most
  the rank of its weight lattice (simple roots are linearly independent).
* `simpleFactorType_rank_le_of_subgroup`: for `H = Spec (B ⧸ J)` connected reductive with maximal
  torus `T_H`, the type of each simple factor of `H` has rank at most `rank Y(T_G)`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section TorusRank

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The character lattice of a torus `S = Spec (A ⧸ I)` has rank `dim S`. -/
theorem finrank_charLattice_eq_algDim (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k (Spec[k] (A ⧸ I))) :
    Module.finrank ℤ (CharLattice k I) = algDim (A ⧸ I) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  let m : GroupLike k (A ⧸ I) ≃* Multiplicative (DiagM.{u} r) :=
    (groupLikeMulEquiv e).trans (groupLikeAddMonoidAlgebraEquiv k (DiagM.{u} r))
  let f : CharLattice k I ≃+ (Fin r → ℤ) := (MulEquiv.toAdditiveLeft m).trans AddEquiv.ulift
  rw [f.toIntLinearEquiv.finrank_eq, Module.finrank_fin_fun,
    algDim_eq_of_ringEquiv e.toAlgEquiv.toRingEquiv, algDim_diagHopf_diagM]

/-- The cocharacter lattice of a torus `S = Spec (A ⧸ I)` has rank `dim S`. -/
theorem finrank_cocharLattice_eq_algDim (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k (Spec[k] (A ⧸ I))) :
    Module.finrank ℤ (CocharLattice k I) = algDim (A ⧸ I) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_charLattice_addEquiv I hT
  have : Module.Free ℤ (CharLattice k I) := Module.Free.of_equiv e.symm.toIntLinearEquiv
  have : Module.Finite ℤ (CharLattice k I) := Module.Finite.equiv e.symm.toIntLinearEquiv
  rw [← finrank_charLattice_eq_algDim I hT,
    (addMonoidHomLequivInt (B := ℤ) ℤ : CocharLattice k I ≃ₗ[ℤ] _).finrank_eq]
  let bX := Module.Free.chooseBasis ℤ (CharLattice k I)
  rw [Module.finrank_eq_card_basis bX.dualBasis, Module.finrank_eq_card_basis bX]

end TorusRank

section Subgroup

variable {B : Type u} [CommRing B] [HopfAlgebra k B]

omit [IsAlgClosed k] in
/-- `B ⧸ f⁻¹(K) ≅ C ⧸ K` for a surjective ring map `f : B → C`, so the dimensions agree. -/
lemma algDim_quotient_comap_of_surjective {C : Type u} [CommRing C] (f : B →+* C)
    (hf : Function.Surjective f) (K : Ideal C) :
    algDim (B ⧸ K.comap f) = algDim (C ⧸ K) := by
  have hker : RingHom.ker ((Ideal.Quotient.mk K).comp f) = K.comap f := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  rw [← hker]
  exact algDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective
    (Ideal.Quotient.mk_surjective.comp hf))

variable [IsDomain B] [Algebra.FiniteType k B]

/-- **A torus of a closed subgroup has rank at most the rank of `G`.** Let `T_G = Spec (B ⧸ I_G)` be
a maximal torus of the connected group `G = Spec B`, `H = Spec (B ⧸ J)` a closed subgroup and
`S = Spec ((B ⧸ J) ⧸ I_S)` a torus of `H`. Then `dim S ≤ dim T_G`: `S` lies in a maximal torus of
`G`, which is conjugate to `T_G`. -/
theorem algDim_le_of_isTorusIdeal {I_G : Ideal B} (hTG : IsMaxTorusIdeal k B I_G)
    (J : Ideal B) [J.IsHopfIdeal k] {I_S : Ideal (B ⧸ J)} (hS : IsTorusIdeal k (B ⧸ J) I_S) :
    algDim ((B ⧸ J) ⧸ I_S) ≤ algDim (B ⧸ I_G) := by
  have hS' := IsTorusIdeal.comap_mk J hS
  obtain ⟨I_T, hT, hle⟩ := exists_isMaxTorusIdeal_le_of_isTorusIdeal hS'
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have _ := hTG.isHopfIdeal
  have _ := hTG.isDomain
  obtain ⟨g, hg⟩ := maximalTori_conjugate I_T hT I_G hTG
  have _ := hS'.isDomain
  have hne : I_S.comap (Ideal.Quotient.mk J) ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  rw [← algDim_quotient_comap_of_surjective _ Ideal.Quotient.mk_surjective I_S]
  refine (algDim_quotient_mono (k := k) hle hne).trans (le_of_eq ?_)
  rw [← hg]
  exact algDim_quotient_comap_of_surjective _ (conjAlgEquiv g).surjective I_G

/-- **G2 rank bound.** A torus `S` of a closed subgroup `H = Spec (B ⧸ J)` of the connected group
`G = Spec B` has `rank Y(S) ≤ rank Y(T_G)` for a maximal torus `T_G` of `G`. -/
theorem finrank_cocharLattice_le_of_isTorusIdeal {I_G : Ideal B} [I_G.IsHopfIdeal k]
    (hTG : IsMaxTorusIdeal k B I_G) (J : Ideal B) [J.IsHopfIdeal k] {I_S : Ideal (B ⧸ J)}
    [I_S.IsHopfIdeal k] (hS : IsTorusIdeal k (B ⧸ J) I_S) :
    Module.finrank ℤ (CocharLattice k I_S) ≤ Module.finrank ℤ (CocharLattice k I_G) := by
  rw [finrank_cocharLattice_eq_algDim I_S hS.isTorus,
    finrank_cocharLattice_eq_algDim I_G hTG.isTorus]
  exact algDim_le_of_isTorusIdeal hTG J hS

end Subgroup

section RootDatumRank

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootDatum ι X Y} (b : P.Base)

/-- The rank of the Dynkin type of an irreducible component `C` of a base `b` is the number of
simple roots in `C`. -/
lemma rank_compDynkinType_eq_card (C : Component b) :
    (compDynkinType b C).rank = Fintype.card (compSupport b C) := by
  rw [← Fintype.card_fin (compDynkinType b C).rank]
  exact Fintype.card_congr (compEquiv b C)

/-- The simple roots of an irreducible component are linearly independent. -/
lemma linearIndependent_compSupport
    {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} (b : P.Base)
    (C : Component b) :
    LinearIndependent ℤ (fun i : compSupport b C => P.root i.1.1) :=
  b.linearIndepOn_root.comp (fun i : compSupport b C => (⟨i.1.1, i.1.2⟩ : (b.support : Set ι)))
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg Subtype.val h))

/-- The rank of an irreducible component of a root datum is at most the rank of `X`. -/
lemma rank_compDynkinType_le_finrank [Module.Finite ℤ X] (C : Component b) :
    (compDynkinType b C).rank ≤ Module.finrank ℤ X := by
  rw [rank_compDynkinType_eq_card]
  exact (linearIndependent_compSupport b C).fintype_card_le_finrank

end RootDatumRank

section SimpleFactor

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- The type of a simple factor of a connected reductive group `H` with maximal torus `T` is the
canonical type of an irreducible component of the Dynkin diagram of `b`. -/
lemma exists_simpleFactorType_eq_compDynkinType (b : (reductiveRootDatum I hred hT).Base)
    (C : GroupRootComponent I hred hT) :
    haveI := finite_rootSet_subtype I hT
    ∃ D : Component b, simpleFactorType I hred hT b C = compDynkinType b D := by
  obtain ⟨α, hα, rfl⟩ := rootCompOf_surjective C
  exact ⟨_, simpleFactorType_rootCompOf I hred hT b hα⟩

/-- The type of each simple factor of `H` has rank at most `rank X(T) = dim T`. -/
theorem simpleFactorType_rank_le_finrank_charLattice (b : (reductiveRootDatum I hred hT).Base)
    (C : GroupRootComponent I hred hT) :
    (simpleFactorType I hred hT b C).rank ≤ Module.finrank ℤ (CharLattice k I) := by
  have := finite_rootSet_subtype I hT
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨D, hD⟩ := exists_simpleFactorType_eq_compDynkinType I hred hT b C
  rw [hD]
  exact rank_compDynkinType_le_finrank b D

end SimpleFactor

section SubgroupSimpleFactor

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]

/-- **G2 (rank of simple factors of a subgroup).** Let `G = Spec B` be connected with maximal torus
`T_G = Spec (B ⧸ I_G)`, and `H = Spec (B ⧸ J)` a connected reductive closed subgroup with maximal
torus `T_H = Spec ((B ⧸ J) ⧸ I_H)`. Then every simple factor of `H` has type of rank at most
`rank Y(T_G)`. -/
theorem simpleFactorType_rank_le_of_subgroup {I_G : Ideal B} [I_G.IsHopfIdeal k]
    (hTG : IsMaxTorusIdeal k B I_G) (J : Ideal B) [J.IsHopfIdeal k] [IsDomain (B ⧸ J)]
    [Algebra.FiniteType k (B ⧸ J)] (I_H : Ideal (B ⧸ J)) [I_H.IsHopfIdeal k]
    [IsDomain ((B ⧸ J) ⧸ I_H)] (hredH : IsReductive k (Spec[k] (B ⧸ J)))
    (hTH : IsMaxTorusIdeal k (B ⧸ J) I_H) (b : (reductiveRootDatum I_H hredH hTH).Base)
    (C : GroupRootComponent I_H hredH hTH) :
    (simpleFactorType I_H hredH hTH b C).rank ≤ Module.finrank ℤ (CocharLattice k I_G) := by
  refine (simpleFactorType_rank_le_finrank_charLattice I_H hredH hTH b C).trans ?_
  rw [finrank_charLattice_eq_algDim I_H hTH.isTorus,
    finrank_cocharLattice_eq_algDim I_G hTG.isTorus]
  exact algDim_le_of_isTorusIdeal hTG J hTH.toIsTorusIdeal

end SubgroupSimpleFactor

end GroupScheme
end AlgebraicGeometry
