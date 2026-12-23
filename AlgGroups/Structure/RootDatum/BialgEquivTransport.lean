/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Tori.TorusIndependence

/-!
# Transport of structure along a bialgebra isomorphism between different rings

Let `e : A ≃ₐc[k] B` be an isomorphism of Hopf algebras, so `G = Spec A ≅ G' = Spec B`, and let
`I ⊆ A`, `I' ⊆ B` be Hopf ideals with `a ∈ I ↔ e a ∈ I'` (for instance `I' = I.map e`), so that
`e` carries `T = Spec (A ⧸ I)` onto `T' = Spec (B ⧸ I')`. This file generalises the
transport for automorphisms in `TorusIndependence` to this setting:

* `quotEquivOfIff`, `charLatticeEquivOfIff`: `A ⧸ I ≃ B ⧸ I'` and `ψ : X(T) ≃ X(T')`;
* `charLatticeEquivOfIff_image_rootSet`: `ψ` carries the roots of `(G, T)` onto those of `(G', T')`;
* `isMaxTorusIdeal_of_iff`, `isReductive_iff_of_bialgEquiv`: maximal tori and reductivity;
* `weylGroupEquivOfIff`: `W(G, T) ≃ W(G', T')`, compatible with `ψ`;
* `weylRootDatum_coroot_charLatticeEquivOfIff`: `(ψ α)^∨ = α^∨ ∘ ψ⁻¹`;
* `rootPairingEquivOfIff`: the root data of `(G, T)` and `(G', T')` are isomorphic;
* `isOfDynkinType_of_iff`, `isSimplyConnected_of_iff` (the converses are the same statements for
  `e.symm`).

The `IsConnectedReductiveOfType` / `IsSimplyConnectedOfType` corollaries are in
`CompleteReducibility.BialgEquivTransportCR`.

* `isOfDynkinType_of_isMaxTorus`, `isSimplyConnected_of_isMaxTorus`: these do not depend on the maximal torus.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Quotient

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
variable (e : A ≃ₐc[k] B) (I : Ideal A) (I' : Ideal B) [I.IsHopfIdeal k] [I'.IsHopfIdeal k]
  (hII' : ∀ a, a ∈ I ↔ e a ∈ I')

omit [IsAlgClosed k] in
include hII' in
/-- The bialgebra isomorphism `A ⧸ I ≃ B ⧸ I'` induced by `e`. -/
noncomputable def quotEquivOfIff : (A ⧸ I) ≃ₐc[k] (B ⧸ I') :=
  let f : (A ⧸ I) →ₐc[k] (B ⧸ I') :=
    quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp e.toBialgHom)
      (fun a ha => by
        change Ideal.Quotient.mk I' (e a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]; exact (hII' a).1 ha)
  BialgEquiv.ofBijective f (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk I' (e a) = 0 at hz
      rw [Ideal.Quotient.eq_zero_iff_mem] at hz
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact (hII' a).2 hz
    · intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, rfl⟩ := e.surjective b
      exact ⟨Ideal.Quotient.mk I a, rfl⟩)

omit [IsAlgClosed k] in
lemma quotEquivOfIff_mk (a : A) :
    quotEquivOfIff e I I' hII' (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I' (e a) := rfl

omit [IsAlgClosed k] in
/-- The induced isomorphism `ψ : X(T) ≃ X(T')` of character lattices. -/
noncomputable def charLatticeEquivOfIff : CharLattice k I ≃+ CharLattice k I' :=
  (groupLikeMulEquiv (quotEquivOfIff e I I' hII')).toAdditive

omit [IsAlgClosed k] in
lemma charLatticeEquivOfIff_val (x : CharLattice k I) :
    (Additive.toMul (charLatticeEquivOfIff e I I' hII' x)).val =
      quotEquivOfIff e I I' hII' (Additive.toMul x).val := rfl

variable (hT : IsTorus k (Spec[k] (A ⧸ I)))
  (hT' : IsTorus k (Spec[k] (B ⧸ I')))

/-- `torusChar` is equivariant for `e` and `ψ`. -/
lemma torusChar_bialgEquiv_eq_mapDomain (a : A) :
    torusChar I' hT' (e a) = AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k
      (charLatticeEquivOfIff e I I' hII').toAddMonoidHom (torusChar I hT a) := by
  have key : ((torusCharEquiv I' hT').toBialgHom.toAlgHom).comp
        (quotEquivOfIff e I I' hII').toBialgHom.toAlgHom =
      (AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k
        (charLatticeEquivOfIff e I I' hII').toAddMonoidHom).comp
        (torusCharEquiv I hT).toBialgHom.toAlgHom := by
    apply algHom_ext_groupLike (M := CharLattice k I) (torusCharEquiv I hT)
    intro x
    change torusCharEquiv I' hT' ((groupLikeMulEquiv (quotEquivOfIff e I I' hII') x).val) =
      AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k
        (charLatticeEquivOfIff e I I' hII').toAddMonoidHom
        (torusCharEquiv I hT x.val)
    rw [torusCharEquiv_groupLike, torusCharEquiv_groupLike,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  exact AlgHom.congr_fun key (Ideal.Quotient.mk I a)

set_option maxHeartbeats 1000000 in
-- The proof is long and does not elaborate within the default limit.
/-- Weight projections are intertwined by `e`. -/
lemma torusWeightProj_map_bialgEquiv (α : CharLattice k I) (D : PointDerivation k B) :
    torusWeightProj I hT α (PointDerivation.map e.toBialgHom D) =
      PointDerivation.map e.toBialgHom
        (torusWeightProj I' hT' (charLatticeEquivOfIff e I I' hII' α) D) := by
  refine PointDerivation.ext fun a => ?_
  have h2 := map_diagConjCoeff_comp (M := CharLattice k I') e.toBialgHom (torusChar I' hT')
    (charLatticeEquivOfIff e I I' hII' α) a
  have h3 := diagConjCoeff_mapDomain_of_injective (M := CharLattice k I) (N := CharLattice k I')
    (torusChar I hT) (charLatticeEquivOfIff e I I' hII').toAddMonoidHom
    (charLatticeEquivOfIff e I I' hII').injective
    ((torusChar I' hT').comp e.toBialgHom)
    (fun b => torusChar_bialgEquiv_eq_mapDomain e I I' hII' hT hT' b) α a
  have h4 : e (diagConjCoeff (M := CharLattice k I) (torusChar I hT) α a) =
      diagConjCoeff (M := CharLattice k I') (torusChar I' hT')
        (charLatticeEquivOfIff e I I' hII' α) (e a) := by
    rw [← h3]; exact h2
  rw [torusWeightProj_apply, PointDerivation.map_apply, PointDerivation.map_apply,
    torusWeightProj_apply]
  exact congrArg D h4

omit [IsAlgClosed k] in
lemma pointDerivation_map_symm_map (D : PointDerivation k A) :
    PointDerivation.map e.toBialgHom (PointDerivation.map e.symm.toBialgHom D) = D :=
  PointDerivation.ext fun a => by
    rw [PointDerivation.map_apply, PointDerivation.map_apply]
    exact congrArg D (e.symm_apply_apply a)

omit [IsAlgClosed k] in
lemma pointDerivation_map_map_symm (D : PointDerivation k B) :
    PointDerivation.map e.symm.toBialgHom (PointDerivation.map e.toBialgHom D) = D :=
  PointDerivation.ext fun b => by
    rw [PointDerivation.map_apply, PointDerivation.map_apply]
    exact congrArg D (e.apply_symm_apply b)

/-- Roots correspond under `charLatticeEquivOfIff`. -/
lemma mem_rootSet_iff_charLatticeEquivOfIff (α : CharLattice k I) :
    charLatticeEquivOfIff e I I' hII' α ∈ rootSet I' hT' ↔ α ∈ rootSet I hT := by
  set ψ := charLatticeEquivOfIff e I I' hII' with hψ
  have h0 : ψ α ≠ 0 ↔ α ≠ 0 := by
    rw [ne_eq, ne_eq, map_eq_zero_iff _ ψ.injective]
  rw [mem_rootSet_iff, mem_rootSet_iff, h0]
  refine and_congr_right fun _ => ?_
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨D, hD, hD0⟩
    refine ⟨PointDerivation.map e.toBialgHom D, ?_, ?_⟩
    · rw [mem_pdWeightSpace_iff] at hD ⊢
      rw [torusWeightProj_map_bialgEquiv e I I' hII' hT hT', hD]
    · intro h
      apply hD0
      rw [← pointDerivation_map_map_symm e D, h, map_zero]
  · rintro ⟨D, hD, hD0⟩
    set D' := PointDerivation.map e.symm.toBialgHom D with hD'
    refine ⟨D', ?_, ?_⟩
    · rw [mem_pdWeightSpace_iff] at hD ⊢
      have h := torusWeightProj_map_bialgEquiv e I I' hII' hT hT' α D'
      rw [hD', pointDerivation_map_symm_map, hD] at h
      have h' := congrArg (PointDerivation.map e.symm.toBialgHom) h
      rw [pointDerivation_map_map_symm] at h'
      rw [hD']; exact h'.symm
    · intro h
      apply hD0
      rw [← pointDerivation_map_symm_map e D, ← hD', h, map_zero]

/-- **The root set is transported by `e`.** -/
theorem charLatticeEquivOfIff_image_rootSet :
    charLatticeEquivOfIff e I I' hII' '' rootSet I hT = rootSet I' hT' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_rootSet_iff_charLatticeEquivOfIff e I I' hII' hT hT' x).2 hx
  · intro hy
    refine ⟨(charLatticeEquivOfIff e I I' hII').symm y, ?_, by simp⟩
    rw [← mem_rootSet_iff_charLatticeEquivOfIff e I I' hII' hT hT']
    simpa using hy

end Quotient

section Points

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
variable (e : A ≃ₐc[k] B)

omit [IsAlgClosed k] in
/-- The isomorphism `G(k) ≃ G'(k)`, `g ↦ g ∘ e⁻¹`. -/
noncomputable def pointsEquivOfBialgEquiv : WithConv (A →ₐ[k] k) ≃* WithConv (B →ₐ[k] k) :=
  { kPointsPullHom (k := k) e.symm.toBialgHom with
    invFun := kPointsPullHom (k := k) e.toBialgHom
    left_inv := fun g => by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change g.ofConv (e.symm (e a)) = g.ofConv a
      rw [e.symm_apply_apply]
    right_inv := fun g => by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
      change g.ofConv (e (e.symm b)) = g.ofConv b
      rw [e.apply_symm_apply] }

omit [IsAlgClosed k] in
lemma pointsEquivOfBialgEquiv_apply (g : WithConv (A →ₐ[k] k)) (b : B) :
    (pointsEquivOfBialgEquiv e g).ofConv b = g.ofConv (e.symm b) := rfl

omit [IsAlgClosed k] in
lemma pointsEquivOfBialgEquiv_apply_apply (g : WithConv (A →ₐ[k] k)) (a : A) :
    (pointsEquivOfBialgEquiv e g).ofConv (e a) = g.ofConv a := by
  rw [pointsEquivOfBialgEquiv_apply, e.symm_apply_apply]

variable (I : Ideal A) (I' : Ideal B) (hII' : ∀ a, a ∈ I ↔ e a ∈ I')

omit [IsAlgClosed k] in
include hII' in
lemma killsIdeal_pointsEquivOfBialgEquiv_iff (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k B I' (pointsEquivOfBialgEquiv e g) ↔ KillsIdeal k A I g := by
  constructor
  · intro h a ha
    rw [← pointsEquivOfBialgEquiv_apply_apply e g a]
    exact h _ ((hII' a).1 ha)
  · intro h b hb
    rw [pointsEquivOfBialgEquiv_apply]
    refine h _ ((hII' _).2 ?_)
    rwa [e.apply_symm_apply]

variable [Algebra.FiniteType k A] [Algebra.FiniteType k B]

omit [Algebra.FiniteType k A] in
/-- Conjugation is compatible with `e`. -/
lemma conjAlgEquiv_bialgEquiv [_root_.IsReduced B] (g : WithConv (A →ₐ[k] k)) (a : A) :
    e (conjAlgEquiv g a) = conjAlgEquiv (pointsEquivOfBialgEquiv e g) (e a) := by
  rw [← sub_eq_zero]
  refine IsNilpotent.eq_zero (isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  set P := pointsEquivOfBialgEquiv e
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (P.symm (WithConv.toConv φ)) g) a
  have h2 := AlgHom.congr_fun (comp_conjAlgEquiv (WithConv.toConv φ) (P g)) (e a)
  change (P.symm (WithConv.toConv φ)).ofConv (conjAlgEquiv g a) =
    (g * P.symm (WithConv.toConv φ) * g⁻¹).ofConv a at h1
  change φ (conjAlgEquiv (P g) (e a)) = (P g * WithConv.toConv φ * (P g)⁻¹).ofConv (e a) at h2
  have h3 : (P.symm (WithConv.toConv φ)).ofConv (conjAlgEquiv g a) = φ (e (conjAlgEquiv g a)) :=
    rfl
  rw [h2, ← h3, h1]
  have h4 : P g * WithConv.toConv φ * (P g)⁻¹ = P (g * P.symm (WithConv.toConv φ) * g⁻¹) := by
    rw [map_mul, map_mul, map_inv, P.apply_symm_apply]
  rw [h4, pointsEquivOfBialgEquiv_apply_apply]

variable [_root_.IsReduced (A ⧸ I)] [_root_.IsReduced (B ⧸ I')]

include hII' in
lemma mem_normaliserPoints_pointsEquiv_iff (g : WithConv (A →ₐ[k] k)) :
    pointsEquivOfBialgEquiv e g ∈ normaliserPoints k I' ↔ g ∈ normaliserPoints k I := by
  set P := pointsEquivOfBialgEquiv e
  rw [mem_normaliserPoints_iff, mem_normaliserPoints_iff]
  have hk := killsIdeal_pointsEquivOfBialgEquiv_iff e I I' hII'
  constructor
  · intro h x hx
    have := h (P x) ((hk x).2 hx)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hk, hk] at this
    exact this
  · intro h y hy
    obtain ⟨x, rfl⟩ := P.surjective y
    rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hk, hk]
    exact h x ((hk x).1 hy)

include hII' in
lemma mem_centraliserPoints_pointsEquiv_iff (g : WithConv (A →ₐ[k] k)) :
    pointsEquivOfBialgEquiv e g ∈ centraliserPoints k I' ↔ g ∈ centraliserPoints k I := by
  set P := pointsEquivOfBialgEquiv e
  rw [mem_centraliserPoints_iff, mem_centraliserPoints_iff]
  have hk := killsIdeal_pointsEquivOfBialgEquiv_iff e I I' hII'
  constructor
  · intro h x hx
    have := h (P x) ((hk x).2 hx)
    rw [← map_inv, ← map_mul, ← map_mul] at this
    exact P.injective this
  · intro h y hy
    obtain ⟨x, rfl⟩ := P.surjective y
    rw [← map_inv, ← map_mul, ← map_mul, h x ((hk x).1 hy)]

/-- `N_G(T)(k) ≃ N_{G'}(T')(k)`. -/
noncomputable def normaliserPointsEquivOfIff :
    normaliserPoints k I ≃* normaliserPoints k I' where
  toFun n := ⟨pointsEquivOfBialgEquiv e n.1,
    (mem_normaliserPoints_pointsEquiv_iff e I I' hII' n.1).2 n.2⟩
  invFun n := ⟨(pointsEquivOfBialgEquiv e).symm n.1, by
    rw [← mem_normaliserPoints_pointsEquiv_iff e I I' hII', MulEquiv.apply_symm_apply]
    exact n.2⟩
  left_inv n := Subtype.ext ((pointsEquivOfBialgEquiv e).symm_apply_apply n.1)
  right_inv n := Subtype.ext ((pointsEquivOfBialgEquiv e).apply_symm_apply n.1)
  map_mul' m n := Subtype.ext (map_mul (pointsEquivOfBialgEquiv e) m.1 n.1)

/-- **The Weyl groups `W(G, T) ≃ W(G', T')`.** -/
noncomputable def weylGroupEquivOfIff : WeylGroup k I ≃* WeylGroup k I' :=
  QuotientGroup.congr _ _ (normaliserPointsEquivOfIff e I I' hII') (by
    ext ⟨x, hx⟩
    rw [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨⟨y, hy⟩, hyC, hyx⟩
      rw [Subgroup.mem_subgroupOf] at hyC
      have : x = pointsEquivOfBialgEquiv e y := (congrArg Subtype.val hyx).symm
      change x ∈ centraliserPoints k I'
      rw [this, mem_centraliserPoints_pointsEquiv_iff e I I' hII']
      exact hyC
    · intro hxC
      refine ⟨(normaliserPointsEquivOfIff e I I' hII').symm ⟨x, hx⟩, ?_,
        MulEquiv.apply_symm_apply _ _⟩
      rw [Subgroup.mem_subgroupOf]
      change (pointsEquivOfBialgEquiv e).symm x ∈ centraliserPoints k I
      rw [← mem_centraliserPoints_pointsEquiv_iff e I I' hII', MulEquiv.apply_symm_apply]
      exact hxC)

lemma weylGroupEquivOfIff_mk (n : normaliserPoints k I) :
    weylGroupEquivOfIff e I I' hII' (QuotientGroup.mk n) =
      QuotientGroup.mk (normaliserPointsEquivOfIff e I I' hII' n) := rfl

variable [_root_.IsReduced A] [_root_.IsReduced B] [I.IsHopfIdeal k] [I'.IsHopfIdeal k]

/-- `ψ` is equivariant for the Weyl group isomorphism. -/
lemma charLatticeEquivOfIff_smul (w : WeylGroup k I) (x : CharLattice k I) :
    charLatticeEquivOfIff e I I' hII' (w • x) =
      weylGroupEquivOfIff e I I' hII' w • charLatticeEquivOfIff e I I' hII' x := by
  induction w using QuotientGroup.induction_on with | _ n => ?_
  rw [weylGroupEquivOfIff_mk]
  apply Additive.toMul.injective
  apply GroupLike.val_injective
  change quotEquivOfIff e I I' hII' (quotConj I n⁻¹ (Additive.toMul x).val) =
    quotConj I' (normaliserPointsEquivOfIff e I I' hII' n)⁻¹
      (quotEquivOfIff e I I' hII' (Additive.toMul x).val)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul x).val
  rw [← ha, quotConj_mk, quotEquivOfIff_mk, quotEquivOfIff_mk, quotConj_mk, ← map_inv]
  exact congrArg _ (conjAlgEquiv_bialgEquiv e n⁻¹.1 a)

end Points

section Ideals

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

omit [IsAlgClosed k] in
lemma mem_map_bialgEquiv_iff (e : A ≃ₐc[k] B) (J : Ideal A) (b : B) :
    b ∈ J.map (e : A →+* B) ↔ e.symm b ∈ J := by
  constructor
  · intro hb
    refine Submodule.span_induction (p := fun x _ => e.symm x ∈ J) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨a, ha, rfl⟩
      change e.symm (e a) ∈ J
      rwa [e.symm_apply_apply]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]; exact J.add_mem hx hy
    · intro r x _ hx
      rw [smul_eq_mul, map_mul]; exact J.mul_mem_left _ hx
  · intro hb
    have := Ideal.mem_map_of_mem (e : A →+* B) hb
    change e (e.symm b) ∈ _ at this
    rwa [e.apply_symm_apply] at this

omit [IsAlgClosed k] in
lemma mem_map_bialgEquiv_iff' (e : A ≃ₐc[k] B) (J : Ideal A) (a : A) :
    a ∈ J ↔ e a ∈ J.map (e : A →+* B) := by
  rw [mem_map_bialgEquiv_iff, e.symm_apply_apply]

omit [IsAlgClosed k] in
/-- The image of a Hopf ideal under a bialgebra isomorphism is a Hopf ideal. -/
lemma isHopfIdeal_map_bialgEquiv (e : A ≃ₐc[k] B) (J : Ideal A) [J.IsHopfIdeal k] :
    (J.map (e : A →+* B)).IsHopfIdeal k := by
  let φ : B →ₐc[k] (A ⧸ J) := (Bialgebra.Quotient.mkBialgHom (R := k) J).comp e.symm.toBialgHom
  have hker : RingHom.ker φ.toAlgHom.toRingHom = J.map (e : A →+* B) := by
    ext b
    rw [mem_map_bialgEquiv_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  exact hker ▸ isHopfIdeal_ker_bialgHom φ

end Ideals

section Tori

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
variable (e : A ≃ₐc[k] B) (I : Ideal A) (I' : Ideal B) [I.IsHopfIdeal k] [I'.IsHopfIdeal k]
  (hII' : ∀ a, a ∈ I ↔ e a ∈ I')

omit [IsAlgClosed k] in
include hII' in
lemma isDomain_quotient_of_iff [IsDomain (A ⧸ I)] : IsDomain (B ⧸ I') :=
  Function.Injective.isDomain (quotEquivOfIff e I I' hII').symm.toAlgEquiv.toRingEquiv.toRingHom
    (quotEquivOfIff e I I' hII').symm.toAlgEquiv.injective

include hII' in
lemma isTorusIdeal_of_iff (hT : IsTorusIdeal k A I) : IsTorusIdeal k B I' := by
  have := hT.isDomain
  exact ⟨inferInstance, isDomain_quotient_of_iff e I I' hII',
    isTorus_of_bialgEquiv (quotEquivOfIff e I I' hII').symm hT.isTorus⟩

include hII' in
/-- **Maximal tori are transported by `e`.** -/
lemma isMaxTorusIdeal_of_iff (hT : IsMaxTorusIdeal k A I) : IsMaxTorusIdeal k B I' := by
  refine ⟨isTorusIdeal_of_iff e I I' hII' hT.toIsTorusIdeal, fun J' hJ' hle => ?_⟩
  have := hJ'.isHopfIdeal
  set J := J'.map (e.symm : B →+* A) with hJ
  have := isHopfIdeal_map_bialgEquiv e.symm J'
  have hJJ' : ∀ a, a ∈ J ↔ e a ∈ J' := fun a => by
    rw [hJ, mem_map_bialgEquiv_iff]; exact Iff.rfl
  have hJT : IsTorusIdeal k A J :=
    isTorusIdeal_of_iff e.symm J' J (mem_map_bialgEquiv_iff' e.symm J') hJ'
  have hleA : J ≤ I := fun a ha => (hII' a).2 (hle ((hJJ' a).1 ha))
  have hJI := hT.eq_of_le J hJT hleA
  ext b
  rw [← e.apply_symm_apply b, ← hJJ', hJI, hII']

end Tori

/-- **Reductivity is invariant under bialgebra isomorphism.** -/
theorem isReductive_iff_of_bialgEquiv {A B : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [_root_.IsReduced A] [_root_.IsReduced B] (e : A ≃ₐc[k] B) :
    IsReductive k (Spec[k] A) ↔ IsReductive k (Spec[k] B) :=
  ⟨isReductive_of_bialgEquiv e.symm, isReductive_of_bialgEquiv e⟩

section Coroots

/-- Two reflections `x ↦ x - a x • α`, `x ↦ x - b x • α` with the same root `α ≠ 0` in a finite
group acting on a torsion-free lattice have the same coroot. -/
lemma coroot_eq_of_reflections {W X : Type*} [Group W] [Finite W] [AddCommGroup X]
    [DistribMulAction W X] (hX : ∀ (n : ℤ) (x : X), n • x = 0 → n = 0 ∨ x = 0)
    {α : X} (hα : α ≠ 0) {a b : X →+ ℤ} (ha : a α = 2) (hb : b α = 2) {w w' : W}
    (hw : ∀ x, w • x = x - a x • α) (hw' : ∀ x, w' • x = x - b x • α) : a = b := by
  have hz : ∀ (g : W) (n : ℤ) (y : X), g • (n • y) = n • (g • y) := fun g n y =>
    map_zsmul (DistribSMul.toAddMonoidHom X g) n y
  have h1 : ∀ x, (w * w') • x = x + (b x - a x) • α := by
    intro x
    rw [mul_smul, hw', hw, map_sub, map_zsmul, ha, smul_eq_mul]
    module
  have hα1 : (w * w') • α = α := by rw [h1, ha, hb, sub_self, zero_smul, add_zero]
  have hαm : ∀ m : ℕ, (w * w') ^ m • α = α := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, hα1, ih]
  have h2 : ∀ (m : ℕ) x, (w * w') ^ m • x = x + ((m : ℤ) * (b x - a x)) • α := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ, mul_smul, h1, smul_add, ih, hz, hαm, Nat.cast_succ, add_mul, one_mul,
        add_smul, add_assoc]
  ext x
  have hN := h2 (orderOf (w * w')) x
  rw [pow_orderOf_eq_one, one_smul, left_eq_add] at hN
  rcases hX _ _ hN with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd (Nat.cast_eq_zero.mp h) (orderOf_pos (w * w')).ne'
    · exact (sub_eq_zero.mp h).symm
  · exact absurd h hα

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k A] [Algebra.FiniteType k B] [IsDomain A] [IsDomain B]
variable (e : A ≃ₐc[k] B) (I : Ideal A) (I' : Ideal B) [I.IsHopfIdeal k] [I'.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] [IsDomain (B ⧸ I')] (hII' : ∀ a, a ∈ I ↔ e a ∈ I')
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  (hred' : IsReductive k (Spec[k] B)) (hT' : IsMaxTorusIdeal k B I')

/-- **Coroots are transported by `e`**: `(ψ α)^∨ = α^∨ ∘ ψ⁻¹`. -/
theorem weylRootDatum_coroot_charLatticeEquivOfIff {α : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) (y : CharLattice k I') :
    (weylRootDatum I' hred' hT').coroot (charLatticeEquivOfIff e I I' hII' α) y =
      (weylRootDatum I hred hT).coroot α ((charLatticeEquivOfIff e I I' hII').symm y) := by
  set ψ := charLatticeEquivOfIff e I I' hII' with hψ
  set D := weylRootDatum I hred hT
  set D' := weylRootDatum I' hred' hT'
  have hα' : ψ α ∈ rootSet I' hT'.isTorus :=
    (mem_rootSet_iff_charLatticeEquivOfIff e I I' hII' hT.isTorus hT'.isTorus α).2 hα
  obtain ⟨hc2, hcs⟩ := weylRootDatum_s_smul I hred hT hα
  obtain ⟨hc2', hcs'⟩ := weylRootDatum_s_smul I' hred' hT' hα'
  have : Finite (WeylGroup k I') := finite_weylGroup I' hT'.isTorus
  have : Module.Free ℤ (CharLattice k I') := free_charLattice I' hT'.isTorus
  have hne : ψ α ≠ 0 := fun h => (D'.zero_notMem) (h ▸ hα')
  have key := coroot_eq_of_reflections (W := WeylGroup k I') (X := CharLattice k I')
    (fun n x h => smul_eq_zero.mp h) hne
    (a := (D.coroot α).comp ψ.symm.toAddMonoidHom) (b := D'.coroot (ψ α))
    (by simpa using hc2) hc2' (w := weylGroupEquivOfIff e I I' hII' (D.s α))
    (w' := D'.s (ψ α)) (fun y => by
      have h := charLatticeEquivOfIff_smul e I I' hII' (D.s α) (ψ.symm y)
      rw [← hψ, AddEquiv.apply_symm_apply] at h
      rw [← h, hcs, map_sub, map_zsmul, AddEquiv.apply_symm_apply]
      rfl) hcs'
  exact (DFunLike.congr_fun key y).symm

/-- The map `Y(T') → Y(T)`, `y ↦ y ∘ ψ`. -/
noncomputable def cocharLatticeMapOfIff : CocharLattice k I' →ₗ[ℤ] CocharLattice k I where
  toFun y := y.comp (charLatticeEquivOfIff e I I' hII').toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B] [IsDomain A] [IsDomain B]
  [IsDomain (A ⧸ I)] [IsDomain (B ⧸ I')] in
lemma cocharLatticeMapOfIff_bijective : Function.Bijective (cocharLatticeMapOfIff e I I' hII') := by
  set ψ := charLatticeEquivOfIff e I I' hII'
  constructor
  · intro y z h
    ext x
    have := DFunLike.congr_fun h (ψ.symm x)
    change y (ψ (ψ.symm x)) = z (ψ (ψ.symm x)) at this
    rwa [show ψ (ψ.symm x) = x from ψ.apply_symm_apply x] at this
  · intro y
    refine ⟨y.comp ψ.symm.toAddMonoidHom, ?_⟩
    ext x
    change y (ψ.symm (ψ x)) = y x
    rw [show ψ.symm (ψ x) = x from ψ.symm_apply_apply x]

/-- The roots of `(G, T)` and `(G', T')` correspond under `ψ`. -/
noncomputable def rootSetEquivOfIff : rootSet I hT.isTorus ≃ rootSet I' hT'.isTorus :=
  (charLatticeEquivOfIff e I I' hII').toEquiv.subtypeEquiv fun α =>
    (mem_rootSet_iff_charLatticeEquivOfIff e I I' hII' hT.isTorus hT'.isTorus α).symm

/-- **The root data of `(G, T)` and `(G', T')` are isomorphic.** -/
noncomputable def rootPairingEquivOfIff :
    RootPairing.Equiv (reductiveRootDatum I hred hT)
      (reductiveRootDatum I' hred' hT') where
  weightMap := (charLatticeEquivOfIff e I I' hII').toIntLinearEquiv.toLinearMap
  coweightMap := cocharLatticeMapOfIff e I I' hII'
  indexEquiv := rootSetEquivOfIff e I I' hII' hT hT'
  weight_coweight_transpose := by ext y x; rfl
  root_weightMap := by ext α; rfl
  coroot_coweightMap := by
    funext β
    refine AddMonoidHom.ext fun (x : CharLattice k I) => ?_
    change (weylRootDatum I' hred' hT').coroot β.1 (charLatticeEquivOfIff e I I' hII' x) =
      (weylRootDatum I hred hT).coroot ((charLatticeEquivOfIff e I I' hII').symm β.1) x
    have hβ : (charLatticeEquivOfIff e I I' hII').symm β.1 ∈ rootSet I hT.isTorus := by
      rw [← mem_rootSet_iff_charLatticeEquivOfIff e I I' hII' hT.isTorus hT'.isTorus,
        AddEquiv.apply_symm_apply]
      exact β.2
    have := weylRootDatum_coroot_charLatticeEquivOfIff e I I' hII' hred hT hred' hT' hβ
      (charLatticeEquivOfIff e I I' hII' x)
    rwa [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply] at this
  bijective_weightMap := (charLatticeEquivOfIff e I I' hII').bijective
  bijective_coweightMap := cocharLatticeMapOfIff_bijective e I I' hII'

include hII' in
/-- **Dynkin type is transported by `e`.** -/
theorem isOfDynkinType_of_iff {t : SimpleDynkinType} (h : IsOfDynkinType I hred hT t) :
    IsOfDynkinType I' hred' hT' t := by
  classical
  obtain ⟨b, f, hb⟩ := h
  let E := rootPairingEquivOfIff e I I' hII' hred hT hred' hT'
  refine ⟨b.map E, f.trans (b.supportMapEquiv E), ?_⟩
  rw [RootPairing.Base.map_equiv_cartanMatrix, Matrix.reindex_apply, Matrix.submatrix_submatrix,
    ← hb]
  congr 1 <;> ext i <;> simp

include hII' in
/-- **Simple connectedness is transported by `e`.** -/
theorem isSimplyConnected_of_iff (h : IsSimplyConnected I hred hT) :
    IsSimplyConnected I' hred' hT' := by
  let E := rootPairingEquivOfIff e I I' hII' hred hT hred' hT'
  set L := cocharLatticeMapOfIff e I I' hII'
  have hmap : Submodule.map L (Submodule.span ℤ
      (Set.range (reductiveRootDatum I' hred' hT').coroot)) = ⊤ := by
    rw [Submodule.map_span, ← h]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨β, rfl⟩, rfl⟩
      exact ⟨E.indexEquiv.symm β, (RootPairing.Hom.coroot_coweightMap_apply _ _ β E.toHom).symm⟩
    · rintro ⟨α, rfl⟩
      refine ⟨_, ⟨E.indexEquiv α, rfl⟩, ?_⟩
      have := RootPairing.Hom.coroot_coweightMap_apply _ _ (E.indexEquiv α) E.toHom
      rw [Equiv.symm_apply_apply] at this
      exact this
  unfold IsSimplyConnected
  rw [eq_top_iff]
  intro y _
  have hy : L y ∈ Submodule.map L (Submodule.span ℤ
      (Set.range (reductiveRootDatum I' hred' hT').coroot)) := by
    rw [hmap]; trivial
  obtain ⟨z, hz, hzy⟩ := hy
  rwa [(cocharLatticeMapOfIff_bijective e I I' hII').1 hzy] at hz

end Coroots

/-! ### Weight projections under a homomorphism -/

section WeightProj

open PointDerivation

variable {B B' : Type u} [CommRing B] [HopfAlgebra k B] [CommRing B'] [HopfAlgebra k B']
variable (f : B →ₐc[k] B') (I : Ideal B) [I.IsHopfIdeal k] (I' : Ideal B') [I'.IsHopfIdeal k]
  (hle : I ≤ I'.comap f)

omit [IsAlgClosed k] in
/-- `res : X(T) → X(T̃)` is injective if `π(T̃) = T`. -/
lemma charLatticeRes_injective (hI : I'.comap f = I) :
    Function.Injective (charLatticeRes f I I' hle) := by
  intro x y hxy
  apply Additive.toMul.injective
  apply GroupLike.val_injective
  have h : quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp f)
        (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)) (Additive.toMul x).val =
      quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp f)
        (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)) (Additive.toMul y).val :=
    congrArg (fun z : CharLattice k I' => (Additive.toMul z).val) hxy
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul x).val
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (Additive.toMul y).val
  rw [← ha, ← hb] at h ⊢
  have h' : Ideal.Quotient.mk I' (f a) = Ideal.Quotient.mk I' (f b) := h
  rw [Ideal.Quotient.eq, ← map_sub] at h'
  rw [Ideal.Quotient.eq, ← hI]
  exact h'

variable (hT : IsTorus k (Spec[k] (B ⧸ I)))
  (hT' : IsTorus k (Spec[k] (B' ⧸ I')))

/-- `torusChar` is equivariant for `f` and `res`. -/
lemma torusChar_map_eq_mapDomain (a : B) :
    torusChar I' hT' (f a) = AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k
      (charLatticeRes f I I' hle) (torusChar I hT a) := by
  let φ : (B ⧸ I) →ₐc[k] (B' ⧸ I') :=
    quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp f)
      (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
  have key : ((torusCharEquiv I' hT').toBialgHom.toAlgHom).comp φ.toAlgHom =
      (AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k
        (charLatticeRes f I I' hle)).comp (torusCharEquiv I hT).toBialgHom.toAlgHom := by
    apply algHom_ext_groupLike (M := CharLattice k I) (torusCharEquiv I hT)
    intro x
    change torusCharEquiv I' hT' ((groupLikeMap φ x).val) =
      AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k
        (charLatticeRes f I I' hle) (torusCharEquiv I hT x.val)
    rw [torusCharEquiv_groupLike, torusCharEquiv_groupLike,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  exact AlgHom.congr_fun key (Ideal.Quotient.mk I a)

set_option maxHeartbeats 1000000 in
-- The proof is long and does not elaborate within the default limit.
/-- `dπ` intertwines the `res α`-projection on `Lie G̃` with the `α`-projection on `Lie G`, if `res` is injective. -/
lemma torusWeightProj_map_of_injective (hinj : Function.Injective (charLatticeRes f I I' hle)) (α : CharLattice k I) (D : PointDerivation k B') :
    torusWeightProj I hT α (PointDerivation.map f D) =
      PointDerivation.map f (torusWeightProj I' hT' (charLatticeRes f I I' hle α) D) := by
  refine PointDerivation.ext fun a => ?_
  have h2 := map_diagConjCoeff_comp (M := CharLattice k I') f (torusChar I' hT')
    (charLatticeRes f I I' hle α) a
  have h3 := diagConjCoeff_mapDomain_of_injective (M := CharLattice k I) (N := CharLattice k I')
    (torusChar I hT) (charLatticeRes f I I' hle) hinj
    ((torusChar I' hT').comp f)
    (fun b => torusChar_map_eq_mapDomain f I I' hle hT hT' b) α a
  have h4 : f (diagConjCoeff (M := CharLattice k I) (torusChar I hT) α a) =
      diagConjCoeff (M := CharLattice k I') (torusChar I' hT')
        (charLatticeRes f I I' hle α) (f a) := by
    rw [← h3]; exact h2
  rw [torusWeightProj_apply, PointDerivation.map_apply, PointDerivation.map_apply,
    torusWeightProj_apply]
  exact congrArg D h4

/-- `torusWeightProj_map_of_injective` when `π(T̃) = T`. -/
lemma torusWeightProj_map (hI : I'.comap f = I) (α : CharLattice k I) (D : PointDerivation k B') :
    torusWeightProj I hT α (PointDerivation.map f D) =
      PointDerivation.map f (torusWeightProj I' hT' (charLatticeRes f I I' hle α) D) :=
  torusWeightProj_map_of_injective f I I' hle hT hT' (charLatticeRes_injective f I I' hle hI) α D

end WeightProj

/-! ### Independence of the maximal torus -/

section MaxTorus

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {I₀ I : Ideal A} [I₀.IsHopfIdeal k] [IsDomain (A ⧸ I₀)] [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT₀ : IsMaxTorusIdeal k A I₀) (hT : IsMaxTorusIdeal k A I)

/-- **The Dynkin type does not depend on the maximal torus** (`G` connected reductive). -/
theorem isOfDynkinType_of_isMaxTorus {I₀ I : Ideal A} [I₀.IsHopfIdeal k] [IsDomain (A ⧸ I₀)]
    [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k (Spec[k] A)} {hT₀ : IsMaxTorusIdeal k A I₀}
    (hT : IsMaxTorusIdeal k A I) {t : SimpleDynkinType} (h : IsOfDynkinType I₀ hred hT₀ t) :
    IsOfDynkinType I hred hT t := by
  obtain ⟨g, hg⟩ := maximalTori_conjugate I₀ hT₀ I hT
  exact isOfDynkinType_of_iff (conjBialgEquiv g) I₀ I (fun a => by rw [← hg]; rfl)
    hred hT₀ hred hT h

/-- **Simple connectedness does not depend on the maximal torus** (`G` connected reductive). -/
theorem isSimplyConnected_of_isMaxTorus {I₀ I : Ideal A} [I₀.IsHopfIdeal k] [IsDomain (A ⧸ I₀)]
    [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k (Spec[k] A)} {hT₀ : IsMaxTorusIdeal k A I₀}
    (hT : IsMaxTorusIdeal k A I) (h : IsSimplyConnected I₀ hred hT₀) :
    IsSimplyConnected I hred hT := by
  obtain ⟨g, hg⟩ := maximalTori_conjugate I₀ hT₀ I hT
  exact isSimplyConnected_of_iff (conjBialgEquiv g) I₀ I (fun a => by rw [← hg]; rfl)
    hred hT₀ hred hT h

end MaxTorus

end GroupScheme
end AlgebraicGeometry
