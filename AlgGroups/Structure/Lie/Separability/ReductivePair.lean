import AlgGroups.Structure.Lie.Separability.FirstOrderSplitting
import AlgGroups.Structure.Lie.Separability.IdentityComponent
import AlgGroups.Structure.Tori.SolvablePullbacks
import AlgGroups.Structure.Transporter.Cell

/-! # Relative separability descends along reductive pairs

Lemma 5.6. To lift a point of the intersection of K and the reduced
centraliser across a square-zero extension, first lift separately to
each group. Their difference is tangent to G, fixed modulo Lie K.
Use the reductive pair hypothesis to correct the two lifts. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A R : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing R] [Algebra k R] {J : Ideal R}

local notation:max "Pt" T:max => WithConv (A →ₐ[k] T)
local notation:max "π" => convPost k A (Ideal.Quotient.mkₐ k J)
local notation:max "extR" => convPost k A (Algebra.ofId k R)
local notation:max "C" H:max => centraliserPtsIdeal (k := k) H
local notation:max "V" I:max => KillsIdeal k A I
local notation:max "L" I:max => pointDerivationKill (k := k) I

variable (K : Ideal A) [K.IsHopfIdeal k] (H : Subgroup (WithConv (A →ₐ[k] k)))

private theorem kills_inv {x : Pt R} (hx : V K x) : V K (x⁻¹) :=
  fun _ ha => hx _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)

private theorem tangent_kills (hJ : J ^ 2 = ⊥) (D : AugDeriv k A J) :
    V K (D.toConv hJ) ↔ ∀ a ∈ K, D a = 0 := by
  have e (a : A) (ha : a ∈ K) : (D.toConv hJ).ofConv a = (D a).1 := by
    rw [AugDeriv.toConv_apply, show Coalgebra.counit (R := k) a = 0 from killsIdeal_one K a ha,
      map_zero, zero_add]
  exact ⟨fun h a ha => Subtype.ext ((e a ha).symm.trans (h a ha)),
    fun h a ha => (e a ha).trans (congrArg Subtype.val (h a ha))⟩

noncomputable def actAug (g : Pt k) (D : AugDeriv k A J) : AugDeriv k A J where
  toLinearMap := D.toLinearMap.comp (conjAlgEquiv g).toLinearMap
  leibniz a b := by
    change D (conjAlgEquiv g (a*b)) = _
    rw [map_mul, D.map_mul_leibniz, counit_conjAlgEquiv, counit_conjAlgEquiv]
    rfl

theorem actAug_point (hJ : J ^ 2 = ⊥) (g : Pt k) (D : AugDeriv k A J) :
    (actAug g D).toConv hJ = extR g * D.toConv hJ * (extR g)⁻¹ := by
  apply WithConv.ofConv_injective
  rw [← comp_conjAlgEquiv_of_algebra]
  ext a
  change _ = (D.toConv hJ).ofConv (conjAlgEquiv g a)
  rw [AugDeriv.toConv_apply, AugDeriv.toConv_apply, counit_conjAlgEquiv]
  rfl

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced (A ⧸ K)]

private theorem lift_reduced (hJ : J ^ 2 = ⊥)
    (z : Pt (R ⧸ J)) (hz : V K z) :
    ∃ x : Pt R, V K x ∧ π x = z := by
  have : Algebra.Smooth k (A ⧸ K) := smooth_of_reduced_hopfAlgebra
  let f := Ideal.Quotient.liftₐ K z.ofConv hz
  let x := Algebra.FormallySmooth.lift J ⟨2,hJ⟩ f
  refine ⟨toConv (x.comp (Ideal.Quotient.mkₐ k K)), fun a ha => ?_, ?_⟩
  · change x (Ideal.Quotient.mk K a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · apply WithConv.ofConv_injective
    ext a
    rw [convPost_ofConv_apply]
    exact AlgHom.congr_fun (Algebra.FormallySmooth.comp_lift J ⟨2,hJ⟩ f) (Ideal.Quotient.mk K a)

private theorem mod_K_fixed (hn : H ≤ normaliserPoints k K)
    (hJ : J ^ 2 = ⊥) (D : AugDeriv k A J)
    {x y : Pt R} (hx : V K x) (hy : V (C H).radical y)
    (hd : D.toConv hJ = x * y⁻¹) :
    ∀ g ∈ H, ∀ a ∈ K, D (conjAlgEquiv g a) = D a := by
  intro g hg
  have hy' : extR g * y * (extR g)⁻¹ = y :=
    (killsIdeal_centraliserPtsIdeal_iff H y).mp (fun _ ha => hy _ (Ideal.le_radical ha)) g hg
  have hx' : V K (extR g * x * (extR g)⁻¹) := by
    intro a ha
    rw [← comp_conjAlgEquiv_of_algebra]
    exact hx _ (conjAlgEquiv_mem_of_mem_normaliserPoints K (hn hg) ha)
  have h : V K ((actAug g D - D).toConv hJ) := by
    rw [sub_eq_add_neg, AugDeriv.toConv_add, AugDeriv.toConv_neg, actAug_point, hd]
    convert killsIdeal_mul_of_isHopfIdeal K hx' (kills_inv K hx) using 1
    have he : extR g * (x*y⁻¹)*(extR g)⁻¹ = (extR g*x*(extR g)⁻¹) * (extR g*y*(extR g)⁻¹)⁻¹ := by group
    rw [he,hy']
    group
  exact fun a ha => sub_eq_zero.mp ((tangent_kills K hJ _).mp h a ha)

private theorem lift_intersection (hn : H ≤ normaliserPoints k K)
    (hp : IsReductivePairFor K H) (hs : IsSeparablePts (k := k) (A := A) H) (hJ : J ^ 2 = ⊥)
    (z : Pt (R ⧸ J)) (hz : V (K ⊔ (C H).radical) z) :
    ∃ w : Pt R, V (K ⊔ (C H).radical) w ∧ π w = z := by
  have : _root_.IsReduced (A ⧸ (C H).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  rw [CommutingCocharacters.killsIdeal_sup_iff] at hz
  obtain ⟨hzK,hzY⟩ := hz
  obtain ⟨x,hx,ex⟩ := lift_reduced K hJ z hzK
  obtain ⟨y,hy,ey⟩ := lift_reduced (C H).radical hJ z hzY
  have hxy : π (x*y⁻¹) = 1 := by rw [map_mul,map_inv,ex,ey,mul_inv_cancel]
  let D := AugDeriv.ofKer hJ hxy
  have hd : D.toConv hJ = x*y⁻¹ := AugDeriv.toConv_ofKer hJ hxy
  obtain ⟨E,he,hf⟩ := split_augmentation K H (stable_of_normalises K H hn) hp hs D
    (mod_K_fixed K H hn hJ D hx hy hd)
  refine ⟨E.toConv hJ * y, ?_, by rw [map_mul,AugDeriv.toConv_ker,one_mul,ey]⟩
  rw [CommutingCocharacters.killsIdeal_sup_iff]
  refine ⟨?_, killsIdeal_mul_of_isHopfIdeal (C H).radical
    ((tangent_kills _ hJ E).mpr he) hy⟩
  have e : E.toConv hJ * y = ((D-E).toConv hJ)⁻¹ * x := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← AugDeriv.toConv_add, sub_add_cancel,
      hd, inv_mul_cancel_right]
  rw [e]
  exact killsIdeal_mul_of_isHopfIdeal K (kills_inv K ((tangent_kills K hJ _).mpr hf)) hx

private theorem smooth_intersection (hn : H ≤ normaliserPoints k K)
    (hp : IsReductivePairFor K H) (hs : IsSeparablePts (k := k) (A := A) H) :
    Algebra.FormallySmooth k (A ⧸ (K ⊔ (C H).radical)) := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro R _ _ J hJ f
  let I := K ⊔ (C H).radical
  let z : Pt (R ⧸ J) := toConv (f.comp (Ideal.Quotient.mkₐ k I))
  have hz : V I z := fun a ha => by
    change f (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  obtain ⟨w,hw,e⟩ := lift_intersection K H hn hp hs hJ z hz
  refine ⟨Ideal.Quotient.liftₐ I w.ofConv hw, ?_⟩
  apply Ideal.Quotient.algHom_ext
  ext a
  exact (convPost_ofConv_apply k (Ideal.Quotient.mkₐ k J) w a).symm.trans
    (AlgHom.congr_fun (congrArg WithConv.ofConv e) a)

private theorem separable_intersection (hn : H ≤ normaliserPoints k K)
    (hp : IsReductivePairFor K H) (hs : IsSeparablePts (k := k) (A := A) H) :
    IsSeparableFor K H := by
  have := smooth_intersection K H hn hp hs
  have hrad : (K ⊔ (C H).radical).IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).mpr (isReduced_of_formallySmooth (k := k))
  have heq : (K ⊔ C H).radical = K ⊔ (C H).radical := by
    rw [← hrad.radical, Ideal.radical_sup, Ideal.radical_sup K (C H).radical, Ideal.radical_idem]
  rw [IsSeparableFor, heq, pointDerivationKill_sup,
    show L (C H).radical = lieFixed H from hs]

local notation:max "K₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))

omit [_root_.IsReduced (A ⧸ K)] in
/-- **Journal Lemma 5.6.** The normalisation is part of Definition 3. -/
theorem isSeparableFor_of_reductivePair (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (hn : H ≤ normaliserPoints k K₀)
    (hp : IsReductivePairFor K H) (hs : IsSeparablePts (k := k) (A := A) H) :
    IsSeparableFor K H := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ K₀) := isDomain_of_bialgEquiv e
  exact (isSeparableFor_component K H).mp (separable_intersection K₀ H hn
    ((isReductivePairFor_component K H).mpr hp) hs)

end AlgebraicGeometry.GroupScheme
