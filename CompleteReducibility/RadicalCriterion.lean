import AlgGroups.Structure.Disconnected.ComponentMaps
import AlgGroups.Structure.Morphisms.ReducedImage
import AlgGroups.Structure.Products.AffineProductPoints
import CompleteReducibility.CharZeroCR

/-! # The connected radical test for closed subgroups

The unipotent radical and the closed image of H in GLR Theorem 4.2.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

-- R_u(H°) is normalised by the full H, so maximality places it in R_u(H).
private theorem component_radical [_root_.IsReduced A] :
    let I := identityComponentIdeal k A
    (unipotentRadicalPoints k (A ⧸ I)).map (inc I) ≤ unipotentRadicalPoints k A := by
  intro I
  let U := unipotentRadicalIdealOf (k := k) I
  have hd : IsDomain (A ⧸ U) := isDomain_quotient_unipotentRadicalIdealOf I
  have hn : (ClosedSubgroupScheme.ofHopfIdeal k A U).IsNormal := by
    apply isNormal_ofHopfIdeal_of_conj
    intro g x hx a ha
    have he : Ideal.comap (conjAlgEquiv g).toRingHom I = I :=
      comap_conjAlgEquiv_identityComponentIdeal k A g
    have : (Ideal.comap (conjAlgEquiv g).toRingHom I).IsHopfIdeal k := by rw [he]; infer_instance
    have : _root_.IsReduced (A ⧸ Ideal.comap (conjAlgEquiv g).toRingHom I) := by
      rw [he]; infer_instance
    have hc := unipotentRadicalIdealOf_comap_conjAlgEquiv (k := k) g I
    rw [unipotentRadicalIdealOf_congr (k := k) he] at hc
    rw [← comp_conjAlgEquiv]
    exact hx _ (hc.le ha)
  have hle := (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp
    ((unipotentRadical_spec (k := k) (A := A)).2.2.2 U hd hn
      (isUnipotent_unipotentRadicalIdealOf I))
  rintro _ ⟨x,hx,rfl⟩
  exact (killsIdeal_unipotentRadicalIdeal_iff _).mp fun a ha =>
    (killsIdeal_unipotentRadicalIdeal_iff _).mpr hx _ (hle ha)

-- Pair H° → H°/R_u(H°) with H° → π(H)°. On the reduced image the first
-- projection is an isogeny and the second is onto. No descent of functions
-- along a morphism known only to be surjective on points is required.
set_option maxHeartbeats 600000 in
private theorem connected_image [IsDomain A] [IsDomain B] (f : B →ₐc[k] A)
    (hs : Function.Surjective (pull f)) (hu : unipotentRadicalPoints k A ≤ (pull f).ker) :
    IsReductive k (Spec[k] B) := by
  obtain ⟨D,_,_,_,_,p,_,hp,hker,_,hD⟩ :=
    isReductive_quotient_unipotentRadical (k := k) (A := A)
  have : Algebra.FiniteType k (D ⊗[k] B) := algebraFiniteType_tensorProduct
  let t := AffineProduct.pair p f
  let I := RingHom.ker t.toAlgHom.toRingHom
  have : I.IsHopfIdeal k := isHopfIdeal_ker_bialgHom t
  have : I.IsPrime := RingHom.ker_isPrime _
  have : IsDomain ((D ⊗[k] B) ⧸ I) := Ideal.Quotient.isDomain _
  let a := (mkH I).comp (AffineProduct.fst k D B)
  let b := (mkH I).comp (AffineProduct.snd k D B)
  have h₁ : t.comp (AffineProduct.fst k D B) = p :=
    BialgHom.ext (AlgHom.congr_fun (AffineProduct.prod_fst p.toAlgHom f.toAlgHom))
  have h₂ : t.comp (AffineProduct.snd k D B) = f :=
    BialgHom.ext (AlgHom.congr_fun (AffineProduct.prod_snd p.toAlgHom f.toAlgHom))
  have image (x : Pt A) : ∃ y, inc I y = pull t x :=
    exists_kPointsPullHom_mk_eq I fun z hz => by
      change x.ofConv (t z) = 0
      rw [show t z = 0 from hz,map_zero]
  have fst (y) (x) (e : inc I y = pull t x) : pull a y = pull p x := by
    unfold a
    rw [kPointsPullHom_comp,MonoidHom.comp_apply,e,← MonoidHom.comp_apply,
      ← kPointsPullHom_comp,h₁]
  have snd (y) (x) (e : inc I y = pull t x) : pull b y = pull f x := by
    unfold b
    rw [kPointsPullHom_comp,MonoidHom.comp_apply,e,← MonoidHom.comp_apply,
      ← kPointsPullHom_comp,h₂]
  have ha : IsIsogeny a := by
    constructor
    · intro z
      obtain ⟨x,rfl⟩ := (show Function.Surjective (pull p) from hp) z
      obtain ⟨y,e⟩ := image x
      exact ⟨y,fst y x e⟩
    · refine (Set.finite_singleton 1).subset ?_
      intro y hy
      obtain ⟨x,ex⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker t (killsIdeal_kPointsPullHom_mk I y)
      have hx := (fst y x ex.symm).symm.trans (MonoidHom.mem_ker.mp hy)
      have hf := hu ((killsIdeal_unipotentRadicalIdeal_iff x).mp ((hker x).mp hx))
      apply kPointsPullHom_mk_injective (k := k) I
      apply (AffineProduct.points (k := k) k (A := D) (B := B)).injective
      rw [map_one,map_one]
      exact Prod.ext (MonoidHom.mem_ker.mp hy) ((snd y x ex.symm).trans (MonoidHom.mem_ker.mp hf))
  apply isReductive_of_surjective_kPointsPullHom (isReductive_of_isIsogeny hD a ha) b
  intro z
  obtain ⟨x,rfl⟩ := hs z
  obtain ⟨y,e⟩ := image x
  exact ⟨y,snd y x e⟩

variable [_root_.IsReduced A] (hB : IsReductive k (Spec[k] B)) (f : B →ₐc[k] A)
local notation "Y" => MonoidHom.range (pull f)
local notation "Yₛ" => Subgroup.map (MulEquiv.toMonoidHom (Spec.mapMulEquiv (R := k) (S := B) (T := k))) Y
include hB

/-- The forward implication in the absolute group N/C, applied to π|H. -/
theorem radical_in_kernel (h : IsGCompletelyReducible k B Yₛ) :
    unipotentRadicalPoints k A ≤ (pull f).ker := by
  let R := vanishingIdeal k B Y
  have hr : IsReductive k (Spec[k] (B ⧸ R)) :=
    isReductive_quotient_of_forall_isPrime_le (vanishingIdeal_le_closureIdentityIdeal Y)
      (fun J _ _ hJ => closureIdentityIdeal_le Y J hJ (killsIdeal_one J))
      (isReductive_closureIdentity_of_isGCompletelyReducible hB h)
  obtain ⟨q,hs,he⟩ := image_projection f
  rw [isReductive_iff_unipotentRadical_trivial,← unipotentRadicalPoints_eq_bot_iff] at hr
  intro x hx
  have hq := mem_bot.mp (hr.le (map_unipotentRadicalPoints_le q hs ⟨x,hx,rfl⟩))
  rw [MonoidHom.mem_ker,← he,MonoidHom.comp_apply,hq,map_one]

omit hB in
/-- Killing the radical gives a closed image with reductive identity
component in all characteristics. -/
theorem image_reductive_component (hu : unipotentRadicalPoints k A ≤ (pull f).ker) :
    IsZariskiClosedPoints Y ∧
      IsReductive k (Spec[k] (B ⧸ closureIdentityIdeal Y)) := by
  let R := vanishingIdeal k B Y
  let I := identityComponentIdeal k A
  let J := identityComponentIdeal k (B ⧸ R)
  obtain ⟨q,hs,he⟩ := image_projection f
  obtain ⟨p,hp,ep⟩ := restrict_epi q hs
  have hcl : IsZariskiClosedPoints Y := by
    intro x hx
    obtain ⟨y,rfl⟩ := exists_kPointsPullHom_mk_eq R hx
    obtain ⟨z,rfl⟩ := hs y
    exact ⟨z,(DFunLike.congr_fun he z).symm⟩
  refine ⟨hcl,?_⟩
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) R J
  apply isReductive_of_bialgEquiv e
  apply connected_image p hp
  intro x hx
  have hx' := hu (component_radical (k := k) (A := A) ⟨x,hx,rfl⟩)
  apply kPointsPullHom_mk_injective (k := k) J
  rw [ep,map_one]
  apply kPointsPullHom_mk_injective (k := k) R
  rw [← MonoidHom.comp_apply,he,map_one]
  exact hx'

/-- The converse in characteristic zero. Restrict the surjection H → π(H)
to identity components before using the connected quotient by the radical. -/
theorem image_cr_char_zero [CharZero k] (hu : unipotentRadicalPoints k A ≤ (pull f).ker) :
    IsGCompletelyReducible k B Yₛ := by
  obtain ⟨hcl,hr⟩ := image_reductive_component f hu
  exact isGCompletelyReducible_of_isReductive_closureIdentity hB hcl hr

end AlgebraicGeometry.GroupScheme
