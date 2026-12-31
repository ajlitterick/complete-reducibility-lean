import CompleteReducibility.Relative.ImageActor
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Main

/-! # Theorem 3.5 on homomorphic images

Gruchot, Litterick and Röhrle, *Relative complete reducibility and
normalized subgroups*, Forum Math. Sigma 8 (2020), e30, Theorem 3.5.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Pointwise
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

-- Realise the inclusion K → N on the chosen reduced models.
private theorem actor_inclusion (K : Ideal A) [K.IsHopfIdeal k] [_root_.IsReduced (A ⧸ K)] :
    let I := (identityComponentIdeal k (A ⧸ K)).comap (Ideal.Quotient.mk K)
    let R := vanishingIdeal k A (normaliserPoints k I)
    ∃ j : (A ⧸ R) →ₐc[k] (A ⧸ K), (inc R).comp (pull j) = inc K := by
  intro I R
  let D := identityComponentIdeal k (A ⧸ K)
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D
  have : IsDomain (A ⧸ I) := isDomain_of_bialgEquiv e
  have hn : (V D).Normal := normal_killSubgroup_identityComponentIdeal
  have h (x : Pt (A ⧸ K)) : inc K x ∈ normaliserPoints k I := by
    rw [mem_normaliserPoints_iff]
    intro y hy
    have hI : V I = (V D).map (inc K) := comap_points _ _
    obtain ⟨z,hz,rfl⟩ := hI.le ((mem_killSubgroup_iff _ _).mpr hy)
    have hc (w : Pt (A ⧸ K)) : KillsIdeal k A I (inc K w * inc K z * (inc K w)⁻¹) :=
      (mem_killSubgroup_iff _ _).mp (hI.ge ⟨_,hn.conj_mem z hz w,by rw [map_mul,map_mul,map_inv]⟩)
    exact ⟨hc x,by simpa using hc x⁻¹⟩
  have hr (a : A) (ha : a ∈ R) : mkH K a = 0 := by
    apply eq_zero_of_forall_ofConv (k := k)
    intro x
    exact (mem_vanishingIdeal_iff k A _ a).mp ha _ (h x)
  refine ⟨quotLiftBialgHom R (mkH K) hr,?_⟩
  rw [← kPointsPullHom_comp,show (quotLiftBialgHom R (mkH K) hr).comp (mkH R) = mkH K from
    BialgHom.ext (quotLiftBialgHom_mk R (mkH K) hr)]

variable {Q : Type u}
    [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]

-- Here A presents N, B presents f(N), and Q presents f(N)/f(C).
-- Apply Theorem 1 to the subgroup H ker(f) ∩ M mapped into f(N).
set_option maxHeartbeats 500000 in
private theorem image_test (s : B →ₐc[k] A) (hs : Function.Surjective (pull s))
    (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)] (hn : (V I).Normal)
    (C : Subgroup (Pt A)) (hc : C = centralizer (V I : Set (Pt A)))
    (J : Ideal A) [J.IsHopfIdeal k] (hm : IsReductive k (Spec[k] (A ⧸ J)))
    (hd : (V (identityComponentIdeal k (A ⧸ J))).map (inc J) = ⁅V I,V I⁆)
    (hf : Finite (V J ⊓ C : Subgroup (Pt A)))
    (he : (Set.univ : Set (Pt A)) = (V J : Set (Pt A)) * (C : Set (Pt A)))
    (p : Q →ₐc[k] B) (hq : IsReductive k (Spec[k] Q)) (hp : Function.Surjective (pull p))
    (hk : (pull p).ker = C.map (pull s)) (hk' : (pull (s.comp p)).ker = C)
    (H : Subgroup (Pt A)) (hH : (H : Set (Pt A)) ⊆ (V J : Set (Pt A)) * ((pull s).ker : Set (Pt A))) :
    ConjugacyTest ((V I).map (pull s)) (H.map (pull s)) ↔
      IsGCompletelyReducible k Q ((H.map (pull (s.comp p))).map
        (Spec.mapMulEquiv (R := k) (S := Q) (T := k)).toMonoidHom) := by
  let m := (mkH J).comp s
  let π := s.comp p
  have sur : Function.Surjective (pull (m.comp p)) := by
    intro y
    obtain ⟨x,rfl⟩ := hp y
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,hb,c,hc',rfl⟩ := he.le (Set.mem_univ a)
    obtain ⟨z,rfl⟩ := (inc_range (k := k) J).ge hb
    refine ⟨z,?_⟩
    change pull π (inc J z) = pull π (inc J z * c)
    rw [map_mul,MonoidHom.mem_ker.mp (hk'.ge hc'),mul_one]
  have fin : Finite (pull (m.comp p)).ker := by
    let g : (pull (m.comp p)).ker → ↥(V J ⊓ C : Subgroup (Pt A)) := fun z =>
      ⟨inc J z,(inc_range J).le ⟨_,rfl⟩,hk'.le (show pull π (inc J z) = 1 from z.property)⟩
    exact Finite.of_injective g fun x y eq => Subtype.ext
      (kPointsPullHom_mk_injective J (congrArg Subtype.val eq))
  let L := imageHopfIdeal s I
  have hL : V L = (V I).map (pull s) := by
    ext x
    simp only [mem_map,mem_killSubgroup_iff]
    exact killsIdeal_imageHopfIdeal_iff s I x
  have hn' : (V L).Normal := hL.symm ▸ hn.map _ hs
  have hi : V (identityComponentIdeal k (A ⧸ J)) ≤ (V L).comap (pull m) := by
    rw [← Subgroup.map_le_iff_le_comap,hL,kPointsPullHom_comp,← Subgroup.map_map,hd]
    exact Subgroup.map_mono (commutator_le_self _)
  have comm (x : Pt B) (hx : x ∈ (pull p).ker) (y : Pt B) (hy : y ∈ V L) : Commute x y := by
    obtain ⟨a,ha,rfl⟩ := hk.le hx
    obtain ⟨b,hb,rfl⟩ := hL.le hy
    exact (show Commute a b from (mem_centralizer_iff.mp (hc.le ha) b hb).symm).map (pull s)
  have hr : H.map (pull s) ≤ (pull m).range := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨b,hb,c,hc',rfl⟩ := hH hx
    obtain ⟨z,rfl⟩ := (inc_range (k := k) J).ge hb
    refine ⟨z,?_⟩
    rw [map_mul,MonoidHom.mem_ker.mp hc',mul_one]
    rfl
  have ht := quotient_test hm hq m p sur fin L hn' hi comm
    (((H.map (pull s)).comap (pull m)).map (pull m))
  rw [Subgroup.map_comap_eq_self hr,hL,H.map_map (pull p) (pull s)] at ht
  exact ht

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) (hG' : IsReductive k (Spec[k] B))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Xₙ" => Subgroup.comap (inc Rₙ) (Subgroup.map (inc K) (V D₀))
local notation "Cₙ" => Subgroup.comap (inc Rₙ) (centraliserPoints k I₀)
local notation "ιN" => affinePoints (A := A) (D := A ⧸ Rₙ) (mkH Rₙ)
include hG hK hG'

set_option maxHeartbeats 800000 in
/-- Journal Theorem 3.5. J defines M inside N, with the properties of
Lemma 3.1(1). The target actor is the reduced image of the full K.
The morphism f need not be onto G'. -/
theorem theorem_3_5
    (J : Ideal (A ⧸ Rₙ)) [J.IsHopfIdeal k] (hm : IsReductive k (Spec[k] ((A ⧸ Rₙ) ⧸ J)))
    (hd : (V (identityComponentIdeal k ((A ⧸ Rₙ) ⧸ J))).map (inc J) = ⁅Xₙ,Xₙ⁆)
    (hf : Finite (V J ⊓ Cₙ : Subgroup (Pt (A ⧸ Rₙ))))
    (he : (Set.univ : Set (Pt (A ⧸ Rₙ))) = (V J : Set (Pt (A ⧸ Rₙ))) * (Cₙ : Set (Pt (A ⧸ Rₙ))))
    (f : B →ₐc[k] (A ⧸ Rₙ)) (hk : (pull f).ker ≤ Cₙ)
    (H : ClosedSubgroupScheme (Spec[k] (A ⧸ Rₙ)))
    (hH : ((H.pointsSubgroup (baseSpec k)).comap
        (Spec.mapMulEquiv (R := k) (S := A ⧸ Rₙ) (T := k)).toMonoidHom : Set (Pt (A ⧸ Rₙ))) ⊆
      (V J : Set (Pt (A ⧸ Rₙ))) * ((pull f).ker : Set (Pt (A ⧸ Rₙ)))) :
    IsRelativelyGCompletelyReducible k A Kₛ ((H.pointsSubgroup (baseSpec k)).map ιN) ↔
    IsRelativelyGCompletelyReducible k B
      (ClosedSubgroupScheme.ofHopfIdeal k B
        (vanishingIdeal k B (((V K).comap (inc Rₙ)).map (pull f))))
      ((H.pointsSubgroup (baseSpec k)).map (affinePoints (A := B) (D := A ⧸ Rₙ) f)) := by
  let I := I₀
  let R := Rₙ
  let X := Xₙ
  let C := Cₙ
  let Y := (H.pointsSubgroup (baseSpec k)).comap
    (Spec.mapMulEquiv (R := k) (S := A ⧸ R) (T := k)).toMonoidHom
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I) := isDomain_of_bialgEquiv e
  let L := I.map (Ideal.Quotient.mk R)
  obtain ⟨_,eL,_⟩ := map_mk_hopfIdeal_properties (k := k) R I (reduced_normaliser I).1
  have : IsDomain ((A ⧸ R) ⧸ L) := isDomain_of_bialgEquiv eL
  have hX : X = (V I).comap (inc R) := by unfold X; rw [comap_points K D₀]
  have hL : X = V L := by
    rw [hX]
    ext x
    rw [mem_comap,mem_killSubgroup_iff,mem_killSubgroup_iff,killsIdeal_map_mk_iff]
  have hn : X.Normal := by
    rw [hX]
    constructor
    intro x hx g
    have hg := (reduced_normaliser I).2.le ((inc_range R).le ⟨g,rfl⟩)
    rw [mem_comap,map_mul,map_mul,map_inv,mem_killSubgroup_iff]
    exact ((mem_normaliserPoints_iff I _).mp hg _ ((mem_killSubgroup_iff _ _).mp hx)).1
  have hc : C = centralizer (X : Set (Pt (A ⧸ R))) := by
    rw [hX]
    ext x
    rw [mem_centralizer_iff,mem_comap,central_iff]
    constructor
    · intro h y hy
      apply kPointsPullHom_mk_injective (k := k) R
      rw [map_mul,map_mul]
      exact (h _ (mem_comap.mp hy)).eq.symm
    · intro h y hy
      have hyR : y ∈ V R := (mem_killSubgroup_iff _ _).mpr fun a ha =>
        (mem_killSubgroup_iff _ _).mp hy a ((reduced_normaliser I).1 ha)
      obtain ⟨z,rfl⟩ := (inc_range (k := k) R).ge hyR
      exact (show Commute x z from (h z hy).symm).map (inc R)
  -- The composite π presents the quotient N/C of Theorem 1.
  let S := vanishingIdeal k B (pull f).range
  obtain ⟨s,hs,es⟩ := image_projection f
  have hker : (pull f).ker = (pull s).ker := by
    ext x
    rw [MonoidHom.mem_ker,← DFunLike.congr_fun es x,MonoidHom.comp_apply,
      map_eq_one_iff _ (kPointsPullHom_mk_injective (k := k) S),MonoidHom.mem_ker]
  obtain ⟨Q,_,_,_,_,p,hp,hpc,hπ⟩ := common_quotient s hs X hn C hc (hker.ge.trans hk)
  have hsur : Function.Surjective (pull (s.comp p)) := hp.comp hs
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,hres⟩,_⟩ := lemma_3_1 hG K hK
  have hq := (hres Q (s.comp p) hsur hπ).1
  refine (theorem_1 hG K hK (s.comp p) hsur hπ H).trans ?_
  rw [← transport_image,← transport_image]
  -- Identify the actor of the image test, first in G', then in f(N).
  obtain ⟨j,hj⟩ := actor_inclusion (k := k) K
  have hjK : (pull j).range = (V K).comap (inc R) := by
    rw [← inc_range K,← hj,MonoidHom.range_comp,
      comap_map_eq_self_of_injective (kPointsPullHom_mk_injective (k := k) R)]
  have hjX : (V D₀).map (pull j) = X := by
    unfold X
    rw [← hj,← Subgroup.map_map,comap_map_eq_self_of_injective (kPointsPullHom_mk_injective (k := k) R)]
  have hfK : (pull (j.comp f)).range = ((V K).comap (inc R)).map (pull f) := by
    rw [kPointsPullHom_comp,MonoidHom.range_comp,hjK]
  rw [← hfK,image_actor hG',kPointsPullHom_comp f j,← (V D₀).map_map (pull f) (pull j),hjX]
  have hsub : (X.map (pull s)).map (inc S) ≤ V S := (map_le_range _ _).trans (inc_range S).le
  have ht := restrict_test S _ hsub (Y.map (pull s))
  rw [comap_map_eq_self_of_injective (kPointsPullHom_mk_injective (k := k) S),
    Subgroup.map_map,Subgroup.map_map,es] at ht
  refine (ht.trans ?_).symm
  rw [hL] at hn hc ⊢
  rw [hker] at hH
  exact image_test s hs L hn C hc J hm (by rw [← hL]; exact hd) hf he p hq hp hpc hπ Y hH

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
