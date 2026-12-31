import AlgGroups.Structure.Radical.DisconnectedImage
import AlgGroups.Structure.Radical.ImageReductive
import AlgGroups.Structure.Subgroups.ReductiveSupplement

/-! # The quotient comparison data in Lemma 3.1

Gruchot, Litterick and Röhrle, *Relative complete reducibility and
normalized subgroups*, Forum Math. Sigma 8 (2020), e30, Lemma 3.1.
-/
open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

open Subgroup
open scoped Pointwise
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem restriction (J R : Ideal A) [J.IsHopfIdeal k] [R.IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ J)] (C : Subgroup (Pt A))
    (hm : V J ≤ V R) (hf : Finite (V J ⊓ C : Subgroup (Pt A)))
    (he : (V R : Set (Pt A)) = (V J : Set (Pt A)) * (C : Set (Pt A))) :
    ∃ j : (A ⧸ R) →ₐc[k] (A ⧸ J), j.comp (mkH R) = mkH J ∧
      ∀ (B : Type u) [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
        (π : B →ₐc[k] (A ⧸ R)), Function.Surjective (pull π) → (pull π).ker = C.comap (inc R) →
        Function.Surjective (pull (j.comp π)) ∧ Finite (pull (j.comp π)).ker := by
  have hl : R ≤ J := le_of_forall_killsIdeal (k := k) R J fun x hx =>
    (mem_killSubgroup_iff R x).mp (hm ((mem_killSubgroup_iff J x).mpr hx))
  let j := quotLiftBialgHom R (mkH J) (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hl ha))
  have hj : j.comp (mkH R) = mkH J := BialgHom.ext (fun a => quotLiftBialgHom_mk R (mkH J) (fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr (hl hb)) a)
  have h (x : Pt (A ⧸ J)) : inc R (pull j x) = inc J x := by
    change ((inc R).comp (pull j)) x = _
    rw [← kPointsPullHom_comp,hj]
  refine ⟨j,hj,?_⟩
  intro B _ _ _ π hs hk
  rw [kPointsPullHom_comp]
  constructor
  · intro y
    obtain ⟨n,rfl⟩ := hs y
    have hn : inc R n ∈ (V R : Set (Pt A)) := (inc_range R).le ⟨_,rfl⟩
    rw [he] at hn
    obtain ⟨m,hm',c,hc,eq⟩ := hn
    obtain ⟨z,rfl⟩ := (inc_range (k := k) J).ge hm'
    have hz : (pull j z)⁻¹ * n ∈ (pull π).ker := by
      rw [hk,mem_comap,map_mul,map_inv,h,← eq,inv_mul_cancel_left]
      exact hc
    rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hz
    exact ⟨z,hz⟩
  · let f : ((pull π).comp (pull j)).ker → ↥(V J ⊓ C : Subgroup (Pt A)) := fun x =>
      ⟨inc J x, (inc_range J).le ⟨_,rfl⟩,by
        rw [← h]
        exact (mem_comap.mp (hk.le (show pull j x ∈ (pull π).ker from x.property)))⟩
    exact Finite.of_injective f fun x y eq => Subtype.ext
      (kPointsPullHom_mk_injective J (congrArg Subtype.val eq))

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private theorem intersect_product (N M C W : Subgroup (Pt A))
    (he : (N : Set (Pt A)) = (M : Set (Pt A)) * (C : Set (Pt A))) (hc : C ≤ W) :
    ((W ⊓ N : Subgroup (Pt A)) : Set (Pt A)) =
      ((W ⊓ M : Subgroup (Pt A)) : Set (Pt A)) * (C : Set (Pt A)) := by
  ext x
  change x ∈ W ∧ x ∈ (N : Set (Pt A)) ↔ _
  rw [he]
  constructor
  · rintro ⟨hx,m,hm,c,hc',rfl⟩
    exact ⟨m,⟨by simpa using W.mul_mem hx (W.inv_mem (hc hc')),hm⟩,c,hc',rfl⟩
  · rintro ⟨m,⟨hw,hm⟩,c,hc',rfl⟩
    exact ⟨W.mul_mem hw (hc hc'),m,hm,c,hc',rfl⟩


/-- Journal Lemma 3.1 (1)–(3). The same reduced closed M works for the
quotient map and every cocharacter of K. The map j on coordinate rings
exhibits the inclusion M → N. The target is reductive and the
restricted morphism is surjective with finite kernel on geometric points. -/
theorem lemma_3_1 (_hG : IsReductive k (Spec[k] A))
    (K : Ideal A) [K.IsHopfIdeal k] (hK : IsReductive k (Spec[k] (A ⧸ K))) :
    let K₀ := identityComponentIdeal k (A ⧸ K)
    let I := K₀.comap (Ideal.Quotient.mk K)
    let X := (V K₀).map (inc K)
    let N := normaliserPoints k I
    let C := centraliserPoints k I
    let R := vanishingIdeal k A N
    ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : _root_.IsReduced (A ⧸ J)),
      let M := V J
      IsReductive k (Spec[k] (A ⧸ J)) ∧ M ≤ N ∧
      (V (identityComponentIdeal k (A ⧸ J))).map (inc J) = ⁅X,X⁆ ∧
      Finite (M ⊓ C : Subgroup (Pt A)) ∧ (N : Set (Pt A)) = (M : Set (Pt A)) * (C : Set (Pt A)) ∧
      (∃ j : (A ⧸ R) →ₐc[k] (A ⧸ J), j.comp (mkH R) = mkH J ∧
        ∀ (B : Type u) [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]
          (π : B →ₐc[k] (A ⧸ R)), Function.Surjective (pull π) → (pull π).ker = C.comap (inc R) →
          IsReductive k (Spec[k] B) ∧ Function.Surjective (pull (j.comp π)) ∧ Finite (pull (j.comp π)).ker) ∧
      ∀ c : Cocharacter k (Spec[k] (A ⧸ K)),
        let l := Cocharacter.map k (ofBialgHom (mkH K)) c
        let P := parSubgroup k k l
        let L := leviSubgroup k k l
        ((P ⊓ N : Subgroup (Pt A)) : Set (Pt A)) =
          ((P ⊓ M : Subgroup (Pt A)) : Set (Pt A)) * (C : Set (Pt A)) ∧
        ((L ⊓ N : Subgroup (Pt A)) : Set (Pt A)) =
          ((L ⊓ M : Subgroup (Pt A)) : Set (Pt A)) * (C : Set (Pt A)) := by
  intro K₀ I X N C R
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K K₀
  have : IsDomain (A ⧸ I) := isDomain_of_bialgEquiv e
  have hr : IsReductive k (Spec[k] (A ⧸ I)) :=
    isReductive_of_bialgEquiv e (isReductive_quotient_identityComponentIdeal hK)
  have hx : V I = X := comap_points K K₀
  obtain ⟨J,hJ,hred,hm,hn,hd,hf,he⟩ := supplement I hr
  rw [hx] at hd
  refine ⟨J,hJ,hred,hm,hn,hd,hf,he,?_,?_⟩
  · have hR : V R = N := (reduced_normaliser I).2
    obtain ⟨j,hj,hres⟩ := restriction J R C (hn.trans hR.ge) hf (by rw [hR]; exact he)
    refine ⟨j,hj,?_⟩
    intro B _ _ _ _ π hs hk
    have h := hres B π hs hk
    exact ⟨quotient_reductive hm (j.comp π) h.1,h⟩
  · intro c l P L
    have hcl : C ≤ L := by
      intro x h
      refine (mem_leviSubgroup_iff_commute l x).mpr fun s => ?_
      apply Eq.symm
      apply (central_iff I x).mp h
      rw [hx]
      exact ⟨_,(mem_killSubgroup_iff K₀ _).mpr
        (cocharEval_kills K₀ c (cocharFactorsThrough_identityComponentIdeal' c) s),
        kPointsPullHom_cocharEval_map (mkH K) c s⟩
    exact ⟨intersect_product N (V J) C P he (hcl.trans (leviSubgroup_le_parSubgroup l k)),
      intersect_product N (V J) C L he hcl⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
