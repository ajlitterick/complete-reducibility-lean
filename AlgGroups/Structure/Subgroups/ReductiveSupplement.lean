import AlgGroups.Structure.Subgroups.NormalisedDerived

/-! # Construction of a reductive supplement to a centraliser

The reductive supplement in GLR, Lemma 3.1 (1).
-/
open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

open Subgroup
open scoped Pointwise

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

private theorem normalises_derived :
    normaliserPoints k I ≤ normalizer (⁅V I,V I⁆ : Subgroup (Pt A)) := by
  intro x hx
  have hn := (mem_normaliserPoints_iff I x).mp hx
  have h : x ∈ normalizer (V I : Set (Pt A)) := by
    rw [mem_normalizer_iff]
    intro z
    rw [mem_killSubgroup_iff,mem_killSubgroup_iff]
    exact ⟨fun hz => (hn z hz).1,fun hz => by simpa [mul_assoc] using (hn _ hz).2⟩
  rw [mem_normalizer_iff_map_conj_eq,map_commutator,mem_normalizer_iff_map_conj_eq.mp h]

theorem central_le_normaliser : centraliserPoints k I ≤ normaliserPoints k I := by
  intro g hg
  rw [mem_normaliserPoints_iff]
  intro x hx
  have hc := (central_iff I g).mp hg x ((mem_killSubgroup_iff _ _).mpr hx)
  rw [hc.eq,hc.inv_left.eq,mul_assoc,mul_assoc,inv_mul_cancel,mul_inv_cancel,mul_one]
  exact ⟨hx,hx⟩

private theorem derived_le_normaliser : ⁅V I,V I⁆ ≤ normaliserPoints k I := by
  apply (commutator_le_self _).trans
  intro x hx
  rw [mem_normaliserPoints_iff]
  intro z hz
  have hz' := (mem_killSubgroup_iff _ _).mpr hz
  exact ⟨(mem_killSubgroup_iff _ _).mp (mul_mem (mul_mem hx hz') (inv_mem hx)),
    (mem_killSubgroup_iff _ _).mp (mul_mem (mul_mem (inv_mem hx) hz') hx)⟩

private theorem finite_representatives :
    ∃ F : Subgroup (Pt A), Finite F ∧ F ≤ normaliserPoints k I ∧
      ∀ x ∈ normaliserPoints k I, ∃ s ∈ F,
        s⁻¹ * x ∈ V (closureIdentityIdeal (normaliserPoints k I)) := by
  let J := vanishingIdeal k A (normaliserPoints k I)
  have he : (inc J).range = normaliserPoints k I :=
    (inc_range J).trans (reduced_normaliser I).2
  obtain ⟨S,hS,hcov⟩ := brion_affine k (A ⧸ J)
  refine ⟨S.map (inc J),Set.finite_coe_iff.mpr ((Set.toFinite (S : Set (Pt (A ⧸ J)))).image (inc J)),
    (map_le_range _ _).trans he.le,?_⟩
  intro x hx
  obtain ⟨g,rfl⟩ := he.ge hx
  obtain ⟨s,hs,h⟩ := hcov g
  refine ⟨_,⟨s,hs,rfl⟩,?_⟩
  rw [← map_inv,← map_mul]
  have : ((identityComponentIdeal k (A ⧸ J)).comap (Ideal.Quotient.mk J)).IsHopfIdeal k :=
    isHopfIdeal_closureIdentityIdeal (normaliserPoints k I)
  apply (comap_points J (identityComponentIdeal k (A ⧸ J))).ge
  exact ⟨_,by simpa using inv_mem h,rfl⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private theorem finite_inter {M D C : Subgroup (Pt A)} (hf : Finite (D ⊓ C : Subgroup (Pt A)))
    (hd : D ≤ M) (hi : D.relIndex M ≠ 0) : Finite (M ⊓ C : Subgroup (Pt A)) := by
  have h : D.relIndex (M ⊓ C) ≠ 0 := mt (relIndex_eq_zero_of_le_right inf_le_left) hi
  rw [← inf_relIndex_right,← inf_assoc,inf_of_le_left hd] at h
  have hb : (⊥ : Subgroup (Pt A)).relIndex (D ⊓ C) ≠ 0 := by
    rw [relIndex_bot_left]; exact Nat.card_pos.ne'
  have := relIndex_ne_zero_trans hb h
  rw [relIndex_bot_left] at this
  exact Nat.finite_of_card_ne_zero this


/-- Construct the supplement from arbitrary finite representatives of
the components, allowing a Galois-stable choice in Lemma 7.1. -/
theorem supplement_of_finite (hI : IsReductive k (Spec[k] (A ⧸ I)))
    (F : Subgroup (Pt A)) (hF : Finite F) (hFN : F ≤ normaliserPoints k I)
    (hcov : ∀ x ∈ normaliserPoints k I, ∃ s ∈ F,
        s⁻¹ * x ∈ V (closureIdentityIdeal (normaliserPoints k I))) :
    let J := vanishingIdeal k A (F ⊔ ⁅V I,V I⁆)
    IsReductive k (Spec[k] (A ⧸ J)) ∧ V J ≤ normaliserPoints k I ∧
    (V (identityComponentIdeal k (A ⧸ J))).map (inc J) = ⁅V I,V I⁆ ∧
    Finite (V J ⊓ centraliserPoints k I : Subgroup (Pt A)) ∧
    (normaliserPoints k I : Set (Pt A)) = (V J : Set (Pt A)) * (centraliserPoints k I : Set (Pt A)) := by
  classical
  intro J
  let D := ⁅V I,V I⁆
  let N := normaliserPoints k I
  let C := centraliserPoints k I
  let Γ := F ⊔ D
  have hΓ : Γ ≤ V J := le_killSubgroup_vanishingIdeal Γ
  have hM : V J ≤ N := by
    have hn : Γ ≤ N := sup_le hFN (derived_le_normaliser I)
    intro x hx
    refine (reduced_normaliser I).2.le ((mem_killSubgroup_iff _ _).mpr fun a ha =>
      (mem_killSubgroup_iff J _).mp hx a ?_)
    exact (mem_vanishingIdeal_iff k A Γ a).mpr fun y hy =>
      (mem_vanishingIdeal_iff k A N a).mp ha y (hn hy)
  have he : closureIdentityIdeal Γ = closureIdentityIdeal D := by
    have hf := Set.toFinite (F : Set (Pt A))
    refine closureIdentityIdeal_eq_of_finset_cover le_sup_right hf.toFinset ?_
    intro g hg
    have h : g ∈ (F : Set (Pt A)) * (D : Set (Pt A)) := by
      rw [← coe_mul_of_left_le_normalizer_right F D (hFN.trans (normalises_derived I))]
      exact hg
    obtain ⟨s,hs,t,ht,rfl⟩ := h
    exact ⟨s,hf.mem_toFinset.mpr hs,by rwa [inv_mul_cancel_left]⟩
  obtain ⟨L,_,_,hL,hr⟩ := derived_model I hI
  have : L.IsPrime := (Ideal.Quotient.isDomain_iff_prime L).mp inferInstance
  have heL : closureIdentityIdeal Γ = L := he.trans (by
    change closureIdentityIdeal ⁅V I,V I⁆ = L
    rw [← hL,closureIdentityIdeal_killSubgroup])
  subst L
  have hD : V (closureIdentityIdeal Γ) = D := hL
  have hi := relIndex_closureIdentity_ne_zero Γ
  rw [hD] at hi
  refine ⟨?_,hM,?_,finite_inter (finite_derived_inter I hI)
    (le_sup_right.trans hΓ) hi,?_⟩
  · apply isReductive_quotient_of_isReductive_identityComponent
    change IsReductive k (Spec[k] (A ⧸ closureIdentityIdeal Γ))
    exact hr
  · have : ((identityComponentIdeal k (A ⧸ J)).comap (Ideal.Quotient.mk J)).IsHopfIdeal k :=
      isHopfIdeal_closureIdentityIdeal Γ
    exact (comap_points J (identityComponentIdeal k (A ⧸ J))).symm.trans hD
  · ext x
    constructor
    · intro hx
      obtain ⟨s,hs,hx'⟩ := hcov x hx
      obtain ⟨d,hd,hc⟩ := component_factor I hI hx'
      refine ⟨s * d,hΓ (mul_mem (mem_sup_left hs) (mem_sup_right hd)),_,hc,?_⟩
      group
    · rintro ⟨m,hm,c,hc,rfl⟩
      exact N.mul_mem (hM hm) (central_le_normaliser I hc)

theorem supplement (hI : IsReductive k (Spec[k] (A ⧸ I))) :
    ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : _root_.IsReduced (A ⧸ J)),
      IsReductive k (Spec[k] (A ⧸ J)) ∧ V J ≤ normaliserPoints k I ∧
      (V (identityComponentIdeal k (A ⧸ J))).map (inc J) = ⁅V I,V I⁆ ∧
      Finite (V J ⊓ centraliserPoints k I : Subgroup (Pt A)) ∧
      (normaliserPoints k I : Set (Pt A)) = (V J : Set (Pt A)) * (centraliserPoints k I : Set (Pt A)) := by
  obtain ⟨F,hF,hFN,hcov⟩ := finite_representatives (k := k) I
  exact ⟨vanishingIdeal k A (F ⊔ ⁅V I,V I⁆),inferInstance,inferInstance,
    supplement_of_finite I hI F hF hFN hcov⟩

end AlgebraicGeometry.GroupScheme
