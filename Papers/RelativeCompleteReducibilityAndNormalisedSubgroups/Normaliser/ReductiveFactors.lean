import AlgGroups.Structure.Subgroups.CentraliserComponent

/-! # Remark 3.2 when the normaliser is reductive -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" J:max => killSubgroup (k := k) J
local notation:max "inc" J:max =>
  kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
local notation "C" => centraliserPoints k I
local notation "N" => normaliserPoints k I
local notation "P" => closureIdentityIdeal N

private theorem normaliser_component_data (hI : IsReductive k (Spec[k] (A ⧸ I))) :
    ∃ (J : Ideal (A ⧸ P)) (_ : J.IsHopfIdeal k) (_ : IsDomain ((A ⧸ P) ⧸ J)),
      (V J).Normal ∧ IsReductive k (Spec[k] ((A ⧸ P) ⧸ J)) ∧ (V J).map (inc P) = V I ∧
      (V (closureIdentityIdeal (centralizer (V J : Set (Pt (A ⧸ P)))))).map (inc P) =
        V (closureIdentityIdeal C) := by
  have : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  have hN := reduced_normaliser (k := k) I
  have hp := closureIdentityIdeal_le N I hN.1 (killsIdeal_one I)
  let J := I.map (Ideal.Quotient.mk P)
  obtain ⟨_,e,_⟩ := map_mk_hopfIdeal_properties (k := k) P I hp
  have : IsDomain ((A ⧸ P) ⧸ J) := isDomain_of_bialgEquiv e
  have hj (a : Pt (A ⧸ P)) : a ∈ V J ↔ inc P a ∈ V I := by
    rw [mem_killSubgroup_iff,mem_killSubgroup_iff]
    exact killsIdeal_map_mk_iff P I a
  have he : (V J).map (inc P) = V I := by
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      exact (hj a).mp ha
    · intro x hx
      obtain ⟨a,rfl⟩ := exists_kPointsPullHom_mk_eq P
        (fun t ht => (mem_killSubgroup_iff I _).mp hx t (hp ht))
      exact ⟨a,(hj a).mpr hx,rfl⟩
  refine ⟨J,inferInstance,inferInstance,?_,isReductive_of_bialgEquiv e hI,he,?_⟩
  · constructor
    intro z hz g
    have hn : inc P g ∈ N := hN.2.le ((mem_killSubgroup_iff _ _).mpr
      fun a ha => killsIdeal_kPointsPullHom_mk P g a (vanishingIdeal_le_closureIdentityIdeal N ha))
    rw [hj,map_mul,map_mul,map_inv,mem_killSubgroup_iff]
    exact ((mem_normaliserPoints_iff I _).mp hn _ ((mem_killSubgroup_iff _ _).mp ((hj z).mp hz))).1
  · have hc : centralizer (V J : Set (Pt (A ⧸ P))) = Subgroup.comap (inc P) C := by
      ext z
      rw [mem_centralizer_iff,mem_comap,centraliser_points_eq,mem_centralizer_iff,← he]
      constructor
      · rintro h _ ⟨x,hx,rfl⟩
        rw [← map_mul,← map_mul,h x hx]
      · intro h x hx
        exact kPointsPullHom_mk_injective P (by rw [map_mul,map_mul]; exact h _ ⟨x,hx,rfl⟩)
    simp only [hc]
    apply component_in_subgroup
    · rw [centraliser_points_eq]
      exact isZariskiClosedPoints_centraliser_set _
    · apply closureIdentityIdeal_anti
      rw [centraliser_points_eq,normaliser_points_eq]
      exact centralizer_le_normalizer _

/-- First sentence of Remark 3.2. Here I cuts out K°. For the M of Lemma
3.1 the left side of the equality is M°. The factors in the product are
precisely those simple factors of N° commuting with C°. -/
theorem remark_3_2_reductive [_root_.IsReduced A] (hI : IsReductive k (Spec[k] (A ⧸ I)))
    (hN : IsReductive k (Spec[k] (A ⧸ vanishingIdeal k A N)))
    (T : Ideal (A ⧸ P)) [T.IsHopfIdeal k] [IsDomain ((A ⧸ P) ⧸ T)]
    (hT : IsMaxTorusIdeal k (A ⧸ P) T) :
    let hP := reductive_identity_of_reductive_points N hN
    IsReductive k (Spec[k] (A ⧸ closureIdentityIdeal C)) ∧
    ⁅V I,V I⁆ = ⨆ (c : GroupRootComponent T hP hT)
      (_ : ∀ z ∈ V (closureIdentityIdeal C), ∀ f ∈ simpleFactorPoints T hP hT c,
        Commute z (inc P f)), (simpleFactorPoints T hP hT c).map (inc P) := by
  intro hP
  refine ⟨reductive_centraliser_component I hN,?_⟩
  obtain ⟨J,_,_,_,hr,hj,hc⟩ := normaliser_component_data I hI
  rw [← hj,← map_commutator,derived_eq_centralising_factors J hr T hP hT,Subgroup.map_iSup]
  apply iSup_congr
  intro c
  rw [Subgroup.map_iSup,← hc]
  apply le_antisymm
  · refine iSup_le fun h => le_iSup_of_le ?_ le_rfl
    rintro _ ⟨z,hz,rfl⟩ f hf
    exact (h z hz f hf).map (inc P)
  · refine iSup_le fun h => le_iSup_of_le ?_ le_rfl
    intro z hz f hf
    change z * f = f * z
    apply kPointsPullHom_mk_injective P
    rw [map_mul,map_mul]
    exact (h _ ⟨z,hz,rfl⟩ f hf).eq

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
