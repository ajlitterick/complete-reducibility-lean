import AlgGroups.LinearAlgebra.TupleStabilisers
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.ClosedOrbits.Comparison
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Irreducibility

/-! # Stability in the fibres of the normaliser quotient

Journal Corollary 4.14. The ineffective kernel is retained in the
definition of stability. We prove its finiteness on each side. -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
open DisconnectedKempf RelativeOrbit
variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

/-- Stability under conjugation. The relative index is the order of
the stabiliser modulo the elements acting trivially on the ambient group. -/
def StableTuple {n : ℕ} (T : Subgroup (Pt A)) (v : Fin n → Pt A) : Prop :=
  Closed T v ∧ (T ⊓ center (Pt A)).relIndex (tupleFix T v) ≠ 0

theorem stable_iff {T : Subgroup (Pt A)} (hf : Finite (T ⊓ center (Pt A) : Subgroup (Pt A)))
    {n : ℕ} (v : Fin n → Pt A) : StableTuple T v ↔ Closed T v ∧ Finite (tupleFix T v) := by
  refine and_congr_right fun _ => ⟨fun h => ?_,fun _ => index_ne_zero⟩
  apply Nat.finite_of_card_ne_zero
  rw [← relIndex_bot_left]
  exact relIndex_ne_zero_trans (K := T ⊓ center (Pt A)) (by rw [relIndex_bot_left]; exact Nat.card_pos.ne') h

variable [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
  (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Tₙ" => Subgroup.comap (inc Rₙ) (V K)
local notation "Sₙ" => Subgroup.comap (inc Rₙ) (V I₀)
local notation "Cₙ" => Subgroup.comap (inc Rₙ) (centraliserPoints k I₀)
include hK

set_option maxHeartbeats 600000 in
private theorem semisimple_actor [Ideal.IsHopfIdeal k I₀] (hss : radicalPoints k ((A ⧸ K) ⧸ D₀) = ⊥) :
    (Sₙ).Normal ∧ Sₙ ≤ Tₙ ∧ (Sₙ).relIndex Tₙ ≠ 0 ∧ ⁅Sₙ,Sₙ⁆ = Sₙ ∧
    Cₙ = centralizer (Sₙ : Set _) ∧ Finite (Sₙ ⊓ Cₙ : Subgroup _) ∧
    Finite (V K ⊓ center (Pt A) : Subgroup _) := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have hI := isReductive_of_bialgEquiv e (isReductive_quotient_identityComponentIdeal hK)
  have hder := radicalPoints_sup_derivedPoints (k := k) (A := (A ⧸ K) ⧸ D₀)
    (isReductive_quotient_identityComponentIdeal hK)
  rw [hss,bot_sup_eq] at hder
  have hx : ⁅V I₀,V I₀⁆ = V I₀ := by
    rw [comap_points K D₀,← map_commutator,← derived_map D₀,hder,Subgroup.map_top,inc_range]
  have hi : (V I₀).relIndex (V K) ≠ 0 := by
    have ht : (⊤ : Subgroup (Pt (A ⧸ K))).map (inc K) = V K := by rw [Subgroup.map_top,inc_range]
    rw [comap_points K D₀,← ht,
      relIndex_map_map_of_injective _ _ (kPointsPullHom_mk_injective K),relIndex_top_right]
    exact index_killSubgroup_identityComponentIdeal_ne_zero
  have hl : V I₀ ≤ V K := by
    rw [comap_points K D₀]
    exact (map_le_range _ _).trans (inc_range K).le
  have hr : (Sₙ).map (inc Rₙ) = V I₀ :=
    map_comap_eq_self (hl.trans ((actor_in_normaliser K hK).ge.trans (map_le_range _ _)))
  have hf := finite_derived_inter I₀ hI
  rw [hx] at hf
  refine ⟨?_,comap_mono hl,?_,?_,?_,?_,?_⟩
  · constructor
    intro x hx' g
    have hg := (reduced_normaliser I₀).2.le ((inc_range Rₙ).le ⟨g,rfl⟩)
    rw [mem_comap,map_mul,map_mul,map_inv,mem_killSubgroup_iff]
    exact ((mem_normaliserPoints_iff I₀ _).mp hg _ ((mem_killSubgroup_iff _ _).mp hx')).1
  · rw [relIndex_comap,actor_in_normaliser K hK]
    exact hi
  · apply Subgroup.map_injective (kPointsPullHom_mk_injective (k := k) Rₙ)
    rw [map_commutator,hr,hx]
  · ext x
    rw [mem_comap,central_iff,mem_centralizer_iff]
    constructor
    · intro h y hy
      apply kPointsPullHom_mk_injective (k := k) Rₙ
      rw [map_mul,map_mul]
      exact (h _ hy).symm
    · intro h y hy
      obtain ⟨z,hz,rfl⟩ := hr.ge hy
      exact (show inc Rₙ x * inc Rₙ z = inc Rₙ z * inc Rₙ x by rw [← map_mul,← map_mul,h z hz])
  · exact Finite.of_injective (fun z : ↥(Sₙ ⊓ Cₙ : Subgroup _) =>
      (⟨inc Rₙ z.val,z.property.1,z.property.2⟩ : ↥(V I₀ ⊓ centraliserPoints k I₀ : Subgroup _)))
      fun _ _ he => Subtype.ext (kPointsPullHom_mk_injective Rₙ (congrArg Subtype.val he))
  · apply finite_of_finite_inter hi inf_le_left
    apply Set.finite_coe_iff.mpr
    refine (Set.finite_coe_iff.mp hf).subset fun x h => ⟨h.1,?_⟩
    exact (central_iff I₀ _).mpr fun y _ => (mem_center_iff.mp h.2.2 y).symm

include hG

set_option maxHeartbeats 800000 in
theorem stable_comparison [_root_.IsReduced B] (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
  (hk : (pull π).ker = Cₙ)
    (hss : radicalPoints k ((A ⧸ K) ⧸ D₀) = ⊥)
    (n : ℕ) (hn : 0 < n) (v : Fin n → Pt (A ⧸ Rₙ)) :
    StableTuple (V K) (inc Rₙ ∘ v) ↔ StableTuple ((Tₙ).map (pull π)) (pull π ∘ v) := by
  have := (comap_mk_hopfIdeal_properties (k := k) K D₀).1
  obtain ⟨hnorm,hl,hi,hperf,hc,hf,hg⟩ := semisimple_actor K hK hss
  have hz : Finite ((Tₙ).map (pull π) ⊓ center (Pt B) : Subgroup _) := by
    rw [image_action_kernel (pull π) hperf (hk.trans hc)]
    infer_instance
  rw [stable_iff hg,stable_iff hz]
  have h₁ := (theorem_4_12 hG K hK π hs hk n hn v).1
  refine and_congr h₁ ?_
  have he : (tupleFix Tₙ v).map (inc Rₙ) = tupleFix (V K) (inc Rₙ ∘ v) := by
    rw [map_tupleFix_eq _ (kPointsPullHom_mk_injective Rₙ),actor_in_normaliser K hK]
  rw [← hk] at hf
  rw [← he]
  constructor
  · intro h
    apply finite_tupleFix_map (pull π) hi hl hf v
    exact Finite.of_injective (fun z : tupleFix Tₙ v =>
      (⟨inc Rₙ z.val,_,z.property,rfl⟩ : (tupleFix Tₙ v).map (inc Rₙ)))
      fun _ _ e => Subtype.ext (kPointsPullHom_mk_injective Rₙ (congrArg Subtype.val e))
  · intro h
    have ht : Finite (Tₙ ⊓ (pull π).ker : Subgroup _) := by
      apply finite_of_finite_inter hi inf_le_left
      rw [← inf_assoc,inf_eq_left.mpr hl]
      exact hf
    have := finite_tupleFix_of_map (pull π) ht v h
    exact Set.finite_coe_iff.mpr ((Set.toFinite (tupleFix Tₙ v : Set (Pt (A ⧸ Rₙ)))).image (inc Rₙ))

/-- Journal Corollary 4.14. For semisimple K° the four stability
conditions agree, including the existence test on the closed fibre. -/
theorem corollary_4_14 [_root_.IsReduced B] (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
  (hk : (pull π).ker = Cₙ)
    (hss : radicalPoints k ((A ⧸ K) ⧸ D₀) = ⊥)
    (n : ℕ) (hn : 0 < n) (v : Fin n → Pt (A ⧸ Rₙ)) :
    let X := orbitFibre (inc Rₙ) (pull π) Tₙ v
    let P := StableTuple (V K) (inc Rₙ ∘ v)
    (P ↔ StableTuple ((Tₙ).map (pull π)) (pull π ∘ v)) ∧
    (P ↔ ClosedSet X ∧ ∃ w ∈ X, StableTuple (V K) w) ∧
    (P ↔ ∀ w ∈ X, StableTuple (V K) w) := by
  intro X P
  have c := stable_comparison hG K hK π hs hk hss n hn
  have same : ∀ w ∈ X, P ↔ StableTuple (V K) w := by
    rintro _ ⟨w,⟨g,hg,e⟩,rfl⟩
    refine (c v).trans (Iff.trans ?_ (c w).symm)
    have hz : Finite ((Tₙ).map (pull π) ⊓ center (Pt B) : Subgroup _) := by
      have := (comap_mk_hopfIdeal_properties (k := k) K D₀).1
      obtain ⟨_,_,_,hperf,hc,_⟩ := semisimple_actor K hK hss
      rw [image_action_kernel (pull π) hperf (hk.trans hc)]
      infer_instance
    rw [stable_iff hz,stable_iff hz]
    refine and_congr (closed_conj hg e) ?_
    let U := (Tₙ).map (pull π)
    have he : (tupleFix U (pull π ∘ v)).map (MulAut.conj g) = tupleFix U (pull π ∘ w) := by
      rw [map_tupleFix_eq _ (MulAut.conj g).injective,
        mem_normalizer_iff_map_conj_eq.mp (le_normalizer hg),e]
      rfl
    rw [← he]
    exact (Subgroup.equivMapOfInjective _ (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).finite_iff
  have hmem := mem_orbitFibre (inc Rₙ) (pull π) Tₙ v
  exact ⟨c v,⟨fun h => ⟨(theorem_4_12 hG K hK π hs hk n hn v).2.1.mp h.1,_,hmem,h⟩,
    by rintro ⟨_,w,hw,h⟩; exact (same w hw).mpr h⟩,
    fun h w hw => (same w hw).mp h,fun h => h _ hmem⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
