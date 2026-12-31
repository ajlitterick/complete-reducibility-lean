import AlgGroups.Structure.Subgroups.NormalisedDerived
import CompleteReducibility.Relative.QuotientCriterion

/-!
# The identity component in Lemma 6.1 (1) and (2)

In this file both the domain of the restriction and the source of the
preimage are N°. The two component qualifications in the printed statement
do not hold in general. See the guide to the Lie algebra results.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "E" R:max => V (identityComponentIdeal k R)

section Connected

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I)
local notation "Nₐ" => A ⧸ Rₙ

omit [Algebra.FiniteType k B] in
private theorem component_reflect_levi (hI : IsReductive k (Spec[k] (A ⧸ I)))
    (π : B →ₐc[k] Nₐ) (hk : (pull π).ker = (centraliserPoints k I).comap (inc Rₙ))
    (c : Cocharacter k (Spec[k] Nₐ)) (hc : ∀ t, inc Rₙ (cocharEval c t) ∈ V I)
    {x : Pt Nₐ} (hx : x ∈ E Nₐ)
    (hl : pull π x ∈ leviSubgroup k k (cocharPush π c)) :
    x ∈ leviSubgroup k k c := by
  let Γ := E Nₐ ⊓ (leviSubgroup k k (cocharPush π c)).comap (pull π)
  let l : kˣ →* Pt Nₐ := ⟨⟨cocharEval c,cocharEval_one c⟩,cocharEval_mul c⟩
  let F := (⁅V I,V I⁆ ⊓ centraliserPoints k I : Subgroup (Pt A))
  have hf : ((inc Rₙ) ⁻¹' (F : Set (Pt A))).Finite :=
    (Set.finite_coe_iff.mp (finite_derived_inter I hI)).preimage
      (kPointsPullHom_mk_injective (k := k) Rₙ).injOn
  have hcomm (a : Pt Nₐ) (ha : a ∈ Γ) (b : Pt Nₐ) (hb : b ∈ l.range) :
      a * b * a⁻¹ * b⁻¹ ∈ (inc Rₙ) ⁻¹' (F : Set (Pt A)) := by
    obtain ⟨s,rfl⟩ := hb
    refine ⟨?_,?_⟩
    · have : ((identityComponentIdeal k Nₐ).comap (Ideal.Quotient.mk Rₙ)).IsHopfIdeal k :=
        isHopfIdeal_closureIdentityIdeal (normaliserPoints k I)
      have ha' : inc Rₙ a ∈ V (closureIdentityIdeal (normaliserPoints k I)) :=
        (comap_points Rₙ (identityComponentIdeal k Nₐ)).ge ⟨a,ha.1,rfl⟩
      obtain ⟨y,hy,hz⟩ := component_factor I hI ha'
      have he := (central_iff I _).mp hz _ (hc s)
      change inc Rₙ (a * cocharEval c s * a⁻¹ * (cocharEval c s)⁻¹) ∈ ⁅V I,V I⁆
      rw [map_mul,map_mul,map_mul,map_inv,map_inv]
      have he' : inc Rₙ a * inc Rₙ (cocharEval c s) * (inc Rₙ a)⁻¹ =
          y * inc Rₙ (cocharEval c s) * y⁻¹ := by
        calc
          _ = y * ((y⁻¹ * inc Rₙ a) * inc Rₙ (cocharEval c s)) * (inc Rₙ a)⁻¹ := by group
          _ = _ := by rw [he.eq]; group
      rw [he']
      exact commutator_mem_commutator (commutator_le_self _ hy) (hc s)
    · have e := (mem_leviSubgroup_iff_commute (cocharPush π c) _).mp (mem_comap.mp ha.2) s
      apply mem_comap.mp
      rw [← hk,MonoidHom.mem_ker]
      change pull π (a * cocharEval c s * a⁻¹ * (cocharEval c s)⁻¹) = 1
      rw [map_mul,map_mul,map_mul,map_inv,map_inv,← push_eval,e.symm,mul_inv_cancel_right,mul_inv_cancel]
  have : (cocharImageIdeal k c).IsPrime := RingHom.ker_isPrime _
  have hle : closureIdentityIdeal l.range ≤ cocharImageIdeal k c := by
    refine closureIdentityIdeal_le _ _ ?_ (killsIdeal_one _)
    intro a ha
    exact (mem_cocharImageIdeal_iff c a).mpr fun t =>
      (mem_vanishingIdeal_iff k Nₐ _ a).mp ha _ ⟨t,rfl⟩
  exact (mem_leviSubgroup_iff_commute c x).mpr fun t =>
    (commute_of_mem_killSubgroup_closureIdentityIdeal hf hcomm (show x ∈ Γ from ⟨hx,hl⟩)
      (show cocharEval c t ∈ V (closureIdentityIdeal l.range) from
        (mem_killSubgroup_iff _ _).mpr fun a ha =>
          killsIdeal_cocharImageIdeal_cocharEval c t a (hle ha))).eq.symm

private theorem component_reflect_parabolic (hI : IsReductive k (Spec[k] (A ⧸ I)))
    [_root_.IsReduced B] (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I).comap (inc Rₙ))
    (c : Cocharacter k (Spec[k] Nₐ)) (hc : ∀ t, inc Rₙ (cocharEval c t) ∈ V I)
    {x : Pt Nₐ} (hx : x ∈ E Nₐ)
    (hp : pull π x ∈ parSubgroup k k (cocharPush π c)) :
    x ∈ parSubgroup k k c := by
  obtain ⟨l,v,hl,hv,he⟩ := exists_levi_mul_unipotent _ ((killsIdeal_parabolic_iff k _).mpr hp)
  obtain ⟨u,hu,rfl⟩ := lift_uni π hs c ((killsIdeal_unipotent_iff k _).mp hv)
  have hu0 : u ∈ E Nₐ := by
    have : (dynamicUnipotentIdeal k Nₐ c).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_dynamicUnipotent _)
    exact (mem_killSubgroup_iff _ _).mpr fun a ha =>
      (killsIdeal_unipotent_iff k _).mpr hu a (identityComponentIdeal_le_of_isPrime _ ha)
  have h : x * u⁻¹ ∈ leviSubgroup k k c := by
    apply component_reflect_levi I hI π hk c hc (mul_mem hx (inv_mem hu0))
    rw [map_mul,map_inv,he,mul_inv_cancel_right]
    exact (killsIdeal_levi_iff k _).mp hl
  have hup := (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
  simpa using mul_mem (leviSubgroup_le_parSubgroup c k h) hup

end Connected

private theorem component_image_preimage (f : B →ₐc[k] A)
    (hs : Function.Surjective (pull f)) (P : Subgroup (Pt A)) (Q : Subgroup (Pt B))
    (hp : ∀ x ∈ P, pull f x ∈ Q) (hr : ∀ x ∈ E A, pull f x ∈ Q → x ∈ P) :
    (P ⊓ E A : Subgroup _).map (pull f) = Q ⊓ E B ∧
    (Q ⊓ E B : Subgroup _).comap (pull f) ⊓ E A = P ⊓ E A := by
  have he (x : Pt A) (hx : x ∈ E A) : pull f x ∈ E B := by
    have hj : identityComponentIdeal k B ≤ imageHopfIdeal f (identityComponentIdeal k A) :=
      identityComponentIdeal_le_of_isPrime _
    exact (mem_killSubgroup_iff _ _).mpr fun a ha =>
      (mem_killSubgroup_iff _ _).mp hx (f a) (Ideal.Quotient.eq_zero_iff_mem.mp (hj ha))
  constructor
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨hp x hx.1,he x hx.2⟩
    · rintro y ⟨hy,hy'⟩
      obtain ⟨x,hx,rfl⟩ := component_le_image f hs hy'
      exact ⟨x,⟨hr x hx hy,hx⟩,rfl⟩
  · exact le_antisymm (fun x hx => ⟨hr x hx.2 hx.1.1,hx.2⟩)
      fun x hx => ⟨⟨hp x hx.1,he x hx.2⟩,hx.2⟩

variable (K : Ideal A) [K.IsHopfIdeal k]
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "X₀" => Subgroup.map (inc K) (V D₀)
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Nₐ" => A ⧸ Rₙ

set_option maxHeartbeats 800000 in
/-- Corrected Lemma 6.1 (1) and (2). The cocharacter c of N takes
values in K°. The image and preimage use the restriction π : N° → Q°. -/
theorem lemma_6_1_1_2_corrected (_hG : IsReductive k (Spec[k] A))
    (hK : IsReductive k (Spec[k] (A ⧸ K))) [_root_.IsReduced B]
    (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (c : Cocharacter k (Spec[k] Nₐ)) (hc : ∀ t, inc Rₙ (cocharEval c t) ∈ X₀) :
    let P := parSubgroup k k c
    let L := leviSubgroup k k c
    let P' := parSubgroup k k (cocharPush π c) ⊓ E B
    let L' := leviSubgroup k k (cocharPush π c) ⊓ E B
    (P ⊓ E Nₐ : Subgroup _).map (pull π) = P' ∧
    (L ⊓ E Nₐ : Subgroup _).map (pull π) = L' ∧
    P'.comap (pull π) ⊓ E Nₐ = P ⊓ E Nₐ ∧
    L'.comap (pull π) ⊓ E Nₐ = L ⊓ E Nₐ := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have hI := isReductive_of_bialgEquiv e (isReductive_quotient_identityComponentIdeal hK)
  rw [← comap_points K D₀] at hc
  have hp := component_image_preimage π hs (parSubgroup k k c) (parSubgroup k k (cocharPush π c))
    (fun _ => kPointsPullHom_mem_parSubgroup_cocharPush π c)
    (fun _ => component_reflect_parabolic I₀ hI π hs hk c hc)
  have hl := component_image_preimage π hs (leviSubgroup k k c) (leviSubgroup k k (cocharPush π c))
    (fun _ => kPointsPullHom_mem_leviSubgroup_cocharPush π c)
    (fun _ => component_reflect_levi I₀ hI π hk c hc)
  exact ⟨hp.1,hl.1,hp.2,hl.2⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
