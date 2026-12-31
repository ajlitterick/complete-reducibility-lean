import AlgGroups.Structure.Disconnected.FiniteAction.Normaliser
import AlgGroups.Structure.Disconnected.TorusData
import AlgGroups.Structure.Dynamic.ParabolicsInParabolic
import AlgGroups.Structure.Subgroups.NormaliserComponent
import AlgGroups.Structure.Tori.NormaliserComponent

/-! # Stable finite representatives from a stable maximal torus

We place the torus in the identity component.  The quotient by the
torus in the full normaliser is still finite.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj IsMulCommutative
universe u v
namespace AlgebraicGeometry.GroupScheme

variable {Γ : Type v} [Group Γ]
  {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation "P" => identityComponentIdeal k A

private theorem relIndex_normaliser {G B : Type u} [Group G] [Group B] (i : B →* G)
    (hi : Function.Injective i) [i.range.FiniteIndex] (T : Subgroup B)
    (h : T.relIndex (normalizer (T : Set B)) ≠ 0) :
    (T.map i).relIndex (normalizer (T.map i : Set G)) ≠ 0 := by
  let N := normalizer (T.map i : Set G)
  have hi' : i.range.relIndex N ≠ 0 := (inferInstance : (i.range.subgroupOf N).FiniteIndex).index_ne_zero
  have hc : N.comap i ≤ normalizer (T : Set B) := by
    intro x hx
    apply mem_normalizer_iff.mpr
    intro y
    simpa only [← map_inv, ← map_mul,mem_map_iff_mem hi] using
      (mem_normalizer_iff.mp (show i x ∈ N from hx) (i y))
  have hd : (T.map i).relIndex (N ⊓ i.range) ≠ 0 := by
    rw [inf_comm,← Subgroup.map_comap_eq,← relIndex_comap,comap_map_eq_self_of_injective hi]
    exact mt (relIndex_eq_zero_of_le_right hc) h
  exact relIndex_ne_zero_trans hd (by rw [inf_comm,inf_relIndex_right]; exact hi')

theorem stable_reps_of_torus (ρ : FiniteOrbitAction Γ (Pt A))
    (hr : IsReductive k (Spec[k] (A ⧸ P)))
    (I : Ideal (A ⧸ P)) [I.IsHopfIdeal k] (ht : IsMaxTorusIdeal k (A ⧸ P) I)
    (hs : ρ.Stable ((V I).map (inc P))) : ρ.HasStableReps (V P) := by
  have := ht.isDomain
  have hidx : (V I).relIndex (normalizer (V I : Set (Pt (A ⧸ P)))) ≠ 0 := by
    have h := relIndex_closureIdentity_ne_zero (normaliserPoints k I)
    have he : V (closureIdentityIdeal (normaliserPoints k I)) = V I := by
      ext x
      rw [mem_killSubgroup_iff,mem_killSubgroup_iff,
        MaxTorusNormaliser.component_eq_torus hr I ht]
    rw [he,(reduced_normaliser I).2,normaliser_points_eq] at h
    exact h
  have : (inc P).range.FiniteIndex := by
    rw [inc_range]
    exact ⟨index_killSubgroup_identityComponentIdeal_ne_zero⟩
  have hi := relIndex_normaliser (inc P) (kPointsPullHom_mk_injective P) (V I) hidx
  let J := I.comap (Ideal.Quotient.mk P)
  have ht' : IsMaxTorusIdeal k A J := ht.comap_identityComponentIdeal
  have : J.IsHopfIdeal k := ht'.isHopfIdeal
  have : IsDomain (A ⧸ J) := ht'.isDomain
  have hm : V J = (V I).map (inc P) := comap_points P I
  rw [← hm] at hs hi
  have : IsMulCommutative (V J) := by
    let e := torusPointsEquiv J ht'.isTorus
    exact ⟨⟨fun a b => e.injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
  have hp : ∀ n : ℕ, 0 < n → Function.Surjective fun x : V J => x ^ n := by
    intro n hn x
    obtain ⟨y,hy,he⟩ := CentreQuotient.exists_pow_eq_of_killsIdeal_torus J ht'.isTorus
      n hn x ((mem_killSubgroup_iff _ _).mp x.property)
    exact ⟨⟨y,(mem_killSubgroup_iff _ _).mpr hy⟩,Subtype.ext he⟩
  refine FiniteOrbitAction.abelian_normaliser hs hp hi (by rw [hm,← inc_range P]; exact map_le_range _ _) ?_
  rw [← normaliser_points_eq]
  intro g
  have hj : P ≤ J := fun a ha => show Ideal.Quotient.mk P a ∈ I by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact I.zero_mem
  obtain ⟨q,hq,hg⟩ := exists_mul_mem_normaliserPoints P ht' hj g⁻¹
    (fun _ hy => killsIdeal_identityComponentIdeal_conj _ hy)
  refine ⟨(q * g⁻¹)⁻¹,inv_mem hg,?_⟩
  rw [mul_inv_rev,inv_inv,inv_mul_cancel_left]
  exact (V P).inv_mem ((mem_killSubgroup_iff _ _).mpr hq)

end AlgebraicGeometry.GroupScheme
