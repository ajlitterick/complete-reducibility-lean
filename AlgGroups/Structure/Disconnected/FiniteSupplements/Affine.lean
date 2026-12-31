import AlgGroups.Structure.Disconnected.FiniteSupplements.Torus
import AlgGroups.Structure.Subgroups.ReducedNormaliser

/-! # Brion’s finite subgroup lifting theorem for affine groups

Brion 1.1 for the affine groups over an algebraically closed field
needed by GLR Lemma 3.1. Work on geometric points of reduced models.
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

private theorem normaliser_step [_root_.IsReduced A]
    (I : Ideal A) [I.IsHopfIdeal k] (ht : IsMaxTorusIdeal k A I)
    (hx : ∃ x : Pt A, KillsIdeal k A I x ∧ x ≠ 1)
    (ih : ∀ (B : Type u) [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
      [_root_.IsReduced B], algDim B < algDim A → HasFiniteReps k B) : HasFiniteReps k A := by
  have := ht.isDomain
  let J := vanishingIdeal k A (normaliserPoints k I)
  obtain ⟨hle,he⟩ := reduced_normaliser (k := k) I
  let L := Ideal.map (Ideal.Quotient.mk J) I
  have hL := ht.map_mk J hle
  have : L.IsHopfIdeal k := hL.isHopfIdeal
  have hn : ∀ g x : Pt (A ⧸ J), KillsIdeal k _ L x → KillsIdeal k _ L (g * x * g⁻¹) := by
    intro g x h
    have hg : inc J g ∈ normaliserPoints k I := by
       exact he.le <| (mem_killSubgroup_iff J _).mpr (killsIdeal_kPointsPullHom_mk J g)
    rw [killsIdeal_map_mk_iff] at h ⊢
    rw [map_mul,map_mul,map_inv]
    exact ((mem_normaliserPoints_iff I _).mp hg _ h).1
  have hex : ∃ x : Pt (A ⧸ J), KillsIdeal k _ L x ∧ x ≠ 1 := by
    obtain ⟨x,hx,hne⟩ := hx
    obtain ⟨y,rfl⟩ := exists_kPointsPullHom_mk_eq J (g := x) (fun a ha => hx a (hle ha))
    exact ⟨y,(killsIdeal_map_mk_iff J I _).mpr hx,fun e => hne (by rw [e,map_one])⟩
  have : Nontrivial A := (Bialgebra.counitAlgHom k A).domain_nontrivial
  have hi : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp ht.isDomain
  have hd := algDim_quotient_le (k := k) J (ne_top_of_le_ne_top hi.ne_top hle)
  obtain ⟨F,hF,hcov⟩ := torus_step L hL.toIsTorusIdeal hex hn
    (fun B _ _ _ _ h => ih B (lt_of_lt_of_le h hd))
  refine ⟨F.map (inc J),(F.equivMapOfInjective _ (kPointsPullHom_mk_injective J)).finite_iff.mp hF,
    fun g => ?_⟩
  let P := identityComponentIdeal k A
  have hi : P ≤ I := identityComponentIdeal_le_of_isPrime I
  obtain ⟨q,hq,hg⟩ := exists_mul_mem_normaliserPoints P ht hi g⁻¹
    (fun _ hy => killsIdeal_identityComponentIdeal_conj _ hy)
  have hh : g * q⁻¹ ∈ V J := by rw [he,← inv_inv g,← mul_inv_rev]; exact inv_mem hg
  obtain ⟨y,hy⟩ := exists_kPointsPullHom_mk_eq J ((mem_killSubgroup_iff J _).mp hh)
  obtain ⟨s,hs,hys⟩ := hcov y
  refine ⟨inc J s,⟨s,hs,rfl⟩,?_⟩
  have hmem : inc J (y⁻¹ * s) ∈ V P := component_maps_into J hys
  rw [map_mul,map_inv,hy,mul_inv_rev,inv_inv, mul_assoc] at hmem
  exact ((V P).mul_mem_cancel_left ((mem_killSubgroup_iff _ _).mpr hq)).mp hmem

/-- A finite subgroup meeting all components, hence surjecting onto
any finite algebraic quotient. -/
theorem brion_affine (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A] : HasFiniteReps k A := by
  induction hn : algDim A using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases torus_or_unipotent (k := k) (A := A) with ⟨I,_,ht,hx⟩ | hu
    · exact normaliser_step I ht hx (fun B _ _ _ _ h => ih _ (h.trans_eq hn) B rfl)
    · exact unipotent_components hu

end AlgebraicGeometry.GroupScheme
