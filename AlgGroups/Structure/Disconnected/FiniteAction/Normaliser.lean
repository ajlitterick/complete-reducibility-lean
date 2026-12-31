import AlgGroups.Structure.Disconnected.FiniteAction.Abelian

/-! # Stable representatives in the normaliser of a stable torus -/

open Subgroup
open scoped IsMulCommutative
universe u v
namespace AlgebraicGeometry.GroupScheme.FiniteOrbitAction

variable {Γ : Type v} {G : Type u} [Group Γ] [Group G]
  {ρ : FiniteOrbitAction Γ G} {H T : Subgroup G}

theorem Stable.normaliser (ht : ρ.Stable T) : ρ.Stable (normalizer (T : Set G)) := by
  intro γ x hx
  apply mem_normalizer_iff.mpr
  intro y
  have hi : ∀ z, ρ.act γ z ∈ T ↔ z ∈ T := by
    intro z
    refine ⟨fun h => ?_,ht _ _⟩
    simpa only [← ρ.mul, inv_mul_cancel, ρ.one] using ht γ⁻¹ _ h
  obtain ⟨z,rfl⟩ := (ρ.equiv γ).surjective y
  rw [equiv_apply, ← map_inv, ← map_mul, ← map_mul, hi,hi]
  exact mem_normalizer_iff.mp hx z

theorem abelian_normaliser [IsMulCommutative T] (ht : ρ.Stable T)
    (hp : ∀ n : ℕ, 0 < n → Function.Surjective fun x : T => x ^ n)
    (hi : T.relIndex (normalizer (T : Set G)) ≠ 0)
    (hle : T ≤ H) (hm : MeetsCosets H (normalizer (T : Set G))) :
    ρ.HasStableReps H := by
  let L := normalizer (T : Set G)
  let J := T.subgroupOf L
  have hj : T ≤ L := le_normalizer
  have : J.Normal := (normal_subgroupOf_iff_le_normalizer hj).mpr le_rfl
  have : J.FiniteIndex := ⟨hi⟩
  let i := (subgroupOfEquivOfLe hj).symm
  have : IsMulCommutative J :=
    ⟨⟨fun a b => i.symm.injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
  have hpow : ∀ n : ℕ, 0 < n → Function.Surjective fun x : J => x ^ n := by
    intro n hn x
    obtain ⟨u,hu⟩ := hp n hn (i.symm x)
    exact ⟨i u,by simpa only [map_pow, MulEquiv.apply_symm_apply] using congrArg i hu⟩
  have hJ : (ρ.restrict L ht.normaliser).Stable J := fun γ x hx => ht γ x.val hx
  obtain ⟨S,hS,hst,hs⟩ := abelian hJ (Or.inr hpow)
  refine ⟨S.map L.subtype, (S.equivMapOfInjective L.subtype L.subtype_injective).finite_iff.mp hS,
    hst.map (fun _ _ => rfl), fun g => ?_⟩
  obtain ⟨x,hx,hg⟩ := hm g
  obtain ⟨s,hs',he⟩ := hs ⟨x,hx⟩
  have hm' : x⁻¹ * s.val ∈ T := he
  exact ⟨s,⟨s,hs',rfl⟩,by simpa [mul_assoc] using H.mul_mem hg (hle hm')⟩

end AlgebraicGeometry.GroupScheme.FiniteOrbitAction
