import AlgGroups.Structure.CentreQuotient.Basic
import AlgGroups.Structure.Disconnected.ComponentMaps
import AlgGroups.Structure.Disconnected.FiniteSupplements.Unipotent
import AlgGroups.Structure.Radical.RadicalImage

/-! # Reduction of the lifting problem modulo a normal torus

Passage through a normal torus in the affine case of Brion 1.1.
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

variable (k A) in
def HasFiniteReps : Prop :=
  ∃ S : Subgroup (Pt A), Finite S ∧ MeetsCosets (V (identityComponentIdeal k A)) S

theorem torus_step [_root_.IsReduced A] (I : Ideal A) [I.IsHopfIdeal k]
    (ht : IsTorusIdeal k A I) (hx : ∃ x : Pt A, KillsIdeal k A I x ∧ x ≠ 1)
    (hn : ∀ g x : Pt A, KillsIdeal k A I x → KillsIdeal k A I (g * x * g⁻¹))
    (ih : ∀ (B : Type u) [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
      [_root_.IsReduced B], algDim B < algDim A → HasFiniteReps k B) : HasFiniteReps k A := by
  have := ht.isDomain
  obtain ⟨B,_,_,_,_,f,_,hs,hk,hd⟩ := exists_affine_quotient_of_normal I hn
  let p := kPointsPullHom (k := k) f
  have hsur : Function.Surjective p := hs
  have hker : p.ker = V I := SetLike.ext fun x => (MonoidHom.mem_ker.trans (hk x)).trans (mem_killSubgroup_iff _ _).symm
  have hd' : algDim B < algDim A := by
    have hp : algDim (A ⧸ I) ≠ 0 := by
      intro h
      obtain ⟨x,hx,hne⟩ := hx
      obtain ⟨y,rfl⟩ := exists_kPointsPullHom_mk_eq I hx
      exact hne (by rw [eq_one_of_algDim_eq_zero_of_isDomain (k := k) h y,map_one])
    have he :=  @hd (inferInstanceAs (_root_.IsReduced (A ⧸ I)))
    omega
  obtain ⟨F,hF,hcov⟩ := ih B hd'
  have : IsMulCommutative (V I) := by
    let e := torusPointsEquiv I ht.isTorus
    exact ⟨⟨fun a b => e.injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
  have hdiv : ∀ m : ℕ, 0 < m → Function.Surjective fun x : V I => x ^ m := by
    intro m hm x
    obtain ⟨y,hy,he⟩ := CentreQuotient.exists_pow_eq_of_killsIdeal_torus I ht.isTorus m hm x ((mem_killSubgroup_iff _ _).mp x.property)
    exact ⟨⟨y,(mem_killSubgroup_iff _ _).mpr hy⟩,Subtype.ext he⟩
  obtain ⟨S,hS,rfl⟩ := lift_finite p hsur F (MulEquiv.subgroupCongr hker.symm) (Or.inr hdiv)
  refine ⟨S,hS,fun g => ?_⟩
  obtain ⟨_,⟨s,hs',rfl⟩,he⟩ := hcov (p g)
  have hh := component_le_image f hsur he
  have hle : p.ker ≤ V (identityComponentIdeal k A) := by
    rw [hker]
    have hi : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp ht.isDomain
    intro x h
    rw [mem_killSubgroup_iff] at h ⊢
    exact fun a ha => h a (identityComponentIdeal_le_of_isPrime I ha)
  change (p g)⁻¹ * p s ∈ (V (identityComponentIdeal k A)).map p at hh
  rw [← map_inv,← map_mul] at hh
  exact ⟨s,hs',(comap_map_eq_self hle).le hh⟩

end AlgebraicGeometry.GroupScheme
