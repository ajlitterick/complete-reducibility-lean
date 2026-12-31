import AlgGroups.LinearAlgebra.FiniteSupplements.Abelian

/-! # Finite orbit actions in the descent of a finite supplement

The automorphisms of an algebraic closure act with finite orbits on
the geometric points of affine groups of finite type.
-/

open Subgroup
universe u v w
namespace AlgebraicGeometry.GroupScheme

structure FiniteOrbitAction (Γ : Type v) (G : Type u) [Group Γ] [Group G] where
  act : Γ → G →* G
  one : ∀ x, act 1 x = x
  mul : ∀ γ δ x, act (γ * δ) x = act γ (act δ x)
  finite : ∀ x, (Set.range fun γ => act γ x).Finite

namespace FiniteOrbitAction

variable {Γ : Type v} {G : Type u} {Q : Type w} [Group Γ] [Group G] [Group Q]
  (ρ : FiniteOrbitAction Γ G) (σ : FiniteOrbitAction Γ Q)

def Stable (H : Subgroup G) : Prop := ∀ γ, ∀ x ∈ H, ρ.act γ x ∈ H

def HasStableReps (H : Subgroup G) : Prop :=
  ∃ S : Subgroup G, Finite S ∧ ρ.Stable S ∧ MeetsCosets H S

def equiv (γ : Γ) : G ≃* G where
  toFun := ρ.act γ
  map_mul' := map_mul _
  invFun := ρ.act γ⁻¹
  left_inv x := by rw [← ρ.mul,inv_mul_cancel,ρ.one]
  right_inv x := by rw [← ρ.mul,mul_inv_cancel,ρ.one]

theorem equiv_apply (γ : Γ) (x : G) : ρ.equiv γ x = ρ.act γ x := rfl

theorem finite_orbit_union (S : Set G) (hs : S.Finite) :
    {x | ∃ γ, ∃ y ∈ S, ρ.act γ y = x}.Finite := by
  refine (hs.biUnion (fun y _ => ρ.finite y)).subset ?_
  rintro _ ⟨γ,y,hy,rfl⟩
  exact Set.mem_biUnion hy (Set.mem_range_self _)

def restrict (H : Subgroup G) (h : ρ.Stable H) : FiniteOrbitAction Γ H where
  act γ := ((ρ.act γ).comp H.subtype).codRestrict H fun x => h γ x x.property
  one x := Subtype.ext (ρ.one _)
  mul γ δ x := Subtype.ext (ρ.mul γ δ x)
  finite x := by
    refine ((ρ.finite x.val).preimage (Set.injOn_of_injective H.subtype_injective)).subset ?_
    rintro _ ⟨γ,rfl⟩
    exact ⟨γ,rfl⟩

def quotient (H : Subgroup G) [H.Normal] (h : ρ.Stable H) : FiniteOrbitAction Γ (G ⧸ H) where
  act γ := QuotientGroup.map H H (ρ.act γ) (fun _ hx => h γ _ hx)
  one x := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg (QuotientGroup.mk' H) (ρ.one x)
  mul γ δ x := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg (QuotientGroup.mk' H) (ρ.mul γ δ x)
  finite x := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    refine ((ρ.finite x).image (QuotientGroup.mk' H)).subset ?_
    rintro _ ⟨γ,rfl⟩
    exact ⟨_,Set.mem_range_self γ,rfl⟩

variable {ρ σ} {H : Subgroup G} {L : Subgroup Q} {f : G →* Q}

theorem Stable.map (h : ρ.Stable H) (hf : ∀ γ x, f (ρ.act γ x) = σ.act γ (f x)) :
    σ.Stable (H.map f) := by
  rintro γ _ ⟨x,hx,rfl⟩
  exact ⟨_,h γ _ hx,hf _ _⟩

theorem Stable.comap (h : σ.Stable L) (hf : ∀ γ x, f (ρ.act γ x) = σ.act γ (f x)) :
    ρ.Stable (L.comap f) := by
  intro γ x hx
  rw [mem_comap,hf]
  exact h γ _ hx

theorem Stable.ker (hf : ∀ γ x, f (ρ.act γ x) = σ.act γ (f x)) : ρ.Stable f.ker := by
  intro γ x hx
  rw [MonoidHom.mem_ker,hf,MonoidHom.mem_ker.mp hx,map_one]

theorem Stable.center (h : ρ.Stable H) : ρ.Stable ((Subgroup.center H).map H.subtype) := by
  rintro γ _ ⟨x,hx,rfl⟩
  let he := (ρ.restrict H h).equiv γ
  refine ⟨he x,Subgroup.mem_center_iff.mpr fun y => ?_,rfl⟩
  obtain ⟨z,rfl⟩ := he.surjective y
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hx z]

end FiniteOrbitAction
end AlgebraicGeometry.GroupScheme
