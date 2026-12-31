import AlgGroups.Structure.Disconnected.FiniteAction.Norm

/-! # Finite representatives invariant under field automorphisms -/

open Subgroup
open scoped IsMulCommutative
universe u v w
namespace AlgebraicGeometry.GroupScheme.FiniteOrbitAction

variable {Γ : Type v} {G : Type u} {Q : Type w} [Group Γ] [Group G] [Group Q]
  {ρ : FiniteOrbitAction Γ G} {σ : FiniteOrbitAction Γ Q} {H L : Subgroup G}

theorem finite_generators [H.FiniteIndex] (hL : ρ.Stable L) (h : MeetsCosets H L) :
    ∃ S : Subgroup G, Group.FG S ∧ ρ.Stable S ∧ S ≤ L ∧ MeetsCosets H S := by
  have hs : ∀ q : G ⧸ H, ∃ x ∈ L, (x : G ⧸ H) = q := by
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x,hx,hg⟩ := h g
    exact ⟨x,hx,(QuotientGroup.eq.mpr hg).symm⟩
  choose r hr he using hs
  let R := {x | ∃ γ, ∃ y ∈ Set.range r, ρ.act γ y = x}
  let S := Subgroup.closure R
  have : Finite R := ρ.finite_orbit_union (Set.range r) (Set.finite_range r)
  refine ⟨S,inferInstanceAs (IsMulFG (Subgroup.closure R)),?_,?_,fun g => ?_⟩
  · intro γ
    change S ≤ S.comap (ρ.act γ)
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨δ,y,hy,rfl⟩
    exact Subgroup.subset_closure (show ρ.act γ (ρ.act δ y) ∈ R from ⟨γ*δ,y,hy,ρ.mul _ _ _⟩)
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨γ,_,⟨q,rfl⟩,rfl⟩
    exact hL _ _ (hr q)
  · exact ⟨r g,Subgroup.subset_closure ⟨1,r g,Set.mem_range_self _,ρ.one _⟩,
      QuotientGroup.eq.mp (he g).symm⟩

private theorem reps_of_torsion [H.FiniteIndex] [IsMulCommutative H]
    (hL : ρ.Stable L) (h : MeetsCosets H L)
    (ht : ∀ x ∈ L, x ∈ H → IsOfFinOrder x) : ρ.HasStableReps H := by
  obtain ⟨S,hS,hst,hsl,hcov⟩ := finite_generators hL h
  let T := H.subgroupOf S
  have : T.FiniteIndex := inferInstanceAs (H.subgroupOf S).FiniteIndex
  have : IsMulFG T := Subgroup.fg_of_index_ne_zero T
  have : IsMulCommutative T := ⟨⟨fun a b => Subtype.ext (Subtype.ext
    (congrArg (fun z : H => z.val) (mul_comm (⟨a.val.val,a.property⟩ : H)
      ⟨b.val.val,b.property⟩)))⟩⟩
  have hf : Finite T := by
    apply CommGroup.finite_of_fg_isMulTorsion
    intro x
    obtain ⟨n,hn,hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht x.val.val (hsl x.val.property) x.property)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext (Subtype.ext hx)⟩
  exact ⟨S,(finite_iff_finite_and_finiteIndex T).mpr ⟨hf,inferInstance⟩,hst,hcov⟩

theorem abelian [H.Normal] [H.FiniteIndex] [IsMulCommutative H] (hh : ρ.Stable H)
    (hp : IsMulTorsion H ∨ ∀ n : ℕ, 0 < n → Function.Surjective fun x : H => x^n) :
    ρ.HasStableReps H := by
  rcases hp with ht | hd
  · refine reps_of_torsion (L := ⊤) (fun _ _ _ => trivial) (fun g => ⟨g,trivial,by simp⟩)
      (fun x _ hx => ?_)
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht ⟨x,hx⟩)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,congrArg Subtype.val he⟩
  obtain ⟨D⟩ := family hh
  exact reps_of_torsion (D.stable_kernel hh) (D.kernel_meets hd) D.torsion_kernel

theorem lift_finite (f : G →* Q) (hf : Function.Surjective f)
    (he : ∀ γ x, f (ρ.act γ x) = σ.act γ (f x)) (B : Subgroup Q) [Finite B]
    (hb : σ.Stable B) {U : Type*} [Group U] [IsMulCommutative U] (e : U ≃* f.ker)
    (hu : IsMulTorsion U ∨ ∀ n : ℕ, 0 < n → Function.Surjective fun x : U => x ^ n) :
    ∃ S : Subgroup G, Finite S ∧ ρ.Stable S ∧ S.map f = B := by
  let L := B.comap f
  let J := f.ker.subgroupOf L
  have hl : f.ker ≤ L := fun x hx => show f x ∈ B from (MonoidHom.mem_ker.mp hx).symm ▸ B.one_mem
  let i := e.trans (subgroupOfEquivOfLe hl).symm
  have : J.FiniteIndex := by
    let p : L →* B := (f.comp L.subtype).codRestrict B (fun x => x.property)
    have hj : J = p.ker := by
      ext x
      exact (Subtype.ext_iff (a1 := p x) (a2 := 1)).symm
    rw [hj]
    infer_instance
  have : IsMulCommutative J := ⟨⟨fun a b => i.symm.injective (by
    rw [map_mul,map_mul,mul_comm])⟩⟩
  have step : IsMulTorsion J ∨ ∀ n : ℕ, 0 < n → Function.Surjective fun x : J => x ^ n := by
    rcases hu with ht | hd
    · left
      intro x
      obtain ⟨u,rfl⟩ := i.surjective x
      obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht u)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,h,map_one]⟩
    · right
      intro n hn x
      obtain ⟨u,hu⟩ := hd n hn (i.symm x)
      exact ⟨i u,by simpa only [map_pow, MulEquiv.apply_symm_apply] using congrArg i hu⟩
  have hL : ρ.Stable L := hb.comap he
  have hJ : (ρ.restrict L hL).Stable J := fun γ x hx => Stable.ker he γ x.val hx
  obtain ⟨S,hS,hst,hs⟩ := abelian hJ step
  refine ⟨S.map L.subtype, (S.equivMapOfInjective L.subtype L.subtype_injective).finite_iff.mp hS,
    hst.map (fun _ _ => rfl),le_antisymm (map_le_iff_le_comap.mpr (map_subtype_le S)) ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨z,hz,h⟩ := hs ⟨x,hy⟩
  change f (x⁻¹ * z.val) = 1 at h
  rw [map_mul,map_inv,inv_mul_eq_one] at h
  exact ⟨z.val,⟨z,hz,rfl⟩,h.symm⟩

end AlgebraicGeometry.GroupScheme.FiniteOrbitAction
