import AlgGroups.LinearAlgebra.FiniteSupplements.Abelian
import AlgGroups.Structure.Borel.NilpotentH1

/-! # Lifting finite groups through tori and central unipotent layers

Lifting a finite subgroup through a torus or a central layer of a
unipotent group, for the finite supplement in Lemma 3.1.
-/
open Subgroup
open scoped IsMulCommutative

namespace AlgebraicGeometry.GroupScheme
variable {G Q U : Type*} [Group G] [Group Q] [Group U]

theorem lift_finite (f : G →* Q) (hf : Function.Surjective f)
    (F : Subgroup Q) [Finite F] [IsMulCommutative U] (e : U ≃* f.ker)
    (hu : IsMulTorsion U ∨ ∀ n : ℕ, 0 < n → Function.Surjective fun x : U => x ^ n) :
    ∃ S : Subgroup G, Finite S ∧ S.map f = F := by
  let L := F.comap f
  let J := f.ker.subgroupOf L
  have hl : f.ker ≤ L := fun x hx => show f x ∈ F from (MonoidHom.mem_ker.mp hx).symm ▸ F.one_mem
  let i := e.trans (subgroupOfEquivOfLe hl).symm
  have : J.FiniteIndex := by
    let p : L →* F := (f.comp L.subtype).codRestrict F (fun x => x.property)
    have hj : J = p.ker := by
      ext x
      exact (Subtype.ext_iff (a1 := p x) (a2 := 1)).symm
    rw [hj]
    infer_instance
  have : IsMulCommutative J := ⟨⟨fun a b => i.symm.injective (by
    rw [map_mul,map_mul,mul_comm])⟩⟩
  have step : IsMulTorsion J ∨ Function.Surjective fun x : J => x ^ J.index := by
    rcases hu with ht | hd
    · left
      intro x
      obtain ⟨u,rfl⟩ := i.surjective x
      obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht u)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,h,map_one]⟩
    · right
      intro x
      obtain ⟨u,hu⟩ := hd J.index index_pos (i.symm x)
      exact ⟨i u,by simpa only [map_pow, MulEquiv.apply_symm_apply] using congrArg i hu⟩
  obtain ⟨S,hS,hs⟩ := lift_abelian J step
  refine ⟨S.map L.subtype, (S.equivMapOfInjective L.subtype L.subtype_injective).finite_iff.mp hS, le_antisymm (map_le_iff_le_comap.mpr
    (map_subtype_le S)) ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨z,hz,he⟩ := hs ⟨x,hy⟩
  change f (x⁻¹ * z.val) = 1 at he
  rw [map_mul,map_inv,inv_mul_eq_one] at he
  exact ⟨z.val,⟨z,hz,rfl⟩,he.symm⟩

theorem lift_unipotent (H : Subgroup G) [H.Normal] [H.FiniteIndex] [Group.IsNilpotent H]
    (hp : IsMulTorsion H ∨ ∀ n : ℕ, 0 < n → Function.Bijective fun x : H => x ^ n) :
    ∃ S : Subgroup G, Finite S ∧ MeetsCosets H S := by
  suffices ∀ n : ℕ, ∀ {G' : Type _} [Group G'] (L : Subgroup G') [L.Normal] [L.FiniteIndex]
      [Group.IsNilpotent L], Group.nilpotencyClass L ≤ n →
      (IsMulTorsion L ∨ ∀ m : ℕ, 0 < m → Function.Bijective fun x : L => x ^ m) →
      ∃ S : Subgroup G', Finite S ∧ MeetsCosets L S from
    this _ H le_rfl hp
  intro n
  induction n with
  | zero =>
    intro G' _ L _ _ _ hn _
    have := Group.nilpotencyClass_zero_iff_subsingleton.mp (Nat.eq_zero_of_le_zero hn)
    have := (finite_iff_finite_and_finiteIndex L).mpr ⟨inferInstance,inferInstance⟩
    exact ⟨⊤,inferInstance,fun g => ⟨g,trivial,by simp⟩⟩
  | succ n ih =>
    intro G' _ L hL _ _ hn h
    let Z := (center L).map L.subtype
    let f := QuotientGroup.mk' Z
    have hf : Function.Surjective f := QuotientGroup.mk_surjective
    have hk : f.ker = Z := QuotientGroup.ker_mk' _
    have he : (f.comp L.subtype).ker = center L := by
      change f.ker.comap L.subtype = _
      rw [hk]
      exact comap_map_eq_self_of_injective L.subtype_injective _
    let e : L ⧸ center L ≃* L.map f :=
      (QuotientGroup.quotientMulEquivOfEq he.symm).trans
        ((QuotientGroup.quotientKerEquivRange (f.comp L.subtype)).trans
          (MulEquiv.subgroupCongr (by rw [MonoidHom.range_comp,range_subtype])))
    have := hL.map f hf
    have := FiniteIndex.map_of_surjective L hf
    have := Group.nilpotent_of_surjective e.toMonoidHom e.surjective
    have hclass := Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective
    rw [Group.nilpotencyClass_quotient_center] at hclass
    have hq : IsMulTorsion (L.map f) ∨ ∀ m : ℕ, 0 < m →
        Function.Bijective fun x : L.map f => x ^ m := by
      rcases h with ht | hd
      · left
        rintro ⟨_,x,hx,rfl⟩
        obtain ⟨m,hm,hx'⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht ⟨x,hx⟩)
        refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,Subtype.ext ?_⟩
        change f x ^ m = 1
        rw [← map_pow,show x ^ m = 1 from congrArg Subtype.val hx',map_one]
      · right
        intro m hm
        have hb := NilpotentH1.pow_bijective_quotient (hd m hm)
        have eq : (fun x : L.map f => x ^ m) =
            e ∘ (fun x => x ^ m) ∘ e.symm := by ext1; simp
        rw [eq]
        exact e.bijective.comp (hb.comp e.symm.bijective)
    obtain ⟨F,hF,hcov⟩ := ih (L.map f) (by omega) hq
    let z := ((center L).equivMapOfInjective L.subtype L.subtype_injective).trans
      (MulEquiv.subgroupCongr hk.symm)
    have hz : IsMulTorsion (center L) ∨ ∀ m : ℕ, 0 < m →
        Function.Surjective fun x : center L => x ^ m := by
      rcases h with ht | hd
      · left
        intro x
        obtain ⟨m,hm,hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht x)
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,Subtype.ext hx⟩
      · exact Or.inr fun m hm => (NilpotentH1.pow_bijective_centre (hd m hm)).2
    obtain ⟨S,hS,rfl⟩ := lift_finite f hf F z hz
    refine ⟨S,hS,fun g => ?_⟩
    obtain ⟨_,⟨x,hx,rfl⟩,he'⟩ := hcov (f g)
    refine ⟨x,hx,?_⟩
    have hkl : f.ker ≤ L := hk.le.trans (map_subtype_le _)
    rw [← map_inv,← map_mul] at he'
    exact (show (L.map f).comap f ≤ L from (comap_map_eq_self hkl).le) he'

end AlgebraicGeometry.GroupScheme
