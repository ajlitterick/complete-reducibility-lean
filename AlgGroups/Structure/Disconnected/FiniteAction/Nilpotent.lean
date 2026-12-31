import AlgGroups.Structure.Borel.NilpotentH1
import AlgGroups.Structure.Disconnected.FiniteAction.Abelian

/-! # Lifting stable finite representatives through a unipotent kernel -/

open Subgroup
open scoped IsMulCommutative
universe u v w
namespace AlgebraicGeometry.GroupScheme.FiniteOrbitAction

variable {Γ : Type v} {G : Type u} {Q : Type w} [Group Γ] [Group G] [Group Q]
  {ρ : FiniteOrbitAction Γ G} {σ : FiniteOrbitAction Γ Q}

theorem nilpotent {H : Subgroup G} [H.Normal] [H.FiniteIndex] [Group.IsNilpotent H]
    (hH : ρ.Stable H)
    (hp : IsMulTorsion H ∨ ∀ n : ℕ, 0 < n → Function.Bijective fun x : H => x ^ n) :
    ρ.HasStableReps H := by
  suffices ∀ n : ℕ, ∀ {G' : Type _} [Group G'] (L : Subgroup G') [L.Normal] [L.FiniteIndex]
      [Group.IsNilpotent L] (σ : FiniteOrbitAction Γ G'), σ.Stable L → Group.nilpotencyClass L ≤ n →
      (IsMulTorsion L ∨ ∀ m : ℕ, 0 < m → Function.Bijective fun x : L => x ^ m) →
      σ.HasStableReps L from
    this _ H ρ hH le_rfl hp
  intro n
  induction n with
  | zero =>
    intro G' _ L _ _ _ σ _ hn _
    have := Group.nilpotencyClass_zero_iff_subsingleton.mp (Nat.eq_zero_of_le_zero hn)
    have := (finite_iff_finite_and_finiteIndex L).mpr ⟨inferInstance,inferInstance⟩
    exact ⟨⊤,inferInstance,fun _ _ _ => trivial,fun g => ⟨g,trivial,by simp⟩⟩
  | succ n ih =>
    intro G' _ L hL _ _ σ hst hn h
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
    let τ := σ.quotient Z hst.center
    have heq : ∀ γ x, f (σ.act γ x) = τ.act γ (f x) := fun _ _ => rfl
    obtain ⟨F,hF,hstF,hcov⟩ := ih (L.map f) τ (hst.map heq) (by omega) hq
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
    obtain ⟨S,hS,hstS,rfl⟩ := lift_finite f hf heq F hstF z hz
    refine ⟨S,hS,hstS,fun g => ?_⟩
    obtain ⟨_,⟨x,hx,rfl⟩,he'⟩ := hcov (f g)
    refine ⟨x,hx,?_⟩
    have hkl : f.ker ≤ L := hk.le.trans (map_subtype_le _)
    rw [← map_inv,← map_mul] at he'
    exact (show (L.map f).comap f ≤ L from (comap_map_eq_self hkl).le) he'

/-- Lift a finite subgroup of the image, also meeting components lost
in passage to the image.  The kernel inside the identity component is
the unipotent group to which we apply the nilpotent argument. -/
theorem preimage_reps (f : G →* Q) (hf : Function.Surjective f)
    (he : ∀ γ x, f (ρ.act γ x) = σ.act γ (f x))
    {H : Subgroup G} [H.FiniteIndex] [H.Normal] (hh : ρ.Stable H)
    (h : σ.HasStableReps (H.map f)) [Group.IsNilpotent (H ⊓ f.ker : Subgroup G)]
    (hu : IsMulTorsion (H ⊓ f.ker : Subgroup G) ∨
      ∀ n : ℕ, 0 < n → Function.Bijective fun x : ↥(H ⊓ f.ker : Subgroup G) => x ^ n) :
    ρ.HasStableReps H := by
  obtain ⟨B,hB,hb,hcover⟩ := h
  let L := B.comap f
  let U := H ⊓ f.ker
  let J := U.subgroupOf L
  have hl : U ≤ L := fun x hx =>
    show f x ∈ B from (MonoidHom.mem_ker.mp hx.2).symm ▸ B.one_mem
  let i := (subgroupOfEquivOfLe hl).symm
  have : J.FiniteIndex := by
    have hi : H.relIndex L ≠ 0 := (inferInstance : (H.subgroupOf L).FiniteIndex).index_ne_zero
    have hd : f.ker.relIndex L ≠ 0 := by
      rw [relIndex_ker,show L.map f = B from Subgroup.map_comap_eq_self_of_surjective hf _]
      exact Nat.card_pos.ne'
    exact ⟨relIndex_inf_ne_zero hi hd⟩
  have : Group.IsNilpotent J := (Group.isNilpotent_congr i).mp inferInstance
  have step : IsMulTorsion J ∨ ∀ n : ℕ, 0 < n → Function.Bijective fun x : J => x ^ n := by
    rcases hu with ht | hd
    · left
      intro x
      obtain ⟨u,rfl⟩ := i.surjective x
      obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht u)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,h,map_one]⟩
    · right
      intro n hn
      have hx : (fun x : J => x^n) = i ∘ (fun x => x^n) ∘ i.symm := by ext1; simp
      rw [hx]
      exact i.bijective.comp ((hd n hn).comp i.symm.bijective)
  have hL : ρ.Stable L := hb.comap he
  have hJ : (ρ.restrict L hL).Stable J :=
    fun γ x hx => ⟨hh γ _ hx.1,Stable.ker he γ x.val hx.2⟩
  obtain ⟨S,hS,hst,hs⟩ := nilpotent hJ step
  refine ⟨S.map L.subtype, (S.equivMapOfInjective L.subtype L.subtype_injective).finite_iff.mp hS,
    hst.map (fun _ _ => rfl), fun g => ?_⟩
  obtain ⟨y,hy,u,hu,hf'⟩ := hcover (f g)
  have hv : g * u ∈ L := show f (g*u) ∈ B by rwa [map_mul,hf',mul_inv_cancel_left]
  obtain ⟨x,hx,he'⟩ := hs ⟨g*u,hv⟩
  have h' : (g*u)⁻¹ * x.val ∈ H := he'.1
  rw [mul_inv_rev,mul_assoc] at h'
  exact ⟨x,⟨x,hx,rfl⟩,(H.mul_mem_cancel_left (H.inv_mem hu)).mp h'⟩

end AlgebraicGeometry.GroupScheme.FiniteOrbitAction
