import AlgGroups.Structure.Disconnected.ComponentIndex
import AlgGroups.Structure.Disconnected.FiniteSupplements.Lift
import AlgGroups.Structure.Disconnected.TorusData
import AlgGroups.Structure.Subgroups.FiniteIndex
import AlgGroups.Structure.Subgroups.NestedPoints

/-! # Finite lifts for groups with unipotent identity component

The case of unipotent identity component in the affine finite lifting theorem.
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

open NilpotentH1

private theorem torsion_unipotent [_root_.IsReduced A]
    (hU : IsUnipotent k (Spec[k] A)) (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    IsMulTorsion (Pt A) := by
  obtain ⟨m,θ,_,hinj,_,_,h1,h2⟩ := exists_unitriangular_presentation hU
  intro x
  have hlt : m + 1 < p ^ (m + 1) := Nat.lt_pow_self hp.out.one_lt
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ (m + 1),by omega,hinj ?_⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    exact Subsingleton.elim _ _
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hb : IsBanded 1 (θ x - 1) := by
    intro i j hij
    rw [Matrix.sub_apply]
    rcases lt_trichotomy j i with h | h | h
    · rw [h2 x i j h,Matrix.one_apply_ne h.ne',sub_zero]
    · rw [h,h1 x,Matrix.one_apply_eq,sub_self]
    · omega
  have he : θ (x ^ p ^ (m + 1)) = (1 + (θ x - 1)) ^ p ^ (m + 1) := by
    rw [map_pow,add_sub_cancel]
  rw [he,add_pow_char_pow_of_commute p (m + 1) (Commute.one_left _),one_pow,
    pow_eq_zero_of_le (by omega) hb.pow_eq_zero,add_zero,map_one]

set_option maxHeartbeats 600000 in
theorem unipotent_components
    (hu : IsUnipotent k (Spec[k] (A ⧸ identityComponentIdeal k A))) :
    ∃ S : Subgroup (Pt A), Finite S ∧ MeetsCosets (V (identityComponentIdeal k A)) S := by
  let I := identityComponentIdeal k A
  let H := V I
  have : H.Normal := normal_killSubgroup_identityComponentIdeal
  have : H.FiniteIndex := ⟨index_killSubgroup_identityComponentIdeal_ne_zero⟩
  let e : Pt (A ⧸ I) ≃* H := (MonoidHom.ofInjective
    (kPointsPullHom_mk_injective I)).trans (MulEquiv.subgroupCongr (inc_range I))
  have : Group.IsNilpotent H := (Group.isNilpotent_congr e).mp (isNilpotent_kPoints hu)
  apply lift_unipotent H
  obtain ⟨p,hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpr | rfl
  · left
    have : Fact p.Prime := ⟨hpr⟩
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (torsion_unipotent hu p y)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,he,map_one]⟩
  · right
    have : CharZero k := CharP.charP_to_charZero k
    intro m hm
    have he : (fun x : H => x ^ m) = e ∘ (fun x => x ^ m) ∘ e.symm := by ext1; simp
    rw [he]
    exact e.bijective.comp ((pow_bijective_kPoints hu (n := m) (by exact_mod_cast hm.ne')).comp
      e.symm.bijective)

theorem torus_or_unipotent :
    (∃ (I : Ideal A) (_ : I.IsHopfIdeal k), IsMaxTorusIdeal k A I ∧
      ∃ x : Pt A, KillsIdeal k A I x ∧ x ≠ 1) ∨
    IsUnipotent k (Spec[k] (A ⧸ identityComponentIdeal k A)) := by
  let J := identityComponentIdeal k A
  by_cases h : ∀ x : Pt (A ⧸ J), jordanSemisimple x = 1
  · right
    apply isUnipotent_iff_forall_isUnipotentPoint.mpr
    intro g
    have he := jordan_mul g
    rw [h,one_mul] at he
    exact he.symm ▸ isUnipotentPoint_jordanUnipotent g
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨I,hI,hd,ht,hy,hm⟩ :=
    exists_maximalTorus_mem_of_isSemisimple _ (isSemisimplePoint_jordanSemisimple x)
  have ht' := ((isMaxTorusIdeal_iff I).mpr ⟨ht,hm⟩).comap_identityComponentIdeal
  refine Or.inl ⟨_,ht'.isHopfIdeal,ht',inc J (jordanSemisimple x),fun a ha => hy _ ha,?_⟩
  exact fun h1 => hx (kPointsPullHom_mk_injective J (h1.trans (map_one _).symm))

end AlgebraicGeometry.GroupScheme
