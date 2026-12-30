/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted to relative conjugation from the public complete-reducibility-lean library.
-/
import Papers.OnRelativeCompleteReducibility.ClosedOrbits.OrbitBoundary

/-! # Finite component extensions of orbit closures

The normal subgroup below lives in the source of the homomorphism.
It need not be normal in the ambient group of the tuples.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u w

namespace AlgebraicGeometry.GroupScheme

open DisconnectedKempf

namespace RelativeOrbit

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {I : Type w}
  {v w x : I → WithConv (A →ₐ[k] k)}

variable {C : Type*} [Group C] (p : C →* WithConv (A →ₐ[k] k)) (S : Subgroup C)

/-- A finite union of translates of a closed orbit is closed.
We use polynomial functions on the ambient tuple space. -/
theorem finite_union (hi : S.index ≠ 0) (h : InClosure p.range v x) :
    ∃ g : C, InClosure (S.map p) v (conjTuples I (p g)⁻¹ x) := by
  classical
  let : S.FiniteIndex := ⟨hi⟩
  let : Fintype (C ⧸ S) := Fintype.ofFinite _
  let r : C ⧸ S → C := Quotient.out
  by_contra! ht
  unfold InClosure at ht
  push Not at ht
  choose f hf hv hx using fun i => ht (r i)
  let d (i) := fun z => f i (conjTuples I (p (r i))⁻¹ z)
  have hd (i) : d i ∈ tupleFun k A I := tupleFun_conj_mem (hf i) _
  have hn : (∏ i, d i) x ≠ 0 := by
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hx i
  apply hn
  apply h _ ((tupleFun k A I).prod_mem fun i _ => hd i)
  rintro _ ⟨g,rfl⟩
  let i : C ⧸ S := g
  have he : (r i)⁻¹ * g ∈ S := QuotientGroup.eq.mp (QuotientGroup.out_eq' i)
  rw [Finset.prod_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have ha := hv i _ (show p ((r i)⁻¹ * g) ∈ S.map p from ⟨_,he,rfl⟩)
  rw [map_mul,map_inv,map_mul] at ha
  exact ha

variable [S.Normal]

lemma translate (g : C) (h : InClosure (S.map p) v x) :
    InClosure (S.map p) (conjTuples I (p g) v) (conjTuples I (p g) x) := by
  intro f hf h0
  apply h _ (tupleFun_conj_mem hf (p g))
  rintro _ ⟨a,ha,rfl⟩
  have hh := h0 _ (show p (g*a*g⁻¹) ∈ S.map p from
    ⟨_,(inferInstance : S.Normal).conj_mem _ ha _,rfl⟩)
  rw [← Equiv.Perm.mul_apply,← map_mul,← map_mul,inv_mul_cancel_right,
    map_mul,map_mul] at hh
  exact hh

/-- A specialisation obtained by translating in the larger group
can be reversed in the smaller closure. -/
lemma reverse_translate (hi : S.index ≠ 0) (g : C)
    (h : InClosure (S.map p) v (conjTuples I (p g) v)) :
    InClosure (S.map p) (conjTuples I (p g) v) v := by
  have hp : ∀ n : ℕ, InClosure (S.map p) (conjTuples I (p g) v)
      (conjTuples I (p (g^(n+1))) v) := by
    intro n
    induction n with
    | zero =>
      rw [zero_add,pow_one]
      have hh := inClosure_of_mem (one_mem (S.map p)) (conjTuples I (p g) v)
      rwa [map_one] at hh
    | succ n ih =>
      apply ih.trans
      have hh := translate p S (g^(n+1)) h
      rwa [← Equiv.Perm.mul_apply,← map_mul,← map_mul,← pow_succ] at hh
  have ht := hp (S.index-1)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)] at ht
  apply ht.trans
  have hg : p (g^S.index) ∈ S.map p := ⟨_,Subgroup.pow_index_mem S g,rfl⟩
  have hh := inClosure_of_mem ((S.map p).inv_mem hg) (conjTuples I (p (g^S.index)) v)
  rwa [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one] at hh

/-- Mutual specialisation inside the image of an irreducible group
forces membership in one orbit. -/
lemma same_orbit [IsAlgClosed k] [Algebra.FiniteType k B] [IsDomain B]
    (φ : A →ₐc[k] B)
    (hx : InClosure (kPointsPullHom (k := k) φ).range v x)
    (hv : InClosure (kPointsPullHom (k := k) φ).range x v) :
    ∃ g ∈ (kPointsPullHom (k := k) φ).range, x = conjTuples I g v := by
  obtain ⟨f,hf,hn,hb⟩ := exists_tupleFun_boundary_hom φ v
  by_contra! he
  exact hn (hv f hf fun _ hg => hb _ (move_closure hg hx) (move_boundary hg he))

/-- On the orbit of the larger group no extra point is acquired by
taking the closure of the orbit of an irreducible normal subgroup. -/
theorem no_other_component [IsAlgClosed k] [Algebra.FiniteType k B] [IsDomain B]
    (φ : A →ₐc[k] B) (hi : S.index ≠ 0)
    (hr : (kPointsPullHom (k := k) φ).range = S.map p)
    (hx : InClosure (S.map p) v x) (g : C) (he : x = conjTuples I (p g) v) :
    ∃ a ∈ S.map p, x = conjTuples I a v := by
  have hy : InClosure (S.map p) x v := by
    subst x
    exact reverse_translate p S hi g hx
  rw [← hr] at hx hy ⊢
  exact same_orbit φ hx hy


end RelativeOrbit

end AlgebraicGeometry.GroupScheme
