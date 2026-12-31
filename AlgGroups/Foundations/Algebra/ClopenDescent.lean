import Mathlib.FieldTheory.PurelyInseparable.Basic
import AlgGroups.Foundations.IdentityComponent

/-! # Descending an open and closed component

An idempotent separates the identity component of a reduced algebraic
group. Across a purely inseparable extension, some positive power of the
chosen lift of this idempotent has coefficients in the smaller field.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

section Clopen

variable {R : Type u} [CommRing R] [_root_.IsReduced R]

private theorem selector (J : Ideal R) [J.IsPrime]
    (hc : IsClopen (PrimeSpectrum.zeroLocus (J : Set R))) :
    ∃ e ∈ J, ∀ x ∈ J, x - e*x = 0 := by
  obtain ⟨e,he,h⟩ := PrimeSpectrum.isClopen_iff_zeroLocus.mp hc
  rw [← PrimeSpectrum.zeroLocus_span {e}] at h
  have hr := PrimeSpectrum.zeroLocus_eq_iff.mp h
  rw [(inferInstance : J.IsPrime).isRadical.radical] at hr
  refine ⟨e,hr.ge (Ideal.le_radical (Ideal.subset_span (Set.mem_singleton e))),?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := (Ideal.mem_radical_iff.mp (hr.le hx))
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hn
  rw [← one_sub_mul]
  apply IsReduced.eq_zero
  refine ⟨n+1,?_⟩
  rw [mul_pow,he.one_sub.pow_succ_eq,pow_succ,hy,← mul_assoc,← mul_assoc,sub_mul,one_mul,
    show e*e = e from he, sub_self,zero_mul,zero_mul]

omit [_root_.IsReduced R] in
private theorem le_of_selector (I J K : Ideal R) (hi : I ≤ K)
    (h : ∃ e ∈ J, ∀ x ∈ J, x - e*x ∈ I)
    (hp : ∀ e ∈ J, ∃ n : ℕ, e ^ n ∈ K) : J ≤ K := by
  obtain ⟨e,he,hh⟩ := h
  obtain ⟨n,hn⟩ := hp _ he
  intro x hx
  have aux (m : ℕ) : x - e^m*x ∈ I := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_assoc,← sub_add_sub_cancel x (e^m*x)]
      exact I.add_mem ih (hh _ (J.mul_mem_left _ hx))
  have hmem := K.add_mem (hi (aux n)) (K.mul_mem_right x hn)
  rwa [sub_add_cancel] at hmem

end Clopen

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

theorem component_selector [IsAlgClosed k] [Algebra.FiniteType k A]
    (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)] :
    let J := (identityComponentIdeal k (A ⧸ I)).comap (Ideal.Quotient.mk I)
    ∃ e ∈ J, ∀ x ∈ J, x - e*x ∈ I := by
  obtain ⟨e,he,hh⟩ := selector _ (isClopen_zeroLocus_identityComponentIdeal k (A ⧸ I))
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective e
  refine ⟨a,he,fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub,map_mul]
  exact hh _ hx

section Pure

variable {F D : Type u} [Field F] [Algebra F k] [IsPurelyInseparable F k]
  [CommRing D] [Algebra F D]
local notation:max "Geo" => (k ⊗[F] D)
local notation "extI" => (Algebra.TensorProduct.includeRight : D →ₐ[F] (k ⊗[F] D))

private theorem power_base (x : Geo) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : D, extI y = x ^ n := by
  let e := Algebra.TensorProduct.comm F k D
  obtain ⟨n,hn,y,hy⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct (e x)
  exact ⟨n,hn,y,e.injective (by rw [map_pow];exact hy)⟩

theorem descend_clopen (I J : Ideal Geo) (hi : ∃ L : Ideal D, I = L.map extI) (hle : I ≤ J)
    (h : ∃ e ∈ J, ∀ x ∈ J, x - e*x ∈ I) : ∃ L : Ideal D, J = L.map extI := by
  let L := J.comap (extI).toRingHom
  have hi' : I ≤ L.map extI := by
    obtain ⟨M,rfl⟩ := hi
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mp hle)
  refine ⟨L,le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr le_rfl)⟩
  apply le_of_selector I J _ hi' h
  intro e he
  obtain ⟨n,hn,y,hy⟩ := power_base e
  refine ⟨n,?_⟩
  rw [← hy]
  apply Ideal.mem_map_of_mem
  change extI y ∈ J
  rw [hy]
  exact J.pow_mem_of_mem he n hn

end Pure

end AlgebraicGeometry.GroupScheme
