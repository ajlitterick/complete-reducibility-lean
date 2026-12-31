import AlgGroups.Structure.Tori.RegularMatrix.Stabiliser

/-! # A principal open neighbourhood of a regular matrix -/

open AlgebraicGeometry WithConv
open scoped Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  {n : Type} [Fintype n]
local notation "Mat" => Matrix n n k

private theorem ne_commute_open (Y : Matrix n n R) (M : Mat) (w : R →ₐ[k] k)
    (h : Y.map w * M ≠ M * Y.map w) :
    ∃ r : R, w r ≠ 0 ∧ ∀ z : R →ₐ[k] k, z r ≠ 0 → Y.map z * M ≠ M * Y.map z := by
  let Z := Y * M.map (algebraMap k R) - M.map (algebraMap k R) * Y
  have he (z : R →ₐ[k] k) : Z.map z = Y.map z * M - M * Y.map z := by
    have hm : (M.map (algebraMap k R)).map z = M := by
      ext i j
      exact z.commutes _
    unfold Z
    rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,hm]
    exact map_sub _
  have hv : ∃ i j, w (Z i j) ≠ 0 := by
    by_contra! hn
    exact h (sub_eq_zero.mp ((he w).symm.trans (Matrix.ext hn)))
  obtain ⟨i,j,hij⟩ := hv
  refine ⟨Z i j,hij,fun z hz heq => hz ?_⟩
  change (Z.map z) i j = 0
  rw [he,heq,sub_self,Matrix.zero_apply]

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [IsAlgClosed k]
  [Algebra.FiniteType k A] [IsDomain A] [DecidableEq n] (m : GLHopf k n →ₐc[k] A)
  (I : Ideal A) [I.IsHopfIdeal k]
  (hr : IsReductive k (Spec[k] A)) (ht : IsMaxTorusIdeal k A I)

theorem regular_condition (Y : Matrix n n R) (w : R →ₐ[k] k)
    (h : Regular m I hr ht (Y.map w)) :
    ∃ r : R, r ≠ 0 ∧ ∀ z : R →ₐ[k] k, z r ≠ 0 → Regular m I hr ht (Y.map z) := by
  classical
  let := (finite_rootSet I ht.isTorus).fintype
  choose a ha hreg using fun α : rootSet I ht.isTorus =>
    ne_commute_open Y _ w (h α.val α.property)
  refine ⟨∏ α, a α,fun hzero => ?_,?_⟩
  · have hn : w (∏ α, a α) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun α _ => ha α
    exact hn (hzero ▸ map_zero w)
  intro z hz α hα
  rw [map_prod] at hz
  exact hreg ⟨α,hα⟩ z (Finset.prod_ne_zero_iff.mp hz _ (Finset.mem_univ _))

end AlgebraicGeometry.GroupScheme.StableTorus
