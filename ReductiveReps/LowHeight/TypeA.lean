import ReductiveReps.LowHeight.HeightFormula
import ReductiveReps.LowHeight.LinkageCriterion
import ReductiveReps.SmallModules.TypeA

/-!
# Low-height linkage for type A

For distinct dominant weights in the same root-lattice coset with
one above the other, the larger pairs to at least two with the highest
coroot. The height inequality therefore also excludes primes dividing
the determinant of the Cartan matrix.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
local notation "X" => CharLattice k I
local notation "D" => weylRootDatum I hr hT
local notation:max "H" μ:max => serreHeight I hr hT b μ

private def coeffA {r : ℕ} (i : Fin r) : ℤ := ((i.val : ℤ) + 1) * (r - (i.val : ℤ))

private theorem coeffA_cartan {r : ℕ} (i : Fin r) :
    ∑ j, coeffA j * CartanMatrix.A r j i = 2 := by
  have left : (∑ j : Fin r, if j.val + 1 = i.val then coeffA j else 0) =
      (i.val : ℤ) * ((r : ℤ) - i.val + 1) := by
    by_cases h : i.val = 0
    · simp [h]
    let a : Fin r := ⟨i.val - 1,by omega⟩
    have ha : (a.val : ℤ) + 1 = i.val := by unfold a; simp; omega
    rw [Finset.sum_eq_single a (fun j _ hj => ite_eq_right fun h => hj (Fin.ext (by
      unfold a; simp; omega))) (fun h => absurd (Finset.mem_univ _) h),
      ite_eq_left (by omega),coeffA,ha]
    ring_nf
    nlinarith
  have right : (∑ j : Fin r, if i.val + 1 = j.val then coeffA j else 0) =
      ((i.val : ℤ) + 2) * ((r : ℤ) - i.val - 1) := by
    by_cases h : i.val + 1 < r
    · let a : Fin r := ⟨i.val + 1,h⟩
      rw [Finset.sum_eq_single a (fun j _ hj => ite_eq_right fun h => hj (Fin.ext h.symm))
        (fun h => absurd (Finset.mem_univ _) h),ite_eq_left rfl]
      simp only [coeffA,a,Nat.cast_add,Nat.cast_one]
      ring
    · rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (by omega)),show
          (r : ℤ) - i.val - 1 = 0 by omega,mul_zero]
  have he (j : Fin r) : coeffA j * CartanMatrix.A r j i =
      (if j = i then 2 * coeffA i else 0) -
      (if j.val + 1 = i.val then coeffA j else 0) -
      (if i.val + 1 = j.val then coeffA j else 0) := by
    by_cases h : j = i
    · subst j
      simp [CartanMatrix.A,mul_comm]
    simp only [CartanMatrix.A,Matrix.of_apply,ite_eq_right h]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun j _ => he j),Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    left,right,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),coeffA]
  ring

private theorem lowerA (hsc : IsSimplyConnected I hr hT)
    {r : ℕ} {a : Fin r → rootSet I hT.isTorus} (ha : IsChainA b a)
    {ν : X} (hv : Dominant b ν) :
    (r : ℤ) * ∑ t, (D).coroot (a t).1 ν ≤ H ν := by
  let f := fun x : X => ∑ t, coeffA t * (D).coroot (a t).1 x
  have he := height_formula hsc b 1 f
    (fun x y => by simp [f,map_add,mul_add,Finset.sum_add_distrib])
    (fun i hi => by
      obtain ⟨t,rfl⟩ := (ha.mem_support i).mp hi
      simp only [f,ha.pairing,one_mul]
      exact coeffA_cartan t) ν
  rw [one_mul] at he
  rw [he,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_
    (hv (a t) ((ha.mem_support _).mpr ⟨_,rfl⟩))
  unfold coeffA
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ t.val by omega) (show (0 : ℤ) ≤ r - t.val - 1 by omega)]

theorem noLinks_A (p : ℕ) [Fact p.Prime] [CharP k p] (hsc : IsSimplyConnected I hr hT)
    {r : ℕ} (hrk : 1 ≤ r) (ht : IsOfDynkinType I hr hT (.A r)) :
    ∃ b' : (reductiveRootDatum I hr hT).Base, NoLinks b' p := by
  obtain ⟨b',a,ha⟩ := exists_isChainA ht
  refine ⟨b',fun {μ ν} h hlt => ?_⟩
  by_contra hne
  have h₂ := ha.two_le h.sub_mem hne h.dominant_left h.dominant_right
  have h₃ := (lowerA hsc ha h.dominant_right).trans_lt hlt
  have hp : r + 1 < p := by
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ r by omega)
    omega
  have h₁ := h.lt_of_typeA ha p (by omega)
    (fun h => (Nat.not_le.mpr hp) (Nat.le_of_dvd (by omega) h))
    (ha.finrank_charLattice hsc) (.of_isSimplyConnected hsc) hne
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ r - 1 by omega) (sub_nonneg.mpr h₂)]

end AlgebraicGeometry.GroupScheme.LowHeight
