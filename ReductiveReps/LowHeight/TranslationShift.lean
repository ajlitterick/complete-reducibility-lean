import ReductiveReps.LowHeight.LabelledOrbit

/-!
# Progress of translation by a fundamental weight

Adding the highest weight to both members of a linked pair changes
the Casimir difference by twice the coefficient at the chosen vertex.
That coefficient is too small to be a nonzero multiple of the prime.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
local notation "X" => CharLattice k I
local notation:max "H" μ:max => serreHeight I hr hT b μ

open IntVector IsLabelled

variable {r : ℕ} {D : Dat} {a : Fin r → rootSet I hT.isTorus}
  {w : List ℤ} {T : ℤ} {L : List (List ℤ)} {c : Fin r → ℤ} {t : Fin r}
local notation:max "F" x:max => lab hr hT a x

theorem cone_height (ha : IsLabelled b a D) {x : X}
    {n : Fin r → ℕ} (hn : x = ∑ i, (n i : ℤ) • (a i).1) :
    H x = 2 * ∑ i, (n i : ℤ) := by
  rw [hn,height_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [height_zsmul,height_simple (ha.mem i),mul_comm]

theorem coeff_add (ha : IsLabelled b a D) (hD : D.Valid r)
    {x y ω ξ : X} {n g m : Fin r → ℕ}
    (hn : x - y = ∑ i, (n i : ℤ) • (a i).1)
    (hg : ω - ξ = ∑ i, (g i : ℤ) • (a i).1)
    (hm : x + ξ - (y + ω) = ∑ i, (m i : ℤ) • (a i).1) (i : Fin r) :
    n i = m i + g i := by
  have hi : x - y = ∑ j, (((m j + g j : ℕ) : ℤ)) • (a j).1 := by
    simp only [Nat.cast_add,add_smul,Finset.sum_add_distrib,← hg,← hm]
    abel
  have he := (hD.coeff (labelled_cone ha hn) i).symm.trans
    (hD.coeff (labelled_cone ha hi) i)
  exact_mod_cast mul_left_cancel₀ (show (D.d : ℤ) ≠ 0 by exact_mod_cast hD.dpos.ne') he

theorem no_fixed_shift (ha : IsLabelled b a D) (hsc : IsSimplyConnected I hr hT)
    (hD : D.Valid r) (hc : D.LowData c t w L) (hL : IsOrbit D r w T L)
    {p : ℕ} [CharP k p] [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hT' : ¬ (p : ℤ) ∣ 2 * T * D.d) {x y ω : X} (hω : F ω = vec r w)
    (h : Linked b y x) {n : Fin r → ℕ} (hn : x - y = ∑ i, (n i : ℤ) • (a i).1)
    (hpos : 0 < n t) (hlt : 8 * (n t : ℤ) < p) (h' : Linked b (y + ω) (x + ω)) :
    False := by
  have hdiv {μ ν : X} (hl : Linked b μ ν) :=
    ha.dvd_sum hD hsc.isSemisimpleGroup (.of_isSimplyConnected hsc) hL p hp2 hT' hl (n := n)
  have hn' : x + ω - (y + ω) = ∑ i, (n i : ℤ) • (a i).1 := by
    rw [add_sub_add_right_eq_sub,hn]
  have hd := dvd_sub (hdiv h' hn') (hdiv h hn)
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single t] at hd
  · simp only [map_add,Pi.add_apply,hω,hc.label,ite_true,hc.length] at hd
    have hx : (p : ℤ) ∣ 2 * n t := by convert hd using 1; ring
    have hy : p ∣ 2 * n t := by exact_mod_cast hx
    exact (Nat.not_le.mpr (by omega)) (Nat.le_of_dvd (by omega) hy)
  · intro i _ hi
    simp only [map_add,Pi.add_apply,hω,hc.label,ite_eq_right hi,add_zero,sub_self]
  · exact fun hn => absurd (Finset.mem_univ _) hn

end AlgebraicGeometry.GroupScheme.LowHeight
