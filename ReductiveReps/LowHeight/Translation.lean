import ReductiveReps.LowHeight.LeviVanishing
import ReductiveReps.LowHeight.TranslationCollision
import ReductiveReps.LowHeight.TranslationShift

/-!
# Translating linked pairs in the low-height region

Write the lower weight as `μ + j • ω`, keeping `μ` fixed. We bound
the height of `μ` plus the height of the current difference, and
separately bound eight times the sum of `j` and the coefficient of
the distinguished root in that difference. Both bounds persist
throughout the translation. When the distinguished root disappears,
restrict to its complementary Levi.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation:max "H" μ:max => serreHeight I hr hT b μ

open IntVector IsLabelled

variable {r : ℕ} {D : Dat} {a : Fin r → rootSet I hT.isTorus}
  {w : List ℤ} {T : ℤ} {L : List (List ℤ)} {c : Fin r → ℤ} {t : Fin r}
local notation:max "F" x:max => lab hr hT a x


variable {p N : ℕ}

theorem vanishing_shift (ha : IsLabelled b a D) (hc : D.LowData c t w L)
    (ih : Smaller k p N) (hN : Nat.card Φ ≤ N) {μ x ω : X} (hμ : Dominant b μ)
    (hω : F ω = vec r w) {j : ℕ} (h : Linked b (μ + (j : ℤ) • ω) x) {n : Fin r → ℕ}
    (hn : x - (μ + (j : ℤ) • ω) = ∑ i, (n i : ℤ) • (a i).1)
    (hb : H μ + H (x - (μ + (j : ℤ) • ω)) < p) (hz : n t = 0) :
    μ + (j : ℤ) • ω = x := by
  refine eq_of_vanishing ih hN (ha.mem t) hμ ?_ h hb ?_
  · intro i hi hi'
    obtain ⟨s,rfl⟩ := (ha.supp i).mp hi
    change (F ((j : ℤ) • ω)) s = 0
    rw [map_zsmul,hω,Pi.smul_apply,smul_eq_mul,hc.label,ite_eq_right (ne_of_apply_ne a hi'),mul_zero]
  · intro y hy
    rw [hn,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zsmul,smul_eq_mul]
    by_cases hit : i = t
    · rw [hit,hz,Nat.cast_zero,zero_mul]
    rw [hy _ (ha.mem i) (ha.inj.ne hit),mul_zero]

variable [hp : Fact p.Prime] [CharP k p]

theorem cancel_shift (ha : IsLabelled b a D) (hsc : IsSimplyConnected I hr hT)
    (hD : D.Valid r) (hc : D.LowData c t w L) (hL : IsOrbit D r w T L)
    (h5 : 5 ≤ p) (hT' : ¬ (p : ℤ) ∣ 2 * T * D.d)
    {μ x ω ξ : X} (hμ : Dominant b μ) (hω : F ω = vec r w)
    (hv : F ξ = 0 ∨ List.ofFn (F ξ) ∈ L)
    {j : ℕ} (h : Linked b (μ + (j : ℤ) • ω) x) {n : Fin r → ℕ}
    (hn : x - (μ + (j : ℤ) • ω) = ∑ i, (n i : ℤ) • (a i).1)
    (hb : H μ + H (x - (μ + (j : ℤ) • ω)) < p)
    (hd : 8 * ((n t : ℤ) + j) < p) (he : μ + (j : ℤ) • ω + ω = x + ξ) :
    μ + (j : ℤ) • ω = x := by
  let y := μ + (j : ℤ) • ω
  have hxy : F x - F y = vec r w - F ξ := by
    rw [← hω,← map_sub,← map_sub]
    congr 1
    exact sub_eq_sub_iff_add_eq_add.mpr (he.symm.trans (add_comm _ _))
  have hn' := labelled_cone ha hn
  have hs := hc.estimate hD (hL.len _ hL.mem) hv (hxy.symm.trans hn')
  have hy (i : Fin r) : (F y) i = (F μ) i + (j : ℤ) * (if i = t then 1 else 0) := by
    dsimp only [y]
    rw [map_add,map_zsmul,hω,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc.label]
  have hdiv := ha.dvd_sum hD hsc.isSemisimpleGroup (.of_isSimplyConnected hsc)
    hL p (by omega) hT' h hn
  by_contra hne
  refine hs.no_collision hD hc.length hp.out h5 (ha.dominant_iff.mp h.dominant_right)
    (ha.dominant_iff.mp h.dominant_left) (ha.dominant_iff.mp hμ) hy hxy
    (fun heq => hne (ha.lab_injective hsc.isSemisimpleGroup heq)) hn' hdiv ?_
  rw [labelled_height hsc ha hc μ,cone_height ha hn] at hb
  omega

end AlgebraicGeometry.GroupScheme.LowHeight
