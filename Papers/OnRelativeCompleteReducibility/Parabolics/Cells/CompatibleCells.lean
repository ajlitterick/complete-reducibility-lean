import Papers.OnRelativeCompleteReducibility.Opposition.MinimalOpposition
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.CentralizerIn

/-!
# Keeping a conjugator in another parabolic

For cocharacters c and d from K with L(c) ≤ L(d), the whole of P(c)
in K lies in the reversed open cell P(d) U(−d). If H ≤ P(d), the
second factor can be discarded when conjugating H into L(c).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- A closed subgroup realising the intersection on points. -/
theorem ClosedSubgroupScheme.exists_points_inf (K D : ClosedSubgroupScheme (Spec[k] A)) :
    ∃ S : ClosedSubgroupScheme (Spec[k] A),
      S.pointsSubgroup (baseSpec k) = K.pointsSubgroup (baseSpec k) ⊓
        D.pointsSubgroup (baseSpec k) := by
  obtain ⟨I, hi, -, he⟩ := K.exists_reduced_ideal_points
  obtain ⟨J, hj, -, hf⟩ := D.exists_reduced_ideal_points
  have := isHopfIdeal_sup (k := k) I J
  refine ⟨ClosedSubgroupScheme.ofHopfIdeal k A (I ⊔ J), ?_⟩
  rw [← he, ← hf]
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [Subgroup.mem_inf]
  refine (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal (I ⊔ J) g).trans ?_
  rw [CommutingCocharacters.killsIdeal_sup_iff]
  exact and_congr (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).symm
    (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g).symm

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- A Levi inclusion gives an open cell containing the first parabolic.
Take both factors in any closed subgroup containing the cocharacters. -/
theorem exists_relative_cell_factors_of_levi_le
    (c d : Cocharacter k K.carrier)
    (hle : dynamicLevi k A (K.cocharacter k c) ≤ dynamicLevi k A (K.cocharacter k d))
    {g : Points (Spec[k] A) (baseSpec k)} (hk : g ∈ K.pointsSubgroup (baseSpec k))
    (hg : g ∈ dynamicParabolic k A (K.cocharacter k c)) :
    ∃ a ∈ K.pointsSubgroup (baseSpec k), a ∈ dynamicParabolic k A (K.cocharacter k d) ∧
      ∃ b ∈ K.pointsSubgroup (baseSpec k), b ∈ dynamicUnipotent k A (K.cocharacter k d).neg ∧
        g = a * b := by
  let G : dynamicParabolic k A (K.cocharacter k c) := ⟨g, hg⟩
  let l := limitMap k A (K.cocharacter k c) G
  have hl : l ∈ dynamicLevi k A (K.cocharacter k d) := hle (limitMap_mem_dynamicLevi _ _ _ _)
  have hlk : l ∈ K.pointsSubgroup (baseSpec k) :=
    limitMap_mem_pointsSubgroup_of_mem _ G (mapMulEquiv_cocharEval_mem K c) hk
  have hc := cocharFactorsThrough_dynamicLevi_of_le hle
    (cocharFactorsThrough_dynamicLeviIdeal (K.cocharacter k c))
  obtain ⟨a, ha, hap, b, hb, hbp, he⟩ := exists_relative_cell_factorization c d hc.levi_symm
    (mul_mem (inv_mem hlk) hk) (inv_limitMap_mul_mem_dynamicUnipotent _ G)
  let B : dynamicParabolic k A (K.cocharacter k d).neg := ⟨b, hbp⟩
  let m := limitMap k A (K.cocharacter k d).neg B
  have hm : m ∈ dynamicLevi k A (K.cocharacter k d) := by
    rw [← dynamicLevi_neg]
    exact limitMap_mem_dynamicLevi _ _ _ _
  have hmk : m ∈ K.pointsSubgroup (baseSpec k) := by
    apply limitMap_mem_pointsSubgroup_of_mem _ B _ hb
    rw [← K.cocharacter_neg]
    exact mapMulEquiv_cocharEval_mem K _
  refine ⟨l * a * m, mul_mem (mul_mem hlk ha) hmk,
    mul_mem (mul_mem (dynamicLevi_le_dynamicParabolic _ _ _ hl) hap)
      (dynamicLevi_le_dynamicParabolic _ _ _ hm),
    m⁻¹ * b, mul_mem (inv_mem hmk) hb, inv_limitMap_mul_mem_dynamicUnipotent _ B, ?_⟩
  change l⁻¹ * g = a * b at he
  rw [mul_assoc, mul_inv_cancel_left, mul_assoc, ← he, mul_inv_cancel_left]

/-- Conjugating out of the Levi by the opposite unipotent subgroup
cannot land back in the parabolic unless the point did not move. -/
theorem conj_eq_self_of_opposite_unipotent
    {R B : Type u} [CommRing R] [CommRing B] [HopfAlgebra R B]
    (d : Cocharacter R (Spec[R] B)) {x b : Points (Spec[R] B) (baseSpec R)}
    (hx : x ∈ dynamicParabolic R B d) (hb : b ∈ dynamicUnipotent R B d.neg)
    (h : b⁻¹ * x * b ∈ dynamicLevi R B d) :
    x = b⁻¹ * x * b := by
  rw [← dynamicLevi_neg] at h
  have hbp := dynamicUnipotent_le_dynamicParabolic _ _ _ hb
  have hn : x ∈ dynamicParabolic R B d.neg := by
    have hm := mul_mem (mul_mem hbp (dynamicLevi_le_dynamicParabolic _ _ _ h)) (inv_mem hbp)
    rwa [mul_assoc b _ b⁻¹, mul_inv_cancel_right, mul_inv_cancel_left] at hm
  have hl : x ∈ dynamicLevi R B d.neg := by
    rw [dynamicLevi_neg, ← dynamicParabolic_inter_neg]
    exact ⟨hx, hn⟩
  let X : dynamicParabolic R B d.neg := ⟨x, hn⟩
  exact (limitMap_eq_self_of_mem_dynamicLevi _ X hl).symm.trans
    (limitMap_eq_conj_of_mem_conj_levi d.neg X hb h)

/-- With L(c) ≤ L(d) and H ≤ P(d), a conjugator in P(c) into
L(c) may be chosen in P(d), with exactly the same effect on H.
The acting subgroup need only contain c, d and the conjugator. -/
theorem exists_conjugator_in_parabolic_of_levi_le
    (c d : Cocharacter k K.carrier)
    (hle : dynamicLevi k A (K.cocharacter k c) ≤ dynamicLevi k A (K.cocharacter k d))
    (hh : H ≤ dynamicParabolic k A (K.cocharacter k d))
    {g : Points (Spec[k] A) (baseSpec k)} (hk : g ∈ K.pointsSubgroup (baseSpec k))
    (hg : g ∈ dynamicParabolic k A (K.cocharacter k c))
    (h : ∀ x ∈ H, g⁻¹ * x * g ∈ dynamicLevi k A (K.cocharacter k c)) :
    ∃ a ∈ K.pointsSubgroup (baseSpec k), a ∈ dynamicParabolic k A (K.cocharacter k d) ∧
      ∀ x ∈ H, a⁻¹ * x * a = g⁻¹ * x * g := by
  obtain ⟨a, ha, hap, b, -, hb, rfl⟩ := exists_relative_cell_factors_of_levi_le c d hle hk hg
  refine ⟨a, ha, hap, fun x hx => ?_⟩
  have he : (a * b)⁻¹ * x * (a * b) = b⁻¹ * (a⁻¹ * x * a) * b := by group
  rw [he]
  exact conj_eq_self_of_opposite_unipotent _ (mul_mem (mul_mem (inv_mem hap) (hh hx)) hap)
    hb (he ▸ hle (h x hx))

end AlgebraicGeometry.GroupScheme
