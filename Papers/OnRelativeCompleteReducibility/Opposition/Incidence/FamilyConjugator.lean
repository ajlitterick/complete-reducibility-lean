import Papers.OnRelativeCompleteReducibility.Parabolics.Cells.CompatibleCells

/-!
# A single conjugator for all containing Levis

Once we can conjugate H into L(c) by an element of P(c) in K,
we can do so by a single element lying in every P(d) over H with
L(c) ≤ L(d), where d ranges over the cocharacters of K.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- Impose a parabolic constraint on the conjugator while retaining
all constraints expressed by membership in X. -/
theorem exists_conjugator_in_closed_intersection
    (X : ClosedSubgroupScheme (Spec[k] A))
    (c d : Cocharacter k (Spec[k] A))
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ X.pointsSubgroup (baseSpec k))
    (hd : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ X.pointsSubgroup (baseSpec k))
    (hle : dynamicLevi k A c ≤ dynamicLevi k A d)
    (hh : H ≤ dynamicParabolic k A d)
    {g : Points (Spec[k] A) (baseSpec k)} (hk : g ∈ X.pointsSubgroup (baseSpec k))
    (hg : g ∈ dynamicParabolic k A c)
    (h : ∀ x ∈ H, g⁻¹ * x * g ∈ dynamicLevi k A c) :
    ∃ a ∈ X.pointsSubgroup (baseSpec k), a ∈ dynamicParabolic k A d ∧
      ∀ x ∈ H, a⁻¹ * x * a = g⁻¹ * x * g := by
  obtain ⟨e, rfl⟩ := X.exists_cocharacter_of_eval_mem c hc
  obtain ⟨f, rfl⟩ := X.exists_cocharacter_of_eval_mem d hd
  exact exists_conjugator_in_parabolic_of_levi_le e f hle hh hk hg h

/-- A point of K in P(c) conjugating H into L(c) can be replaced
inside the intersection of an arbitrary family, with the same effect
on every point of H. Each constraint Q comes with an allowed Levi
of Q containing L(c). There is no common parabolic lower bound
assumption and the family may be infinite. -/
theorem exists_conjugator_in_sInf_of_levi_le
    (c : Cocharacter k K.carrier)
    {g : Points (Spec[k] A) (baseSpec k)} (hk : g ∈ K.pointsSubgroup (baseSpec k))
    (hg : g ∈ dynamicParabolic k A (K.cocharacter k c))
    (h : ∀ x ∈ H, g⁻¹ * x * g ∈ dynamicLevi k A (K.cocharacter k c))
    {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}
    (hD : ∀ Q ∈ D, H ≤ Q ∧ ∃ d : Cocharacter k K.carrier,
      Q = dynamicParabolic k A (K.cocharacter k d) ∧
      dynamicLevi k A (K.cocharacter k c) ≤ dynamicLevi k A (K.cocharacter k d)) :
    ∃ a ∈ K.pointsSubgroup (baseSpec k), a ∈ dynamicParabolic k A (K.cocharacter k c) ∧
      a ∈ sInf D ∧ ∀ x ∈ H, a⁻¹ * x * a = g⁻¹ * x * g := by
  have := Algebra.FiniteType.isNoetherianRing k A
  let b := K.cocharacter k c
  let M := K.pointsSubgroup (baseSpec k) ⊓ dynamicParabolic k A b
  have hL : dynamicLevi k A b ≤ sInf D := by
    refine le_sInf fun Q hQ => ?_
    obtain ⟨d, rfl, hl⟩ := (hD Q hQ).2
    exact hl.trans (dynamicLevi_le_dynamicParabolic _ _ _)
  have hp : ∀ Q ∈ D, IsRParabolic k A Q := by
    intro Q hQ
    obtain ⟨d, he, -⟩ := (hD Q hQ).2
    exact ⟨_, he⟩
  let F (S : Subgroup (Points (Spec[k] A) (baseSpec k))) :=
    ∃ X : ClosedSubgroupScheme (Spec[k] A), X.pointsSubgroup (baseSpec k) = S ⊓ M ∧
      ∃ a ∈ X.pointsSubgroup (baseSpec k), ∀ x ∈ H, a⁻¹ * x * a = g⁻¹ * x * g
  suffices F (sInf D) by
    obtain ⟨X, he, a, ha, hx⟩ := this
    rw [he] at ha
    exact ⟨a, ha.2.1, ha.2.2, ha.1, hx⟩
  refine sInf_induction_of_isRParabolic hp F ?_ ?_
  · obtain ⟨X, he⟩ := K.exists_points_inf (dynamicParabolicScheme k A b)
    rw [dynamicParabolicScheme_pointsSubgroup] at he
    exact ⟨X, by rw [top_inf_eq]; exact he, g, he.ge ⟨hk, hg⟩, fun _ _ => rfl⟩
  rintro Q hQ S hs ⟨X, he, a, ha, hx⟩
  obtain ⟨hh, d, rfl, hle⟩ := hD Q hQ
  have hm {e : Cocharacter k K.carrier}
      (hf : CocharFactorsThrough (dynamicLeviIdeal k A b) (K.cocharacter k e)) (t : kˣ) :
      Spec.mapMulEquiv (cocharEval (k := k) (K.cocharacter k e) t) ∈ X.pointsSubgroup (baseSpec k) := by
    have hl := (killsIdeal_levi_iff_mem b _).mp
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hf t)
    exact he.ge ⟨hs (hL hl), mapMulEquiv_cocharEval_mem K e t, dynamicLevi_le_dynamicParabolic _ _ _ hl⟩
  have hbc := cocharFactorsThrough_dynamicLeviIdeal b
  have hbd := (cocharFactorsThrough_dynamicLevi_of_le hle hbc).levi_symm
  obtain ⟨p, hpx, hpd, hph⟩ := exists_conjugator_in_closed_intersection X b (K.cocharacter k d)
    (hm (e := c) hbc) (hm (e := d) hbd) hle hh ha (he.le ha).2.2
    (fun x hx' => by rw [hx x hx']; exact h x hx')
  obtain ⟨Y, hy⟩ := (dynamicParabolicScheme k A (K.cocharacter k d)).exists_points_inf X
  rw [dynamicParabolicScheme_pointsSubgroup] at hy
  refine ⟨Y, ?_, p, hy.ge ⟨hpd, hpx⟩, fun x hx' => (hph x hx').trans (hx x hx')⟩
  rw [hy, he, inf_assoc]

/-- For reductive G, a single Levi witness at P(c) gives a
simultaneous conjugator for all d from K with L(c) ≤ L(d) whose
parabolics contain H. Include P(c) itself among the constraints. -/
theorem HasRelativeLeviContaining.exists_conjugator_for_all
    (hG : IsReductive k (Spec[k] A)) {c : Cocharacter k K.carrier}
    (h : HasRelativeLeviContaining k A K (dynamicParabolic k A (K.cocharacter k c)) H) :
    ∃ a ∈ K.pointsSubgroup (baseSpec k), ∀ d : Cocharacter k K.carrier,
      H ≤ dynamicParabolic k A (K.cocharacter k d) →
      dynamicLevi k A (K.cocharacter k c) ≤ dynamicLevi k A (K.cocharacter k d) →
      a ∈ dynamicParabolic k A (K.cocharacter k d) ∧
        ∀ x ∈ H, a⁻¹ * x * a ∈ dynamicLevi k A (K.cocharacter k d) := by
  let D := {Q | H ≤ Q ∧ ∃ d : Cocharacter k K.carrier,
    Q = dynamicParabolic k A (K.cocharacter k d) ∧
    dynamicLevi k A (K.cocharacter k c) ≤ dynamicLevi k A (K.cocharacter k d)}
  obtain ⟨g, hk, hg, hL⟩ := h.exists_conjugator hG
  obtain ⟨a, ha, -, hs, he⟩ := exists_conjugator_in_sInf_of_levi_le (D := D) c hk
    (dynamicUnipotent_le_dynamicParabolic _ _ _ hg) hL (fun _ hQ => hQ)
  refine ⟨a, ha, fun d hd hle => ⟨?_, fun x hx => ?_⟩⟩
  · exact Subgroup.mem_sInf.mp hs _ ⟨hd, d, rfl, hle⟩
  rw [he x hx]
  exact hle (hL x hx)

end AlgebraicGeometry.GroupScheme
