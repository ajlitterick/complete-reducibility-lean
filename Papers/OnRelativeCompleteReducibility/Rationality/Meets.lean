import Papers.OnRelativeCompleteReducibility.Rationality.Combinations

/-! # Simultaneous rational witnesses -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}
  {S : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem IsRationalParabolic.witness_bot (h : IsRationalParabolic F K P) :
    RationalWitness F K P ⊥ := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, rfl, bot_le⟩

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

/-- Given commuting representatives and compatible unipotent factors,
the two rational conjugators can be combined using one projection. -/
theorem RationalWitness.inf_of_commute (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hd : RationalIn F K d)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d)
    (hu : dynamicUnipotent k (k ⊗[F] A₀) c ≤ dynamicParabolic k (k ⊗[F] A₀) d)
    (hv : dynamicUnipotent k (k ⊗[F] A₀) d ≤ dynamicParabolic k (k ⊗[F] A₀) c)
    (hp : RationalWitness F K (dynamicParabolic k (k ⊗[F] A₀) c) H)
    (hq : RationalWitness F K (dynamicParabolic k (k ⊗[F] A₀) d) H) :
    RationalWitness F K (dynamicParabolic k (k ⊗[F] A₀) c ⊓ dynamicParabolic k (k ⊗[F] A₀) d) H := by
  obtain ⟨u, hur, huK, hup, huL⟩ := hp.exists_conjugator hG hc
  obtain ⟨v, hvr, hvK, hvq, hvL⟩ := hq.exists_conjugator hG hd
  let V : dynamicParabolic k (k ⊗[F] A₀) c := ⟨v, hv hvq⟩
  let l := limitMap k (k ⊗[F] A₀) c V
  have hl : l ∈ dynamicLevi k (k ⊗[F] A₀) c := limitMap_mem_dynamicLevi k (k ⊗[F] A₀) c V
  have hlK : l ∈ K.pointsSubgroup (baseSpec k) := by
    apply limitMap_mem_pointsSubgroup_of_mem c V _ hvK
    obtain ⟨a, ha⟩ := hc.lift
    rw [← ha]
    exact mapMulEquiv_cocharEval_mem K a
  have hlQ : l ∈ dynamicParabolic k (k ⊗[F] A₀) d :=
    limitMap_mem_of_unipotent_le _ V hu (dynamicUnipotent_le_dynamicParabolic k (k ⊗[F] A₀) _ hvq)
  obtain ⟨m, hm⟩ := hc.exists_nsmul_add hd hcd
  obtain ⟨e, he, -, hep, hel⟩ := hm m le_rfl
  rw [← dynamicParabolic_inf_of_unipotent_le _ hu] at hep
  rw [← hep]
  refine he.witness_of_conj (g := u * l) (mul_mem hur (hc.1.limit V hvr))
    (mul_mem huK hlK) ?_ ?_
  · rw [hep, Subgroup.mem_inf]
    exact ⟨mul_mem (dynamicUnipotent_le_dynamicParabolic _ _ _ hup)
      (dynamicLevi_le_dynamicParabolic _ _ _ hl), mul_mem (hu hup) hlQ⟩
  · intro x hx
    let X : dynamicParabolic k (k ⊗[F] A₀) c := ⟨x, hp.le hx⟩
    have hlim : limitMap k (k ⊗[F] A₀) c (V⁻¹ * X * V) = (u * l)⁻¹ * x * (u * l) := by
      rw [map_mul, map_mul, map_inv, limitMap_eq_conj_of_mem_conj_levi _ X hup (huL x hx)]
      change l⁻¹ * (u⁻¹ * x * u) * l = _
      group
    rw [← hlim, hel, Subgroup.mem_inf]
    exact ⟨limitMap_mem_dynamicLevi _ _ _ _, limitMap_mem_levi_of_commute hcd _ (hvL x hx)⟩

/-- Closure under binary intersections with a common rational lower
bound. The lower bound is not required to contain H. -/
theorem RationalWitness.inf_of_le (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hQ : RationalWitness F K Q H) (hS : RationalWitness F K S H)
    (hP : IsRationalParabolic F K P) (hp : P ≤ Q) (hs : P ≤ S) :
    RationalWitness F K (Q ⊓ S) H := by
  obtain ⟨a, ha, rfl⟩ := hP
  obtain ⟨c, hc, rfl, hac⟩ := hQ.parabolic.align hG ha hp
  obtain ⟨d, hd, rfl, had⟩ := hS.parabolic.align hG ha hs
  exact RationalWitness.inf_of_commute hG hc hd
    (cocharFactorsThrough_dynamicLevi_of_le (dynamicLevi_le_of_dynamicParabolic_le hG hac hp) had)
    ((BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hp).trans hs)
    ((BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hs).trans hp) hQ hS

theorem RationalWitness.sInf_of_le (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hP : IsRationalParabolic F K P) {D : Set (Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)))}
    (hD : ∀ Q ∈ D, RationalWitness F K Q H ∧ P ≤ Q) : RationalWitness F K (sInf D) H := by
  have := Algebra.FiniteType.isNoetherianRing k (k ⊗[F] A₀)
  refine sInf_induction_of_isRParabolic (k := k) (fun Q h => (hD Q h).1.parabolic.geometric.isRParabolic)
    (fun S => RationalWitness F K S H) rationalWitness_top fun Q hQ S hS ih => ?_
  exact (hD Q hQ).1.inf_of_le hG ih hP (hD Q hQ).2
    ((le_sInf fun _ h => (hD _ h).2).trans hS)

theorem IsRationalParabolic.sInf_of_le (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hP : IsRationalParabolic F K P) {D : Set (Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)))}
    (hD : ∀ Q ∈ D, IsRationalParabolic F K Q ∧ P ≤ Q) :
    IsRationalParabolic F K (sInf D) :=
  (RationalWitness.sInf_of_le hG hP fun Q h =>
    ⟨(hD Q h).1.witness_bot, (hD Q h).2⟩).parabolic

end AlgebraicGeometry.GroupScheme
