/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.ProjectionFixed
import CompleteReducibility.UnipotentConjugacy

/-!
# A cocharacter of a simple factor detecting that a projection is not completely reducible

Let `H = Spec A` be connected reductive over an algebraically closed field `k`, let `H_C` be a
simple factor with complement `M_C`, so that `H(k) = H_C(k) M_C(k)` with commuting factors, and let
`Y ≤ H(k)` be closed and connected with connected projection `π_C(Y)` in `H_C`.

* `uniSubgroup_le_simpleFactorPoints`: for a cocharacter `c` of `H_C`, `Q_c(H) ≤ H_C` on points.
* `exists_cochar_of_not_isGCompletelyReducible_connectedProjectionInFactor`: if `π_C(Y)` is not
  `H_C`-completely reducible, there is a cocharacter `c` of `H_C` with `Y ≤ P_c(H)`, no
  `Q_c(H)`-conjugate of `Y` contained in `L_c(H)`, `Q_c(H) ≤ H_C`, and `L_c(H)` normalising `H_C`.

Here `P_c(H) = P_c(H_C) M_C`, `L_c(H) = L_c(H_C) M_C` and `Q_c(H) = Q_c(H_C)`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section ProjectionCocharacter

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- A cocharacter factoring through `H_C` has its values in `H_C(k)`. -/
private lemma cocharEval_mem_simpleFactorPoints (C : GroupRootComponent I hred hT)
    {c : Cocharacter k (Spec[k] A)}
    (hc : CocharFactorsThrough (simpleFactorIdeal I hred hT C) c) (lam : kˣ) :
    cocharEval (k := k) c lam ∈ simpleFactorPoints I hred hT C :=
  (killsIdeal_simpleFactorIdeal_iff I hred hT C _).mp
    ((cocharFactorsThrough_iff_forall_cocharEval _ c).mp hc lam)

/-- For a cocharacter `c` of the simple factor `H_C`, `Q_c(H) ≤ H_C` on `k`-points. Write
`r = h m` with `h ∈ H_C`, `m ∈ M_C ≤ L_c(H)`; taking limits, `1 = c_c(h) m`, so
`m = c_c(h)⁻¹ ∈ H_C`. -/
theorem uniSubgroup_le_simpleFactorPoints (C : GroupRootComponent I hred hT)
    {c : Cocharacter k (Spec[k] A)}
    (hc : CocharFactorsThrough (simpleFactorIdeal I hred hT C) c) :
    uniSubgroup k k c ≤ simpleFactorPoints I hred hT C := by
  intro r hr
  obtain ⟨h, hh, m, hm, rfl⟩ := exists_simpleFactor_mul_complement I hred hT C r
  have hmL : m ∈ leviSubgroup k k c := complementPoints_le_leviSubgroup I hred hT C
    (cocharEval_mem_simpleFactorPoints I hred hT C hc) hm
  have hmP := leviSubgroup_le_parSubgroup c k hmL
  have hrU := (mem_uniSubgroup_iff k k c _).mp hr
  have hrP : h * m ∈ parSubgroup k k c := (mem_parSubgroup_iff k k c _).mpr hrU.1
  have hhP : h ∈ parSubgroup k k c := by
    simpa using mul_mem hrP (inv_mem hmP)
  have hlimr : limitMapPoints c ⟨h * m, hrP⟩ = 1 := by
    apply WithConv.ofConv_injective
    ext a
    rw [limitMapPoints_ofConv_apply]
    exact hrU.2 a
  have hlimm : limitMapPoints c ⟨m, hmP⟩ = m := by
    apply WithConv.ofConv_injective
    ext a
    have h1 := congrArg (fun x => (x.ofConv a).coeff 0)
      (show orbitHom k k c m = convPost k A (laurentConst k k) m from hmL)
    simp only [orbitHom_coeff] at h1
    rw [limitMapPoints_ofConv_apply]
    refine h1.trans ?_
    rw [convPost_ofConv_apply]
    rw [laurentConst_coeff, ite_eq_left rfl]
  have hmul : limitMapPoints c ⟨h, hhP⟩ * m = 1 := by
    have h1 := map_mul (limitMapPoints c) ⟨h, hhP⟩ ⟨m, hmP⟩
    rw [hlimm] at h1
    exact h1.symm.trans hlimr
  have hlimh : limitMapPoints c ⟨h, hhP⟩ ∈ simpleFactorPoints I hred hT C :=
    (killsIdeal_simpleFactorIdeal_iff I hred hT C _).mp
      (killsIdeal_limitMapPoints c _ hc ⟨h, hhP⟩
        ((killsIdeal_simpleFactorIdeal_iff I hred hT C h).mpr hh))
  exact mul_mem hh (by rw [← inv_eq_of_mul_eq_one_right hmul]; exact inv_mem hlimh)

/-- **A cocharacter of `H_C` for a projection which is not completely reducible.** Let `H = Spec A` be connected
reductive, `H_C` a simple factor and `Y ≤ H(k)` closed and connected such that `π_C(Y)` is not
`H_C`-completely reducible. Then some cocharacter `c` of `H_C` satisfies: `Y ≤ P_c(H)`; no
`Q_c(H)`-conjugate of `Y` lies in `L_c(H)`; `Q_c(H) ≤ H_C`; and `L_c(H)` normalises `H_C`. -/
theorem exists_cochar_of_not_isGCompletelyReducible_connectedProjectionInFactor
    (C : GroupRootComponent I hred hT) {Y : Subgroup (WithConv (A →ₐ[k] k))}
    (hY : IsConnectedClosedPoints Y)
    (hncr : ¬ IsGCompletelyReducible k (A ⧸ simpleFactorIdeal I hred hT C)
      ((connectedProjectionInFactor I hred hT C Y).map
        (Spec.mapMulEquiv (R := k) (S := A ⧸ simpleFactorIdeal I hred hT C) (T := k)).toMonoidHom)) :
    ∃ c : Cocharacter k (Spec[k] A),
      CocharFactorsThrough (simpleFactorIdeal I hred hT C) c ∧
      Y ≤ parSubgroup k k c ∧
      (∀ r : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c) r →
        ¬ conjSubgroup r Y ≤ leviSubgroup k k c) ∧
      (∀ r : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c) r →
        KillsIdeal k A (simpleFactorIdeal I hred hT C) r) ∧
      leviSubgroup k k c ≤ normaliserPoints k (simpleFactorIdeal I hred hT C) := by
  have hM := complementPoints_normal I hred hT C
  have hN := simpleFactorPoints_normal I hred hT C
  by_contra hno
  refine hncr (isGCompletelyReducible_quotient_of_forall_conj_le_leviSubgroup
    (simpleFactorIdeal I hred hT C) _ fun c hc hXP => ?_)
  rw [map_connectedProjectionInFactor] at hXP ⊢
  have hval := cocharEval_mem_simpleFactorPoints I hred hT C hc
  have hU : ∀ r : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c) r →
      KillsIdeal k A (simpleFactorIdeal I hred hT C) r := fun r hr =>
    (killsIdeal_simpleFactorIdeal_iff I hred hT C r).mpr
      (uniSubgroup_le_simpleFactorPoints I hred hT C hc ((killsIdeal_unipotent_iff k r).mp hr))
  by_contra hr
  refine hno ⟨c, hc, le_parSubgroup_of_connectedProjection_le I hred hT C hval hY hXP,
    fun r hrU hrY => hr ⟨r, ?_, ?_⟩, hU, fun l _ => ?_⟩
  · have hle : simpleFactorIdeal I hred hT C ⊔ dynamicUnipotentIdeal k A c ≤
        RingHom.ker r.ofConv.toRingHom := sup_le (hU r hrU) hrU
    exact fun a ha => hle ha
  · -- `a = y m` with `y ∈ Y`, `m ∈ M_C`, and `m` commutes with `r ∈ H_C`
    have hrC := (killsIdeal_simpleFactorIdeal_iff I hred hT C r).mp (hU r hrU)
    rintro _ ⟨a, ha, rfl⟩
    have ha' := killSubgroup_connectedProjection_le_projectionImage I hred hT C hY.1 ha
    rw [projectionImage_eq] at ha'
    have ha2 : a ∈ ((Y ⊔ complementPoints I hred hT C : Subgroup _) :
        Set (WithConv (A →ₐ[k] k))) := ha'.2
    rw [Subgroup.mul_normal] at ha2
    obtain ⟨y, hy, m, hm, rfl⟩ := Set.mem_mul.mp ha2
    have hcomm := commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT hrC hm
    have e : r * (y * m) * r⁻¹ = (r * y * r⁻¹) * m := by
      have h1 : m * r⁻¹ = r⁻¹ * m := hcomm.inv_left.eq.symm
      rw [mul_assoc, mul_assoc, h1]
      group
    change r * (y * m) * r⁻¹ ∈ _
    rw [e]
    exact mul_mem (hrY ⟨y, hy, rfl⟩) (complementPoints_le_leviSubgroup I hred hT C hval hm)
  · refine (mem_normaliserPoints_iff _ l).mpr fun h hh => ?_
    rw [killsIdeal_simpleFactorIdeal_iff] at hh
    simp only [killsIdeal_simpleFactorIdeal_iff]
    exact ⟨hN.conj_mem h hh l, by simpa using hN.conj_mem h hh l⁻¹⟩

end ProjectionCocharacter

end GroupScheme

end AlgebraicGeometry
