/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Hopf.Characters
import AlgGroups.Structure.RootDatum.Roots

/-! # Points and characters of tori

Over an algebraically closed field a nonzero character is surjective on
points (`exists_torusPtChar_eq`). Evaluation on a cocharacter is a power
(`torusPtChar_cocharEval`), with exponent given by the lattice pairing.
Use `ofConv_eq_sum_torusVal` to expand a regular function in characters.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupScheme

section Evaluation

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable {M : Type u} [AddCommGroup M]

/-- The point of `H` obtained by evaluating `k[M]` at the character `ξ : M → k`, through a
comorphism `φ : A → k[M]` (for instance that of a torus, or of a diagonalisable subgroup). -/
noncomputable def diagPoint (φ : A →ₐc[k] AddMonoidAlgebra k M) (ξ : Multiplicative M →* k) :
    WithConv (A →ₐ[k] k) :=
  WithConv.toConv ((AddMonoidAlgebra.lift k k M ξ).comp (φ : A →ₐ[k] AddMonoidAlgebra k M))

variable (I : Ideal A) [I.IsHopfIdeal k]

/-- A `k`-point of a torus `T` is the point of `T` given by evaluating characters at it. -/
lemma diagPoint_torusPtChar (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    diagPoint (M := CharLattice k I) (torusChar I hT) (torusPtChar I t ht) = t := by
  have key : (AddMonoidAlgebra.lift k k (CharLattice k I) (torusPtChar I t ht)).comp
      (torusCharEquiv I hT).toBialgHom.toAlgHom = Ideal.Quotient.liftₐ I t.ofConv ht := by
    apply algHom_ext_groupLike (M := CharLattice k I) (torusCharEquiv I hT)
    intro x
    change AddMonoidAlgebra.lift k k (CharLattice k I) (torusPtChar I t ht)
      (torusCharEquiv I hT x.val) = _
    rw [torusCharEquiv_groupLike, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  apply WithConv.ofConv_injective
  ext a
  exact AlgHom.congr_fun key (Ideal.Quotient.mk I a)

/-- Some cocharacter through `T` pairs positively with a given nonzero character. -/
lemma exists_cochar_pos (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (α : CharLattice k I) :
    ∃ (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c),
      α ≠ 0 → 0 < cocharLatticeOf I c hc α := by
  by_cases hα : α = 0
  · obtain ⟨c, hc, -⟩ := exists_cocharLatticeOf_eq I hT 0
    exact ⟨c, hc, fun h => absurd hα h⟩
  · obtain ⟨y, hy⟩ := exists_cocharLattice_apply_ne_zero I hT hα
    rcases lt_or_gt_of_ne hy with h | h
    · obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT (-y)
      refine ⟨c, hc, fun _ => ?_⟩
      rw [hcy, AddMonoidHom.neg_apply]
      omega
    · obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT y
      exact ⟨c, hc, fun _ => hcy ▸ h⟩

omit [I.IsHopfIdeal k] in
lemma cocharEval_kills (c : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough I c) (lam : kˣ) :
    ∀ a ∈ I, (cocharEval (k := k) c lam).ofConv a = 0 :=
  (cocharFactorsThrough_iff_forall_cocharEval I c).1 hc lam

/-- `α(λ(lam)) = lam ^ ⟨α, λ⟩`. -/
lemma torusPtChar_cocharEval (c : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough I c) (lam : kˣ) (α : CharLattice k I) :
    torusPtChar I (cocharEval (k := k) c lam)
        (cocharEval_kills I c hc lam)
        (Multiplicative.ofAdd α) =
      (lam : k) ^ cocharLatticeOf I c hc α := by
  rw [torusPtChar_ofAdd]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul α).val
  rw [← ha]
  change laurentEvalT (k := k) k lam (cocharAlg k c a) = _
  rw [← cocharQuot_mk I c hc, ha, cocharQuot_groupLike I c hc (Additive.toMul α),
    laurentEvalT_single, smul_eq_mul, mul_one]
  rfl

omit [IsAlgClosed k] in
/-- A power `r ^ m` (`m ∈ ℤ`, `m > 0`) of a unit, as `(r : k) ^ m.toNat`. -/
lemma units_zpow_eq_pow_toNat (r : kˣ) {m : ℤ} (hm : 0 < m) :
    (r : k) ^ m = (r : k) ^ m.toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg hm.le]

/-- Over `k = k̄`, every unit is an `m`-th power of a unit (`m ∈ ℤ`, `m > 0`). -/
lemma exists_units_zpow_eq {m : ℤ} (hm : 0 < m) (s : kˣ) : ∃ r : kˣ, (r : k) ^ m = s := by
  have hm' : 0 < m.toNat := by omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (s : k) hm'
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hm'.ne'] at hz
    exact s.ne_zero hz.symm
  refine ⟨Units.mk0 z hz0, ?_⟩
  rw [units_zpow_eq_pow_toNat _ hm, Units.val_mk0, hz]

/-- **`α : T(k) → kˣ` is surjective.** For a nonzero character `α` of the torus `T`
and `s ∈ kˣ` there is `t ∈ T(k)` with `α(t) = s`; `t` can be taken as `λ(r)` for a cocharacter
`λ` through `T`. -/
theorem exists_torusPtChar_eq (hT : IsTorus k (Spec[k] (A ⧸ I)))
    {α : CharLattice k I} (hα : α ≠ 0) (s : kˣ) :
    ∃ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0),
      torusPtChar I t ht (Multiplicative.ofAdd α) = s := by
  obtain ⟨c, hc, hpos⟩ := exists_cochar_pos I hT α
  obtain ⟨r, hr⟩ := exists_units_zpow_eq (hpos hα) s
  exact ⟨cocharEval (k := k) c r, cocharEval_kills I c hc r,
    (torusPtChar_cocharEval I c hc r α).trans hr⟩

end Evaluation

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsAlgClosed k]

theorem torusVal_injective (hT : IsTorus k (Spec[k] (A ⧸ I))) [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] :
    Function.Injective (torusVal : CharLattice k I → torusPts (k := k) I →* k) := fun μ ν h => by
  by_contra hne
  have := IsAlgClosed.instInfinite (K := k)
  obtain ⟨s, hs0, hs1⟩ : ∃ s : k, s ≠ 0 ∧ s ≠ 1 := by
    obtain ⟨s, hs⟩ := (Set.toFinite ({0, 1} : Set k)).exists_notMem
    exact ⟨s, fun h => hs (by simp [h]), fun h => hs (by simp [h])⟩
  obtain ⟨t, ht, hts⟩ := exists_torusPtChar_eq I hT (sub_ne_zero.2 hne) (Units.mk0 s hs0)
  let t' : torusPts (k := k) I := ⟨t, (mem_killSubgroup_iff I t).2 ht⟩
  have h1 := torusVal_add (μ - ν) ν t'
  rw [sub_add_cancel, h] at h1
  have h2 : torusVal (μ - ν) t' = 1 := mul_right_cancel₀ (torusVal_ne_zero ν t') (by rw [one_mul, ← h1])
  rw [torusVal_apply, hts] at h2
  exact hs1 h2

/-- A regular function on `T` is a combination of characters. -/
theorem ofConv_eq_sum_torusVal (hT : IsTorus k (Spec[k] (A ⧸ I))) (F : A) (t : torusPts (k := k) I) :
    t.1.ofConv F = (torusChar I hT F).coeff.sum fun μ c => c * torusVal μ t := by
  conv_lhs => rw [← diagPoint_torusPtChar I hT t.1 (kills_torusPts t)]
  change AddMonoidAlgebra.lift k k (CharLattice k I) (torusPtChar I t.1 (kills_torusPts t)) (torusChar I hT F) = _
  rw [AddMonoidAlgebra.lift_apply]
  rfl

end AlgebraicGeometry.GroupScheme
