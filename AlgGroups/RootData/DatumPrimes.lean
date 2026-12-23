/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.ConnectionIndex

/-!
# Bad primes and torsion primes of a root datum

Closed subsystems, the predicates `IsBadPrimeRootDatum`, `IsTorsionPrimeRootDatum`, `IsGoodCharRootDatum` and `IsVeryGoodCharRootDatum`, and
their agreement with the tables for the Dynkin types of the components.
-/

open Matrix

open scoped TensorProduct Matrix

open ReflectionParabolic

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Closed Subsystems, Intrinsic Prime Predicates, and Agreement with Dynkin Tables -/

section ClosedSubsystemsAndPrimes

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- A subset `Ψ ⊆ ι` of roots of a `RootDatum P` is a **closed subsystem** if it is symmetric
(`α ∈ Ψ → -α ∈ Ψ`) and closed under root addition (`α, β ∈ Ψ`, `α + β = γ ∈ Φ` → `γ ∈ Ψ`). -/
structure IsClosedSubsystem (P : RootDatum ι X Y) (Ψ : Set ι) : Prop where
  neg_mem : ∀ {i j : ι}, i ∈ Ψ → P.root j = -P.root i → j ∈ Ψ
  add_mem : ∀ {i j k : ι}, i ∈ Ψ → j ∈ Ψ → P.root k = P.root i + P.root j → k ∈ Ψ

/-- The `ℤ`-span of the roots in a subset `Ψ ⊆ ι`. -/
def subsystemRootSpan (P : RootDatum ι X Y) (Ψ : Set ι) : Submodule ℤ X :=
  Submodule.span ℤ (P.root '' Ψ)

/-- The `ℤ`-span of the coroots in a subset `Ψ ⊆ ι`. -/
def subsystemCorootSpan (P : RootDatum ι X Y) (Ψ : Set ι) : Submodule ℤ Y :=
  Submodule.span ℤ (P.coroot '' Ψ)

variable [Finite ι]

/-- **Intrinsic definition of bad prime** of a finite reduced `RootDatum P`: a prime `p` dividing
some simple-root coefficient of the highest root of some irreducible component of a base `b`. -/
def IsBadPrimeRootDatum (P : RootDatum ι X Y) [P.IsReduced] (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (b : P.Base) (C : Component b) (j : compSupport b C),
    (p : ℤ) ∣ rootCoeff b (highestRootOfComp b C) j.1

/-- **Good characteristic** for a finite reduced `RootDatum P`: `p` is not a bad prime. It is meant for `p = 0` or `p` prime;
as defined it also holds for `1` and for every composite number, so theorems must assume that `p` is prime where this matters. -/
def IsGoodCharRootDatum (P : RootDatum ι X Y) [P.IsReduced] (p : ℕ) : Prop :=
  ¬ IsBadPrimeRootDatum P p

/-- **Very good characteristic** for a finite reduced `RootDatum P`, for `p = 0` or `p` prime (see `IsGoodCharRootDatum`): `p` is
good and, if `p ≠ 0`, does not divide `|det C_Φ|` for a base `b` (equivalently for every base `b`,
`p` is very good for every irreducible component `compDynkinType b C`). -/
def IsVeryGoodCharRootDatum (P : RootDatum ι X Y) [P.IsReduced] (p : ℕ) : Prop :=
  IsGoodCharRootDatum P p ∧
    (p = 0 ∨ ∀ (b : P.Base) (C : Component b), ¬ (p ∣ (compDynkinType b C).cartanMatrix.det.natAbs))

/-- **Intrinsic definition of torsion prime of the root system `Φ`** (i.e., of the simply
connected group): a prime `p` dividing some simple-coroot coefficient of `θ^∨` (the coroot of
the highest root `θ`) of some irreducible component. -/
def IsTorsionPrimeRootSystem (P : RootDatum ι X Y) [P.IsReduced] (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (b : P.Base) (C : Component b) (j : compSupport b C),
    (p : ℤ) ∣ corootCoeff b (highestRootOfComp b C) j.1

/-- **Intrinsic definition of torsion prime of the `RootDatum P`** (Steinberg 1975): a prime `p`
that is either a torsion prime of the root system `Φ` OR divides the order of a torsion element
of `Y ⧸ ℤΦ^∨` (i.e., `Y ⧸ ℤΦ^∨` has `p`-torsion). -/
def IsTorsionPrimeRootDatum (P : RootDatum ι X Y) [P.IsReduced] (p : ℕ) : Prop :=
  p.Prime ∧ (IsTorsionPrimeRootSystem P p ∨ ∃ q : Y ⧸ P.corootSpan ℤ, q ≠ 0 ∧ p • q = 0)

/-! #### Agreement with `SimpleDynkinType` tables on every irreducible component -/

variable {P : RootDatum ι X Y}

/-- For a fixed base `b` and component `C`, `p` divides a simple-root coefficient of
`highestRootOfComp b C` iff `(compDynkinType b C).IsBadPrime p`. -/
theorem comp_isBadPrime_iff [P.IsReduced] (b : P.Base) (C : Component b) {p : ℕ} (hp : p.Prime) :
    (∃ j : compSupport b C, (p : ℤ) ∣ rootCoeff b (highestRootOfComp b C) j.1) ↔
      (compDynkinType b C).IsBadPrime p := by
  have hht := (highestRootOfComp_coeffs_eq b C).2
  rw [SimpleDynkinType.isBadPrime_iff_exists_dvd_highestRootCoeff (compDynkinType_isCanonical b C) hp]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(compEquiv b C).symm j, ?_⟩
    have h1 := hht ((compEquiv b C).symm j)
    rw [(compEquiv b C).apply_symm_apply] at h1
    rw [h1] at hj
    exact Int.ofNat_dvd.mp hj
  · rintro ⟨i, hi⟩
    refine ⟨compEquiv b C i, ?_⟩
    rw [hht i]
    exact Int.ofNat_dvd.mpr hi

/-- For a fixed base `b` and component `C`, `p` divides a simple-coroot coefficient of
`(highestRootOfComp b C)^∨` iff `(compDynkinType b C).IsTorsionPrime p`. -/
theorem comp_isTorsionPrime_iff [P.IsReduced] (b : P.Base) (C : Component b) {p : ℕ} (hp : p.Prime) :
    (∃ j : compSupport b C, (p : ℤ) ∣ corootCoeff b (highestRootOfComp b C) j.1) ↔
      (compDynkinType b C).IsTorsionPrime p := by
  have hht := (highestRootOfComp_coeffs_eq b C).1
  rw [SimpleDynkinType.isTorsionPrime_iff_exists_dvd_highestCorootCoeff (compDynkinType_isCanonical b C) hp]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(compEquiv b C).symm j, ?_⟩
    have h1 := hht ((compEquiv b C).symm j)
    rw [(compEquiv b C).apply_symm_apply] at h1
    rw [h1] at hj
    exact Int.ofNat_dvd.mp hj
  · rintro ⟨i, hi⟩
    refine ⟨compEquiv b C i, ?_⟩
    rw [hht i]
    exact Int.ofNat_dvd.mpr hi

/-- If `p` is very good for `P`, then for every base `b` and every component `C`,
`(compDynkinType b C).IsVeryGoodChar p`, and if `p` is prime then `¬ (p ∣ b.cartanMatrix.det.natAbs)`. -/
theorem isVeryGoodChar_comp_of_isVeryGoodCharRootDatum [P.IsReduced] {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharRootDatum P p) (b : P.Base) (C : Component b) :
    (compDynkinType b C).IsVeryGoodChar p := by
  rw [SimpleDynkinType.isVeryGoodChar_iff_isGoodChar_and_not_dvd_det (compDynkinType_isCanonical b C) (Or.inr hp)]
  refine ⟨?_, ?_⟩
  · intro hbad
    apply hvg.1
    exact ⟨hp, b, C, (comp_isBadPrime_iff b C hp).mpr hbad⟩
  · rcases hvg.2 with rfl | hndvd
    · exact absurd rfl hp.ne_zero
    · exact Or.inr (hndvd b C)

theorem not_dvd_det_of_isVeryGoodCharRootDatum [DecidableEq ι] [P.IsReduced] {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharRootDatum P p) (b : P.Base) :
    ¬ (p ∣ b.cartanMatrix.det.natAbs) := by
  let : Fintype (Component b) := Fintype.ofFinite _
  rw [det_cartanMatrix_eq_prod_comp b, Int.natAbs_prod]
  intro hdvd
  have hprod : ∀ S : Finset (Component b),
      p ∣ ∏ C ∈ S, (compDynkinType b C).cartanMatrix.det.natAbs →
        ∃ C ∈ S, p ∣ (compDynkinType b C).cartanMatrix.det.natAbs := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | @insert C S hC ih =>
      rw [Finset.prod_insert hC]
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact ⟨C, Finset.mem_insert_self _ _, h1⟩
      · obtain ⟨C', hC', hdiv⟩ := ih h2
        exact ⟨C', Finset.mem_insert_of_mem hC', hdiv⟩
  obtain ⟨C, _, hC⟩ := hprod Finset.univ hdvd
  rcases hvg.2 with rfl | hndvd
  · exact hp.ne_zero rfl
  · exact hndvd b C hC

/-- For any very good prime `p` of `P`, `X ⧸ ℤΦ` has no `p`-torsion. -/
theorem no_p_torsion_rootQuot_of_isVeryGood [P.IsReduced] [Module.Finite ℤ X]
    {p : ℕ} (hp : p.Prime) (hvg : IsVeryGoodCharRootDatum P p)
    (q : X ⧸ P.rootSpan ℤ) (hq : p • q = 0) : q = 0 := by
  let : DecidableEq ι := Classical.decEq _
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  exact no_p_torsion_rootQuot_of_not_dvd_det b hp (not_dvd_det_of_isVeryGoodCharRootDatum hp hvg b) q hq

/-- For any very good prime `p` of `P`, `Y ⧸ ℤΦ^∨` has no `p`-torsion. -/
theorem no_p_torsion_corootQuot_of_isVeryGood [P.IsReduced] [Module.Finite ℤ X]
    {p : ℕ} (hp : p.Prime) (hvg : IsVeryGoodCharRootDatum P p)
    (q : Y ⧸ P.corootSpan ℤ) (hq : p • q = 0) : q = 0 := by
  let : DecidableEq ι := Classical.decEq _
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  exact no_p_torsion_corootQuot_of_not_dvd_det b hp (not_dvd_det_of_isVeryGoodCharRootDatum hp hvg b) q hq

/-- Every very good prime of `P` is not a torsion prime of `P`. -/
theorem not_isTorsionPrimeRootDatum_of_isVeryGood [P.IsReduced] [Module.Finite ℤ X]
    {p : ℕ} (hp : p.Prime) (hvg : IsVeryGoodCharRootDatum P p) :
    ¬ IsTorsionPrimeRootDatum P p := by
  rintro ⟨_, hsys | ⟨q, hq0, hqp⟩⟩
  · obtain ⟨_, b, C, hC⟩ := hsys
    have htor : (compDynkinType b C).IsTorsionPrime p := (comp_isTorsionPrime_iff b C hp).mp hC
    have hbad : (compDynkinType b C).IsBadPrime p :=
      SimpleDynkinType.isTorsionPrime_imp_isBadPrime _ _ htor
    exact hvg.1 ⟨hp, b, C, (comp_isBadPrime_iff b C hp).mpr hbad⟩
  · exact hq0 (no_p_torsion_corootQuot_of_isVeryGood hp hvg q hqp)

end ClosedSubsystemsAndPrimes

end GroupScheme

end AlgebraicGeometry
