import AlgGroups.Foundations.Lie.Bracket
import AlgGroups.Structure.Lie.Separability.Basic
import AlgGroups.Structure.Lie.SubgroupRoots
import AlgGroups.Structure.RootSubgroups.Product
import AlgGroups.Structure.Transporter.Cell

/-! # Separability in characteristic zero

The characteristic zero part of Theorem 5.4 only needs the tangent-space
consequence of Cartier's theorem. The convolution powers of a derivation
at the counit provide a direct proof. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

section Powers
open PointDerivation

local notation:max "X" D:max => toConvDual D

private theorem binomial (D : PointDerivation k A) (n : ℕ) (a b : A) :
    ((X D)^n).ofConv (a*b) =
      ∑ p ∈ Finset.antidiagonal n, n.choose p.1 •
        (((X D)^p.1).ofConv a * ((X D)^p.2).ofConv b) := by
  have hc : Commute (tensorDual (X D) 1) (tensorDual 1 (X D)) := by
    change tensorDual (X D) 1 * tensorDual 1 (X D) =
      tensorDual 1 (X D) * tensorDual (X D) 1
    rw [tensorDual_mul, tensorDual_mul, one_mul, mul_one]
  have h := isPrimDual_toConvDual D
  unfold IsPrimDual at h
  rw [← mulDual_tmul, map_pow, h, hc.add_pow', ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [tensorDual_pow_left, tensorDual_pow_right, tensorDual_mul, mul_one, one_mul]
  change (n.choose p.1 • (tensorDual ((X D)^p.1) ((X D)^p.2)).ofConv) (a ⊗ₜ[k] b) = _
  rw [LinearMap.smul_apply,tensorDual_tmul]

private theorem convolution_power (D : PointDerivation k A) (a : A)
    (ha : Coalgebra.counit (R := k) a = 0) (m : ℕ) :
    (∀ n < m, ((X D)^n).ofConv (a^m) = 0) ∧
      ((X D)^m).ofConv (a^m) = (m.factorial : k) * D a ^ m := by
  have hz : ((X D)^0).ofConv a = 0 := by rw [pow_zero]; exact ha
  induction m with
  | zero =>
    refine ⟨fun n hn => (Nat.not_lt_zero _ hn).elim,?_⟩
    rw [pow_zero, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact Bialgebra.counit_one
  | succ m ih =>
    constructor
    · intro n hn
      rw [pow_succ, binomial]
      apply Finset.sum_eq_zero
      rintro ⟨i,j⟩ hij
      change n.choose i • (((X D)^i).ofConv (a^m) * ((X D)^j).ofConv a) = 0
      have h : i+j=n := Finset.mem_antidiagonal.mp hij
      by_cases hi : i < m
      · rw [ih.1 i hi, zero_mul, smul_zero]
      · rw [show j = 0 by omega, hz, mul_zero, smul_zero]
    · rw [pow_succ a, binomial, Finset.sum_eq_single (m,1)]
      · change (m+1).choose m • (((X D)^m).ofConv (a^m) * ((X D)^1).ofConv a) = _
        rw [ih.2, pow_one, toConvDual_ofConv_apply, Nat.choose_succ_self_right,
          nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ring
      · rintro ⟨i,j⟩ hij hne
        have h : i+j=m+1 := Finset.mem_antidiagonal.mp hij
        change (m+1).choose i • (((X D)^i).ofConv (a^m) * ((X D)^j).ofConv a) = 0
        by_cases hi : i < m
        · rw [ih.1 i hi, zero_mul, smul_zero]
        have hi' : i ≠ m := fun he => hne (Prod.ext he (show j=1 by omega))
        rw [show j=0 by omega, hz, mul_zero, smul_zero]
      · exact fun hn => (hn (Finset.mem_antidiagonal.mpr rfl)).elim

private theorem nilpotent_killed [CharZero k] (D : PointDerivation k A)
    {a : A} (ha : IsNilpotent a) : D a = 0 := by
  have h : Coalgebra.counit (R := k) a = 0 :=
    (ha.map (Bialgebra.counitAlgHom k A)).eq_zero
  obtain ⟨m,hm⟩ := ha
  have he := (convolution_power D a h m).2
  rw [hm, map_zero] at he
  exact eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_left_eq_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) he.symm)

end Powers

/-- In characteristic zero, reduction of a closed subgroup preserves its
Lie algebra inside the ambient Lie algebra. -/
theorem lie_radical_charZero [CharZero k] (I : Ideal A) [I.IsHopfIdeal k] :
    pointDerivationKill (k := k) I.radical = pointDerivationKill (k := k) I := by
  apply le_antisymm (pointDerivationKill_anti Ideal.le_radical)
  intro D hD a ha
  rw [← subgroupLieMap_symm I D hD, subgroupLieMap_apply]
  apply nilpotent_killed
  obtain ⟨n,hn⟩ := ha
  exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn]⟩

theorem scheme_centraliser_hopf (K : Ideal A) [K.IsHopfIdeal k]
    (H : Subgroup (WithConv (A →ₐ[k] k))) :
    (K ⊔ centraliserPtsIdeal H).IsHopfIdeal k :=
  isHopfIdeal_of_forall_subgroup k A _ fun T _ _ =>
    ⟨killsSubgroupGen K T ⊓ centraliserPtsSubgroup H T, fun x => by
      rw [Subgroup.mem_inf, mem_killsSubgroupGen_iff, mem_centraliserPtsSubgroup_iff,
        CommutingCocharacters.killsIdeal_sup_iff]⟩

/-- **Journal Theorem 5.4, characteristic zero.** -/
theorem isSeparableFor_of_charZero [CharZero k] (K : Ideal A) [K.IsHopfIdeal k]
    (H : Subgroup (WithConv (A →ₐ[k] k))) : IsSeparableFor K H := by
  have := scheme_centraliser_hopf K H
  rw [IsSeparableFor, lie_radical_charZero, pointDerivationKill_sup,
    pointDerivationKill_centraliserPtsIdeal]

/-- In characteristic zero every subgroup of the ground-field points is separable. -/
theorem separable_charZero [CharZero k] (H : Subgroup (WithConv (A →ₐ[k] k))) :
    IsSeparablePts H :=
  (isSeparableFor_bot_iff H).mp (isSeparableFor_of_charZero ⊥ H)

end AlgebraicGeometry.GroupScheme
