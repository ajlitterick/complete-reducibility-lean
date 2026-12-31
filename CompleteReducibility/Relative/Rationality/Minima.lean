/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Rationality.Below

/-! # Minimal rational parabolics and Levis -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

section Definitions

variable (F) (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀)))

def IsMinimalRationalOvergroup (H P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  Minimal (fun Q => IsRationalParabolic F K Q ∧ H ≤ Q) P

def IsRationalLevi (L : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ L = dynamicLevi k (k ⊗[F] A₀) c

def IsMinimalRationalLevi (H L : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  Minimal (fun M => IsRationalLevi F K M ∧ H ≤ M) L

end Definitions

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

section Minimal

variable [IsNoetherianRing (k ⊗[F] A₀)]

theorem IsRationalParabolic.exists_minimal (hp : IsRationalParabolic F K P) (h : H ≤ P) :
    ∃ Q, IsMinimalRationalOvergroup F K H Q ∧ Q ≤ P := by
  let D := {Q | IsRationalParabolic F K Q ∧ H ≤ Q ∧ Q ≤ P}
  obtain ⟨Q, hq⟩ := exists_minimal_of_isRParabolic (D := D)
    (fun _ hQ => hQ.1.geometric.isRParabolic) ⟨P, hp, h, le_rfl⟩
  exact ⟨Q, ⟨⟨hq.prop.1, hq.prop.2.1⟩, fun _ hx hl =>
    hq.2 ⟨hx.1, hx.2, hl.trans hq.prop.2.2⟩ hl⟩, hq.prop.2.2⟩

theorem IsRationalLevi.exists_minimal (hp : IsRationalLevi F K P) (h : H ≤ P) :
    ∃ Q, IsMinimalRationalLevi F K H Q ∧ Q ≤ P := by
  let D := {Q | IsRationalLevi F K Q ∧ H ≤ Q ∧ Q ≤ P}
  have he : ∃ Q, Minimal (· ∈ D) Q := by
    refine exists_minimal_of_closed_points (fun Q hQ => ?_) ⟨P, hp, h, le_rfl⟩
    obtain ⟨c, -, rfl⟩ := hQ.1
    exact ⟨dynamicLeviIdeal k (k ⊗[F] A₀) c, fun g => killsIdeal_levi_iff_mem c g⟩
  obtain ⟨Q, hq⟩ := he
  exact ⟨Q, ⟨⟨hq.prop.1, hq.prop.2.1⟩, fun _ hx hl =>
    hq.2 ⟨hx.1, hx.2, hl.trans hq.prop.2.2⟩ hl⟩, hq.prop.2.2⟩

theorem exists_minimal_rational_levi :
    ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ IsMinimalRationalLevi F K H (dynamicLevi k (k ⊗[F] A₀) c) := by
  have ht : IsRationalLevi F K ⊤ := ⟨_, rationalIn_trivial, (dynamicLevi_trivial _ _).symm⟩
  obtain ⟨L, hm, -⟩ := ht.exists_minimal (show H ≤ ⊤ from le_top)
  obtain ⟨c, hc, rfl⟩ := hm.prop.1
  exact ⟨c, hc, hm⟩

end Minimal

theorem RationalIrreducibleInLevi.minimal [Infinite k]
    (hi : RationalIrreducibleInLevi F K H c) (hc : RationalIn F K c)
    (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c) : IsMinimalRationalLevi F K H (dynamicLevi k (k ⊗[F] A₀) c) := by
  refine ⟨⟨⟨c, hc, rfl⟩, hh⟩, ?_⟩
  rintro M ⟨⟨d, hd, rfl⟩, hl⟩ hle
  have hf := cocharFactorsThrough_dynamicLevi_of_le hle
    ((cocharFactorsThrough_iff_eval_of_infinite _ d).mpr
      (fun t => (killsIdeal_levi_iff k _).mpr (mem_leviSubgroup_cocharEval _ t)))
  obtain ⟨hp, hn⟩ := (le_dynamicLevi_iff _).mp hl
  exact (le_dynamicLevi_iff _).mpr ⟨hi d hd hf hp, hi d.neg hd.neg (CocharFactorsThrough.neg _ hf) hn⟩

variable [IsAlgClosed k]

/-- In a minimal rational Levi the restricted tests coincide. This
part needs no reductivity hypothesis. -/
theorem IsMinimalRationalLevi.cr_iff_irreducible [Algebra.FiniteType k (k ⊗[F] A₀)]
    (hm : IsMinimalRationalLevi F K H (dynamicLevi k (k ⊗[F] A₀) c)) (hc : RationalIn F K c) :
    RationalCRInLevi F K H c ↔ RationalIrreducibleInLevi F K H c := by
  refine ⟨fun h d hd hcd hh => ?_, RationalIrreducibleInLevi.cr⟩
  obtain ⟨e, he, hce, hp, hl⟩ := h d hd hcd hh
  obtain ⟨m, hf⟩ := hc.exists_nsmul_add he hce
  obtain ⟨f, hr, -, -, hL⟩ := hf m le_rfl
  have hle : dynamicLevi k (k ⊗[F] A₀) c ≤ dynamicLevi k (k ⊗[F] A₀) c ⊓ dynamicLevi k (k ⊗[F] A₀) e :=
    hm.2 ⟨⟨f, hr, hL.symm⟩, le_inf hm.prop.2 hl⟩ inf_le_left
  exact (le_inf (hle.trans (inf_le_right.trans (dynamicLevi_le_dynamicParabolic _ _ _)))
    le_rfl).trans (hp.ge.trans inf_le_left)

end AlgebraicGeometry.GroupScheme
