/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.Multiples
import ReductiveReps.HighestWeight.Divide
import ReductiveReps.HighestWeight.Steinberg

/-!
# Simple modules are classified by the dominant weights

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)` and let `b` be a base of its roots.

* `hasSimple_iff_dominant`: `lam` is the highest weight of a simple rational module iff it is dominant. By `exists_equiv_of_isHighest` the module is
  unique.
* `exists_steinberg`: Steinberg's tensor product theorem with the modules supplied: for `lam₀` restricted and `lam₁` dominant the module with highest
  weight `lam₀ + p ^ r • lam₁` is `L(lam₀) ⊗ L(lam₁)^[r]`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}

/-- **The highest weights of the simple modules are the dominant weights.** -/
theorem hasSimple_iff_dominant {lam : CharLattice k I} : HasSimple b lam ↔ Dominant b lam :=
  ⟨HasSimple.dominant, fun h => by
    obtain ⟨n, hn, h1⟩ := exists_nsmul_hasSimple h
    exact hasSimple_of_nsmul hn h1⟩

/-- **Steinberg's tensor product theorem**, with the existence of the modules. -/
theorem exists_steinberg (p : ℕ) [Fact p.Prime] [CharP k p] {r : ℕ} (hr : r ≠ 0) {lam₀ lam₁ : CharLattice k I} (h₀ : Restricted b p lam₀)
    (h₁ : Dominant b lam₁) : ∃ (m n : ℕ) (ρ : Representation k (WithConv (A →ₐ[k] k)) (Fin m → k))
      (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k)),
      (IsRational ρ ∧ NoSub ρ ∧ IsHighest b ρ lam₀) ∧ (IsRational σ ∧ NoSub σ ∧ IsHighest b σ lam₁) ∧
      IsRational (ρ.tprod (twistRep p r σ)) ∧ NoSub (ρ.tprod (twistRep p r σ)) ∧ IsHighest b (ρ.tprod (twistRep p r σ)) (lam₀ + p ^ r • lam₁) := by
  obtain ⟨m, ρ, h1, h2, h3⟩ := hasSimple_iff_dominant.2 h₀.dominant
  obtain ⟨n, σ, h4, h5, h6⟩ := hasSimple_iff_dominant.2 h₁
  exact ⟨m, n, ρ, σ, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h1.tprod h4.twist, noSub_tprod_twist p h1 h4 h2 h5 h3 h₀ hr,
    h3.tprod h1 h4.twist (h6.twist h4)⟩

end GroupScheme
end AlgebraicGeometry
