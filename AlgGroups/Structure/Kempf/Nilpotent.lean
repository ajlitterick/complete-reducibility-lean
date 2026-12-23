/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Disconnected.RootDatum
import AlgGroups.Structure.Kempf.MinWeight
import AlgGroups.Structure.Transporter.Exp

/-!
# Nilpotent elements of `Lie G` are unstable

An element `v` of `Lie G` is nilpotent if its invariant derivation is locally nilpotent (`IsLocNil`).

* `isLocNil_map_iff`: nilpotency of an element of `Lie H` can be tested in `Lie G`, for `H ≤ G` closed.
* `mem_lieUnipotent_of_minWeight_pos`, `minWeight_pos_of_mem_lieUnipotent`: for `v ≠ 0`, `m(v, γ) > 0` iff
  `v ∈ Lie R_u(P_γ)`.
* `NilpotentMemLieBorelRadical`: the statement that every nilpotent element of `Lie G`, `G` connected reductive,
  lies in the Lie algebra of the unipotent radical of a Borel subgroup (Borel, *Linear Algebraic Groups*, 2nd ed.,
  14.25). It is proved in `AlgGroups.Structure.Borel.NilpotentBorel`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section Subgroup

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- `D_v` on `k[H] = A / I` lifts to the invariant derivation of the image of `v` in `Lie G`. -/
private lemma invDeriv_mk (I : Ideal A) [I.IsHopfIdeal k] (v : PointDerivation k (A ⧸ I)) (a : A) :
    invDeriv v (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk I (invDeriv (PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) I) v) a) := by
  classical
  let π := Bialgebra.Quotient.mkBialgHom (R := k) I
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [invDeriv_repr _ 𝓡, map_sum]
  refine (invDeriv_repr v (𝓡.induced π.toCoalgHom)).trans (Finset.sum_congr rfl fun i _ => ?_)
  rfl

/-- Nilpotency of an element of `Lie H` can be tested in `Lie G`, for a closed subgroup `H` of `G`. -/
theorem isLocNil_map_iff (I : Ideal A) [I.IsHopfIdeal k] (v : PointDerivation k (A ⧸ I)) :
    IsLocNil (PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) I) v) ↔ IsLocNil v := by
  set w := PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) I) v
  have hpow : ∀ (n : ℕ) (a : A),
      (invDeriv v ^ n) (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I ((invDeriv w ^ n) a) := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, invDeriv_mk, ih]
  have hc : ∀ (n : ℕ) (a : A), Coalgebra.counit (R := k) ((invDeriv v ^ n) (Ideal.Quotient.mk I a)) =
      Coalgebra.counit (R := k) ((invDeriv w ^ n) a) := fun n a => by rw [hpow]; rfl
  constructor
  · intro h a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨N, hN⟩ := h a
    exact ⟨N, fun n hn => by rw [hc]; exact hN n hn⟩
  · intro h a
    obtain ⟨N, hN⟩ := h (Ideal.Quotient.mk I a)
    exact ⟨N, fun n hn => by rw [← hc]; exact hN n hn⟩

end Subgroup

section Connected

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]

omit [IsAlgClosed k] [IsDomain A] in
/-- A vector with `m(v, γ) > 0` lies in `Lie Q_γ`. -/
lemma mem_lieUnipotent_of_minWeight_pos
    {γ : Cocharacter k (Spec[k] A)} {v : PointDerivation k A}
    (h : 0 < minWeight γ v) :
    v ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A γ) :=
  (mem_pointDerivationKill_dynamicUnipotent_iff γ v).2 fun _ hn =>
    pdWeightProj_eq_zero_of_lt_minWeight γ (lt_of_le_of_lt hn h)

omit [IsAlgClosed k] [IsDomain A] in
/-- A nonzero vector of `Lie Q_γ` has `m(v, γ) > 0`. -/
lemma minWeight_pos_of_mem_lieUnipotent
    {γ : Cocharacter k (Spec[k] A)} {v : PointDerivation k A} (hv : v ≠ 0)
    (h : v ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A γ)) :
    0 < minWeight γ v := by
  by_contra hn
  exact pdWeightProj_minWeight_ne_zero γ hv
    ((mem_pointDerivationKill_dynamicUnipotent_iff γ v).1 h _ (not_lt.1 hn))

variable (k A) in
/-- **Nilpotent elements and Borel subgroups.** Let `G = Spec A` be connected reductive over
`k = k̄`. Every nilpotent element of `Lie G` lies in the Lie algebra of the unipotent radical of some
Borel subgroup of `G`. Here `v` is nilpotent if its invariant derivation is locally nilpotent
(`IsLocNil`), equivalently if it acts nilpotently on every rational `G`-module.

Source: A. Borel, *Linear Algebraic Groups*, 2nd ed., GTM 126, 1991, Proposition 14.25. (`Lie G` is
the union of the Lie algebras of the Borel subgroups `B`; a nilpotent element of `Lie B` maps to a
nilpotent element of the Lie algebra of the torus `B/R_u(B)`, which is `0`.)

Proved: `nilpotentMemLieBorelRadical` in `AlgGroups.Structure.Borel.NilpotentBorel`. -/
def NilpotentMemLieBorelRadical : Prop :=
  IsReductive k (Spec[k] A) →
    ∀ v : PointDerivation k A, IsLocNil v →
      ∃ (I_B : Ideal A) (_ : I_B.IsHopfIdeal k), IsBorelIdeal k A I_B ∧
        v ∈ pointDerivationKill (k := k) (unipotentRadicalIdealOf (k := k) I_B)

end Connected

end GroupScheme
end AlgebraicGeometry
