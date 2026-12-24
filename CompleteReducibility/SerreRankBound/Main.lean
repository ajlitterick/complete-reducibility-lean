/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E6Seven
import CompleteReducibility.SerreRankBound.E7Large
import CompleteReducibility.SerreRankBound.E8Thirteen.Main
import CompleteReducibility.SerreRankBound.F4Five
import CompleteReducibility.SerreRankBound.FromE8

/-!
# Images of `SL₂` in exceptional groups, in characteristic larger than the rank

* `isGCompletelyReducible_range_of_rank_lt`: **let `G` be a simply connected group of type `F₄`, `E₆`, `E₇` or `E₈` over an algebraically closed field of characteristic `p`. If `p` is
  larger than the rank of `G`, then the image of every homomorphism from `SL₂` to `G` is `G`-completely reducible.** The homomorphism is arbitrary: it may be inseparable, or trivial.
* `serreA1_of_rank_lt`: the same as a `SerreBound.SerreA1`.

This is the case of images of `SL₂` in J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki, Exposé 932, Astérisque 299 (2005), Théorème 4.4: if `p` is larger than the ranks
of the simple factors of `G`, then all connected reductive subgroups of `G` are `G`-completely reducible. For exceptional `G` this is due to M. W. Liebeck and G. M. Seitz, *Reductive
subgroups of exceptional algebraic groups*, Mem. Amer. Math. Soc. 580 (1996), Theorem 1. The proof here is different and uses no classification of subgroups. Other
connected reductive subgroups of exceptional groups, and type `G₂`, are not treated here. For all connected reductive subgroups of the groups of type `A`, `B`, `C` and `D` see
`CompleteReducibility.SerreRankBound.Classical.Main`.

## The proof

Suppose that the image of `φ : SL₂ → G` is not completely reducible, and let `P = L Q` be a minimal parabolic subgroup which contains it. Then some level of the Lie algebra of `Q` has
nonzero first cohomology, as a module for `SL₂` through `L` (`Support.Levels`), and so has a composition factor `(L(p - 2) ⊗ L(1)^[1])^[i]` (`ReductiveReps.SL2.ExtSimple`). This gives
long chains of roots in the level (`Char.Chain`, `Char.Height`).

* If `p` is large, there are no such chains, by the heights of the roots (`SerreA1.gcr_of_heights`). This is sufficient for `F₄` and `p ≥ 7`, `E₆` and `p ≥ 11`, `E₇` and `p ≥ 13`,
  `E₈` and `p ≥ 19`.
* For `F₄` and `p = 5`, `E₆` and `p = 7`, `E₈` and `p = 13` the possible chains are listed, and the values of the simple roots are excluded by relations between the weights of the
  levels (`F4Five`, `E6Seven`, `E8Thirteen.Main`).
* For `E₈` and `p = 17` one case is left, which is excluded by an argument with the bracket of the Lie algebra (`Bracket.Seventeen`).
* For `E₈` and `p = 11` see `E8Eleven.Main`. The case of `E₇` and `p = 11` follows from this (`FromE8`).
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound

open SerreBound SerreA1

/-- Type `F₄`, characteristic at least `7`. -/
theorem serreA1_F4_of_ge (k : Type u) [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 7 ≤ p) : SerreBound.SerreA1 k .F4 :=
  fun _ _ _ _ _ _ _ _ _ _ hsc hty φ => gcr_of_heights cartF4 IntVector.validF4 rootList_F4 heights_F4 hsc.isSemisimpleGroup hty
    ((Fact.out : p.Prime).odd_of_ne_two (by omega)) (by omega) (by omega) φ

/-- Type `E₆`, characteristic at least `11`. -/
theorem serreA1_E6_of_ge (k : Type u) [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 11 ≤ p) : SerreBound.SerreA1 k .E6 :=
  fun _ _ _ _ _ _ _ _ _ _ hsc hty φ => gcr_of_heights cartE6 IntVector.validE6 rootList_E6 heights_E6 hsc.isSemisimpleGroup hty
    ((Fact.out : p.Prime).odd_of_ne_two (by omega)) (by omega) (by omega) φ

/-- **Images of `SL₂` in exceptional groups**, as a `SerreBound.SerreA1`. -/
theorem serreA1_of_rank_lt (k : Type u) [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] {t : SimpleDynkinType}
    (ht : t = .F4 ∨ t = .E6 ∨ t = .E7 ∨ t = .E8) (hp : t.rank < p) : SerreBound.SerreA1 k t := by
  have h : ∀ n, ¬ n.Prime → p ≠ n := fun n hn h => hn (h ▸ Fact.out)
  have h6 := h 6 (by norm_num); have h8 := h 8 (by norm_num); have h9 := h 9 (by norm_num); have h10 := h 10 (by norm_num); have h12 := h 12 (by norm_num)
  have h14 := h 14 (by norm_num); have h15 := h 15 (by norm_num); have h16 := h 16 (by norm_num); have h18 := h 18 (by norm_num)
  rcases ht with rfl | rfl | rfl | rfl
  · change 4 < p at hp
    by_cases h1 : p = 5
    · subst h1; exact serreA1_F4_five k
    · exact serreA1_F4_of_ge k (p := p) (by omega)
  · change 6 < p at hp
    by_cases h1 : p = 7
    · subst h1; exact serreA1_E6_seven k
    · exact serreA1_E6_of_ge k (p := p) (by omega)
  · change 7 < p at hp
    by_cases h1 : p = 11
    · subst h1; exact serreA1_E7_eleven k
    · exact serreA1_E7_of_ge k (p := p) (by omega)
  · change 8 < p at hp
    by_cases h1 : p = 11
    · subst h1; exact serreA1_E8_eleven k
    by_cases h2 : p = 13
    · subst h2; exact serreA1_E8_thirteen k
    by_cases h3 : p = 17
    · subst h3; exact serreA1_E8_seventeen k
    · exact serreA1_E8_of_ge k (p := p) (by omega)

open scoped MonoidalCategory MonObj in
/-- **Images of `SL₂` in exceptional groups.** Let `G = Spec A` be a simply connected group of type `t`, one of `F₄`, `E₆`, `E₇`, `E₈`, over an algebraically closed field of
characteristic `p`, and suppose that `p` is larger than the rank of `G`. Then the image of every homomorphism `φ : SL₂ → G` is `G`-completely reducible. -/
theorem isGCompletelyReducible_range_of_rank_lt {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] {t : SimpleDynkinType}
    (ht : t = .F4 ∨ t = .E6 ∨ t = .E7 ∨ t = .E8) (hp : t.rank < p) {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    (hsc : IsSimplyConnected I hred hT) (hty : IsOfDynkinType I hred hT t) (φ : A →ₐc[k] SLHopf k (Fin 2)) :
    IsGCompletelyReducible k A ((kPointsPullHom (k := k) φ).range.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) :=
  serreA1_of_rank_lt k ht hp A hred I hT hsc hty φ

end SerreRankBound
end GroupScheme
end AlgebraicGeometry
