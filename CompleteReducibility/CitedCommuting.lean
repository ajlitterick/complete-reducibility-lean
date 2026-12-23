import CompleteReducibility.CommutingProducts
import CompleteReducibility.SimpleFactorCR
import AlgGroups.Structure.SimpleFactors.Classification

/-!
# Commuting complete reducibility subgroups (cited)

Results of Bate, Martin and Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew.
Math. 621 (2008), 213-235, on products of commuting subgroups, stated as propositions
(`def … : Prop`). Theorems that use them take them as hypotheses. The third is proved in a later file.

* `CommutingConnectedGCRProduct` (Theorem 1.3),
* `ClassicalFactorCommutingGCR` (Theorem 4.6),
* `GCRProductIffIdentityComponent` (Proposition 5.6, first assertion).

Lemma 2.7 is in `CompleteReducibility.CitedEpiCR` for epimorphisms with finite kernel. Not encoded: Example 5.3 (needs `Sp_8`, `SL_2 × SL_2` acting on a tensor product).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- **Products of commuting `G`-cr subgroups (cited).** Let `G = Spec A` be a connected reductive
group over `k = k̄` of characteristic `p ≥ 0`, with maximal torus `T = Spec (A ⧸ I)`. Suppose that
`p` is good for `G` or `p > 3`. If `X` and `Y` are commuting connected closed `G`-completely
reducible subgroups of `G`, then `XY` is `G`-completely reducible.

Source: M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine
angew. Math. 621 (2008), 213–235, Theorem 1.3, p. 214: "Suppose that `G` is connected and that `p`
is good for `G` or `p > 3`. Let `A` and `B` be commuting connected `G`-completely reducible
subgroups of `G`. Then `AB` is `G`-completely reducible." Here `p = 0` counts as good
(`IsGoodCharGroup` holds for `p` not a bad prime) and `ringChar k = p`. -/
def CommutingConnectedGCRProduct [IsDomain A] : Prop :=
  ∀ (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (I : Ideal A) [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I),
    (IsGoodCharGroup I hred hT (ringChar k) ∨ 3 < ringChar k) → CommutingConnectedProductGCR k A

/-- A simple Dynkin type of classical type: `A_n`, `B_n`, `C_n` or `D_n`. -/
def SimpleDynkinType.IsClassical : SimpleDynkinType → Prop
  | .A _ | .B _ | .C _ | .D _ => True
  | _ => False

/-- **Theorem 1.3 for simple groups of classical type (cited).** Let `G'` be a connected reductive
group over `k = k̄` and `H_C` one of its simple factors, of classical type (`A_n`, `B_n`, `C_n`
or `D_n`, with respect to a base `b`). If `p = char k` is good for `H_C` or `p > 3`, then the
product of any two commuting connected `H_C`-completely reducible subgroups of `H_C` is
`H_C`-completely reducible.

Source: M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine
angew. Math. 621 (2008), 213–235, Theorem 4.6, p. 225: "Theorem 1.3 holds for `G` a simple group
of classical type". The simple group `G` of the theorem is `H_C` (a simple factor is a simple
algebraic group, possibly after passing to the isogeny class: `(∗)` depends only on the type, by
Lemma 4.3 there). Goodness of `p` for `H_C` is the table condition on its type
(`SimpleDynkinType.IsGoodChar`), as in BMR §2.1. -/
def ClassicalFactorCommutingGCR : Prop :=
  ∀ (B : Type u) [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
    (hred : IsReductive k ((Spec ↧B).asOver (Spec ↧k))) (I : Ideal B) [I.IsHopfIdeal k]
    [IsDomain (B ⧸ I)] (hT : IsMaxTorusIdeal k B I) (b : (reductiveRootDatum I hred hT).Base)
    (C : GroupRootComponent I hred hT),
    (simpleFactorType I hred hT b C).IsClassical →
      ((simpleFactorType I hred hT b C).IsGoodChar (ringChar k) ∨ 3 < ringChar k) →
      CommutingConnectedProductGCR k (B ⧸ simpleFactorIdeal I hred hT C)

/-- **Products with a finite quotient of order prime to `p`.** Let `G = Spec A` be a
reductive group over `k = k̄`, possibly non-connected. Let `X = killSubgroup K₁` and
`Y = killSubgroup K₂` be closed `G`-completely reducible subgroups such that `X` normalises `Y`.
Let `X° = killSubgroup K₁'` and `Y° = killSubgroup K₂'` be their identity components (`K₁'`, `K₂'`
prime Hopf ideals with `X° ≤ X`, `Y° ≤ Y` of finite index), and suppose `X°` centralises `Y°` and the
index of `X°Y°` in `XY` is a unit in `k` (prime to `p`). Then `XY` is `G`-completely reducible if
and only if `X°Y°` is.

Source: M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine
angew. Math. 621 (2008), 213–235, Proposition 5.6, p. 233 (first assertion; "Let `A`, `B` be
`G`-completely reducible subgroups of `G` such that `A` normalizes `B`, `A⁰` centralizes `B⁰` and
the index of `(AB)⁰` in `AB` is coprime to `p`. Then `AB` is `G`-completely reducible if and only if
`(AB)⁰` is `G`-completely reducible"; the proof notes `(AB)⁰ = A⁰B⁰`). The final sentence of the
proposition (`p` good for `G⁰'`) is not encoded.

Proved: `gcrProductIffIdentityComponent` in `CompleteReducibility.ProductIdentityComponentCR`. -/
def GCRProductIffIdentityComponent : Prop :=
  IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
    ∀ (K₁ K₂ K₁' K₂' : Ideal A) [K₁.IsHopfIdeal k] [K₂.IsHopfIdeal k] [K₁'.IsHopfIdeal k]
      [K₂'.IsHopfIdeal k] [K₁'.IsPrime] [K₂'.IsPrime],
      killSubgroup (k := k) K₁' ≤ killSubgroup (k := k) K₁ →
      killSubgroup (k := k) K₂' ≤ killSubgroup (k := k) K₂ →
      (((killSubgroup (k := k) K₁').relIndex (killSubgroup (k := k) K₁) : ℕ) ≠ 0) →
      (((killSubgroup (k := k) K₂').relIndex (killSubgroup (k := k) K₂) : ℕ) ≠ 0) →
      IsGCompletelyReducible k A
        ((killSubgroup (k := k) K₁).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
      IsGCompletelyReducible k A
        ((killSubgroup (k := k) K₂).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
      (∀ x ∈ killSubgroup (k := k) K₁, ∀ y ∈ killSubgroup (k := k) K₂,
        x * y * x⁻¹ ∈ killSubgroup (k := k) K₂) →
      (∀ x ∈ killSubgroup (k := k) K₁', ∀ y ∈ killSubgroup (k := k) K₂', Commute x y) →
      ((((killSubgroup (k := k) K₁' ⊔ killSubgroup (k := k) K₂').relIndex
          (killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂) : ℕ) : k) ≠ 0) →
      (IsGCompletelyReducible k A
          ((killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂).map
            (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
        IsGCompletelyReducible k A
          ((killSubgroup (k := k) K₁' ⊔ killSubgroup (k := k) K₂').map
            (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))

end GroupScheme
end AlgebraicGeometry
