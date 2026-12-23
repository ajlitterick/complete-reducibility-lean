/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Kempf.MinWeight

/-!
# Kempf's optimal cocharacters: definitions and the statement of the theorem

For `G = Spec A` and a "length" `N : Y(G) → ℝ`, the *Kempf ratio* of `v ∈ Lie G` at a cocharacter
`γ` is `kempfRatio N v γ = m(v, γ) / N γ`, where `m(v, γ) = minWeight γ v` is the least weight of
`γ` occurring in `v`. A nontrivial `γ` is *Kempf-optimal* for `v` (`IsKempfOptimal`) if it maximises
this ratio over all nontrivial cocharacters.

`KempfOptimal k A N` is the statement of Kempf's theorem, Ann. of Math. 108 (1978),
Lemma 3.2(c) and Theorem 3.4, for the adjoint action of `G` on `Lie G` and the closed subset `{0}`:
for every `v ≠ 0` that is unstable (some `μ` has `m(v, μ) > 0`),

* (a) an optimal cocharacter exists;
* (b) all optimal cocharacters `γ` have the same parabolic subgroup `P_γ` (as ideals);
* (c) the set of optimal cocharacters is stable under conjugation by `P_γ(k)` for `γ` optimal.

It is a proposition about `G` and `N`. **It does not contain the conditions under which it is true**: `G` connected reductive, and `N`
the length of an invariant form. It is false for some groups which are not reductive (for example `𝔾ₘ` acting on
`V₁ ⊕ V₋₁`) and for some lengths. So do not assume it for every group: use `kempfOptimal_of_form` or `kempfOptimal_weylLength`
(`AlgGroups.Structure.Kempf.KempfTheorem`), which prove it, or the guarded form `KempfOptimalOfInvariantForm`.

**Indivisibility.** Kempf's set `Λ_x` consists of the *indivisible* optimal cocharacters. The
library has no scalar multiples `n • γ` of cocharacters of a noncommutative `G` and no notion of
indivisibility, so `KempfOptimal` uses the set of all nontrivial maximisers instead. Statements
(a)–(c) for this set follow from Kempf's Theorem 3.4: every maximiser is a positive multiple `nγ`
of an element `γ ∈ Λ_x` (the ratio is unchanged under positive scaling, as `m(v, nγ) = n m(v, γ)`
and `N (nγ) = n N γ`), and `P_{nγ} = P_γ`; for (c), `p ∈ P_γ` preserves the filtration
`⨁_{n ≥ m} 𝔤_n(γ)`, so `m(v, pγp⁻¹) = m(Ad(p⁻¹)v, γ) ≥ m(v, γ)` and `pγp⁻¹` is again a maximiser.

**Which lengths.** Kempf's theorem holds when `N` is the `G`-invariant extension to `Y(G)` of
(the square root of) a Weyl-group-invariant positive definite quadratic form on `Y(T)`, `T` a
maximal torus (Kempf, p. 305). `weylLength` (`AlgGroups.Structure.Weyl.WeylLength`) is such an `N`. `IsConjInvariantLength N` records the properties of `N` used here.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

section Kempf

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- A length function on cocharacters: zero on the trivial cocharacter, positive on nontrivial
ones, and invariant under conjugation by `G(k)`. It is not required that `N (nγ) = n N γ`, so this does not suffice for Kempf's
theorem. -/
def IsConjInvariantLength (N : Cocharacter k (Spec[k] A) → ℝ) : Prop :=
  N (trivialCocharacter k _) = 0 ∧
    (∀ γ, γ ≠ trivialCocharacter k _ → 0 < N γ) ∧
    ∀ (g : Points (Spec[k] A) (baseSpec k)) γ,
      N (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) γ) = N γ

variable {k A}

/-- The Kempf ratio `m(v, γ) / N γ`. -/
noncomputable def kempfRatio (N : Cocharacter k (Spec[k] A) → ℝ)
    (v : PointDerivation k A) (γ : Cocharacter k (Spec[k] A)) : ℝ :=
  (minWeight γ v : ℝ) / N γ

/-- `γ` is nontrivial and maximises `m/N` among the nontrivial cocharacters. -/
def IsOptimalFor (N : Cocharacter k (Spec[k] A) → ℝ) (m : Cocharacter k (Spec[k] A) → ℤ)
    (γ : Cocharacter k (Spec[k] A)) : Prop :=
  γ ≠ trivialCocharacter k _ ∧ ∀ γ', γ' ≠ trivialCocharacter k _ → (m γ' : ℝ) / N γ' ≤ m γ / N γ

/-- `γ` is nontrivial and maximises the Kempf ratio of `v` among nontrivial cocharacters: `IsOptimalFor` for the function `m(v, ·)`. -/
def IsKempfOptimal (N : Cocharacter k (Spec[k] A) → ℝ)
    (v : PointDerivation k A) (γ : Cocharacter k (Spec[k] A)) : Prop :=
  IsOptimalFor N (fun γ => minWeight γ v) γ

variable (k A)

/-- **Kempf's theorem** (Kempf, *Instability in invariant theory*, Ann. of Math. 108 (1978),
Lemma 3.2(c) and Theorem 3.4), for the adjoint action on `Lie G` and the closed set `{0}`, stated
for the length `N` (see the module docstring: true for `N` coming from a Weyl-invariant positive
definite form on `Y(T)`; the indivisibility in Kempf's `Λ_x` is dropped). For `v ≠ 0` unstable:
(a) an optimal `γ` exists; (b) optimal cocharacters share `P_γ`; (c) the optimal set is stable
under conjugation by `P_γ(k)`, `γ` optimal.

The conditions on `G` (connected reductive) and on `N` are **not** part of this definition, and without them it can be false; see the
module docstring. -/
def KempfOptimal (N : Cocharacter k (Spec[k] A) → ℝ) : Prop :=
  ∀ v : PointDerivation k A, v ≠ 0 →
    (∃ μ : Cocharacter k (Spec[k] A), 0 < minWeight μ v) →
      (∃ γ, IsKempfOptimal N v γ) ∧
      (∀ γ γ', IsKempfOptimal N v γ → IsKempfOptimal N v γ' →
        dynamicParabolicIdeal k A γ = dynamicParabolicIdeal k A γ') ∧
      (∀ γ, IsKempfOptimal N v γ →
        ∀ p ∈ dynamicParabolic k A γ,
          IsKempfOptimal N v (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ p) γ))

end Kempf

section Conjugation

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- If `H` stabilises the line `k v`, then conjugating a Kempf-optimal cocharacter by an
element of `H` gives a Kempf-optimal cocharacter (equivariance and scalar invariance of `minWeight`, and invariance of `N`). -/
lemma isKempfOptimal_cocharConj {N : Cocharacter k (Spec[k] A) → ℝ}
    (hN : IsConjInvariantLength k A N) {v : PointDerivation k A} {g : WithConv (A →ₐ[k] k)}
    {c : k} (hc : c ≠ 0) (hg : Ad g v = c • v)
    {γ : Cocharacter k (Spec[k] A)} (hγ : IsKempfOptimal N v γ) :
    IsKempfOptimal N v (cocharConj g γ) := by
  have hNc : N (cocharConj g γ) = N γ := hN.2.2 _ γ
  have hm : minWeight (cocharConj g γ) v = minWeight γ v := by
    rw [← minWeight_smul (cocharConj g γ) hc v, ← hg, minWeight_cocharConj_Ad]
  have hr : kempfRatio N v (cocharConj g γ) = kempfRatio N v γ := by
    unfold kempfRatio
    rw [hNc, hm]
  refine ⟨fun h => ?_, fun γ' hγ' => (hγ.2 γ' hγ').trans_eq hr.symm⟩
  have h1 := hN.2.1 γ hγ.1
  rw [← hNc, h, hN.1] at h1
  exact lt_irrefl _ h1

end Conjugation

end GroupScheme
end AlgebraicGeometry
