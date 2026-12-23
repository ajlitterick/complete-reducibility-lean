import CompleteReducibility.NonDescendingWitness
import AlgGroups.Structure.SimplyConnected
import AlgGroups.Structure.Radical
import AlgGroups.Structure.LeviRootDatum

/-!
# Subgroup structure and complete reducibility (cited)

Results of Serre and of Litterick, Stewart and Thomas on `G`-complete reducibility of connected
reductive subgroups, stated as propositions (`def … : Prop`). Theorems that
use them take them as hypotheses. `SerreCharZeroCR` is proved in a later file, and `E6DerivedLeviType` here.

* `SerreCharZeroCR`: Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (Astérisque 299, 2005),
  Proposition 4.2 (connected case).
* `SerreRankBoundCR`: ibid., Théorème 4.4 (connected case).
* `LSTSimpleSubgroupGCR`: Litterick, Stewart, Thomas, *Complete reducibility and subgroups of
  exceptional algebraic groups*, Theorem 2.37 and Table 2.3 (case of a simple subgroup).
* `LSTExample248`: ibid., Examples 2.40 and 2.48 (type `F₄`, `p = 2`).
* `E6DerivedLeviHereditary`: a standard structural fact (see its docstring).

Subgroups are encoded as in `CompleteReducibility.Hereditary`: a closed subgroup `K = Spec C` of
`G = Spec A` is a surjective bialgebra map `A → C`, and a closed subgroup of `K` is a subgroup of
`C(k)` pushed to `G(k)` by `kPointsPullHom`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- **`D` is a connected reductive group of Dynkin type `t`**: `Spec D` is connected reductive and
its root datum (for a maximal torus `T = Spec (D ⧸ IT)`) has a base with the Cartan matrix of `t`.
For `t` of exceptional type this says that `Spec D` is a simple algebraic group of type `t` up to a
central torus (which does not affect `G`-complete reducibility of subgroups). -/
def IsConnectedReductiveOfType (D : Type u) [CommRing D] [HopfAlgebra k D]
    [Algebra.FiniteType k D] (t : SimpleDynkinType) : Prop :=
  ∃ (_ : IsDomain D) (hred : IsReductive k ((Spec ↧D).asOver (Spec ↧k))) (IT : Ideal D)
    (_ : IT.IsHopfIdeal k) (_ : IsDomain (D ⧸ IT)) (hT : IsMaxTorusIdeal k D IT),
    IsOfDynkinType IT hred hT t

lemma IsConnectedReductiveOfType.isReductive {D : Type u} [CommRing D] [HopfAlgebra k D]
    [Algebra.FiniteType k D] {t : SimpleDynkinType} (h : IsConnectedReductiveOfType k D t) :
    IsReductive k ((Spec ↧D).asOver (Spec ↧k)) := by
  obtain ⟨_, hred, -⟩ := h
  exact hred

/-- **`D` is a simply connected simple group of Dynkin type `t`**: `Spec D` is connected reductive
of type `t` (`IsConnectedReductiveOfType`), and with respect to *every* maximal torus
`T = Spec (D ⧸ I)` its root datum has type `t` and its coroots span `Y(T)` (`IsSimplyConnected`).
Unlike `IsConnectedReductiveOfType` this excludes a central torus. (That the second condition
for one maximal torus implies it for all is the conjugacy of maximal tori; it is part of the
definition here so that statements about an arbitrary maximal torus can use it directly.) -/
def IsSimplyConnectedOfType (D : Type u) [CommRing D] [HopfAlgebra k D]
    [Algebra.FiniteType k D] (t : SimpleDynkinType) : Prop :=
  IsConnectedReductiveOfType k D t ∧
    ∀ (_ : IsDomain D) (hred : IsReductive k ((Spec ↧D).asOver (Spec ↧k))) (I : Ideal D)
      (_ : I.IsHopfIdeal k) (_ : IsDomain (D ⧸ I)) (hT : IsMaxTorusIdeal k D I),
      IsOfDynkinType I hred hT t ∧ IsSimplyConnected I hred hT

/-- **Serre, Proposition 4.2.** In characteristic `0`, a closed connected subgroup `X` of a
reductive group `G` is `G`-completely reducible if and only if it is reductive.

Source: J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 2003/2004, exposé 932,
Astérisque 299 (2005), 195-217, Proposition 4.2: "Supposons `k` de caractéristique 0, et supposons
que `Γ` soit fermé. Les propriétés suivantes sont équivalentes: (i) `Γ` est `G`-cr. (ii)
`R_u(Γ) = 1`. (iii) La composante neutre `Γ⁰` de `Γ` est un groupe réductif." Here `G = Spec B` is
connected (Serre's standing assumption, §3: `G` "lisse et connexe"; `B` a domain), `X = Γ` connected,
and `X = Spec C` is given by a surjection `h : B → C` with `C` a domain.

Proved: `serreCharZeroCR` in `CompleteReducibility.CharZeroCR`. -/
def SerreCharZeroCR : Prop :=
  ringChar k = 0 → ∀ (B C : Type u) [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    [CommRing C] [HopfAlgebra k C] (h : B →ₐc[k] C), Function.Surjective h → IsDomain B →
    IsDomain C → IsReductive k ((Spec ↧B).asOver (Spec ↧k)) →
    (IsGCompletelyReducible k B (imagePoints k h ⊤) ↔
      IsReductive k ((Spec ↧C).asOver (Spec ↧k)))

/-- **Serre, Theorem 4.4 (cited), connected case.** Let `G` be a connected reductive group of
irreducible type `t` over `k` of characteristic `p > 0` with `p ≥ 1 + rank t`, and let `X` be a
closed connected reductive subgroup of `G`. Then `X` is `G`-completely reducible.

Source: J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932, Astérisque 299 (2005),
Théorème 4.4 (Jantzen, McNinch, Liebeck-Seitz): "Supposons que `p ≥ a(G)`, que `Γ` soit un
sous-groupe fermé de `G`, et que `(Γ : Γ⁰)` soit premier à `p`. Il y a alors équivalence entre
(i) `Γ` est `G`-cr (ii) `Γ⁰` est réductif." with `a(G) = 1 + rang(G)` for `G` simple (§4.2, (1));
`a(G) = sup(1, a(G₁), …)` over the simple quotients otherwise, which for `G` of irreducible type
`t` is `1 + rank t`. Only the implication (ii) ⇒ (i) for `Γ` connected is stated. -/
def SerreRankBoundCR : Prop :=
  ∀ (B C : Type u) [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    [CommRing C] [HopfAlgebra k C] (h : B →ₐc[k] C), Function.Surjective h → IsDomain C →
    ∀ t : SimpleDynkinType, IsConnectedReductiveOfType k B t →
    0 < ringChar k → t.rank + 1 ≤ ringChar k →
    IsReductive k ((Spec ↧C).asOver (Spec ↧k)) →
    IsGCompletelyReducible k B (imagePoints k h ⊤)

/-- The set of primes `≤ n`. -/
def primesLE (n : ℕ) : Set ℕ := {p | p.Prime ∧ p ≤ n}

/-- **The sets of primes `N(X, G)` of Table 2.3** of Litterick-Stewart-Thomas, for `X` an
irreducible root system and `G` of exceptional type; empty cells (and types `X` not in the table) are
`∅`. The entries `B₂` also apply to `C₂`, and the last row `C₄, D₄` to both. In the table "`≤ n`"
means all primes at most `n`. -/
def lstNonGCRPrimes : SimpleDynkinType → SimpleDynkinType → Set ℕ
  | .A 1, .E8 => primesLE 7
  | .A 1, .E7 => primesLE 7
  | .A 1, .E6 => primesLE 5
  | .A 1, .F4 => primesLE 3
  | .A 1, .G2 => {2}
  | .A 2, .E8 => primesLE 3
  | .A 2, .E7 => primesLE 3
  | .A 2, .E6 => primesLE 3
  | .A 2, .F4 => {3}
  | .B 2, .E8 => {2, 5}
  | .B 2, .E7 => {2}
  | .B 2, .E6 => {2}
  | .B 2, .F4 => {2}
  | .C 2, .E8 => {2, 5}
  | .C 2, .E7 => {2}
  | .C 2, .E6 => {2}
  | .C 2, .F4 => {2}
  | .G2, .E8 => {7, 3, 2}
  | .G2, .E7 => {7, 2}
  | .A 3, .E8 => {2}
  | .A 3, .E7 => {2}
  | .B 3, .E8 => {2}
  | .B 3, .E7 => {2}
  | .B 3, .E6 => {2}
  | .B 3, .F4 => {2}
  | .C 3, .E8 => {3}
  | .B 4, .E8 => {2}
  | .C 4, .E8 => {2}
  | .C 4, .E7 => {2}
  | .D 4, .E8 => {2}
  | .D 4, .E7 => {2}
  | _, _ => ∅

/-- `N(G₂, E₆) = ∅` (Table 2.3). -/
theorem lstNonGCRPrimes_G2_E6 : lstNonGCRPrimes .G2 .E6 = ∅ := rfl

/-- **Litterick-Stewart-Thomas, Theorem 2.37 (cited), simple subgroups.** Let `G` be of exceptional
type `s` and `H` a connected reductive subgroup of `G` of irreducible type `t`. If
`p ∉ N(t, G)` (Table 2.3, `lstNonGCRPrimes`), then `H` is `G`-completely reducible.

Source: A. Litterick, D. I. Stewart, A. R. Thomas, *Complete reducibility and subgroups of
exceptional algebraic groups*, in: Groups St Andrews 2022 in Newcastle, LMS Lecture Note Ser. 496,
CUP 2024, Theorem 2.37: "Let `G` be a simple algebraic group of exceptional type in characteristic
`p`. Let `X` be an irreducible root system and let `N(X, G)` be the set of primes defined by
Table 2.3. If `H` is a connected reductive subgroup of `G` and `p ∉ N(X, G)` whenever `H` has a
simple factor of type `X`, then `H` is `G`-cr." Here only the case that `H` itself is simple of type
`X` is stated, for `t` a canonical label (`t.IsCanonical`: `B₁`, `C₁`, `D₂`, `D₃` excluded, since
Table 2.3 lists only the canonical names). (Numbering is that of arXiv:2209.11310v2; the published numbering was not checked.) -/
def LSTSimpleSubgroupGCR : Prop :=
  ∀ (A D : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [CommRing D]
    [HopfAlgebra k D] [Algebra.FiniteType k D] (h : A →ₐc[k] D), Function.Surjective h →
    ∀ s t : SimpleDynkinType, s.isExceptional → t.IsCanonical → IsConnectedReductiveOfType k A s →
    IsConnectedReductiveOfType k D t → ringChar k ∉ lstNonGCRPrimes t s →
    IsGCompletelyReducible k A (imagePoints k h ⊤)

/-- **Litterick-Stewart-Thomas, Examples 2.40 and 2.48 (cited).** Let `G = F₄` in characteristic
`p = 2`. Then `G` has a closed subgroup `K` of type `B₄` containing a subgroup `H` of type `G₂`
which is `G`-completely reducible but not `K`-completely reducible; so `K` is not `G`-descending
hereditary.

Source: A. Litterick, D. I. Stewart, A. R. Thomas, *Complete reducibility and subgroups of
exceptional algebraic groups*, LMS Lecture Note Ser. 496, CUP 2024, Example 2.40 ("`G = F₄`, `p = 2`.
Every subgroup of type `G₂` is `G`-cr") and Example 2.48 ("`G = F₄`, `p = 2`. Then `G` contains
subgroups `C₄` and `B₄`, which respectively contain subgroups `D̃₄` and `D₄`, and these in turn
respectively contain simple subgroups `H₁` and `H₂` of type `G₂`. [...] `H₂` is non-`B₄`-cr [...]
So `H₁` and `H₂` are examples of `G`-cr subgroups that are non-`M`-cr in some reductive maximal
subgroup `M` of `G`."). The subgroup `H` is `killSubgroup J` for a Hopf ideal `J` of `C = A ⧸ I_K`.
(Numbering is that of arXiv:2209.11310v2; the published numbering was not checked.) -/
def LSTExample248 : Prop :=
  ∀ (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A], ringChar k = 2 →
    IsConnectedReductiveOfType k A .F4 →
    ∃ (IK : Ideal A) (_ : IK.IsHopfIdeal k), IsConnectedReductiveOfType k (A ⧸ IK) (.B 4) ∧
      ∃ (J : Ideal (A ⧸ IK)) (_ : J.IsHopfIdeal k),
        IsConnectedReductiveOfType k ((A ⧸ IK) ⧸ J) .G2 ∧
        IsGCompletelyReducible k A
          (imagePoints k (Bialgebra.Quotient.mkBialgHom (R := k) IK) (killSubgroup (k := k) J)) ∧
        ¬ IsGCompletelyReducible k (A ⧸ IK)
          ((killSubgroup (k := k) J).map
            (Spec.mapMulEquiv (R := k) (S := A ⧸ IK) (T := k)).toMonoidHom)

/-- **`E₆` as a derived Levi subgroup of `E₇`, `E₈`.** This is meant for `s = E₇, E₈` only, and is false for example for `s = G₂`. A group
`G` of type `E₇` (resp. `E₈`) has a `G`-hereditary closed subgroup of type `E₆`: the derived group
of a Levi subgroup (`G`-hereditary in the sense of `IsGHereditaryHom`). Not a citation: the existence of the Levi subgroup with derived group of type
`E₆` is proved (`e6DerivedLeviType`, via `AlgGroups.Structure.LeviRootDatum`). -/
def E6DerivedLeviHereditary (s : SimpleDynkinType) : Prop :=
  ∀ (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A],
    IsConnectedReductiveOfType k A s →
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (f : A →ₐc[k] B), IsGHereditaryHom k f ∧ IsConnectedReductiveOfType k B .E6

/-- **The derived group of a Levi subgroup of type `E₆`.** A group `G` of type `s` has a
cocharacter `c` whose Levi subgroup `L_G(c)` has derived subgroup `[L, L]` of type `E₆`. This holds
for `s = E₇, E₈` (`e6DerivedLeviType`, from `exists_levi_derived_E6_of_E7`,
`exists_levi_derived_E6_of_E8` in `AlgGroups.Structure.LeviRootDatum`). -/
def E6DerivedLeviType (s : SimpleDynkinType) : Prop :=
  ∀ (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A],
    IsConnectedReductiveOfType k A s →
    ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
        IsConnectedReductiveOfType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) .E6

/-- `E6DerivedLeviType` holds for `E₇` and `E₈`. -/
theorem e6DerivedLeviType (s : SimpleDynkinType) (hs : s = .E7 ∨ s = .E8) :
    E6DerivedLeviType k s := by
  intro A _ _ _ hA
  obtain ⟨hdom, hred, IT, hIT, hdomIT, hT, hG⟩ := hA
  obtain ⟨c, hft, hd, hred', I', hI', hdI', hT', hG'⟩ : ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
      ∃ (_ : IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (hred' : IsReductive k ((Spec ↧((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))).asOver (Spec ↧k)))
        (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (_ : I'.IsHopfIdeal k) (_ : IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I'))
        (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I'),
        IsOfDynkinType I' hred' hT' .E6 := by
    rcases hs with rfl | rfl
    · exact exists_levi_derived_E6_of_E7 IT hred hT hG
    · exact exists_levi_derived_E6_of_E8 IT hred hT hG
  exact ⟨c, hft, hd, hred', I', hI', hdI', hT', hG'⟩

end GroupScheme
end AlgebraicGeometry
