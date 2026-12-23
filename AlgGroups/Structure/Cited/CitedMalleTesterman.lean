/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.CoveringTheorem

/-!
# Cited results from Malle–Testerman

Two theorems from G. Malle and D. Testerman, *Linear algebraic groups and finite groups of Lie
type*, Cambridge Stud. Adv. Math. 133, Cambridge University Press, 2011 (`MT`), stated as
propositions about the fixed group `G = Spec A` over `k = k̄`: `MT` Theorems 6.10 and 17.10, used in
`CompleteReducibility.UnipotentCentraliser`. Both are proved in later files, named in the docstrings.

* `MalleTestermanBorelCover k A` (`MT` Theorem 6.10): for a connected `G` and a Borel subgroup `B`,
  `G = ⋃_{g ∈ G} g⁻¹ B g`.
* `MalleTestermanBorelTits k A` (`MT` Theorem 17.10, Borel–Tits): for `G` connected reductive and
  `U` a closed unipotent subgroup lying in a Borel subgroup, there is a parabolic subgroup `P` with
  `U ≤ R_u(P)` and `N_G(U) ≤ P`.

`MT` Theorem 2.5 (Jordan decomposition) is not cited: it is proved in the library
(`jordan_mul`, `jordan_commute`, `jordan_unique`, `jordan_map_bialgHom` in
`AlgGroups.Structure.Borel.JordanKolchin`).

## Encoding

* Closed subgroups are Hopf ideals `J` of `A`, with `k`-points the `y` with `KillsIdeal k A J y`;
  Borel subgroups are `IsBorelIdeal` (a maximal connected solvable closed subgroup).
* A closed subgroup `U` is unipotent iff all its `k`-points are unipotent
  (`isUnipotent_iff_forall_isUnipotentPoint`), which is the form used.
* `N_G(U)` is the normaliser of `U(k)` in `G(k)` (for `U` closed and `k = k̄`, the `k`-points of the
  normaliser of the variety `U`).
* Parabolic subgroups: for `G` connected reductive the parabolic subgroups are exactly the
  `P_λ = parSubgroup λ` for cocharacters `λ` of `G`, and then `R_u(P_λ) = U_λ = uniSubgroup λ`
  (T. A. Springer, *Linear algebraic groups*, 2nd ed., Birkhäuser 1998, 8.4.5 and 8.4.6, Exercise
  8.4.6(5); see also Bate–Martin–Röhrle, *A geometric approach to complete reducibility*, Invent.
  Math. 161 (2005), §6). So "a parabolic `P` with `U ≤ R_u(P)` and `N_G(U) ≤ P`" is stated as "a
  cocharacter `λ` with `U(k) ≤ U_λ(k)` and `N_{G(k)}(U(k)) ≤ P_λ(k)`".
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- **Malle–Testerman, Theorem 6.10.** "Let `G` be a connected linear algebraic group with Borel
subgroup `B`. Then `G = ⋃_{g ∈ G} g⁻¹ B g`." Here `G = Spec A` is connected (`[IsDomain A]`) over
`k = k̄`, and the statement is on `k`-points: for every Borel subgroup `B = Spec (A ⧸ I_B)` and
every `g ∈ G(k)` there is `x ∈ G(k)` with `x g x⁻¹ ∈ B(k)`, i.e. `g ∈ x⁻¹ B x`.

(G. Malle, D. Testerman, *Linear algebraic groups and finite groups of Lie type*, Cambridge Stud.
Adv. Math. 133, Cambridge University Press, 2011, Theorem 6.10.)

Proved: `malleTestermanBorelCover` in `AlgGroups.Structure.Borel.BorelCover`. -/
def MalleTestermanBorelCover (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] : Prop :=
  ∀ I_B : Ideal A, IsBorelIdeal k A I_B →
    ∀ g : WithConv (A →ₐ[k] k), ∃ x : WithConv (A →ₐ[k] k), KillsIdeal k A I_B (x * g * x⁻¹)

/-- **Malle–Testerman, Theorem 17.10 (Borel–Tits).** "Let `G` be a connected reductive linear
algebraic group. Let `U ≤ G` be a closed unipotent subgroup of `G`, which lies in a Borel subgroup
of `G`. Then there exists a parabolic subgroup `P` of `G` with `U ≤ R_u(P)` and `N_G(U) ≤ P`."

Here `G = Spec A` is connected (`[IsDomain A]`) and reductive over `k = k̄`; `U = Spec (A ⧸ J)` is
a reduced closed subgroup all of whose `k`-points are unipotent, contained in a Borel subgroup
`Spec (A ⧸ I_B)`. The parabolic `P` with its unipotent radical is rendered as `P_λ`, `U_λ` for a
cocharacter `λ` (Springer, *Linear algebraic groups*, 2nd ed., 8.4.5–8.4.6: for connected
reductive `G` these are exactly the parabolic subgroups and their unipotent radicals), and
`N_G(U)` as the normaliser of `U(k)` in `G(k)`.

(G. Malle, D. Testerman, *Linear algebraic groups and finite groups of Lie type*, Cambridge Stud.
Adv. Math. 133, Cambridge University Press, 2011, Theorem 17.10.)

Proved: `malleTestermanBorelTits` in `CompleteReducibility.BorelTits`. -/
def MalleTestermanBorelTits (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] : Prop :=
  IsReductive k (Spec[k] A) →
    ∀ (J : Ideal A) [J.IsHopfIdeal k], _root_.IsReduced (A ⧸ J) →
      (∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A J y → IsUnipotentPoint y) →
      (∃ I_B : Ideal A, IsBorelIdeal k A I_B ∧
        ∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A J y → KillsIdeal k A I_B y) →
      ∃ c : Cocharacter k (Spec[k] A),
        (∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A J y → y ∈ uniSubgroup k k c) ∧
        ∀ g : WithConv (A →ₐ[k] k),
          (∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A J y →
            KillsIdeal k A J (g * y * g⁻¹) ∧ KillsIdeal k A J (g⁻¹ * y * g)) →
          g ∈ parSubgroup k k c

end GroupScheme
end AlgebraicGeometry
