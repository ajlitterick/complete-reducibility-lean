/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.DefinedOver
import AlgGroups.Structure.Dynamic.ScalarExtension
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic
import CompleteReducibility.GCR

/-!
# `G`-complete reducibility over a subfield

Let `F → k` be a homomorphism of fields with `k` algebraically closed, `A₀` a Hopf algebra of finite
type over `F`, and `G = Spec (k ⊗[F] A₀)`, an affine algebraic group over `k` defined over `F`.
Subgroups are subgroups of `G(k)`, as in `CompleteReducibility.GCR`.

## Definitions

* `IsDefinedOver F S`: the subgroup `S` of `G(k)` is Zariski closed and its vanishing ideal is the
  extension of an ideal of `A₀`.
* `IsGCompletelyReducibleOver F H`: `H` is `G`-completely reducible over `F`
  (Bate–Martin–Röhrle–Tange 2013, Definition 5.1; Bate–Herpel–Martin–Röhrle 2017, Definition 9.1).
* `CocharacterCriterionOver F H`: for every cocharacter `λ` over `F` with `H ≤ P_λ` there is a
  cocharacter `μ` over `F` with `P_λ = P_μ` and `H ≤ L_μ`.
* `ParabolicOverSubfieldIsDynamic F k A₀`: the statement that, for `G` connected reductive, every
  R-parabolic subgroup of `G` defined over `F` is `P_λ` for a cocharacter `λ` over `F` (Springer,
  Lemma 15.1.2(ii)). It is proved in `CompleteReducibility.ParabolicOverSubfield`.

## Main statements

* `isDefinedOver_dynamicParabolic_cocharExt`, `isDefinedOver_dynamicLevi_cocharExt`: `P_λ` and `L_λ`
  are defined over `F` for `λ` a cocharacter over `F`.
* `cocharacterCriterionOver_of_unipotent_conj`: a condition which implies the criterion.
* `isGCompletelyReducibleOver_self_iff`: for `F = k` the notion is `IsGCompletelyReducible`.
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section Definitions

variable (F : Type u) {k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

/-- **`G`-complete reducibility over a subfield.** Let `G = Spec (k ⊗[F] A₀)`. A subgroup `H` of
`G(k)` is `G`-completely reducible over `F` if whenever `H` is contained in an R-parabolic subgroup
`P` of `G` which is defined over `F`, there is an R-Levi subgroup of `P` which is defined over `F` and
contains `H`. Here `P = P_σ` for some cocharacter `σ` of `G` over `k`, not necessarily defined over
`F`, and similarly for the R-Levi subgroups; `H` is not assumed to be defined over `F`.

Sources: M. Bate, B. Martin, G. Röhrle, R. Tange, *Closed orbits and uniform S-instability in
geometric invariant theory*, Trans. Amer. Math. Soc. 365 (2013), no. 7, 3643–3673, Definition 5.1;
M. Bate, S. Herpel, B. Martin, G. Röhrle, *Cocharacter-closure and the rational Hilbert–Mumford
theorem*, Math. Z. 287 (2017), Definition 9.1. In both, `k` is an algebraic closure of `F`. -/
def IsGCompletelyReducibleOver
    (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)),
    IsRParabolic k (k ⊗[F] A₀) P → IsDefinedOver F P → H ≤ P →
      ∃ L : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)),
        IsRLeviOf k (k ⊗[F] A₀) L P ∧ IsDefinedOver F L ∧ H ≤ L

/-- The criterion for `G`-complete reducibility over `F` in terms of cocharacters over `F`: for every
cocharacter `λ` of `G` over `F` such that `H ≤ P_λ` there is a cocharacter `μ` over `F` such that
`P_λ = P_μ` and `H ≤ L_μ`. -/
def CocharacterCriterionOver
    (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ c₀ : Cocharacter F (Spec[F] A₀),
    H ≤ dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀) →
      ∃ μ₀ : Cocharacter F (Spec[F] A₀),
        dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀) =
          dynamicParabolic k (k ⊗[F] A₀) (cocharExt k μ₀) ∧
        H ≤ dynamicLevi k (k ⊗[F] A₀) (cocharExt k μ₀)

variable (k A₀) in
/-- **Parabolic subgroups defined over a subfield come from cocharacters over it.** Let `k` be
an algebraically closed field and `F` any subfield of `k`. Let `G = Spec (k ⊗[F] A₀)` be a connected
reductive group, defined over `F`. If `P` is an R-parabolic subgroup of `G` (that is, `P = P_σ` for
some cocharacter `σ` of `G` over `k`) which is defined over `F`, then `P = P_λ` for some cocharacter
`λ` of `G` over `F`. No restriction on the characteristic.

Source: T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhäuser, 1998, Lemma 15.1.2(ii),
pp. 252–253: for `G` connected reductive, the subgroups `P(λ)` with `λ` a cocharacter defined over `F`
are exactly the parabolic subgroups defined over `F`. The source speaks of parabolic subgroups; the
statement here is for the R-parabolic subgroups `P_σ`, which for `G` connected are the parabolic
subgroups (Proposition 8.4.5 there). "Defined over `F`" is as in 1.3.7 there.

Proved: `parabolicOverSubfieldIsDynamic` in `CompleteReducibility.ParabolicOverSubfield`. -/
def ParabolicOverSubfieldIsDynamic [IsAlgClosed k] [Algebra.FiniteType F A₀]
    [IsDomain (k ⊗[F] A₀)] : Prop :=
  IsReductive k (Spec[k] (k ⊗[F] A₀)) →
    ∀ P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)),
      IsRParabolic k (k ⊗[F] A₀) P → IsDefinedOver F P →
        ∃ c₀ : Cocharacter F (Spec[F] A₀),
          P = dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀)

end Definitions

section Basic

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]
/-! ### The criterion by cocharacters over `F` -/

/-! ### Conjugating by rational points of `U_λ` -/

/-- The image in `G(k)` of a point of `U_λ(F)` lies in `P_λ`. -/
private lemma pointExt_mem_dynamicParabolic (c₀ : Cocharacter F (Spec[F] A₀))
    {u : WithConv (A₀ →ₐ[F] F)} (hu : u ∈ uniSubgroup F F c₀) :
    Spec.mapMulEquiv (pointExt k u) ∈ dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀) := by
  have hpar : u ∈ parSubgroup F F c₀ := by
    obtain ⟨ψ, -, hψ⟩ := hu
    exact ⟨ψ, hψ⟩
  refine (mem_dynamicParabolic_mapMulEquiv_iff k (k ⊗[F] A₀) _ _).mpr ?_
  rw [← extPts_mem_parSubgroup_iff, extPts_pointExt, ← killsIdeal_parabolic_iff]
  intro a ha
  have h0 := (killsIdeal_parabolic_iff (c := c₀) (T := F) (g := u)).mpr hpar a ha
  rw [convPost_ofConv_apply, h0, map_zero]

/-- `P_{u · λ} = P_λ` for `λ` a cocharacter over `F` and `u ∈ U_λ(F)`, as subgroups of `G(k)`. -/
theorem dynamicParabolic_cocharExt_conj (c₀ : Cocharacter F (Spec[F] A₀))
    {u : WithConv (A₀ →ₐ[F] F)} (hu : u ∈ uniSubgroup F F c₀) :
    dynamicParabolic k (k ⊗[F] A₀) (cocharExt k
        (Cocharacter.conj F ((baseSpecIsoUnit F).inv ≫ Spec.mapMulEquiv u) c₀)) =
      dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀) := by
  rw [cocharExt_conj]
  exact dynamicParabolic_conj_of_mem k (k ⊗[F] A₀) (cocharExt k c₀)
    (pointExt_mem_dynamicParabolic c₀ hu)

/-- If for every cocharacter `λ` over `F` with `H ≤ P_λ` there is `u ∈ U_λ(F)` with
`H ≤ L_{u · λ}`, then `H` satisfies the criterion by cocharacters over `F`. -/
theorem cocharacterCriterionOver_of_unipotent_conj
    {H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}
    (hH : ∀ c₀ : Cocharacter F (Spec[F] A₀),
      H ≤ dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀) →
        ∃ u ∈ uniSubgroup F F c₀, H ≤ dynamicLevi k (k ⊗[F] A₀) (cocharExt k
          (Cocharacter.conj F ((baseSpecIsoUnit F).inv ≫ Spec.mapMulEquiv u) c₀))) :
    CocharacterCriterionOver F H := by
  intro c₀ hle
  obtain ⟨u, hu, hL⟩ := hH c₀ hle
  exact ⟨_, (dynamicParabolic_cocharExt_conj c₀ hu).symm, hL⟩

end Basic

/-! ### The case `F = k` -/

open DefinedOver

section Self

variable {k A₀ : Type u} [Field k] [CommRing A₀] [HopfAlgebra k A₀]

/-- For `F = k`, `G`-complete reducibility over `F` is `G`-complete reducibility. -/
theorem isGCompletelyReducibleOver_self_iff
    (H : Subgroup (Points (Spec[k] (k ⊗[k] A₀)) (baseSpec k))) :
    IsGCompletelyReducibleOver k H ↔ IsGCompletelyReducible k (k ⊗[k] A₀) H := by
  constructor
  · intro h c hle
    obtain ⟨L, hL, -, hHL⟩ := h _ ⟨c, rfl⟩ ((isDefinedOver_self_iff _).mpr
      (isZariskiClosedPoints_of_kills (mem_dynamicParabolic_iff_kills (A := k ⊗[k] A₀) c))) hle
    exact ⟨L, hL, hHL⟩
  · rintro h _ ⟨c, rfl⟩ - hle
    obtain ⟨_, ⟨ν, hP, rfl⟩, hHL⟩ := h c hle
    exact ⟨_, ⟨ν, hP, rfl⟩, (isDefinedOver_self_iff _).mpr
      (isZariskiClosedPoints_of_kills (mem_dynamicLevi_iff_kills (A := k ⊗[k] A₀) ν)), hHL⟩

end Self

end GroupScheme

end AlgebraicGeometry
