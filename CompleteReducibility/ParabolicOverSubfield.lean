/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.FiltrationRationality
import CompleteReducibility.OverSubfield

/-!
# Parabolic subgroups defined over a subfield

* `exists_cocharExt_of_isDefinedOver`: let `k` be algebraically closed, `F` any subfield, and `G` an affine algebraic group over `F` with `G_k` connected and
  reduced. Every R-parabolic subgroup of `G_k` which is defined over `F` is `P_λ` for a cocharacter `λ` of `G` over `F`.
* `parabolicOverSubfieldIsDynamic`: the statement `ParabolicOverSubfieldIsDynamic` (Springer, *Linear Algebraic Groups*, Lemma 15.1.2(ii)), for `G_k`
  connected reductive.
* `isGCompletelyReducibleOver_of_cocharacterCriterionOver`: for `G` connected reductive,
  `CocharacterCriterionOver F H` implies that `H` is `G`-completely reducible over `F`
  (Bate–Martin–Röhrle–Tange 2013, Lemma 5.2, "if" direction).
* `isGCompletelyReducibleOver_of_unipotent_conj`: it suffices to find, for each `λ` over `F` with
  `H ≤ P_λ`, some `u ∈ U_λ(F)` with `H ≤ L_{u · λ}`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k] {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]
  [Algebra.FiniteType F A₀] [IsDomain (k ⊗[F] A₀)]

/-- **R-parabolic subgroups defined over a subfield come from cocharacters over the subfield**, for `G_k` connected and reduced. -/
theorem exists_cocharExt_of_isDefinedOver {P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}
    (hP : IsRParabolic k (k ⊗[F] A₀) P) (hPF : IsDefinedOver F P) :
    ∃ c₀ : Cocharacter F (Spec[F] A₀), P = dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀) := by
  obtain ⟨c, rfl⟩ := hP
  obtain ⟨I₀, h1, h2⟩ := hPF.exists_ideal
  have h3 := isReduced_dynamicParabolic (A := k ⊗[F] A₀) c
  have h4 : ∀ g : WithConv (k ⊗[F] A₀ →ₐ[k] k), KillsIdeal k (k ⊗[F] A₀) (dynamicParabolicIdeal k (k ⊗[F] A₀) c) g ↔
      KillsIdeal k (k ⊗[F] A₀) (I₀.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀)) g := fun g => by
    rw [killsIdeal_parabolic_iff, ← h1, mem_dynamicParabolic_mapMulEquiv_iff]
  have hc : dynamicParabolicIdeal k (k ⊗[F] A₀) c = I₀.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀) :=
    le_antisymm (le_of_forall_killsIdeal (k := k) _ _ fun g hg => (h4 g).2 hg) (le_of_forall_killsIdeal (k := k) _ _ fun g hg => (h4 g).1 hg)
  obtain ⟨c₀, hc₀⟩ := WeightFiltration.exists_cocharExt_parabolic hc
  refine ⟨c₀, ?_⟩
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := k ⊗[F] A₀) (T := k)).surjective x
  rw [mem_dynamicParabolic_mapMulEquiv_iff, mem_dynamicParabolic_mapMulEquiv_iff, hc₀]

variable (F k A₀) in
/-- **Springer, *Linear Algebraic Groups*, Lemma 15.1.2(ii)**, the direction from parabolic subgroups to cocharacters. -/
theorem parabolicOverSubfieldIsDynamic : ParabolicOverSubfieldIsDynamic F k A₀ :=
  fun _ _ hP hPF => exists_cocharExt_of_isDefinedOver hP hPF

/-- Let `G` be connected reductive and defined over a subfield `F` of `k`, and let `H` be any subgroup
of `G(k)`. If for every cocharacter `λ` over `F` with `H ≤ P_λ` there is a cocharacter `μ` over `F` with
`P_λ = P_μ` and `H ≤ L_μ`, then `H` is `G`-completely reducible over `F`.

For `G` connected this is the "if" direction of Lemma 5.2 of M. Bate, B. Martin, G. Röhrle, R. Tange,
*Closed orbits and uniform S-instability in geometric invariant theory*, Trans. Amer. Math. Soc. 365
(2013), no. 7, 3643–3673. -/
theorem isGCompletelyReducibleOver_of_cocharacterCriterionOver
    (hred : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    {H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}
    (hH : CocharacterCriterionOver F H) : IsGCompletelyReducibleOver F H := by
  intro P hP hPF hle
  obtain ⟨c₀, rfl⟩ := parabolicOverSubfieldIsDynamic F k A₀ hred P hP hPF
  obtain ⟨μ₀, hPμ, hL⟩ := hH c₀ hle
  exact ⟨_, ⟨cocharExt k μ₀, hPμ, rfl⟩, isDefinedOver_dynamicLevi_cocharExt k μ₀, hL⟩

/-- Let `G` be connected reductive and defined over a subfield `F` of `k`, and let `H` be any subgroup
of `G(k)`. If for every cocharacter `λ` over `F` with `H ≤ P_λ` there is `u ∈ U_λ(F)` with
`H ≤ L_{u · λ}`, then `H` is `G`-completely reducible over `F`. -/
theorem isGCompletelyReducibleOver_of_unipotent_conj
    (hred : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    {H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}
    (hH : ∀ c₀ : Cocharacter F (Spec[F] A₀),
      H ≤ dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀) →
        ∃ u ∈ uniSubgroup F F c₀, H ≤ dynamicLevi k (k ⊗[F] A₀) (cocharExt k
          (Cocharacter.conj F ((baseSpecIsoUnit F).inv ≫ Spec.mapMulEquiv u) c₀))) :
    IsGCompletelyReducibleOver F H :=
  isGCompletelyReducibleOver_of_cocharacterCriterionOver hred
    (cocharacterCriterionOver_of_unipotent_conj hH)

end GroupScheme

end AlgebraicGeometry
