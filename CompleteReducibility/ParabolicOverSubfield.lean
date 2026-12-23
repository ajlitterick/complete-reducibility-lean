import AlgGroups.Structure.Dynamic.FiltrationRationality
import CompleteReducibility.OverSubfield

/-!
# Parabolic subgroups defined over a subfield

* `exists_cocharExt_of_isDefinedOver`: let `k` be algebraically closed, `F` any subfield, and `G` an affine algebraic group over `F` with `G_k` connected and
  reduced. Every R-parabolic subgroup of `G_k` which is defined over `F` is `P_λ` for a cocharacter `λ` of `G` over `F`.
* `parabolicOverSubfieldIsDynamic`: the statement `ParabolicOverSubfieldIsDynamic` (Springer, *Linear Algebraic Groups*, Lemma 15.1.2(ii)), for `G_k`
  connected reductive.
* `isGCompletelyReducibleOver_of_criterion`: the criterion for complete reducibility over `F` by cocharacters over `F`, with nothing cited.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k] {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]
  [Algebra.FiniteType F A₀] [IsDomain (k ⊗[F] A₀)]

/-- **R-parabolic subgroups defined over a subfield come from cocharacters over the subfield**, for `G_k` connected and reduced. -/
theorem exists_cocharExt_of_isDefinedOver {P : Subgroup (Points ((Spec ↧(k ⊗[F] A₀)).asOver (Spec ↧k)) (baseSpec k))}
    (hP : IsRParabolic k (k ⊗[F] A₀) P) (hPF : IsDefinedOver F P) :
    ∃ c₀ : Cocharacter F ((Spec ↧A₀).asOver (Spec ↧F)), P = dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀) := by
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

/-- For `G_k` connected reductive, the criterion by cocharacters over `F` implies complete reducibility over `F`. -/
theorem isGCompletelyReducibleOver_of_criterion (hred : IsReductive k ((Spec ↧(k ⊗[F] A₀)).asOver (Spec ↧k)))
    {H : Subgroup (Points ((Spec ↧(k ⊗[F] A₀)).asOver (Spec ↧k)) (baseSpec k))} (hH : CocharacterCriterionOver F H) : IsGCompletelyReducibleOver F H :=
  isGCompletelyReducibleOver_of_cocharacterCriterionOver (parabolicOverSubfieldIsDynamic F k A₀) hred hH

end GroupScheme

end AlgebraicGeometry
