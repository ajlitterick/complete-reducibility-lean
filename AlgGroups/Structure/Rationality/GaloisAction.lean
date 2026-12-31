import AlgGroups.Structure.Disconnected.FiniteAction.Basic
import AlgGroups.Structure.Rationality.FrobeniusDescent
import AlgGroups.Structure.Rationality.GaloisConjugation

/-! # Galois-stable subgroups on geometric points -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme

open WeightFiltration

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A]
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Pt" => WithConv ((k ⊗[F] A) →ₐ[k] k)

theorem finite_with_values {S : Finset A} (hS : Algebra.adjoin F (S : Set A) = ⊤)
    {X : Set Pt} {V : A → Set k} (hv : ∀ a, (V a).Finite)
    (hx : ∀ x ∈ X, ∀ a ∈ S, x.ofConv (1 ⊗ₜ[F] a) ∈ V a) : X.Finite := by
  have (a : S) : Finite (V a.val) := hv a
  let r : X → ∀ a : S, V a.val := fun x a => ⟨_,hx x x.property a a.property⟩
  refine Finite.of_injective r fun x y h => Subtype.ext ((extPts F k A k).injective
    (WithConv.ofConv_injective (AlgHom.ext_of_adjoin_eq_top hS fun a ha => ?_)))
  rw [extPts_apply, extPts_apply]
  exact congrArg Subtype.val (congrFun h ⟨a,ha⟩)

variable [Algebra.IsAlgebraic F k] [Algebra.FiniteType F A]

variable (F k A) in
noncomputable def twistAction : FiniteOrbitAction (k ≃ₐ[F] k) Pt where
  act := twist
  one := twist_one
  mul γ δ x := (twist_mul γ δ x).symm
  finite x := by
    obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := F) (A := A)
    apply finite_with_values hS (V := fun a =>
      (minpoly F (x.ofConv (1 ⊗ₜ[F] a))).rootSet k) (fun a => Polynomial.rootSet_finite _ _)
    rintro _ ⟨γ,rfl⟩ a _
    rw [twist_apply,Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
      minpoly.aeval_algHom F γ.toAlgHom _⟩

theorem twistAction_act (γ : k ≃ₐ[F] k) (x : Pt) :
    (twistAction F k A).act γ x = twist γ x := rfl

variable [IsAlgClosed k]

theorem twistAction_component :
    (twistAction F k A).Stable (killSubgroup (k := k) (identityComponentIdeal k Gr)) :=
  twist_identity

omit [IsAlgClosed k] in
theorem stable_vanishing {H : Subgroup Pt} (hs : (twistAction F k A).Stable H) :
    ∀ γ : k ≃ₐ[F] k, ∀ a ∈ vanishingIdeal k Gr H, semi γ a ∈ vanishingIdeal k Gr H := by
  intro γ a ha x hx
  have he := twist_semi γ (twist γ⁻¹ x) a
  rw [twist_mul,mul_inv_cancel,twist_one,ha (twist γ⁻¹ x) (hs γ⁻¹ x hx),map_zero] at he
  exact he

theorem perfect_defined [PerfectField F]
    {H : Subgroup (Points (Spec[k] Gr) (baseSpec k))}
    (hs : (twistAction F k A).Stable (algPoints (A := Gr) H))
    (hc : ∀ x : Pt, (∀ a ∈ vanishingIdeal k Gr (algPoints (A := Gr) H), x.ofConv a = 0) →
      x ∈ algPoints (A := Gr) H) : IsDefinedOver F H :=
  ⟨hc,perfect_ideal _ (stable_vanishing hs)⟩

end AlgebraicGeometry.GroupScheme
