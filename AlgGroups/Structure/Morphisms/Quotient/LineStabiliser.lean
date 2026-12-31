import AlgGroups.Structure.Kempf.RationalOperations
import AlgGroups.Structure.Morphisms.Quotient.EquivariantProjection
import AlgGroups.Structure.Morphisms.Quotient.RepresentationImage
import AlgGroups.Structure.Morphisms.Quotient.SchemeKernel

/-! # The reduced quotient acting on the translates of a projection -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.SmoothQuotient

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

private theorem cyclic_quotient (ρ : Representation k (Pt A) W) (hρ : IsRational ρ)
    (v : W) (hv : v ≠ 0) (hspan : ⊤ ≤ Submodule.span k (Set.range fun g => ρ g v))
    (H : Subgroup (Pt A)) [H.Normal] (hline : ∀ h ∈ H, ∃ t : k, ρ h v = t • v) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] A), Function.Surjective (pull π) ∧
      H ≤ (pull π).ker ∧
      ∀ (ℓ : Module.Dual k W), ℓ v = 0 → ∀ f : A, (∀ g, ℓ (ρ g v) = g.ofConv f) →
        f ∈ kerIdeal π := by
  obtain ⟨e,he,hp,hf⟩ := projection ρ v hv hspan H hline
  let τ := ρ.linHom ρ
  have ht : IsRational (orbitRep τ e) := (hρ.linHom hρ).sub _ (stable τ e)
  obtain ⟨B,_,_,_,_,π,hs,hk,hc⟩ := representation_image (orbitRep τ e) ht
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,π,hs,
    fun h hh => hk h (normal_fixes_orbit τ e H hf h hh),?_⟩
  intro ℓ hz f h
  apply coefficient_in_kernel π ρ hρ v e he ℓ _ _ f h
  · intro w
    obtain ⟨a,ha⟩ := hp w
    rw [ha,map_smul,hz,smul_zero]
  · intro w
    let L : Module.Dual k (cyclic τ e) :=
      (ℓ.comp (LinearMap.applyₗ w)).comp (cyclic τ e).subtype
    exact hc L (generator τ e)

/-- For a line stable under the normal subgroup, the image kills H on
geometric points, with scheme kernel contained in the line stabiliser. -/
theorem line_quotient (ρ : Representation k (Pt A) W) (hρ : IsRational ρ)
    (v : W) (hv : v ≠ 0) (H : Subgroup (Pt A)) [H.Normal]
    (hline : ∀ h ∈ H, ∃ t : k, ρ h v = t • v) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] A), Function.Surjective (pull π) ∧
      H ≤ (pull π).ker ∧
      ∀ (ℓ : Module.Dual k W), ℓ v = 0 → ∀ f : A, (∀ g, ℓ (ρ g v) = g.ofConv f) →
        f ∈ kerIdeal π := by
  have hn : generator ρ v ≠ 0 := fun h => hv (congrArg Subtype.val h)
  have hl (h : Pt A) (hh : h ∈ H) : ∃ t : k, orbitRep ρ v h (generator ρ v) = t • generator ρ v := by
    obtain ⟨a,ha⟩ := hline h hh
    exact ⟨a,Subtype.ext ha⟩
  obtain ⟨B,_,_,_,_,π,hs,hk,hc⟩ := cyclic_quotient (orbitRep ρ v) (hρ.sub _ (stable ρ v))
    _ hn (orbit_spans ρ v) H hl
  exact ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,π,hs,hk,
    fun ℓ hz => hc (ℓ.comp (cyclic ρ v).subtype) hz⟩

end AlgebraicGeometry.GroupScheme.SmoothQuotient
