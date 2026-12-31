import AlgGroups.Structure.Morphisms.Quotient.InvariantCoefficients
import AlgGroups.Structure.Morphisms.Quotient.InvariantDescent

/-! # Capturing the generators of the geometric quotient over the ground field -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.GroundQuotient

variable {F k D E : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing D] [HopfAlgebra F D] [CommRing E] [HopfAlgebra F E]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem finite_support (q : D →ₐc[F] E)
    (z : k ⊗[F] (leftInvariants q.toAlgHom).toSubmodule) :
    ∃ S : Finset (leftInvariants q.toAlgHom).toSubmodule,
      ∀ (n : ℕ) (f : GLHopf F (Fin n) →ₐc[F] D), (∀ x ∈ S, x.val ∈ f.toAlgHom.range) →
        (leftInvariants q.toAlgHom).toSubmodule.subtype.lTensor k z ∈
          (extendMap k f).toAlgHom.range := by
  classical
  induction z using TensorProduct.inductionOn with
  | add _ _ hu hv =>
    obtain ⟨s,hs⟩ := hu
    obtain ⟨t,ht⟩ := hv
    refine ⟨s ∪ t,fun n f h => ?_⟩
    rw [map_add]
    exact Subalgebra.add_mem _ (hs n f fun x hx => h x (Finset.mem_union_left _ hx))
      (ht n f fun x hx => h x (Finset.mem_union_right _ hx))
  | tmul t d =>
    refine ⟨{d},fun n f h => ?_⟩
    obtain ⟨a,ha⟩ := h d (Finset.mem_singleton_self _)
    refine ⟨t ⊗ₜ[F] a,?_⟩
    rw [LinearMap.lTensor_tmul]
    exact (extendMap_tmul f t a).trans (congrArg (fun x : D => t ⊗ₜ[F] x) ha)

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [IsAlgClosed k] [Algebra.FiniteType F D] [Algebra.FiniteType F E]
  [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] E)]

/-- Every generator of the geometric quotient comes from the ground
representation, which meanwhile kills the given ground subgroup. -/
theorem covering_map (q : D →ₐc[F] E) (π : B →ₐc[k] Geo D)
    (hq : (pull (extendMap k q)).range = (pull π).ker) :
    ∃ (n : ℕ) (f : GLHopf F (Fin n) →ₐc[F] D),
      π.toAlgHom.range ≤ (extendMap k f).toAlgHom.range ∧
      q.toAlgHom.comp f.toAlgHom = (1 : WithConv (D →ₐ[F] E)).ofConv.comp f.toAlgHom := by
  classical
  have h (b : B) : ∃ S : Finset (leftInvariants q.toAlgHom).toSubmodule,
      ∀ (n : ℕ) (f : GLHopf F (Fin n) →ₐc[F] D), (∀ x ∈ S, x.val ∈ f.toAlgHom.range) →
        π b ∈ (extendMap k f).toAlgHom.range := by
    have hi (y : Pt (Geo E)) (g : Pt (Geo D)) :
        (pull (extendMap k q) y * g).ofConv (π b) = g.ofConv (π b) := by
      have hy := MonoidHom.mem_ker.mp (hq.le (show pull (extendMap k q) y ∈
        (pull (extendMap k q)).range from ⟨y,rfl⟩))
      change (pull π (pull (extendMap k q) y * g)).ofConv b = (pull π g).ofConv b
      rw [map_mul,hy,one_mul]
    obtain ⟨z,hz⟩ := invariant_lift q (π b) hi
    rw [← hz]
    exact finite_support q z
  choose S hS using h
  obtain ⟨T,hT⟩ := Algebra.FiniteType.out (R := k) (A := B)
  have hn : (pull (extendMap k q)).range.Normal := by rw [hq]; infer_instance
  obtain ⟨n,f,hf,hc⟩ := finite_model q.toAlgHom (right_of_left q hn) (T.biUnion S)
  refine ⟨n,f,?_,hc⟩
  have he : (⊤ : Subalgebra k B) ≤ ((extendMap k f).toAlgHom.range).comap π.toAlgHom := by
    rw [← hT]
    apply Algebra.adjoin_le
    intro b hb
    exact hS b n f fun x hx => hf x (Finset.mem_biUnion.mpr ⟨b,hb,hx⟩)
  rintro _ ⟨b,rfl⟩
  exact he (show b ∈ (⊤ : Subalgebra k B) from Algebra.mem_top)

end AlgebraicGeometry.GroupScheme.GroundQuotient
