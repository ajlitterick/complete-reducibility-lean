/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.GIT.TupleLimits
import AlgGroups.Structure.GIT.TuplePolynomials
import AlgGroups.Structure.Kempf.DisconnectedOrbitBoundary

/-! # Closed orbits of tuples and cocharacter limits

The pointwise polynomial condition makes sense for any subgroup.
The cocharacters come from the chosen affine source.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u w

namespace AlgebraicGeometry.GroupScheme

open DisconnectedKempf

namespace RelativeOrbit

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {I : Type}
  {v w x : I → WithConv (A →ₐ[k] k)}

variable (φ : A →ₐc[k] B)

theorem limit_in_closure [Infinite k] {J : Type*} {z : J → WithConv (A →ₐ[k] k)} (c : Cocharacter k (Spec[k] B))
    (hv : ∀ i, z i ∈ parSubgroup k k (cocharPush φ c)) :
    InClosure (kPointsPullHom (k := k) φ).range z
      (fun i => limitMapPoints (cocharPush φ c) ⟨z i,hv i⟩) := by
  intro f hf h
  obtain ⟨q,hq,he⟩ := exists_polynomial_tupleFun (cocharPush φ c) hf z hv
  have h0 : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0 : k)).infinite_compl.mono
    intro t ht
    have hg := hq (Units.mk0 t ht)
    rw [h _ ⟨_,kPointsPullHom_cocharEval φ c _⟩] at hg
    rw [Set.mem_ofPred_eq,Polynomial.eval_zero]
    exact hg.symm
  rw [he,h0,Polynomial.eval_zero]

end RelativeOrbit

namespace RelativeOrbit

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {I : Type w}
  {v w x : I → WithConv (A →ₐ[k] k)}

variable (φ : A →ₐc[k] B)

/-- Zariski closedness on points, using polynomial functions in any
finite collection of the coordinates. -/
def Closed (S : Subgroup (WithConv (A →ₐ[k] k))) (v : I → WithConv (A →ₐ[k] k)) : Prop :=
  ∀ x, InClosure S v x → ∃ g ∈ S, x = conjTuples I g v

/-- Test limits along the given source, at the initial tuple only. -/
def AllLimits (v : I → WithConv (A →ₐ[k] k)) : Prop :=
  ∀ c : Cocharacter k (Spec[k] B), ∀ hP : ∀ i, v i ∈ parSubgroup k k (cocharPush φ c),
    ∃ g ∈ (kPointsPullHom (k := k) φ).range,
      (fun i => limitMapPoints (cocharPush φ c) ⟨v i,hP i⟩) = conjTuples I g v

lemma allLimits_of_closed [Infinite k]
    (h : Closed (kPointsPullHom (k := k) φ).range v) : AllLimits φ v :=
  fun c hP => h _ (limit_in_closure φ c hP)

end RelativeOrbit

section
variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] {I : Type*}

/-- The orbit condition at the given tuple, expressed by genuine
extensions to the affine line. -/
def TupleLimitsInOrbit (K : ClosedSubgroupScheme (Spec[k] A))
    (v : I → Points (Spec[k] A) (baseSpec k)) : Prop :=
  ∀ c : Cocharacter k K.carrier, ∀ w, HasTupleLimit (K.cocharacter k c) v w →
    w ∈ tupleOrbit (K.pointsSubgroup (baseSpec k)) v

end

end AlgebraicGeometry.GroupScheme
