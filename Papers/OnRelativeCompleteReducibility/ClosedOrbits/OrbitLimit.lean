/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted to relative conjugation from the public complete-reducibility-lean library.
-/
import Papers.OnRelativeCompleteReducibility.ClosedOrbits.OrbitBoundary
import Papers.OnRelativeCompleteReducibility.Parabolics.Image
import CompleteReducibility.ClosedOrbits

/-! # Limits and relative conjugation

Specialisation into the orbit closure needs only an infinite field.
For the converse, apply Hilbert–Mumford with an ambient coordinate
representation and the representation of the acting group on the
dual of the span of translates of a boundary function. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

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

/-- Matrix coefficients restrict along an arbitrary group morphism. -/
lemma rational_restrict {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hr : IsRational ρ) :
    IsRational (MonoidHom.comp ρ (kPointsPullHom (k := k) φ) :
      Representation k (WithConv (B →ₐ[k] k)) V) := by
  intro f w
  obtain ⟨a,ha⟩ := hr f w
  exact ⟨φ a,fun g => ha _⟩

variable [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B]

/-- A boundary point produces a limit outside the orbit of the given
tuple. Reductivity is used only for the acting group. -/
theorem connected [IsDomain B] [Finite I] (hred : IsReductive k (Spec[k] B))
    (hx : InClosure (kPointsPullHom (k := k) φ).range v x)
    (hne : ∀ g ∈ (kPointsPullHom (k := k) φ).range, x ≠ conjTuples I g v) :
    ∃ (c : Cocharacter k (Spec[k] B))
      (hP : ∀ i, v i ∈ parSubgroup k k (cocharPush φ c)),
      ∀ g ∈ (kPointsPullHom (k := k) φ).range,
        (fun i => limitMapPoints (cocharPush φ c) ⟨v i,hP i⟩) ≠ conjTuples I g v := by
  classical
  let p := kPointsPullHom (k := k) φ
  obtain ⟨V₁,_,_,_,ρ₁,ev₁,S,hρ₁,he₁,hr₁,hS,hcoord⟩ :=
    exists_rationalRep_coordinates (k := k) (A := A) (Q := I)
  obtain ⟨V₂,_,_,_,ρ₂,ev₂,hρ₂,he₂,hr₂,hn,hb⟩ := boundary_rep φ v
  obtain ⟨θ,hθ⟩ := exists_orbit_algHom (A := B) (tupleFun k A I)
      (fun h => conjTuples I (p h) v) fun f hf => by
    obtain ⟨a,ha⟩ := exists_regular_orbitMap hf v
    exact ⟨φ a,fun g => ha (p g)⟩
  obtain ⟨c,h1,h2⟩ := exists_cochar_of_algHom hred (rational_restrict φ hρ₁) hρ₂
    (ev₁ v) (ev₂ v) θ ((Pi.evalAlgHom k (fun _ => k) x).comp (tupleFun k A I).val)
    (fun f hf => hx f.1 f.2 (by
      rintro _ ⟨g,rfl⟩
      have h := hθ f g
      rw [hf,map_zero] at h
      exact h.symm))
    (fun ψ => ⟨⟨_,hr₁ ψ⟩,fun g => (hθ _ g).trans (congrArg ψ (he₁ _ _).symm)⟩)
    (fun ψ => ⟨⟨_,hr₂ ψ⟩,by change ψ (ev₂ x) = 0; rw [hb x hx hne,map_zero],
      fun g => (hθ _ g).trans (congrArg ψ (he₂ _ _).symm)⟩)
  have hP : ∀ i, v i ∈ parSubgroup k k (cocharPush φ c) := by
    intro i
    apply mem_parSubgroup_of_forall_polynomial _ _ S hS
    intro a ha
    obtain ⟨Λ,hΛ⟩ := hcoord i a ha
    obtain ⟨q,hq⟩ := h1 Λ
    refine ⟨q,fun t => ?_⟩
    have h := hq t
    rw [zpow_zero,one_mul] at h
    rw [← h]
    change _ = Λ (ρ₁ (kPointsPullHom φ _) (ev₁ v))
    rw [he₁,hΛ,kPointsPullHom_cocharEval]
    rfl
  refine ⟨c,hP,?_⟩
  rintro _ ⟨g,rfl⟩ hg
  apply hn
  have hz : ev₂ (conjTuples I (kPointsPullHom φ g) v) = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro Λ
    obtain ⟨q,hq,he⟩ := exists_polynomial_tupleFun (cocharPush φ c) (hr₂ Λ) v hP
    obtain ⟨q',hq'⟩ := h2 Λ
    have eq : q = Polynomial.X * q' := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.finite_singleton (0 : k)).infinite_compl.mono
      intro t ht
      have h3 := hq (Units.mk0 t ht)
      have h4 := hq' (Units.mk0 t ht)
      rw [he₂,kPointsPullHom_cocharEval,zpow_one] at h4
      rw [Set.mem_ofPred_eq,Polynomial.eval_mul,Polynomial.eval_X]
      exact h3.symm.trans h4
    rw [eq,Polynomial.eval_mul,Polynomial.eval_X,zero_mul] at he
    exact (congrArg (fun z => Λ (ev₂ z)) hg.symm).trans he
  rw [← he₂] at hz
  have hid : ρ₂ g⁻¹ (ρ₂ g (ev₂ v)) = ev₂ v := by
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  rw [← hid,hz,map_zero]

end RelativeOrbit

end AlgebraicGeometry.GroupScheme
