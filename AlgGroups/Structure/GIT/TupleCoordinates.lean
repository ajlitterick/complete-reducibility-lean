/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Kempf.OrbitBoundary

/-! # Coordinate representations for tuples and polynomial tests for parabolics -/

universe u
open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section Coordinates

variable [Algebra.FiniteType k A] {Q : Type} [Finite Q]

/-- A rational representation with an equivariant map from the `Q`-tuples whose coordinates include generators of the coordinate ring of each factor. -/
theorem exists_rationalRep_coordinates :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V) (ρ : Representation k (WithConv (A →ₐ[k] k)) V)
      (ev : (Q → WithConv (A →ₐ[k] k)) → V) (S : Finset A), IsRational ρ ∧ (∀ g x, ρ g (ev x) = ev (conjTuples Q g x)) ∧
      (∀ Λ : Module.Dual k V, (fun x => Λ (ev x)) ∈ tupleFun k A Q) ∧ Algebra.adjoin k (S : Set A) = ⊤ ∧
      ∀ i, ∀ a ∈ S, ∃ Λ : Module.Dual k V, ∀ x, Λ (ev x) = (x i).ofConv a := by
  classical
  obtain ⟨S, hS⟩ := (‹Algebra.FiniteType k A›).out
  let f : Q × A → (Q → WithConv (A →ₐ[k] k)) → k := fun p x => (x p.1).ofConv p.2
  have hf : ∀ p, f p ∈ tupleFun k A Q := fun p => coord_mem_tupleFun p.1 p.2
  let F : Submodule k ((Q → WithConv (A →ₐ[k] k)) → k) :=
    ⨆ p : Q × S, Submodule.span k (Set.range fun g : WithConv (A →ₐ[k] k) => fun x => f (p.1, p.2) (conjTuples Q g x))
  have h0 : ∀ p : Q × S, FiniteDimensional k (Submodule.span k (Set.range fun g : WithConv (A →ₐ[k] k) => fun x => f (p.1, p.2) (conjTuples Q g x))) :=
    fun p => finiteDimensional_span_conj (hf (p.1, p.2))
  have : FiniteDimensional k F := Submodule.finiteDimensional_iSup _
  have hind : ∀ P : ((Q → WithConv (A →ₐ[k] k)) → k) → Prop, (∀ p : Q × S, ∀ g, P fun x => f (p.1, p.2) (conjTuples Q g x)) → P 0 →
      (∀ f₁ f₂, P f₁ → P f₂ → P (f₁ + f₂)) → (∀ (c : k) f₁, P f₁ → P (c • f₁)) → ∀ f' ∈ F, P f' := by
    intro P h1 h2 h3 h4 f' hf'
    refine Submodule.iSup_induction _ (motive := P) hf' (fun a y hy => ?_) h2 h3
    induction hy using Submodule.span_induction with
    | mem f' h => obtain ⟨g, rfl⟩ := h; exact h1 a g
    | zero => exact h2
    | add f₁ f₂ _ _ h₁ h₂ => exact h3 _ _ h₁ h₂
    | smul c f₁ _ h₁ => exact h4 c _ h₁
  have hF : ∀ f' ∈ F, f' ∈ tupleFun k A Q :=
    hind _ (fun a g => tupleFun_conj_mem (hf _) g) (zero_mem _) (fun _ _ => add_mem) fun c _ h => Subalgebra.smul_mem _ h c
  have hgen : ∀ (p : Q × S) g, (fun x => f (p.1, p.2) (conjTuples Q g x)) ∈ F := fun a g =>
    Submodule.mem_iSup_of_mem a (Submodule.subset_span ⟨g, rfl⟩)
  have hstab : ∀ g, ∀ f' ∈ F, (fun x => f' (conjTuples Q g x)) ∈ F := by
    intro g
    refine hind _ (fun a h => ?_) F.zero_mem (fun _ _ => F.add_mem) fun c _ => F.smul_mem c
    have : (fun x => f (a.1, a.2) (conjTuples Q h (conjTuples Q g x))) = fun x => f (a.1, a.2) (conjTuples Q (h * g) x) := by
      funext x; rw [map_mul]; rfl
    rw [this]
    exact hgen a _
  obtain ⟨ρ, ev, h1, h2, h3, h4⟩ := exists_rationalRep_dual (conjTuples Q) F hstab fun f' hf' x => exists_regular_orbitMap (hF f' hf') x
  refine ⟨Module.Dual k F, inferInstance, inferInstance, inferInstance, ρ, ev, S, h1, h2, fun Λ => ?_, hS, fun i a ha => ?_⟩
  · obtain ⟨f', hf'⟩ := h4 Λ
    simp only [hf', h3]
    exact hF _ f'.2
  · have hS1 : f (i, a) ∈ F := by
      have := hgen (i, ⟨a, ha⟩) 1
      rwa [map_one] at this
    exact ⟨Module.Dual.eval k F ⟨f (i, a), hS1⟩, fun x => h3 x ⟨f (i, a), hS1⟩⟩

end Coordinates

variable [IsAlgClosed k]

/-- `u ∈ P_γ(k)` if, for generators `a` of `A`, `(γ(t) u γ(t)⁻¹)(a)` is a polynomial in `t`. -/
lemma mem_parSubgroup_of_forall_polynomial (γ : Cocharacter k (Spec[k] A)) (u : WithConv (A →ₐ[k] k)) (S : Set A)
    (hS : Algebra.adjoin k S = ⊤) (h : ∀ a ∈ S, ∃ q : Polynomial k,
      ∀ t : kˣ, (cocharEval (k := k) γ t * u * (cocharEval (k := k) γ t)⁻¹).ofConv a = q.eval (t : k)) : u ∈ parSubgroup k k γ := by
  have h' : ∀ a : A, ∃ q : Polynomial k, ∀ t : kˣ, (cocharEval (k := k) γ t * u * (cocharEval (k := k) γ t)⁻¹).ofConv a = q.eval (t : k) := by
    intro a
    have ha : a ∈ Algebra.adjoin k S := hS ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact h a ha
    | algebraMap r => exact ⟨Polynomial.C r, fun t => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, hp'⟩ := ha
      obtain ⟨q, hq'⟩ := hb
      exact ⟨p + q, fun t => by rw [map_add, hp', hq', Polynomial.eval_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨p, hp'⟩ := ha
      obtain ⟨q, hq'⟩ := hb
      exact ⟨p * q, fun t => by rw [map_mul, hp', hq', Polynomial.eval_mul]⟩
  have key : ∀ (a : A) (q : Polynomial k), (∀ t : kˣ, (cocharEval (k := k) γ t * u * (cocharEval (k := k) γ t)⁻¹).ofConv a = q.eval (t : k)) →
      (orbitHom k k γ u).ofConv a = polyToLaurent k q := by
    intro a q hq
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_laurentEvalT_eq_zero _ fun t => ?_
    have h1 := hq t
    rw [← convPost_laurentEvalT_orbitHom, convPost_ofConv_apply] at h1
    rw [map_sub, h1, sub_eq_zero]
    have : (laurentEvalT (k := k) k t).comp (polyToLaurent k) = Polynomial.aeval (t : k) := by
      ext
      change laurentEvalT (k := k) k t (polyToLaurent k Polynomial.X) = _
      rw [← Polynomial.monomial_one_one_eq_X, polyToLaurent_monomial, laurentEvalT_single]
      simp
    exact ((AlgHom.congr_fun this q).trans (Polynomial.aeval_def _ _)).symm
  rw [mem_parSubgroup_iff]
  intro a n hn
  obtain ⟨q, hq⟩ := h' a
  rw [← orbitHom_coeff, key a q hq]
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn.le
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact polyToLaurent_coeff_negSucc k q m

end AlgebraicGeometry.GroupScheme
