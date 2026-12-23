/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.ConnectedAction
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Rational representations and their weight spaces

Let `G = Spec A` be an algebraic group over an algebraically closed field `k` and let `ρ` be a finite-dimensional representation of `G(k)`.

* `IsRational ρ`: the matrix coefficients of `ρ` are regular functions on `G`. This passes to subrepresentations, quotients, duals and tensor
  products.
* `wt I ρ μ`: the weight space of the weight `μ ∈ X(T)`, where `T = Spec (A ⧸ I)`.
* `iSup_wt_eq_top`, `iSupIndep_wt`: if `T` is a torus, a rational representation is the direct sum of its weight spaces.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The matrix coefficients of `ρ` are regular functions. -/
def IsRational (ρ : Representation k (WithConv (A →ₐ[k] k)) V) : Prop :=
  ∀ (f : Module.Dual k V) (v : V), ∃ F : A, ∀ g : WithConv (A →ₐ[k] k), f (ρ g v) = g.ofConv F

section Closure

variable {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {σ : Representation k (WithConv (A →ₐ[k] k)) W}

theorem isRational_stdRep [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] (σ : GLHopf k n →ₐc[k] A) : IsRational (stdRep σ) := fun f v => by
  obtain ⟨F, hF⟩ := exists_matrixCoeff σ f v
  exact ⟨F, fun g => (hF g).symm⟩

theorem IsRational.of_injective (h : IsRational σ) (φ : V →ₗ[k] W) (hφ : Function.Injective φ) (hc : ∀ g v, φ (ρ g v) = σ g (φ v)) :
    IsRational ρ := fun f v => by
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hφ)
  obtain ⟨F, hF⟩ := h (f ∘ₗ ψ) (φ v)
  refine ⟨F, fun g => ?_⟩
  rw [← hF, ← hc, LinearMap.comp_apply, ← LinearMap.comp_apply ψ φ, hψ, LinearMap.id_apply]

theorem IsRational.of_surjective (h : IsRational ρ) (φ : V →ₗ[k] W) (hφ : Function.Surjective φ) (hc : ∀ g v, φ (ρ g v) = σ g (φ v)) :
    IsRational σ := fun f w => by
  obtain ⟨v, rfl⟩ := hφ w
  obtain ⟨F, hF⟩ := h (f ∘ₗ φ) v
  exact ⟨F, fun g => by rw [← hF, ← hc]; rfl⟩

theorem IsRational.sub (h : IsRational ρ) (U : Submodule k V) (hU : ∀ g, U ≤ U.comap (ρ g)) : IsRational (ρ.subrepresentation U hU) :=
  h.of_injective U.subtype U.injective_subtype fun _ _ => rfl

theorem IsRational.quot (h : IsRational ρ) (U : Submodule k V) (hU : ∀ g, U ≤ U.comap (ρ g)) : IsRational (ρ.quotient U hU) :=
  h.of_surjective U.mkQ U.mkQ_surjective fun _ _ => rfl

theorem IsRational.dual [FiniteDimensional k V] (h : IsRational ρ) : IsRational ρ.dual := fun f φ => by
  obtain ⟨v, rfl⟩ := (Module.evalEquiv k V).surjective f
  obtain ⟨F, hF⟩ := h φ v
  refine ⟨HopfAlgebra.antipode k F, fun g => ?_⟩
  have := hF g⁻¹
  exact this

theorem IsRational.tprod [FiniteDimensional k V] [FiniteDimensional k W] (h : IsRational ρ) (h' : IsRational σ) : IsRational (ρ.tprod σ) := fun f x => by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨F, hF⟩ := hx; obtain ⟨F', hF'⟩ := hy
    exact ⟨F + F', fun g => by rw [map_add, map_add, hF, hF', map_add]⟩
  | tmul v w =>
    let b := Module.finBasis k V
    let c := Module.finBasis k W
    choose F hF using fun i => h (b.coord i) v
    choose F' hF' using fun i => h' (c.coord i) w
    refine ⟨∑ i, ∑ j, f (b i ⊗ₜ c j) • (F i * F' j), fun g => ?_⟩
    have h1 : ρ g v = ∑ i, g.ofConv (F i) • b i := by
      conv_lhs => rw [← b.sum_repr (ρ g v)]
      exact Finset.sum_congr rfl fun i _ => by rw [← hF]; rfl
    have h2 : σ g w = ∑ i, g.ofConv (F' i) • c i := by
      conv_lhs => rw [← c.sum_repr (σ g w)]
      exact Finset.sum_congr rfl fun i _ => by rw [← hF']; rfl
    rw [Representation.tprod_apply, TensorProduct.map_tmul, h1, h2, sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_tmul_smul, map_smul, map_smul, map_mul, smul_eq_mul, smul_eq_mul, mul_comm]

end Closure

/-! ### Weight spaces -/

variable (I : Ideal A) [I.IsHopfIdeal k]

/-- The weight space of `μ` in `ρ`. -/
def wt (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (μ : CharLattice k I) : Submodule k V where
  carrier := {v | ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0), ρ t v = torusPtChar I t ht (Multiplicative.ofAdd μ) • v}
  zero_mem' := fun t ht => by simp
  add_mem' := fun hv hw t ht => by rw [map_add, hv t ht, hw t ht, smul_add]
  smul_mem' := fun c v hv t ht => by rw [map_smul, hv t ht, smul_comm]

variable {I}

theorem mem_wt {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {μ : CharLattice k I} {v : V} : v ∈ wt I ρ μ ↔
    ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0), ρ t v = torusPtChar I t ht (Multiplicative.ofAdd μ) • v := Iff.rfl

/-- `T(k)`. -/
noncomputable def torusPts (I : Ideal A) [I.IsHopfIdeal k] : Submonoid (WithConv (A →ₐ[k] k)) := (killSubgroup (k := k) I).toSubmonoid

theorem kills_torusPts (t : torusPts (k := k) I) : ∀ a ∈ I, t.1.ofConv a = 0 := (mem_killSubgroup_iff I t.1).1 t.2

variable [IsAlgClosed k]

/-- The value of the character `μ` at the points of `T`. -/
noncomputable def torusVal (μ : CharLattice k I) : torusPts (k := k) I →* k where
  toFun t := torusPtChar I t.1 (kills_torusPts t) (Multiplicative.ofAdd μ)
  map_one' := by
    rw [torusPtChar_ofAdd]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul μ).val
    rw [← ha]
    have h1 : Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) = 1 := by rw [ha]; exact (Additive.toMul μ).isGroupLikeElem_val.counit_eq_one
    exact h1
  map_mul' s t := torusPtChar_mul I _ _ _ _

omit [IsAlgClosed k] in
theorem torusVal_apply (μ : CharLattice k I) (t : torusPts (k := k) I) :
    torusVal μ t = torusPtChar I t.1 (kills_torusPts t) (Multiplicative.ofAdd μ) := rfl

theorem torusVal_add (μ ν : CharLattice k I) (t : torusPts (k := k) I) : torusVal (μ + ν) t = torusVal μ t * torusVal ν t := by
  rw [torusVal_apply, ofAdd_add, map_mul]; rfl

theorem torusVal_ne_zero (μ : CharLattice k I) (t : torusPts (k := k) I) : torusVal μ t ≠ 0 := fun h => by
  have h1 := torusVal_add μ (-μ) t
  rw [h, zero_mul, add_neg_cancel, torusVal_apply, ofAdd_zero, map_one] at h1
  exact one_ne_zero h1

theorem torusVal_injective (hT : IsTorus k (Spec[k] (A ⧸ I))) [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] :
    Function.Injective (torusVal : CharLattice k I → torusPts (k := k) I →* k) := fun μ ν h => by
  by_contra hne
  have := IsAlgClosed.instInfinite (K := k)
  obtain ⟨s, hs0, hs1⟩ : ∃ s : k, s ≠ 0 ∧ s ≠ 1 := by
    obtain ⟨s, hs⟩ := (Set.toFinite ({0, 1} : Set k)).exists_notMem
    exact ⟨s, fun h => hs (by simp [h]), fun h => hs (by simp [h])⟩
  obtain ⟨t, ht, hts⟩ := exists_torusPtChar_eq I hT (sub_ne_zero.2 hne) (Units.mk0 s hs0)
  let t' : torusPts (k := k) I := ⟨t, (mem_killSubgroup_iff I t).2 ht⟩
  have h1 := torusVal_add (μ - ν) ν t'
  rw [sub_add_cancel, h] at h1
  have h2 : torusVal (μ - ν) t' = 1 := mul_right_cancel₀ (torusVal_ne_zero ν t') (by rw [one_mul, ← h1])
  rw [torusVal_apply, hts] at h2
  exact hs1 h2

/-- A regular function on `T` is a combination of characters. -/
theorem ofConv_eq_sum_torusVal (hT : IsTorus k (Spec[k] (A ⧸ I))) (F : A) (t : torusPts (k := k) I) :
    t.1.ofConv F = (torusChar I hT F).coeff.sum fun μ c => c * torusVal μ t := by
  conv_lhs => rw [← diagPoint_torusPtChar I hT t.1 (kills_torusPts t)]
  change AddMonoidAlgebra.lift k k (CharLattice k I) (torusPtChar I t.1 (kills_torusPts t)) (torusChar I hT F) = _
  rw [AddMonoidAlgebra.lift_apply]
  rfl

section Decomposition

variable [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] (hT : IsTorus k (Spec[k] (A ⧸ I)))
  {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

include hT

/-- Distinct characters are linearly independent, with coefficients in a vector space. -/
theorem eq_zero_of_sum_torusVal {S : Finset (CharLattice k I)} {w : CharLattice k I → V}
    (h : ∀ t : torusPts (k := k) I, ∑ μ ∈ S, torusVal μ t • w μ = 0) {μ : CharLattice k I} (hμ : μ ∈ S) : w μ = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  have hli : LinearIndependent k (fun μ : CharLattice k I => (torusVal μ : torusPts (k := k) I → k)) :=
    (linearIndependent_monoidHom (torusPts (k := k) I) k).comp _ (torusVal_injective hT)
  refine linearIndependent_iff'.1 hli S (fun μ => f (w μ)) (funext fun t => ?_) μ hμ
  have h1 := congrArg f (h t)
  rw [map_sum, map_zero] at h1
  rw [Finset.sum_apply]
  refine Eq.trans ?_ h1
  exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem exists_wt_decomp [FiniteDimensional k V] (hρ : IsRational ρ) (v : V) : ∃ (S : Finset (CharLattice k I)) (w : CharLattice k I → V),
    (∀ μ, w μ ∈ wt I ρ μ) ∧ v = ∑ μ ∈ S, w μ := by
  classical
  let b := Module.finBasis k V
  choose F hF using fun i => hρ (b.coord i) v
  let S : Finset (CharLattice k I) := Finset.univ.biUnion fun i => (torusChar I hT (F i)).coeff.support
  let w : CharLattice k I → V := fun μ => ∑ i, (torusChar I hT (F i)).coeff μ • b i
  have hw : ∀ t : torusPts (k := k) I, ρ t.1 v = ∑ μ ∈ S, torusVal μ t • w μ := fun t => by
    conv_lhs => rw [← b.sum_repr (ρ t.1 v)]
    simp only [w, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : b.repr (ρ t.1 v) i = t.1.ofConv (F i) := hF i t.1
    rw [h1, ofConv_eq_sum_torusVal hT, Finsupp.sum, Finset.sum_smul]
    refine Finset.sum_subset_zero_on_sdiff (fun μ hμ => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hμ⟩) (fun μ hμ => ?_) (fun μ _ => ?_)
    · rw [Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 hμ).2, zero_smul, smul_zero]
    · rw [smul_smul, mul_comm]
  refine ⟨S, fun μ => if μ ∈ S then w μ else 0, fun μ => ?_, ?_⟩
  · by_cases hμ : μ ∈ S
    · beta_reduce; rw [ite_eq_left hμ]
      intro s hs
      let s' : torusPts (k := k) I := ⟨s, (mem_killSubgroup_iff I s).2 hs⟩
      have h1 : ∀ t : torusPts (k := k) I, ∑ μ ∈ S, torusVal μ t • (ρ s (w μ) - torusVal μ s' • w μ) = 0 := fun t => by
        have h2 : ρ (s * t.1) v = ∑ μ ∈ S, torusVal μ (s' * t) • w μ := hw (s' * t)
        rw [map_mul, mul_apply_eq_comp, hw t, map_sum] at h2
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun ν _ => by rw [smul_sub, map_smul, map_mul, smul_smul, mul_comm]
      exact sub_eq_zero.1 (eq_zero_of_sum_torusVal hT h1 hμ)
    · beta_reduce; rw [ite_eq_right hμ]; exact zero_mem _
  · have h1 := hw 1
    rw [show ((1 : torusPts (k := k) I) : WithConv (A →ₐ[k] k)) = 1 from rfl, map_one] at h1
    refine (h1.trans (Finset.sum_congr rfl fun μ hμ => ?_))
    beta_reduce; rw [map_one, one_smul, ite_eq_left hμ]

theorem iSup_wt_eq_top [FiniteDimensional k V] (hρ : IsRational ρ) : ⨆ μ, wt I ρ μ = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨S, w, hw, rfl⟩ := exists_wt_decomp hT hρ v
  exact Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem μ (hw μ)

/-- A vanishing sum of weight vectors vanishes termwise. -/
theorem eq_zero_of_sum_wt {S : Finset (CharLattice k I)} {w : CharLattice k I → V} (hw : ∀ μ ∈ S, w μ ∈ wt I ρ μ)
    (h : ∑ μ ∈ S, w μ = 0) {μ : CharLattice k I} (hμ : μ ∈ S) : w μ = 0 :=
  eq_zero_of_sum_torusVal hT (S := S) (fun t => by
    have h1 := congrArg (ρ t.1) h
    rw [map_sum, map_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun ν hν => (hw ν hν t.1 (kills_torusPts t)).symm) hμ

theorem iSupIndep_wt : iSupIndep (wt I ρ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  exact fun S w hw h μ hμ => eq_zero_of_sum_wt hT (ρ := ρ) hw h hμ

end Decomposition

end GroupScheme
end AlgebraicGeometry
