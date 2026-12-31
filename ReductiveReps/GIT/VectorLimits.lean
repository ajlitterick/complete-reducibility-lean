import Mathlib.Algebra.Polynomial.Reverse
import AlgGroups.Structure.Tori.CocharImage
import ReductiveReps.GIT.VectorOrbitBoundary

/-! # Limits of a cocharacter acting on a vector space -/

open CategoryTheory AlgebraicGeometry WithConv Polynomial
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.VectorOrbit

variable {k V A : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing A] [HopfAlgebra k A]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {v w : V}
  {c : Cocharacter k (Spec[k] A)}
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

/-- All polynomial functions extend along the trajectory to the stated
value at zero. -/
def HasLimit (ρ : Representation k (Pt A) V) (c : Cocharacter k (Spec[k] A)) (v w : V) : Prop :=
  ∀ f ∈ polynomials k V, ∃ p : Polynomial k,
    (∀ t : kˣ, f (ρ (cocharEval (k := k) c t) v) = p.eval (t : k)) ∧ f w = p.eval 0

/-- An admissible vector has a limit. -/
theorem exists_limit [FiniteDimensional k V] (h : WeightGE ρ c 0 v) :
    ∃ w, HasLimit ρ c v w := by
  classical
  let e := Module.finBasis k V
  choose q hq using fun i => h (e.coord i)
  refine ⟨∑ i, (q i).eval 0 • e i,?_⟩
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨l,rfl⟩ := hf
    refine ⟨∑ i, q i * C (l (e i)),fun t => ?_,?_⟩
    · change l _ = _
      rw [← e.sum_repr (ρ _ v),map_sum,eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hq i t
      rw [Module.Basis.coord_apply,zpow_zero,one_mul] at hi
      rw [map_smul,smul_eq_mul,hi,eval_mul,eval_C]
    · change l _ = _
      simp only [map_sum,map_smul,smul_eq_mul,eval_finsetSum,eval_mul,eval_C]
  | algebraMap r => exact ⟨C r,fun t => by rw [eval_C]; rfl,by rw [eval_C]; rfl⟩
  | add _ _ _ _ h h' =>
    obtain ⟨a,ha,he⟩ := h
    obtain ⟨b,hb,hf⟩ := h'
    exact ⟨a+b,fun _ => by rw [Pi.add_apply,ha,hb,eval_add],by rw [Pi.add_apply,he,hf,eval_add]⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨a,ha,he⟩ := h
    obtain ⟨b,hb,hf⟩ := h'
    exact ⟨a*b,fun _ => by rw [Pi.mul_apply,ha,hb,eval_mul],by rw [Pi.mul_apply,he,hf,eval_mul]⟩

section Positive

variable {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]

/-- A polynomial equivariant map which vanishes at a limit and is nonzero
at the original point gives a strictly positive least weight. -/
theorem boundary_positive
    {σ : Representation k (Pt A) W} (hσ : IsRational σ) (ev : V → W)
    (he : ∀ g x, σ g (ev x) = ev (ρ g x))
    (hr : ∀ f : Module.Dual k W, (fun x => f (ev x)) ∈ polynomials k V)
    {x : V} (hv : ev v ≠ 0) (hx : ev x = 0)
    (hl : HasLimit ρ c v x) :
    0 < leastWeight σ c (ev v) := by
  let T := cocharImageIdeal k c
  have hT := isTorusIdeal_cocharImageIdeal (k := k) c
  have hc := cocharFactorsThrough_cocharImageIdeal c
  have := hT.isHopfIdeal
  have := hT.isDomain
  have hs := weightGE_leastWeightSet_iff T hT.isTorus hσ
    (Y := {ev v}) ⟨ev v,rfl,hv⟩ c hc 1
  simp only [leastWeightSet,Set.forall_mem_singleton] at hs
  apply Int.lt_iff_add_one_le.mpr
  apply hs.mpr
  intro f
  obtain ⟨q,hq,hq'⟩ := hl _ (hr f)
  have hz : q.eval 0 = 0 := by rw [← hq',hx,map_zero]
  obtain ⟨p,rfl⟩ : Polynomial.X ∣ q :=
    Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero,hz])
  exact ⟨p,fun t => by rw [he,hq,zpow_one,Polynomial.eval_mul,Polynomial.eval_X]⟩

end Positive

variable [Infinite k]

lemma HasLimit.punctured (h : HasLimit ρ c v w) {f : V → k} (hf : f ∈ polynomials k V)
    (hn : f w ≠ 0) : ∃ t : kˣ, f (ρ (cocharEval (k := k) c t) v) ≠ 0 := by
  obtain ⟨q,hq,he⟩ := h f hf
  by_contra! ht
  have h0 : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0 : k)).infinite_compl.mono
    intro t h
    have h' := hq (Units.mk0 t h)
    rw [ht] at h'
    rw [Set.mem_ofPred_eq,Polynomial.eval_zero]
    exact h'.symm
  exact hn (he.trans (by rw [h0,eval_zero]))

lemma HasLimit.inClosure (h : HasLimit ρ c v w) : InClosure k (orbit ρ v) w := by
  intro f hf hz
  by_contra hn
  obtain ⟨t,ht⟩ := h.punctured hf hn
  exact ht (hz _ ⟨cocharEval c t,rfl⟩)

lemma HasLimit.fixed (h : HasLimit ρ c v w) (s : kˣ) :
    ρ (cocharEval (k := k) c s) w = w := by
  apply separates (k := k)
  intro f hf
  obtain ⟨p,hp,ep⟩ := h f hf
  obtain ⟨q,hq,eq⟩ := h _ (polynomial_comp hf (ρ (cocharEval c s)))
  have he : q = p.comp (C (s : k) * X) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0 : k)).infinite_compl.mono
    intro t ht
    let t' := Units.mk0 t ht
    have hi := hq t'
    rw [← mul_apply_eq_comp,← map_mul,← cocharEval_mul,hp] at hi
    rw [Set.mem_ofPred_eq,eval_comp,eval_mul,eval_C,eval_X]
    exact hi.symm
  rw [he,eval_comp,eval_mul,eval_X,mul_zero,← ep] at eq
  exact eq

private lemma constant_of_inverse (p q : Polynomial k)
    (h : ∀ t : kˣ, p.eval (t : k) = q.eval ((t : k)⁻¹)) : p.natDegree = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  have hd : (reflect q.natDegree q).natDegree ≤ q.natDegree :=
    natDegree_reflect_le.trans (max_le le_rfl le_rfl)
  have he : p * X ^ q.natDegree = reflect q.natDegree q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0 : k)).infinite_compl.mono
    intro t ht
    let : Invertible t := invertibleOfNonzero ht
    have h' := eval₂_reflect_mul_pow (RingHom.id k) t q.natDegree _ hd
    rw [reflect_reflect,eval₂_id,eval₂_id,invOf_eq_inv] at h'
    rw [Set.mem_ofPred_eq,eval_mul,eval_pow,eval_X]
    exact (congrArg (fun z => z * t ^ q.natDegree) (h (Units.mk0 t ht))).trans h'
  rw [← he,natDegree_mul hp (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hd
  omega

lemma fixed_of_opposite (hp : WeightGE ρ c 0 v) (hn : WeightGE ρ c.neg 0 v) (s : kˣ) :
    ρ (cocharEval (k := k) c s) v = v := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k _).mp ?_)
  intro f
  obtain ⟨p,hp⟩ := hp f
  obtain ⟨q,hq⟩ := hn f
  simp only [zpow_zero,one_mul] at hp hq
  have hd := constant_of_inverse p q (fun t => by
    have h := hq t⁻¹
    rw [cocharEval_neg,cocharEval_inv,inv_inv,hp,Units.val_inv_eq_inv_val] at h
    exact h)
  have h1 := hp 1
  rw [cocharEval_one,map_one,one_apply_eq_self] at h1
  rw [map_sub,hp,h1,eq_C_of_natDegree_eq_zero hd,eval_C,eval_C,sub_self]

end AlgebraicGeometry.GroupScheme.VectorOrbit
