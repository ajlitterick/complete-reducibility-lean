/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.Subquotients
import ReductiveReps.Weights.MinusOne
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Modules with a nondegenerate invariant form, for groups whose Weyl group contains `-1`

Let `ρ` be a rational representation of a connected reductive group on `V`, with a nondegenerate invariant bilinear form `f` which is symmetric or
alternating, and suppose that `-1` lies in the Weyl group.

* `duality_orth`: `X ↦ X^⊥` is a `LatticeIntervals.Duality` on the lattice of submodules, for the dimensions of the weight spaces.
* `lt_finrank_of_form`: if every nonsemisimple subquotient of `V` has dimension at least `b` and `V` is not semisimple, then `dim V > b`.
* `inf_orth_ne_of_isAlt`: if `f` is alternating and the central element `n ^ 2` acts trivially, then no simple subquotient `Y / X` has `Y ∩ Y^⊥ = X`.
* `two_mul_le_finrank_of_isAlt`: in that case `dim V ≥ 2 b`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals

namespace AlgebraicGeometry
namespace GroupScheme

theorem alt_swap {k W : Type*} [Field k] [AddCommGroup W] [Module k W] {f : LinearMap.BilinForm k W} (hf : f.IsAlt) (x y : W) : f x y = -f y x := by
  have h := hf (x + y)
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf x, hf y] at h
  linear_combination h

/-- An alternating form on a space of odd dimension is degenerate (characteristic not two). -/
theorem even_finrank_of_isAlt {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (h2 : (2 : k) ≠ 0)
    {f : LinearMap.BilinForm k W} (hf : f.IsAlt) (hnd : f.Nondegenerate) : Even (Module.finrank k W) := by
  classical
  by_contra ho
  rw [Nat.not_even_iff_odd] at ho
  let B := Module.finBasis k W
  have h1 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B := f) B).1 hnd
  have h3 : (LinearMap.BilinForm.toMatrix B f).transpose = -LinearMap.BilinForm.toMatrix B f := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
    exact alt_swap hf _ _
  have h4 := congrArg Matrix.det h3
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow, neg_one_mul] at h4
  exact h1 ((mul_eq_zero.1 (by linear_combination h4 : (2 : k) * _ = 0)).resolve_left h2)

/-- The codimension of the radical of an alternating form is even. -/
theorem even_finrank_sub_ker_of_isAlt {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (h2 : (2 : k) ≠ 0)
    {f : LinearMap.BilinForm k W} (hf : f.IsAlt) : ∃ c, Module.finrank k W = Module.finrank k (LinearMap.ker f) + 2 * c := by
  obtain ⟨C, hC⟩ := (LinearMap.ker f).exists_isCompl
  have h3 : (f.restrict C).IsAlt := fun x => hf x
  have h4 : (f.restrict C).Nondegenerate := by
    have hl : ∀ x : C, (∀ y : C, f x y = 0) → x = 0 := fun x hx => by
      have h5 : (x : W) ∈ LinearMap.ker f := by
        refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
        have h6 : w ∈ LinearMap.ker f ⊔ C := by rw [hC.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h6
        have h7 : f x a = 0 := by rw [alt_swap hf, LinearMap.mem_ker.1 ha]; simp
        rw [map_add, h7, hx ⟨b, hb⟩]; simp
      have h8 : (x : W) ∈ LinearMap.ker f ⊓ C := ⟨h5, x.2⟩
      rw [hC.inf_eq_bot] at h8
      exact Subtype.ext h8
    refine ⟨fun x hx => hl x hx, fun x hx => hl x fun y => ?_⟩
    exact (alt_swap hf _ _).trans (by rw [show f y x = 0 from hx y, neg_zero])
  obtain ⟨c, hc⟩ := even_finrank_of_isAlt h2 h3 h4
  exact ⟨c, by have := Submodule.finrank_add_eq_of_isCompl hC; omega⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
  {f : LinearMap.BilinForm k V} (hinv : ∀ g v w, f (ρ g v) (ρ g w) = f v w)

include hT hinv in
/-- The weight spaces of `μ` and `ν` are orthogonal unless `ν = -μ`. -/
theorem form_wt_eq_zero {μ ν : CharLattice k I} (h : μ + ν ≠ 0) {v w : V} (hv : v ∈ wt I ρ μ) (hw : w ∈ wt I ρ ν) : f v w = 0 := by
  by_contra h0
  refine h (torusVal_injective hT.isTorus (MonoidHom.ext fun t => ?_))
  have h1 := hinv t.1 v w
  rw [hv t.1 (kills_torusPts t), hw t.1 (kills_torusPts t), map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul] at h1
  have h2 : torusVal (0 : CharLattice k I) t = 1 := by rw [torusVal_apply, ofAdd_zero, map_one]
  rw [h2, torusVal_add]
  have h3 : torusVal ν t * torusVal μ t = 1 := mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)
  rw [mul_comm]; exact h3

/-- The submodule `X^⊥`. -/
def orth (hinv : ∀ g v w, f (ρ g v) (ρ g w) = f v w) (X : Subrepresentation ρ) : Subrepresentation ρ :=
  ⟨f.orthogonal X.toSubmodule, fun g v hv x hx => by
    have h1 := hv (ρ g⁻¹ x) (X.apply_mem_toSubmodule g⁻¹ hx)
    have h2 := hinv g (ρ g⁻¹ x) v
    have h3 : ρ g (ρ g⁻¹ x) = x := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [h3] at h2
    exact h2.trans h1⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem mem_orth {X : Subrepresentation ρ} {v : V} : v ∈ (orth hinv X).toSubmodule ↔ ∀ x ∈ X.toSubmodule, f x v = 0 := Iff.rfl

theorem finrank_wt_neg [FiniteDimensional k V] {n : normaliserPoints k I} (hn : ActsAsNeg n) (X : Subrepresentation ρ) (μ : CharLattice k I) :
    mult (-μ) X = mult μ X := by
  have key : ∀ μ : CharLattice k I, mult μ X ≤ mult (-μ) X := fun μ => by
    refine LinearMap.finrank_le_finrank_of_injective (f := (ρ n.1).restrict fun v hv => ⟨X.apply_mem_toSubmodule _ hv.1, ?_⟩) fun x y h => ?_
    · rw [← hn μ]; exact rep_mem_wt_smul n hv.2
    · have h1 : ρ n.1⁻¹ (ρ n.1 x) = ρ n.1⁻¹ (ρ n.1 y) := congrArg (ρ n.1⁻¹) (congrArg Subtype.val h)
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h1
      exact Subtype.ext h1
  refine le_antisymm ?_ (key μ)
  have := key (-μ)
  rwa [neg_neg] at this

include hT hinv in
theorem form_wtProj [FiniteDimensional k V] (hρ : IsRational ρ) {μ : CharLattice k I} {π : V →ₗ[k] V} (h2 : ∀ v ∈ wt I ρ μ, π v = v)
    (h3 : ∀ ν ≠ μ, ∀ v ∈ wt I ρ ν, π v = 0) {w : V} (hw : w ∈ wt I ρ (-μ)) (v : V) : f w (π v) = f w v := by
  have h6 : v ∈ ⨆ ν, wt I ρ ν := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
  induction h6 using Submodule.iSup_induction' with
  | mem ν v hv =>
    by_cases hν : ν = μ
    · subst hν; rw [h2 v hv]
    · rw [h3 ν hν v hv, map_zero]
      exact (form_wt_eq_zero hT hinv (fun h => hν (neg_add_eq_zero.1 h).symm) hw hv).symm
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]

include hT hinv in
theorem form_wtProj' [FiniteDimensional k V] (hρ : IsRational ρ) {μ : CharLattice k I} {π : V →ₗ[k] V} (h2 : ∀ v ∈ wt I ρ (-μ), π v = v)
    (h3 : ∀ ν ≠ -μ, ∀ v ∈ wt I ρ ν, π v = 0) {v : V} (hv : v ∈ wt I ρ μ) (x : V) : f (π x) v = f x v := by
  have h6 : x ∈ ⨆ ν, wt I ρ ν := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
  induction h6 using Submodule.iSup_induction' with
  | mem ν x hx =>
    by_cases hν : ν = -μ
    · subst hν; rw [h2 x hx]
    · rw [h3 ν hν x hx, map_zero, LinearMap.zero_apply]
      exact (form_wt_eq_zero hT hinv (fun h => hν (eq_neg_of_add_eq_zero_left h)) hx hv).symm
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]

omit [IsAlgClosed k] in
theorem exists_form_eq [FiniteDimensional k V] (hnd : f.Nondegenerate) (l : Module.Dual k V) : ∃ v, ∀ w, f w v = l w := by
  have h5 : Function.Injective f.flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => hnd.2 v fun w => LinearMap.congr_fun hv w
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := k) (V := V)).symm).1 h5 l
  exact ⟨v, fun w => LinearMap.congr_fun hv w⟩

variable (hnd : f.Nondegenerate) (hrefl : f.IsRefl)
include hT hnd

theorem mult_orth_neg [FiniteDimensional k V] (hρ : IsRational ρ) (μ : CharLattice k I) (X : Subrepresentation ρ) :
    mult μ (orth hinv X) + mult (-μ) X = mult μ (⊤ : Subrepresentation ρ) := by
  obtain ⟨π, h1, h2, h3⟩ := exists_wtProj hT hρ μ
  obtain ⟨π', h1', h2', h3'⟩ := exists_wtProj hT hρ (-μ)
  set W : Submodule k V := X.toSubmodule ⊓ wt I ρ (-μ) with hW
  let φ : ↥(wt I ρ μ) →ₗ[k] Module.Dual k W := (LinearMap.lcomp k k W.subtype) ∘ₗ f.flip ∘ₗ Submodule.subtype _
  have hφ : ∀ v w, φ v w = f w v := fun _ _ => rfl
  have hsurj : Function.Surjective φ := fun l => by
    obtain ⟨l', hl'⟩ := l.exists_extend
    obtain ⟨v, hv⟩ := exists_form_eq hnd l'
    refine ⟨⟨π v, h1 v⟩, LinearMap.ext fun w => ?_⟩
    rw [hφ]
    exact (form_wtProj hT hinv hρ h2 h3 w.2.2 v).trans ((hv w).trans (LinearMap.congr_fun hl' w))
  have hker : (LinearMap.ker φ).map (Submodule.subtype _) = (orth hinv X).toSubmodule ⊓ wt I ρ μ := by
    ext v
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(mem_orth hinv).2 fun x hx => ?_, v.2⟩
      have h5 := LinearMap.congr_fun (LinearMap.mem_ker.1 hv) ⟨π' x, wtProj_mem hT hρ h2' h3' X hx, h1' x⟩
      exact (form_wtProj' hT hinv hρ h2' h3' v.2 x).symm.trans h5
    · rintro ⟨hv, hv'⟩
      exact ⟨⟨v, hv'⟩, LinearMap.mem_ker.2 (LinearMap.ext fun w => (mem_orth hinv).1 hv w w.2.1), rfl⟩
  have h5 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Subspace.dual_finrank_eq] at h5
  have h6 : Module.finrank k (LinearMap.ker φ) = mult μ (orth hinv X) := by
    rw [mult, ← hker]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _))
  have h7 : Module.finrank k W = mult (-μ) X := rfl
  have h8 : mult μ (⊤ : Subrepresentation ρ) = Module.finrank k (wt I ρ μ) := by
    have h9 : (⊤ : Subrepresentation ρ).toSubmodule ⊓ wt I ρ μ = wt I ρ μ := top_inf_eq _
    rw [mult, h9]
  rw [h6, h7, add_comm] at h5
  rw [h8]; exact h5

theorem mult_orth [FiniteDimensional k V] (hρ : IsRational ρ) {n : normaliserPoints k I} (hn : ActsAsNeg n) (μ : CharLattice k I) (X : Subrepresentation ρ) :
    mult μ (orth hinv X) + mult μ X = mult μ (⊤ : Subrepresentation ρ) := by
  have h7 : mult (-μ) X = mult μ X := finrank_wt_neg hn X μ
  rw [← h7]; exact mult_orth_neg hT hinv hnd hρ μ X

include hrefl

theorem duality_orth [FiniteDimensional k V] (hρ : IsRational ρ) {n : normaliserPoints k I} (hn : ActsAsNeg n) :
    Duality (orth hinv) (mult (I := I) (ρ := ρ)) (fun X => Module.finrank k X.toSubmodule) where
  invol X := Subrepresentation.toSubmodule_injective (LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl _)
  anti X Y h := LinearMap.BilinForm.orthogonal_le h
  add := mult_sup_add_mult_inf hT hρ
  dual := mult_orth hT hinv hnd hρ hn
  d_add := finrank_sup_add_finrank_inf
  d_dual X := by
    have h1 := LinearMap.BilinForm.finrank_orthogonal hnd X.toSubmodule
    have h2 := Submodule.finrank_le X.toSubmodule
    have h3 : Module.finrank k (⊤ : Subrepresentation ρ).toSubmodule = Module.finrank k V := finrank_top k V
    change Module.finrank k (f.orthogonal X.toSubmodule) + _ = _
    omega
  d_lt := finrank_strictMono

-- Keep the original field and coordinate algebra assumptions for existing callers.
omit hT hnd hrefl in
theorem top_inf_orth {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
    {f : LinearMap.BilinForm k V} (hinv : ∀ g v w, f (ρ g v) (ρ g w) = f v w)
    (hnd : f.Nondegenerate) :
    (⊤ : Subrepresentation ρ) ⊓ orth hinv ⊤ = ⊥ := by
  refine le_antisymm (fun v hv => ?_) bot_le
  exact (Submodule.mem_bot k).2 (hnd.2 v fun w => (mem_orth hinv).1 hv.2 w trivial)

include hred hinv

/-- If every nonsemisimple subquotient of `V` has dimension at least `b`, and `V` is not semisimple and has a form, then `dim V > b`. -/
theorem lt_finrank_of_form [FiniteDimensional k V] (hρ : IsRational ρ) {n : normaliserPoints k I} (hn : ActsAsNeg n) {b : ℕ}
    (hb : ∀ X Y : Subrepresentation ρ, X ≤ Y → ¬ (subquotRep X Y).IsSemisimpleRepresentation → b ≤ Module.finrank k (Subquot X Y))
    (hss : ¬ ρ.IsSemisimpleRepresentation) : b < Module.finrank k V := by
  have h1 := (duality_orth hT hinv hnd hrefl hρ hn).lt_of_not_compl
    (fun X Y Z h1 h2 h3 => compl_of_mult hred hT hρ h1 h2 h3) (b := b) (fun X Y hXY hc => by
      have := hb X Y hXY fun h => hc (compl_of_isSemisimple h)
      have := finrank_subquot hXY
      omega) (top_inf_orth hinv hnd) fun h => hss (isSemisimple_of_compl h)
  have h3 : Module.finrank k (⊤ : Subrepresentation ρ).toSubmodule = Module.finrank k V := finrank_top k V
  simp only [h3] at h1
  omega

omit hnd hrefl in
/-- An alternating form does not induce a nondegenerate form on a simple subquotient, if `n ^ 2` acts trivially. -/
theorem inf_orth_ne_of_isAlt [FiniteDimensional k V] (h2 : (2 : k) ≠ 0) (halt : f.IsAlt) (hρ : IsRational ρ) {n : normaliserPoints k I} (hn : ActsAsNeg n)
    (hz : ∀ v, ρ (n.1 * n.1) v = v) {X Y : Subrepresentation ρ} (hXY : X ⋖ Y) : Y ⊓ orth hinv Y ≠ X := fun hX => by
  obtain ⟨μ, hμ⟩ := exists_mult_eq_add_one hred hT hρ hXY
  let W := Y.toSubmodule ⊓ wt I ρ μ
  let g : LinearMap.BilinForm k W := LinearMap.BilinForm.restrict (f.compl₂ (ρ n.1) : LinearMap.BilinForm k V) W
  have hg : ∀ v w : W, g v w = f v (ρ n.1 w) := fun _ _ => rfl
  have hzz : ∀ v, ρ n.1 (ρ n.1 v) = v := fun v => by rw [← mul_apply_eq_comp, ← map_mul, hz]
  have hgalt : g.IsAlt := fun v => by
    have h3 := hinv n.1 v (ρ n.1 v)
    rw [hzz, alt_swap halt] at h3
    rw [hg]
    exact (mul_eq_zero.1 (by linear_combination -h3 : (2 : k) * _ = 0)).resolve_left h2
  obtain ⟨c, hc⟩ := even_finrank_sub_ker_of_isAlt h2 hgalt
  have hker : (LinearMap.ker g).map W.subtype = X.toSubmodule ⊓ wt I ρ μ := by
    ext v
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, v.2.2⟩
      rw [← hX]
      refine ⟨v.2.1, (mem_orth hinv).2 fun x hx => ?_⟩
      obtain ⟨π', h1', h2', h3'⟩ := exists_wtProj hT hρ (-μ)
      have h4 : π' x ∈ Y.toSubmodule := wtProj_mem hT hρ h2' h3' Y hx
      have h5 : ρ n.1 (π' x) ∈ W := ⟨Y.apply_mem_toSubmodule _ h4, by
        have := rep_mem_wt_smul n (h1' x); rwa [hn, neg_neg] at this⟩
      have h6 : f v (π' x) = 0 := by
        have := LinearMap.congr_fun (LinearMap.mem_ker.1 hv) ⟨_, h5⟩
        rw [hg] at this
        change f v (ρ n.1 (ρ n.1 (π' x))) = 0 at this
        rwa [hzz] at this
      have h7 : f v x = f v (π' x) := by
        rw [alt_swap halt, alt_swap halt v]
        exact congrArg _ (form_wtProj' hT hinv hρ h2' h3' v.2.2 x).symm
      rw [alt_swap halt]
      change -(f v x) = 0
      rw [h7, h6, neg_zero]
    · rintro ⟨hv, hv'⟩
      rw [← hX] at hv
      refine ⟨⟨v, hv.1, hv'⟩, LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_), rfl⟩
      rw [hg]
      have h4 := (mem_orth hinv).1 hv.2 (ρ n.1 w) (Y.apply_mem_toSubmodule _ w.2.1)
      change f v (ρ n.1 w) = 0
      rw [alt_swap halt, h4, neg_zero]
  have h6 : Module.finrank k (LinearMap.ker g) = mult μ X := by
    rw [mult, ← hker]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _))
  have h7 : Module.finrank k W = mult μ Y := rfl
  omega

omit hrefl in
/-- If every nonsemisimple subquotient of `V` has dimension at least `b`, the form is alternating and `n ^ 2` acts trivially, then `dim V ≥ 2 b` unless
`V` is semisimple. -/
theorem two_mul_le_finrank_of_isAlt [FiniteDimensional k V] (h2 : (2 : k) ≠ 0) (halt : f.IsAlt) (hρ : IsRational ρ) {n : normaliserPoints k I}
    (hn : ActsAsNeg n) (hz : ∀ v, ρ (n.1 * n.1) v = v) {b : ℕ}
    (hb : ∀ X Y : Subrepresentation ρ, X ≤ Y → ¬ (subquotRep X Y).IsSemisimpleRepresentation → b ≤ Module.finrank k (Subquot X Y))
    (hss : ¬ ρ.IsSemisimpleRepresentation) : 2 * b ≤ Module.finrank k V := by
  have h1 := (duality_orth hT hinv hnd halt.isRefl hρ hn).two_mul_le
    (fun X Y Z h1 h2 h3 => compl_of_mult hred hT hρ h1 h2 h3)
    (fun X Y hXY => inf_orth_ne_of_isAlt hred hT hinv h2 halt hρ hn hz hXY) (b := b) (fun X Y hXY hc => by
      have := hb X Y hXY fun h => hc (compl_of_isSemisimple h)
      have := finrank_subquot hXY
      omega) _ le_rfl (top_inf_orth hinv hnd) fun h => hss (isSemisimple_of_compl h)
  have h3 : Module.finrank k (⊤ : Subrepresentation ρ).toSubmodule = Module.finrank k V := finrank_top k V
  simp only [h3] at h1
  omega

end GroupScheme
end AlgebraicGeometry
