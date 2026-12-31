/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.TotallySplit
import ReductiveReps.Existence.ChevalleyAlgebra
import ReductiveReps.Existence.DiagonalTorus
import AlgGroups.Structure.MatrixGroup.RootDatumOfModel

/-!
# The automorphism group of the Chevalley algebra of an even unimodular root lattice

Let `F` be a `UnimodularForm r`, `k` an algebraically closed field of any characteristic, and `G` the identity component of the group of
automorphisms of the algebra `F.br k`, a closed subgroup of `GL(V)` with `V = k^(r + |Φ|)`.

* `isMaxTorusIdeal_autG`: the diagonal torus `T` with character group `ℤ^r` is a maximal torus of `G`; it is its own centraliser in the automorphism group.
* `isReductive_autG`: `G` is reductive, because `V` is irreducible.
* `mem_rootSet_autG_iff`: the roots of `(G, T)` are the roots of `F`. The elements of `Lie(G)` are derivations, and a derivation of weight `μ ≠ 0` is zero
  if `μ` is not a root.
* `isSimplyConnectedOfType_autG`: if the matrix of `F` is the Cartan matrix of type `t`, then `G` is simply connected of type `t`.
-/

open Polynomial CategoryTheory AlgebraicGeometry WithConv
open scoped Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

open UnimodularForm

variable {r : ℕ} (F : UnimodularForm r) (k : Type u) [Field k]

/-- The weights of the diagonal torus. -/
def autWt : F.Ix → Fin r → ℤ := Sum.elim (fun _ => 0) Subtype.val

/-- The automorphism group of the product `F.br k`. -/
noncomputable def autG : Subgroup (Matrix.GeneralLinearGroup F.Ix k) where
  carrier := {g | ∀ u v, (g : Matrix F.Ix F.Ix k) *ᵥ F.br k u v = F.br k ((g : Matrix F.Ix F.Ix k) *ᵥ u) ((g : Matrix F.Ix F.Ix k) *ᵥ v)}
  one_mem' u v := by simp
  mul_mem' {g h} hg hh u v := by
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec]; rw [hh u v, hg]
  inv_mem' {g} hg u v := by
    have h : ∀ w : F.Ix → k, (g : Matrix F.Ix F.Ix k) *ᵥ ((g⁻¹ : Matrix.GeneralLinearGroup F.Ix k) : Matrix F.Ix F.Ix k) *ᵥ w = w := fun w => by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    have h' : ∀ w : F.Ix → k, ((g⁻¹ : Matrix.GeneralLinearGroup F.Ix k) : Matrix F.Ix F.Ix k) *ᵥ (g : Matrix F.Ix F.Ix k) *ᵥ w = w := fun w => by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    have h1 := hg ((g⁻¹ : Matrix.GeneralLinearGroup F.Ix k).1 *ᵥ u) ((g⁻¹ : Matrix.GeneralLinearGroup F.Ix k).1 *ᵥ v)
    rw [h, h] at h1
    rw [← h1, h']

variable {F k}

lemma mem_autG {g : Matrix.GeneralLinearGroup F.Ix k} : g ∈ autG F k ↔
    ∀ u v, (g : Matrix F.Ix F.Ix k) *ᵥ F.br k u v = F.br k ((g : Matrix F.Ix F.Ix k) *ᵥ u) ((g : Matrix F.Ix F.Ix k) *ᵥ v) := Iff.rfl

/-- The product respects the weights. -/
lemma sc_weight (i j l : F.Ix) (h : F.sc i j l ≠ 0) : autWt F l = autWt F i + autWt F j := by
  rcases i with i | a <;> rcases j with j | b
  · exact absurd rfl h
  · rcases l with l | c
    · simp [sc, Ev] at h
    · simp only [sc, Ev, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, mul_ite, mul_one, mul_zero, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      simp [autWt, h.1]
  · rcases l with l | c
    · simp [sc, Ev] at h
    · simp only [sc, Ev, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, mul_ite, mul_one, mul_zero, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      simp [autWt, h.1]
  · by_cases h0 : a.1 + b.1 = 0
    · rw [sc, ite_eq_left h0] at h
      rcases l with l | c
      · simp [autWt, h0]
      · simp [Hv] at h
    · rw [sc, ite_eq_right h0] at h
      rcases l with l | c
      · simp [Ev] at h
      · simp only [Ev, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, mul_ite, mul_one, mul_zero, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
        simp [autWt, h.1]

lemma wtDiag_mem_autG (χ : Multiplicative (Fin r → ℤ) →* kˣ) : wtDiag (autWt F) χ ∈ autG F k := by
  intro u v
  rw [wtDiag_mulVec, wtDiag_mulVec, wtDiag_mulVec]
  funext l
  rw [br_apply, br_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : F.sc i j l = 0
  · simp [h]
  · rw [sc_weight i j l h, ofAdd_add, map_mul, Units.val_mul]; ring

/-! ### The root elements -/

section Curve

variable {R : Type*} [CommRing R]

/-- The matrix entries of `x_a(t)`. -/
lemma xMap_entry (a : F.Root) (t : R) (l j : F.Ix) : LinearMap.toMatrix' (F.xMap R a t) l j =
    (if l = j then 1 else 0) + t * (F.sc (.inr a) j l : R) + t ^ 2 * (if j = .inr ⟨-a.1, a.2.neg⟩ then (F.Ev ℤ a.1 l : R) else 0) := by
  rw [LinearMap.toMatrix'_apply, xMap_apply, Ev_eq a, br_single]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, adTwo_apply]
  congr 2
  rw [← cast_Ev]
  by_cases h : j = .inr ⟨-a.1, a.2.neg⟩
  · simp [h]
  · simp [h, Ne.symm h]

end Curve

/-- The root elements as invertible matrices. -/
noncomputable def chevGL (a : F.Root) (t : k) : Matrix.GeneralLinearGroup F.Ix k where
  val := LinearMap.toMatrix' (F.xMap k a t)
  inv := LinearMap.toMatrix' (F.xMap k a (-t))
  val_inv := by
    rw [← LinearMap.toMatrix'_comp, show (F.xMap k a t).comp (F.xMap k a (-t)) = LinearMap.id from LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, xMap_comp, add_neg_cancel, xMap_zero], LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp, show (F.xMap k a (-t)).comp (F.xMap k a t) = LinearMap.id from LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, xMap_comp, neg_add_cancel, xMap_zero], LinearMap.toMatrix'_id]

lemma chevGL_mulVec (a : F.Root) (t : k) (v : F.Ix → k) : (chevGL a t : Matrix F.Ix F.Ix k) *ᵥ v = F.xMap k a t v := LinearMap.toMatrix'_mulVec _ _

lemma chevGL_mem_autG (a : F.Root) (t : k) : chevGL a t ∈ autG F k := fun u v => by
  rw [chevGL_mulVec, chevGL_mulVec, chevGL_mulVec, xMap_br]

/-- The curve `t ↦ x_a(t)`. -/
noncomputable def chevCurve (k : Type u) [Field k] (a : F.Root) : Matrix F.Ix F.Ix k[X] := LinearMap.toMatrix' (F.xMap k[X] a X)

lemma chevCurve_eval (a : F.Root) (t : k) : (chevCurve k a).map (Polynomial.eval t) = LinearMap.toMatrix' (F.xMap k a t) := by
  ext l j
  rw [Matrix.map_apply, chevCurve, xMap_entry, xMap_entry]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_intCast, apply_ite (Polynomial.eval t),
    Polynomial.eval_one, Polynomial.eval_zero]

lemma isCurveIn_chevCurve (a : F.Root) : IsCurveIn (autG F k) (chevCurve k a) where
  at_zero := by rw [chevCurve_eval, xMap_zero, LinearMap.toMatrix'_id]
  mem t := ⟨chevGL a t, chevGL_mem_autG a t, (chevCurve_eval a t).symm⟩

lemma chevCurve_derivative (a : F.Root) (l j : F.Ix) : Polynomial.eval 0 (Polynomial.derivative (chevCurve k a l j)) = (F.sc (.inr a) j l : k) := by
  have h : chevCurve k a l j = C (if l = j then (1 : k) else 0) + X * C (F.sc (.inr a) j l : k) +
      X ^ 2 * C (if j = .inr ⟨-a.1, a.2.neg⟩ then (F.Ev ℤ a.1 l : k) else 0) := by
    rw [chevCurve, xMap_entry]
    simp only [apply_ite (C : k → k[X]), map_one, map_zero, map_intCast]
  rw [h, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C]
  simp

variable [IsAlgClosed k]

variable (F k) in
/-- The ideal of the identity component of the automorphism group. -/
noncomputable def autIdeal : Ideal (GLHopf k F.Ix) := matrixIdentityIdeal k F.Ix (autG F k)

noncomputable instance : (autIdeal F k).IsHopfIdeal k := isHopfIdeal_matrixIdentityIdeal _ _ _

lemma autIdeal_le : autIdeal F k ≤ wtTorusIdeal.{u} k (autWt F) := matrixIdentityIdeal_le_wtTorusIdeal _ _ wtDiag_mem_autG

lemma kills_chevGL (a : F.Root) (t : k) : KillsIdeal k (GLHopf k F.Ix) (autIdeal F k) (GLHopf.glPoint (chevGL a t)) := by
  intro f hf
  have hc := isCurveIn_chevCurve (k := k) a
  have h0 := curveMap_eq_zero_of_mem_matrixIdentityIdeal hc hf
  have h1 := eval_curveMap (hu := hc.isUnit_det) t (chevGL a t) (chevCurve_eval a t).symm f
  rw [h0, Polynomial.eval_zero] at h1
  exact h1.symm

/-! ### The equations -/

/-- The equations of the automorphism group. -/
noncomputable def autEq (F : UnimodularForm r) (k : Type u) [Field k] (i j l : F.Ix) : MvPolynomial (F.Ix × F.Ix) k :=
  ∑ m, MvPolynomial.X (l, m) * MvPolynomial.C (F.sc i j m : k) -
    ∑ p, ∑ q, MvPolynomial.X (p, i) * MvPolynomial.X (q, j) * MvPolynomial.C (F.sc p q l : k)

omit [IsAlgClosed k] in
lemma eval_autEq (M : Matrix F.Ix F.Ix k) (i j l : F.Ix) : MvPolynomial.eval (fun q : F.Ix × F.Ix => M q.1 q.2) (autEq F k i j l) =
    (M *ᵥ F.br k (Pi.single i 1) (Pi.single j 1)) l - F.br k (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1) l := by
  simp only [autEq, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [br_single, br_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  rfl

omit [IsAlgClosed k] in
lemma mem_autG_of_basis {g : Matrix.GeneralLinearGroup F.Ix k} (h : ∀ i j l, MvPolynomial.eval (fun q : F.Ix × F.Ix => (g : Matrix F.Ix F.Ix k) q.1 q.2)
    (autEq F k i j l) = 0) : g ∈ autG F k := by
  intro u v
  let G := Matrix.toLin' (g : Matrix F.Ix F.Ix k)
  let P : (F.Ix → k) →ₗ[k] (F.Ix → k) →ₗ[k] (F.Ix → k) := (F.br k).compr₂ G
  let Q : (F.Ix → k) →ₗ[k] (F.Ix → k) →ₗ[k] (F.Ix → k) := (F.br k).compl₁₂ G G
  suffices h : P = Q from LinearMap.congr_fun (LinearMap.congr_fun h u) v
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
  funext l
  have h1 := h i j l
  rw [eval_autEq, sub_eq_zero] at h1
  exact h1

lemma mem_autG_of_kills {g : Matrix.GeneralLinearGroup F.Ix k} (hg : KillsIdeal k (GLHopf k F.Ix) (autIdeal F k) (GLHopf.glPoint g)) : g ∈ autG F k := by
  refine mem_autG_of_basis fun i j l => ?_
  have key : ∀ g' : Matrix.GeneralLinearGroup F.Ix k, (GLHopf.glPoint g').ofConv (matToGL k F.Ix (autEq F k i j l)) =
      MvPolynomial.eval (fun q : F.Ix × F.Ix => (g' : Matrix F.Ix F.Ix k) q.1 q.2) (autEq F k i j l) := fun g' => by
    have h1 : ((GLHopf.glPoint g').ofConv).comp (matToGL k F.Ix) = MvPolynomial.aeval (fun q : F.Ix × F.Ix => (g' : Matrix F.Ix F.Ix k) q.1 q.2) := by
      apply MvPolynomial.algHom_ext
      intro q
      rw [MvPolynomial.aeval_X]
      have h2 := pointsEquiv_apply_entry (k := k) (GLHopf.glPoint g') q.1 q.2
      rw [GLHopf.pointsEquiv_glPoint] at h2
      exact h2.symm
    exact congrArg (fun f => f (autEq F k i j l)) h1
  rw [← key]
  refine hg _ (matrixGroupIdeal_le_matrixIdentityIdeal _ _ _ ?_)
  rw [matrixGroupIdeal, mem_vanishingIdeal_iff]
  rintro _ ⟨g', hg', rfl⟩
  change (GLHopf.glPoint g').ofConv _ = 0
  rw [key, eval_autEq, hg', sub_self]

/-- The derivative at `1` in the direction `M`. -/
noncomputable def autTanD (M : Matrix F.Ix F.Ix k) : MvPolynomial (F.Ix × F.Ix) k →ₗ[k] k where
  toFun P := ∑ q : F.Ix × F.Ix, MvPolynomial.eval (fun p : F.Ix × F.Ix => (1 : Matrix F.Ix F.Ix k) p.1 p.2) (MvPolynomial.pderiv q P) * M q.1 q.2
  map_add' P Q := by simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c P := by simp only [Derivation.map_smul, MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

omit [IsAlgClosed k] in
lemma autTanD_mul (M : Matrix F.Ix F.Ix k) (P Q) : autTanD M (P * Q) =
    MvPolynomial.eval (fun p : F.Ix × F.Ix => (1 : Matrix F.Ix F.Ix k) p.1 p.2) P * autTanD M Q +
      MvPolynomial.eval (fun p : F.Ix × F.Ix => (1 : Matrix F.Ix F.Ix k) p.1 p.2) Q * autTanD M P := by
  change ∑ q : F.Ix × F.Ix, _ = _ * ∑ q : F.Ix × F.Ix, _ + _ * ∑ q : F.Ix × F.Ix, _
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

omit [IsAlgClosed k] in
lemma autTanD_C (M : Matrix F.Ix F.Ix k) (c : k) : autTanD M (MvPolynomial.C c) = 0 := by
  change ∑ q : F.Ix × F.Ix, _ = _
  simp

omit [IsAlgClosed k] in
lemma autTanD_X (M : Matrix F.Ix F.Ix k) (a b : F.Ix) : autTanD M (MvPolynomial.X (a, b)) = M a b := by
  change ∑ q : F.Ix × F.Ix, _ = _
  rw [Finset.sum_eq_single (a, b) (fun q _ hq => by rw [MvPolynomial.pderiv_X_of_ne hq.symm]; simp) (by simp)]
  simp

/-- The elements of the Lie algebra are derivations. -/
lemma lie_autG {M : Matrix F.Ix F.Ix k} (hM : InLieOf (autIdeal F k) M) (i j l : F.Ix) :
    ∑ m, M l m * (F.sc i j m : k) = ∑ p, M p i * (F.sc p j l : k) + ∑ q, M q j * (F.sc i q l : k) := by
  have key := lie_upper_bound (autG F k) (autEq F k i j l) (fun g hg => by rw [eval_autEq, hg, sub_self]) (PointDerivation.glOfMatrix M)
    fun x hx => hM x (matrixGroupIdeal_le_matrixIdentityIdeal _ _ _ hx)
  rw [PointDerivation.glToMatrix_glOfMatrix] at key
  change autTanD M (autEq F k i j l) = 0 at key
  simp only [autEq, map_sub, map_sum, autTanD_mul, autTanD_C, autTanD_X, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_zero, zero_add, map_mul, Matrix.one_apply]
    at key
  rw [sub_eq_zero] at key
  refine Eq.trans (Finset.sum_congr rfl fun m _ => mul_comm _ _) (key.trans ?_)
  simp only [mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-! ### The maximal torus -/

lemma closure_autWt : AddSubgroup.closure (Set.range (autWt F)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← ClassicalRoots.sum_smul_eps v]
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
  exact AddSubgroup.subset_closure ⟨(Sum.inr ⟨Pi.single i 1, isRoot_single i⟩ : F.Ix), rfl⟩

omit [IsAlgClosed k] in
lemma cast_eps_ne (x y) : (F.eps x y : k) ≠ 0 := fun h => by
  have h1 := congrArg (Int.cast : ℤ → k) (eps_mul_self (F := F) x y)
  rw [Int.cast_mul, h, zero_mul, Int.cast_one] at h1
  exact zero_ne_one h1

omit [IsAlgClosed k] in
/-- The reduction of the form `B` is non-degenerate. -/
lemma eq_zero_of_C {h : Fin r → k} (hh : ∀ j, ∑ i, h i * (F.B (Pi.single i 1) (Pi.single j 1) : k) = 0) : h = 0 := by
  have h1 : h ᵥ* F.C.map (Int.cast : ℤ → k) = 0 := by
    funext j
    simpa [Matrix.vecMul, dotProduct, B_single] using hh j
  have h2 : F.C.map (Int.cast : ℤ → k) * F.D.map (Int.cast : ℤ → k) = 1 := by
    have := congrArg (fun M : Matrix (Fin r) (Fin r) ℤ => M.map (Int.cast : ℤ → k)) (show F.C * F.D = 1 from F.mul_inv)
    simpa [Matrix.map_mul_intCast, Matrix.map_one] using this
  have h3 := congrArg (fun x => x ᵥ* F.D.map (Int.cast : ℤ → k)) h1
  simpa [Matrix.vecMul_vecMul, h2] using h3

omit [IsAlgClosed k] in
/-- An automorphism `g` which is scalar on the root vectors is the identity on the vectors `H x`. -/
lemma autG_H {g : Matrix.GeneralLinearGroup F.Ix k} (hg : g ∈ autG F k)
    (hE : ∀ l (b : F.Root), l ≠ .inr b → (g : Matrix F.Ix F.Ix k) l (.inr b) = 0) (hH : ∀ (b : F.Root) i, (g : Matrix F.Ix F.Ix k) (.inr b) (.inl i) = 0)
    (l i : Fin r) : (g : Matrix F.Ix F.Ix k) (.inl l) (.inl i) = if l = i then 1 else 0 := by
  have hne : ∀ b : F.Root, (g : Matrix F.Ix F.Ix k) (.inr b) (.inr b) ≠ 0 := fun b h => by
    have h1 : (g : Matrix F.Ix F.Ix k).det = 0 := Matrix.det_eq_zero_of_column_eq_zero (.inr b) fun l => by
      by_cases hl : l = .inr b
      · rw [hl, h]
      · exact hE l b hl
    exact (Matrix.isUnit_det_of_invertible (g : Matrix F.Ix F.Ix k)).ne_zero h1
  have h1 : (fun l => (g : Matrix F.Ix F.Ix k) (.inl l) (.inl i) - if l = i then 1 else 0) = 0 := by
    refine eq_zero_of_C (F := F) fun j => ?_
    let b : F.Root := ⟨Pi.single j 1, isRoot_single j⟩
    have h2 := congrFun (hg (Pi.single (.inl i) 1) (Pi.single (.inr b) 1)) (.inr b)
    rw [br_single, br_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h2
    have h3 : ((g : Matrix F.Ix F.Ix k) *ᵥ fun l => (F.sc (.inl i) (.inr b) l : k)) (.inr b) =
        (g : Matrix F.Ix F.Ix k) (.inr b) (.inr b) * (F.B (Pi.single i 1) b.1 : k) := by
      refine (Finset.sum_eq_single (.inr b) (fun m _ hm => ?_) (by simp)).trans ?_
      · rcases m with m | c
        · simp [sc, Ev]
        · have : c.1 ≠ b.1 := fun h => hm (by rw [Subtype.ext h])
          simp [sc, Ev, this]
      · simp [sc, Ev]
    rw [h3, Fintype.sum_sum_type] at h2
    have h4 : ∀ (l : F.Ix), ∑ q, (g : Matrix F.Ix F.Ix k).col (.inl i) l * (g : Matrix F.Ix F.Ix k).col (.inr b) q * (F.sc l q (.inr b) : k) =
        (g : Matrix F.Ix F.Ix k) l (.inl i) * (g : Matrix F.Ix F.Ix k) (.inr b) (.inr b) * (F.sc l (.inr b) (.inr b) : k) := fun l => by
      rw [Finset.sum_eq_single (Sum.inr b : F.Ix)]
      · rfl
      · intro q _ hq
        rw [Matrix.col_apply, Matrix.col_apply, hE q b hq, mul_zero, zero_mul]
      · simp
    simp only [h4, hH, zero_mul, Finset.sum_const_zero, add_zero] at h2
    refine mul_left_cancel₀ (hne b) ?_
    rw [mul_zero, Finset.mul_sum]
    have h5 : ∀ l : Fin r, (F.sc (.inl l) (.inr b) (.inr b) : k) = (F.B (Pi.single l 1) b.1 : k) := fun l => by simp [sc, Ev]
    simp only [h5] at h2
    have h6 : ∑ x : Fin r, (g : Matrix F.Ix F.Ix k) (.inr b) (.inr b) * ((if x = i then (1 : k) else 0) * (F.B (Pi.single x 1) b.1 : k)) =
        (g : Matrix F.Ix F.Ix k) (.inr b) (.inr b) * (F.B (Pi.single i 1) b.1 : k) := by simp
    calc _ = (∑ x : Fin r, (g : Matrix F.Ix F.Ix k) (.inl x) (.inl i) * (g : Matrix F.Ix F.Ix k) (.inr b) (.inr b) * (F.B (Pi.single x 1) b.1 : k)) -
          ∑ x : Fin r, (g : Matrix F.Ix F.Ix k) (.inr b) (.inr b) * ((if x = i then (1 : k) else 0) * (F.B (Pi.single x 1) b.1 : k)) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [h6, ← h2, sub_self]
  exact sub_eq_zero.1 (congrFun h1 l)

/-- The centraliser of the diagonal torus in the automorphism group is diagonal. -/
lemma autG_commute_diagonal {g : Matrix.GeneralLinearGroup F.Ix k} (hg : g ∈ autG F k)
    (hcomm : ∀ t : Matrix.GeneralLinearGroup F.Ix k, KillsIdeal k (GLHopf k F.Ix) (wtTorusIdeal.{u} k (autWt F)) (GLHopf.glPoint t) → t * g = g * t) :
    ∀ i j, i ≠ j → (g : Matrix F.Ix F.Ix k) i j = 0 := by
  have h : ∀ i j, autWt F i ≠ autWt F j → (g : Matrix F.Ix F.Ix k) i j = 0 := fun i j hij => by
    obtain ⟨χ, hχ⟩ := exists_char_ne (k := k) hij
    have h1 := congrArg (fun M : Matrix.GeneralLinearGroup F.Ix k => (M : Matrix F.Ix F.Ix k) i j) (hcomm _ (kills_wtDiag (autWt F) χ))
    simp only [Units.val_mul, coe_wtDiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    have h2 : ((χ (.ofAdd (autWt F i)) : k) - χ (.ofAdd (autWt F j))) * (g : Matrix F.Ix F.Ix k) i j = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 fun h => hχ (Units.ext h))
  have hE : ∀ l (b : F.Root), l ≠ .inr b → (g : Matrix F.Ix F.Ix k) l (.inr b) = 0 := fun l b hl => h _ _ (by
    rcases l with l | c
    · exact b.2.ne_zero.symm
    · exact fun h1 => hl (congrArg Sum.inr (Subtype.ext h1)))
  have hH : ∀ (b : F.Root) i, (g : Matrix F.Ix F.Ix k) (.inr b) (.inl i) = 0 := fun b i => h _ _ b.2.ne_zero
  intro i j hij
  rcases j with j | b
  · rcases i with i | c
    · rw [autG_H hg hE hH, ite_eq_right fun h => hij (congrArg _ h)]
    · exact hH c j
  · exact hE i b hij

omit [IsAlgClosed k] in
/-- A diagonal automorphism lies in the torus. -/
lemma autG_diagonal {g : Matrix.GeneralLinearGroup F.Ix k} (hg : g ∈ autG F k) (hd : ∀ i j, i ≠ j → (g : Matrix F.Ix F.Ix k) i j = 0) :
    KillsIdeal k (GLHopf k F.Ix) (wtTorusIdeal.{u} k (autWt F)) (GLHopf.glPoint g) := by
  let c : F.Ix → k := fun i => (g : Matrix F.Ix F.Ix k) i i
  have hgd : (g : Matrix F.Ix F.Ix k) = Matrix.diagonal c := by
    ext i j
    by_cases h : i = j
    · subst h; simp [c]
    · rw [Matrix.diagonal_apply_ne _ h, hd i j h]
  have hc : ∀ i, c i ≠ 0 := fun i h => by
    have h1 : (g : Matrix F.Ix F.Ix k).det = 0 := by rw [hgd, Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) h
    exact (Matrix.isUnit_det_of_invertible (g : Matrix F.Ix F.Ix k)).ne_zero h1
  have hcH : ∀ i, c (.inl i) = 1 := fun i => by
    have := autG_H hg (fun l b hl => hd _ _ hl) (fun b i => hd _ _ (by simp)) i i
    simpa using this
  -- the relations between the diagonal entries
  have hrel : ∀ i j l, F.sc i j l ≠ 0 → (F.sc i j l : k) ≠ 0 → c l = c i * c j := fun i j l _ h => by
    have h1 := congrFun (hg (Pi.single i 1) (Pi.single j 1)) l
    rw [br_single, hgd, Matrix.mulVec_diagonal, Matrix.diagonal_mulVec_single, Matrix.diagonal_mulVec_single, mul_one, mul_one,
      show (Pi.single i (c i) : F.Ix → k) = c i • Pi.single i 1 by rw [← Pi.single_smul]; simp,
      show (Pi.single j (c j) : F.Ix → k) = c j • Pi.single j 1 by rw [← Pi.single_smul]; simp, map_smul, map_smul, LinearMap.smul_apply, br_single] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact mul_right_cancel₀ h (by linear_combination h1)
  have hadd : ∀ a b : F.Root, ∀ h : F.B a.1 b.1 = -1, c (.inr ⟨a.1 + b.1, (isRoot_add_iff a.2 b.2).2 h⟩) = c (.inr a) * c (.inr b) := fun a b h => by
    have h0 : a.1 + b.1 ≠ 0 := ((isRoot_add_iff a.2 b.2).2 h).ne_zero
    have h1 : F.sc (.inr a) (.inr b) (.inr ⟨a.1 + b.1, (isRoot_add_iff a.2 b.2).2 h⟩) = F.eps a.1 b.1 := by simp [sc, h0, Ev]
    refine hrel _ _ _ ?_ (by rw [h1]; exact cast_eps_ne _ _)
    rw [h1]; exact fun h2 => cast_eps_ne (F := F) (k := k) a.1 b.1 (by rw [h2, Int.cast_zero])
  have hneg : ∀ a : F.Root, c (.inr a) * c (.inr ⟨-a.1, a.2.neg⟩) = 1 := fun a => by
    obtain ⟨i, hi⟩ : ∃ i, (a.1 i : k) ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : ∀ j, (F.B (Pi.single j 1) a.1 : k) = 0 := fun j => by
        rw [B_single, Matrix.mulVec, dotProduct, Int.cast_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [Int.cast_mul, h i, mul_zero]
      obtain ⟨y, hy, hay⟩ := exists_B_eq_neg_one a.2
      have h2 : (F.B y a.1 : k) = 0 := by
        rw [B_eq_sum, Int.cast_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [Int.cast_mul, h1 i, mul_zero]
      rw [B_comm, hay] at h2
      simp at h2
    have h1 : F.sc (.inr a) (.inr ⟨-a.1, a.2.neg⟩) (.inl i) = -a.1 i := by simp [sc, Hv]
    have h2 := hrel (.inr a) (.inr ⟨-a.1, a.2.neg⟩) (.inl i) (by rw [h1]; exact fun h => hi (by rw [neg_eq_zero.1 h, Int.cast_zero]))
      (by rw [h1, Int.cast_neg]; exact neg_ne_zero.2 hi)
    rw [← h2, hcH]
  -- the character with the same values on the simple roots
  let u : Fin r → kˣ := fun i => Units.mk0 (c (.inr ⟨Pi.single i 1, isRoot_single i⟩)) (hc _)
  let χ : Multiplicative (Fin r → ℤ) →* kˣ :=
    { toFun := fun v => ∏ i, u i ^ v.toAdd i
      map_one' := by simp
      map_mul' := fun v w => by simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  have hχs : ∀ i, χ (.ofAdd (Pi.single i 1)) = u i := fun i => by
    change ∏ j, u j ^ (Pi.single i 1 : Fin r → ℤ) j = u i
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp), Pi.single_eq_same, zpow_one]
  have hpos : ∀ a (ha : F.IsRoot a), (∀ i, 0 ≤ a i) → c (.inr ⟨a, ha⟩) = χ (.ofAdd a) := fun a ha hp => by
    refine root_induction (P := fun a => ∀ ha : F.IsRoot a, c (.inr ⟨a, ha⟩) = χ (.ofAdd a)) (fun i _ => ?_) (fun a ha ih i hi _ => ?_) ha hp ha
    · rw [hχs]; rfl
    · rw [ofAdd_add, map_mul, Units.val_mul, ← ih ha, hχs]
      exact hadd ⟨a, ha⟩ ⟨_, isRoot_single i⟩ hi
  refine kills_of_diagonal (autWt F) g χ (hgd.trans (congrArg _ (funext fun i => ?_)))
  rcases i with i | a
  · rw [hcH]; exact (congrArg Units.val (map_one χ)).symm
  · rcases root_nonneg_or_nonpos a.2 with h | h
    · exact hpos a.1 a.2 h
    · have h1 := hpos (-a.1) a.2.neg fun i => by have := h i; simp only [Pi.neg_apply]; omega
      have h2 := hneg a
      rw [h1, ofAdd_neg, map_inv] at h2
      have h3 : ((χ (.ofAdd a.1))⁻¹ : kˣ) * (χ (.ofAdd a.1) : k) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc c (.inr a) = c (.inr a) * (((χ (.ofAdd a.1))⁻¹ : kˣ) * (χ (.ofAdd a.1) : k)) := by rw [h3, mul_one]
        _ = _ := by rw [← mul_assoc, h2, one_mul]; rfl

variable (F k) in
/-- **The diagonal torus is a maximal torus.** -/
theorem isMaxTorusIdeal_autG : IsMaxTorusIdeal k (GLHopf k F.Ix ⧸ autIdeal F k) ((wtTorusIdeal.{u} k (autWt F)).map (Ideal.Quotient.mk (autIdeal F k))) :=
  isMaxTorusIdeal_map_wtTorusIdeal closure_autWt (autIdeal F k) autIdeal_le (fun _ hg hcomm => autG_commute_diagonal (mem_autG_of_kills hg) hcomm)
    ⟨1, one_pos, fun g hg hd => ⟨g, autG_diagonal (mem_autG_of_kills hg) hd, by simp⟩⟩

/-! ### Reductivity -/

omit [IsAlgClosed k] in
lemma xMap_H (a : F.Root) (h : Fin r → k) : F.xMap k a 1 (Sum.elim h fun _ => 0) =
    (Sum.elim h fun _ => 0) - (∑ i, h i * (F.B (Pi.single i 1) a.1 : k)) • F.Ev k a.1 := by
  have h1 : F.adTwo k a (Sum.elim h fun _ => 0) = 0 := by rw [adTwo_apply]; simp
  have h2 : F.br k (F.Ev k a.1) (Sum.elim h fun _ => 0) = -((∑ i, h i * (F.B (Pi.single i 1) a.1 : k)) • F.Ev k a.1) := by
    funext l
    rw [Ev_eq, br_apply, Finset.sum_eq_single (Sum.inr a : F.Ix) (fun b _ hb => by simp [hb]) (by simp), Fintype.sum_sum_type]
    simp only [Pi.single_eq_same, one_mul, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, ← Ev_eq, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : (F.sc (.inr a) (.inl i) l : k) = -(F.B (Pi.single i 1) a.1 : k) * F.Ev k a.1 l := by
      rw [← cast_Ev, F.B_comm]; simp [sc]
    rw [h3]; ring
  rw [xMap_apply, h1, h2]; simp [sub_eq_add_neg]

omit [IsAlgClosed k] in
lemma xMap_E {x y : Fin r → ℤ} (hx : F.IsRoot x) (hy : F.IsRoot y) (h : F.B x y = -1) :
    F.xMap k ⟨x, hx⟩ 1 (F.Ev k y) = F.Ev k y + (F.eps x y : k) • F.Ev k (x + y) := by
  have h1 : F.adTwo k ⟨x, hx⟩ (F.Ev k y) = 0 := adTwo_E _ fun h2 => by
    rw [show y = -x from h2, B_neg_right, hx.B_self] at h; omega
  have h2 := congrArg (bc k) (br_E_E hx hy (by omega))
  rw [bc_br, bc_smul, bc_Ev, bc_Ev, bc_Ev] at h2
  rw [xMap_apply, h1]
  change _ + (1 : k) • F.br k (F.Ev k x) _ + _ = _
  rw [h2]; simp

omit [IsAlgClosed k] in
lemma xMap_E_neg (a : F.Root) : F.xMap k a 1 (F.Ev k (-a.1)) = F.Ev k (-a.1) - F.Hv k a.1 + F.Ev k a.1 := by
  have h2 := congrArg (bc k) (br_E_neg a.2)
  rw [bc_br, bc_neg, bc_Ev, bc_Ev, bc_Hv] at h2
  rw [xMap_apply, adTwo_E_neg, h2]; simp [sub_eq_add_neg]

/-- **The module `V` is irreducible** for the torus and the root elements. -/
theorem eq_top_of_stable_autG (W : Submodule k (F.Ix → k)) (hT : ∀ χ : Multiplicative (Fin r → ℤ) →* kˣ, ∀ v ∈ W,
    (fun i => (χ (.ofAdd (autWt F i)) : k) * v i) ∈ W) (hR : ∀ a : F.Root, ∀ v ∈ W, F.xMap k a 1 v ∈ W) (hne : W ≠ ⊥) : W = ⊤ := by
  classical
  -- a root vector in `W`
  have h1 : ∃ a : F.Root, F.Ev k a.1 ∈ W := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    by_cases h : ∃ a : F.Root, v (.inr a) ≠ 0
    · obtain ⟨a, ha⟩ := h
      refine ⟨a, ?_⟩
      have h2 := W.smul_mem (v (.inr a))⁻¹ (weightComponent_mem (autWt F) W hT a.1 v hv)
      convert h2 using 1
      funext l
      rcases l with l | b
      · simp [autWt, Ev, a.2.ne_zero.symm]
      · by_cases hab : b.1 = a.1
        · obtain rfl := Subtype.ext hab
          simp [autWt, Ev, ha]
        · simp [autWt, Ev, hab]
    · push Not at h
      have hv1 : v = Sum.elim (fun i => v (.inl i)) fun _ => 0 := by
        funext l; rcases l with l | b
        · rfl
        · exact h b
      by_contra hcon
      push Not at hcon
      refine hv0 (hv1.trans ?_)
      have h3 : (fun i => v (.inl i)) = 0 := by
        refine eq_zero_of_C (F := F) fun j => ?_
        by_contra h4
        let a : F.Root := ⟨Pi.single j 1, isRoot_single j⟩
        have h5 := hR a v hv
        rw [hv1, xMap_H] at h5
        have h6 := W.sub_mem (hv1 ▸ hv) h5
        rw [sub_sub_cancel] at h6
        refine hcon a ?_
        have h7 := W.smul_mem (∑ i, v (.inl i) * (F.B (Pi.single i 1) a.1 : k))⁻¹ h6
        rwa [smul_smul, inv_mul_cancel₀ h4, one_smul] at h7
      rw [h3]; funext l; rcases l with l | b <;> rfl
  -- all root vectors are in `W`
  have hstep : ∀ x z, F.IsRoot x → F.IsRoot z → F.B x z = -1 → F.Ev k x ∈ W → F.Ev k (x + z) ∈ W := fun x z hx hz h hxW => by
    have h2 := hR ⟨z, hz⟩ _ hxW
    rw [xMap_E hz hx (by rwa [B_comm])] at h2
    have h3 := W.smul_mem (F.eps z x : k)⁻¹ (W.sub_mem h2 hxW)
    rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (cast_eps_ne _ _), one_smul, add_comm] at h3
  have hall : ∀ y, F.IsRoot y → F.Ev k y ∈ W := by
    obtain ⟨a, ha⟩ := h1
    intro y hy
    refine (mem_of_closed (F := F) {x | F.IsRoot x ∧ F.Ev k x ∈ W} (fun x hx => hx.1) (fun x hx y hy h => ⟨hy, ?_⟩) ⟨a.1, a.2, ha⟩ hy).2
    rcases h with h | h
    · have hr := (isRoot_add_iff hx.1 hy).2 h
      have h2 := hstep (x + y) (-x) hr hx.1.neg (by rw [B_neg_right, B_add_left, hx.1.B_self, F.B_comm y, h]; norm_num) (hstep x y hx.1 hy h hx.2)
      rwa [show x + y + -x = y by abel] at h2
    · have hr := (isRoot_sub_iff hy hx.1).2 (by rwa [B_comm])
      have h2 := hstep x (y - x) hx.1 hr (by rw [B_sub_right, hx.1.B_self, h]; norm_num) hx.2
      rwa [add_sub_cancel] at h2
  rw [eq_top_iff]
  intro v _
  rw [show v = ∑ i, v i • (Pi.single i 1 : F.Ix → k) by ext x; simp [Pi.single_apply]]
  refine W.sum_mem fun i _ => W.smul_mem _ ?_
  rcases i with i | b
  · let a : F.Root := ⟨Pi.single i 1, isRoot_single i⟩
    have h2 := hR a _ (hall _ a.2.neg)
    rw [xMap_E_neg] at h2
    have h3 := W.sub_mem (W.add_mem (hall _ a.2.neg) (hall _ a.2)) h2
    rw [show F.Ev k (-a.1) + F.Ev k a.1 - (F.Ev k (-a.1) - F.Hv k a.1 + F.Ev k a.1) = F.Hv k a.1 by abel] at h3
    rwa [← Hv_single]
  · rw [← Ev_eq]; exact hall _ b.2

instance isDomain_autG : IsDomain (GLHopf k F.Ix ⧸ autIdeal F k) :=
  have : (autIdeal F k).IsPrime := RingHom.ker_isPrime _
  Ideal.Quotient.isDomain _

variable (F k) in
/-- **The identity component of the automorphism group is reductive.** -/
theorem isReductive_autG : IsReductive k (Spec[k] (GLHopf k F.Ix ⧸ autIdeal F k)) := by
  refine isReductive_of_semisimple_natural (autIdeal F k) ?_
  intro W hW
  have hstab : ∀ g : Matrix.GeneralLinearGroup F.Ix k, KillsIdeal k (GLHopf k F.Ix) (autIdeal F k) (GLHopf.glPoint g) →
      ∀ w ∈ W, (g : Matrix F.Ix F.Ix k) *ᵥ w ∈ W := by
    intro g hg w hw
    have h := hW _ hg w hw
    have hM : pointMatrix (GLHopf.glPoint g) = (g : Matrix F.Ix F.Ix k) :=
      congrArg (fun h : Matrix.GeneralLinearGroup F.Ix k => (h : Matrix F.Ix F.Ix k)) (GLHopf.pointsEquiv_glPoint g)
    rwa [hM] at h
  by_cases hbot : W = ⊥
  · exact ⟨⊤, by rw [hbot]; exact isCompl_bot_top, fun g _ w _ => Submodule.mem_top⟩
  · have htop : W = ⊤ := by
      refine eq_top_of_stable_autG W (fun χ v hv => ?_) (fun a v hv => ?_) hbot
      · have := hstab (wtDiag (autWt F) χ) (fun x hx => kills_wtDiag (autWt F) χ x (autIdeal_le hx)) v hv
        rwa [wtDiag_mulVec] at this
      · have := hstab (chevGL a 1) (kills_chevGL a 1) v hv
        rwa [chevGL_mulVec] at this
    exact ⟨⊥, by rw [htop]; exact isCompl_top_bot, fun g _ w hw => by
      rw [Submodule.mem_bot] at hw ⊢; subst hw; simp⟩

/-! ### The roots -/

/-- **A derivation of the Chevalley algebra has only roots and zero as weights.** -/
theorem isRoot_of_lie {M : Matrix F.Ix F.Ix k} (hM : InLieOf (autIdeal F k) M) (i j : F.Ix) (hij : M i j ≠ 0) (hne : autWt F i - autWt F j ≠ 0) :
    F.IsRoot (autWt F i - autWt F j) := by
  rcases j with j | b
  · rcases i with i | c
    · exact absurd (sub_self _) hne
    · simpa [autWt] using c.2
  rcases i with i | c
  · simpa [autWt] using b.2.neg
  change c.1 - b.1 ≠ 0 at hne
  change F.IsRoot (c.1 - b.1)
  by_contra hr
  have hcb : c.1 ≠ b.1 := sub_ne_zero.1 hne
  -- the action of the vectors `H x`
  have h1 : ∀ i, (F.B (Pi.single i 1) (c.1 - b.1) : k) = 0 := fun i => by
    have h2 := lie_autG hM (.inl i) (.inr b) (.inr c)
    rw [Finset.sum_eq_single (Sum.inr b : F.Ix) (fun m _ hm => ?_) (by simp), Finset.sum_eq_zero (fun p _ => ?_), zero_add,
      Finset.sum_eq_single (Sum.inr c : F.Ix) (fun q _ hq => ?_) (by simp)] at h2
    · have h3 : (F.sc (.inl i) (.inr b) (.inr b) : k) = F.B (Pi.single i 1) b.1 := by simp [sc, Ev]
      have h4 : (F.sc (.inl i) (.inr c) (.inr c) : k) = F.B (Pi.single i 1) c.1 := by simp [sc, Ev]
      rw [h3, h4] at h2
      rw [B_sub_right, Int.cast_sub]
      exact mul_left_cancel₀ hij (by rw [mul_sub, h2, sub_self, mul_zero])
    · rcases q with q | d
      · simp [sc]
      · have : c.1 ≠ d.1 := fun h => hq (by rw [Subtype.ext h])
        simp [sc, Ev, this]
    · rcases p with p | d
      · simp [sc, Ev, hcb]
      · by_cases h0 : d.1 + b.1 = 0
        · simp [sc, h0, Hv]
        · have : c.1 ≠ d.1 + b.1 := fun h => hr (by rw [h, add_sub_cancel_right]; exact d.2)
          simp [sc, h0, Ev, this]
    · rcases m with m | d
      · simp [sc, Ev]
      · have : d.1 ≠ b.1 := fun h => hm (by rw [Subtype.ext h])
        simp [sc, Ev, this]
  -- so the characteristic is `2` and `c = -b`
  let p := ringChar k
  obtain ⟨z, hz⟩ := dvd_of_forall_B (F := F) (x := c.1 - b.1) (p : ℤ) fun i => (CharP.intCast_eq_zero_iff k p _).1 (h1 i)
  have hq : F.β (c.1 - b.1) (c.1 - b.1) = 2 - F.B c.1 b.1 := by
    rw [β_sub_self, show F.β c.1 c.1 = 1 from c.2, show F.β b.1 b.1 = 1 from b.2]; norm_num
  have hz0 : z ≠ 0 := fun h => hne (by rw [hz, h, smul_zero])
  have hp0 : p ≠ 0 := fun h => hne (by rw [hz, h, Nat.cast_zero, zero_smul])
  have hp2 : 2 ≤ (p : ℤ) := by
    have := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    exact_mod_cast this.two_le
  have hz1 : 1 ≤ F.β z z := F.pos z hz0
  have hB : F.B c.1 b.1 = -2 := by
    have h2 := neg_two_le_B c.2 b.2
    rw [hz, β_smul_left, β_smul_right] at hq
    nlinarith [mul_le_mul hp2 hp2 (by norm_num) (by omega), mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ p by omega) (show (0 : ℤ) ≤ p by omega)) (sub_nonneg.2 hz1)]
  have hbc : b.1 = -c.1 := eq_neg_of_B c.2 b.2 hB
  obtain ⟨y, hy, hby⟩ := exists_B_eq_neg_one b.2
  let d : F.Root := ⟨-y, hy.neg⟩
  have hbd : F.B b.1 d.1 = 1 := by simp [d, hby]
  let e : F.Root := ⟨d.1 - b.1, (isRoot_sub_iff d.2 b.2).2 (by rwa [B_comm])⟩
  have hbd0 : b.1 + d.1 ≠ 0 := fun h => by
    have := congrArg (F.B b.1) h; rw [B_add_right, b.2.B_self, hbd, B_zero_right] at this; omega
  have h2 := lie_autG hM (.inr b) (.inr d) (.inr e)
  rw [Finset.sum_eq_zero (fun m _ => ?_), Finset.sum_eq_single (Sum.inr c : F.Ix) (fun q _ hq => ?_) (by simp), Finset.sum_eq_zero (fun q _ => ?_),
    add_zero] at h2
  · have hcd0 : c.1 + d.1 ≠ 0 := fun h => by
      have h3 := e.2.ne_zero
      exact h3 (by change d.1 - b.1 = 0; rw [hbc, ← h]; abel)
    have h3 : (F.sc (.inr c) (.inr d) (.inr e) : k) = F.eps c.1 d.1 := by
      have h4 : e.1 = c.1 + d.1 := by change d.1 - b.1 = _; rw [hbc]; abel
      simp [sc, hcd0, Ev, h4]
    rw [h3] at h2
    exact mul_ne_zero hij (cast_eps_ne _ _) h2.symm
  · rcases q with q | f
    · have h3 : e.1 ≠ b.1 := fun h => by
        have h4 := congrArg (F.B b.1) (show d.1 - b.1 = b.1 from h)
        rw [B_sub_right, b.2.B_self, hbd] at h4; omega
      simp [sc, Ev, h3]
    · by_cases h0 : b.1 + f.1 = 0
      · simp [sc, h0, Hv]
      · have h3 : e.1 ≠ b.1 + f.1 := fun h => by
          have h4 : f.1 = d.1 - b.1 - b.1 := by rw [show d.1 - b.1 = b.1 + f.1 from h]; abel
          have h5 := B_le_two b.2 f.2
          have h6 := neg_two_le_B b.2 f.2
          rw [h4, B_sub_right, B_sub_right, b.2.B_self, hbd] at h6; omega
        simp [sc, h0, Ev, h3]
  · rcases q with q | f
    · have h3 : e.1 ≠ d.1 := fun h => b.2.ne_zero (by
        have h4 : d.1 - b.1 = d.1 := h
        simpa using h4)
      simp [sc, Ev, h3]
    · by_cases h0 : f.1 + d.1 = 0
      · simp [sc, h0, Hv]
      · have h3 : e.1 ≠ f.1 + d.1 := fun h => hq (by
          have h4 : d.1 - b.1 = f.1 + d.1 := h
          have h5 : f.1 = c.1 := by rw [show c.1 = -b.1 by rw [hbc, neg_neg], ← sub_eq_zero]; rw [← sub_eq_zero] at h4; rw [← neg_eq_zero, ← h4]; abel
          rw [Subtype.ext h5])
        simp [sc, h0, Ev, h3]
  · have h3 : F.sc (.inr b) (.inr d) m = 0 := by
      have h4 : ¬F.IsRoot (b.1 + d.1) := fun h => by rw [isRoot_add_iff b.2 d.2] at h; omega
      rw [sc, ite_eq_right hbd0, Ev_of_not h4]; simp
    rw [h3, Int.cast_zero, mul_zero]

instance isHopfIdeal_map_autWt : ((wtTorusIdeal.{u} k (autWt F)).map (Ideal.Quotient.mk (autIdeal F k))).IsHopfIdeal k :=
  (isMaxTorusIdeal_autG F k).toIsTorusIdeal.isHopfIdeal

instance isDomain_map_autWt : IsDomain ((GLHopf k F.Ix ⧸ autIdeal F k) ⧸ (wtTorusIdeal.{u} k (autWt F)).map (Ideal.Quotient.mk (autIdeal F k))) :=
  (isMaxTorusIdeal_autG F k).toIsTorusIdeal.isDomain

variable (F k) in
/-- The identification of the character group with `ℤ^r`. -/
noncomputable def autPsi : CharLattice k ((wtTorusIdeal.{u} k (autWt F)).map (Ideal.Quotient.mk (autIdeal F k))) ≃+ (Fin r → ℤ) :=
  (wtPsi closure_autWt (autIdeal F k) autIdeal_le).trans AddEquiv.ulift

/-- **The roots of `G` are the roots of `F`.** -/
theorem mem_rootSet_autG_iff (α : CharLattice k ((wtTorusIdeal.{u} k (autWt F)).map (Ideal.Quotient.mk (autIdeal F k)))) :
    α ∈ rootSet _ (isTorusIdeal_map_wtTorusIdeal k closure_autWt (autIdeal F k) autIdeal_le).isTorus ↔ F.IsRoot (autPsi F k α) := by
  refine (mem_rootSet_wt_iff_psi closure_autWt (autIdeal F k) autIdeal_le α).trans ?_
  constructor
  · rintro ⟨hne, X, hX, i, j, h, hXij⟩
    have h' : autPsi F k α = autWt F i - autWt F j := congrArg ULift.down h
    have hne' : autPsi F k α ≠ 0 := fun h0 => hne (ULift.ext h0)
    rw [h'] at hne' ⊢
    exact isRoot_of_lie hX i j hXij hne'
  · intro hα
    let a : F.Root := ⟨_, hα⟩
    obtain ⟨y, hy, hay⟩ := exists_B_eq_neg_one a.2
    have hr := (isRoot_add_iff a.2 hy).2 hay
    have hLie := inLieOf_curve_identity (isCurveIn_chevCurve (k := k) a)
    refine ⟨fun h0 => hα.ne_zero (congrArg ULift.down h0), _, hLie, .inr ⟨a.1 + y, hr⟩, .inr ⟨y, hy⟩, ULift.ext ?_, ?_⟩
    · change autPsi F k α = a.1 + y - y
      rw [add_sub_cancel_right]
    · rw [Matrix.of_apply, chevCurve_derivative]
      have h1 : F.sc (.inr a) (.inr ⟨y, hy⟩) (.inr ⟨a.1 + y, hr⟩) = F.eps a.1 y := by simp [sc, hr.ne_zero, Ev]
      rw [h1]; exact cast_eps_ne _ _

/-! ### The type -/

variable (F) in
/-- The root system of `F` as a model. -/
def latticeModel {t : SimpleDynkinType} (e : Fin t.rank ≃ Fin r) (h : ∀ i j, F.C (e i) (e j) = t.cartanMatrix i j) : LatticeModel r t where
  Φ := {x | F.IsRoot x}
  cor v := F.C *ᵥ v
  simple i := Pi.single i 1
  e := e
  refl_mem v hv x hx := by rw [← B_eq]; exact isRoot_reflect hx hv
  pairing_self v hv := by rw [← B_eq]; exact hv.B_self
  span x := ⟨1, one_ne_zero, by
    rw [one_smul, ← ClassicalRoots.sum_smul_eps x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (isRoot_single i))⟩
  simple_mem i := isRoot_single i
  simple_li := by
    have h1 := (Pi.basisFun ℤ (Fin r)).linearIndependent
    rwa [show ⇑(Pi.basisFun ℤ (Fin r)) = fun i => Pi.single i 1 from funext fun i => Pi.basisFun_apply ℤ _ i] at h1
  pairing_simple_le i j hij := by rw [← B_eq, B, β_single, β_single]; exact F.le_zero i j hij
  mem_span_simple v _ := by
    rw [← ClassicalRoots.sum_smul_eps v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  coroot_mem_span v _ := by
    have h1 : F.C *ᵥ v = ∑ i, v i • F.C *ᵥ Pi.single i 1 := by
      conv_lhs => rw [← ClassicalRoots.sum_smul_eps v, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.mulVec_smul _ _ _
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  cartan i j := by rw [← B_eq, B, β_single, β_single, ← h]; rfl

variable (F k) in
/-- **Existence of the simply connected group** whose Cartan matrix is the matrix of an even unimodular form. -/
theorem isSimplyConnectedOfType_autG {t : SimpleDynkinType} (e : Fin t.rank ≃ Fin r) (h : ∀ i j, F.C (e i) (e j) = t.cartanMatrix i j) :
    IsOfDynkinType _ (isReductive_autG F k) (isMaxTorusIdeal_autG F k) t ∧ IsSimplyConnected _ (isReductive_autG F k) (isMaxTorusIdeal_autG F k) := by
  have hΦ : (autPsi F k) '' rootSet _ (isMaxTorusIdeal_autG F k).isTorus = (latticeModel F e h).Φ := by
    ext v
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact (mem_rootSet_autG_iff α).1 hα
    · intro hv
      exact ⟨(autPsi F k).symm v, (mem_rootSet_autG_iff _).2 (by rw [AddEquiv.apply_symm_apply]; exact hv), AddEquiv.apply_symm_apply _ _⟩
  refine ⟨LatticeModel.isOfDynkinType_of_model _ _ _ (latticeModel F e h) (autPsi F k) hΦ,
    LatticeModel.isSimplyConnected_of_model _ _ _ (latticeModel F e h) (autPsi F k) hΦ ?_⟩
  have h1 : ∀ i, F.C *ᵥ Pi.single i 1 ∈ Submodule.span ℤ ((latticeModel F e h).cor '' (latticeModel F e h).Φ) := fun i =>
    Submodule.subset_span ⟨_, isRoot_single i, rfl⟩
  rw [eq_top_iff]
  intro w _
  have h2 : w = ∑ i, (F.D *ᵥ w) i • F.C *ᵥ Pi.single i 1 := by
    calc w = F.C *ᵥ (F.D *ᵥ w) := by rw [Matrix.mulVec_mulVec, show F.C * F.D = 1 from F.mul_inv, Matrix.one_mulVec]
      _ = _ := by
        conv_lhs => rw [← ClassicalRoots.sum_smul_eps (F.D *ᵥ w), Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun i _ => Matrix.mulVec_smul _ _ _
  rw [h2]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 i)

end GroupScheme
end AlgebraicGeometry
