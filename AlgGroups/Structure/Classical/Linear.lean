/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.OrthogonalReductive
import AlgGroups.Structure.Classical.SymplecticReductive
import AlgGroups.Structure.MatrixGroup.TypeA

/-!
# `GL_n` and `SL_n`: maximal torus, roots and Dynkin type

Let `k` be algebraically closed, of any characteristic. `GL_n` and `SL_n` are treated together: both
are given by a subgroup `S ≤ GL_n(k)` that is a union of fibres of `det`, with a diagonal torus of
weights `w`; the common hypotheses are collected in `IsLinearSplit S w`.

* `glHopf_isReductive`, `isMaxTorusIdeal_glTorus`, `isOfDynkinType_gl`: `GL_n` is connected reductive,
  its diagonal torus is maximal, and `GL_{n+1}` has type `A_n` for `n ≥ 1`.
* `isDomain_sl`, `isReductive_sl`, `isMaxTorusIdeal_slTorus`, `isOfDynkinType_sl`,
  `isSimplyConnected_sl`: the same for `SL_n`, which is also simply connected.
* `matrixGroupIdeal_top`: the ideal of `GL_n` in its own coordinate ring is `0`.

`IsOfDynkinType` only sees the root system, so `isOfDynkinType_gl` says that the derived group of
`GL_{n+1}` has type `A_n`; the centre is not recorded.
-/

universe u

open CategoryTheory AlgebraicGeometry Polynomial
open scoped Matrix

namespace AlgebraicGeometry
namespace GroupScheme

section Points

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

lemma pointMatrix_glPoint (g : Matrix.GeneralLinearGroup n k) :
    pointMatrix (GLHopf.glPoint g) = (g : Matrix n n k) :=
  congrArg (fun h : Matrix.GeneralLinearGroup n k => (h : Matrix n n k)) (GLHopf.pointsEquiv_glPoint g)

lemma glPoint_pointsEquiv (x : WithConv (GLHopf k n →ₐ[k] k)) :
    GLHopf.glPoint (GLHopf.pointsEquiv k k n x) = x :=
  (GLHopf.pointsEquiv k k n).symm_apply_apply x

/-- An element of `S` is a point of the Zariski closure of `S`. -/
lemma killsIdeal_matrixGroupIdeal_of_mem {S : Subgroup (Matrix.GeneralLinearGroup n k)}
    {g : Matrix.GeneralLinearGroup n k} (hg : g ∈ S) :
    KillsIdeal k (GLHopf k n) (matrixGroupIdeal k n S) (GLHopf.glPoint g) :=
  fun f hf => (mem_vanishingIdeal_iff k _ _ f).1 hf _ ⟨g, hg, rfl⟩

/-- The elementary matrix `1 + c E_ij` in `GL_n(k)`. -/
def transvectionGL {i j : n} (hij : i ≠ j) (c : k) : Matrix.GeneralLinearGroup n k where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by rw [Matrix.transvection_mul_transvection_same _ _ hij]; simp
  inv_val := by rw [Matrix.transvection_mul_transvection_same _ _ hij]; simp

lemma det_transvectionGL {i j : n} (hij : i ≠ j) (c : k) :
    ((transvectionGL hij c : Matrix.GeneralLinearGroup n k) : Matrix n n k).det = 1 :=
  Matrix.det_transvection_of_ne i j hij c

variable [IsAlgClosed k] {r : ℕ} (w : n → (Fin r → ℤ))

/-- The point `diag(φ(w_i))` of `GL_n` given by a point `φ` of the torus `Hom(ℤ^r, 𝔾ₘ)`. -/
noncomputable def wtPoint (φ : AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k) :
    Matrix.GeneralLinearGroup n k :=
  GLHopf.pointsEquiv k k n (WithConv.toConv (φ.comp (wtBialgHom.{u} k w).toAlgHom))

lemma killsIdeal_wtPoint {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    [IsAlgClosed k] {r : ℕ} (w : n → (Fin r → ℤ)) (φ : AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k) :
    KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint (wtPoint w φ)) := by
  intro f hf
  rw [wtPoint, glPoint_pointsEquiv]
  change φ (wtBialgHom.{u} k w f) = 0
  rw [(mem_wtTorusIdeal k w f).1 hf, map_zero]

omit [IsAlgClosed k] in
lemma wtPoint_coe (φ : AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k) :
    (wtPoint w φ : Matrix n n k) =
      Matrix.diagonal fun a => φ (AddMonoidAlgebra.single (wtVec.{u} w a) (1 : k)) := by
  ext a b
  rw [wtPoint, pointsEquiv_apply_entry]
  change φ (wtBialgHom.{u} k w (glX k n a b)) = _
  rw [wtBialgHom_glX']
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

variable {w}

/-- Points of the diagonal torus are diagonal. -/
lemma eq_zero_of_killsIdeal_wtTorusIdeal {g : Matrix.GeneralLinearGroup n k}
    (hg : KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint g)) {i j : n}
    (hij : i ≠ j) : (g : Matrix n n k) i j = 0 := by
  have h : glX k n i j ∈ wtTorusIdeal.{u} k w :=
    Ideal.Quotient.eq_zero_iff_mem.1 (mk_glX_eq_zero i j hij w)
  have := hg _ h
  rwa [← pointMatrix_glPoint g]

/-- A diagonal matrix whose entries are given by a character `u ∈ (kˣ)^r` evaluated at the weights is a
point of the diagonal torus. -/
lemma killsIdeal_wtTorusIdeal_of_diagonal {g : Matrix.GeneralLinearGroup n k}
    (hoff : ∀ i j, i ≠ j → (g : Matrix n n k) i j = 0) (u : Fin r → kˣ)
    (hu : ∀ a, (g : Matrix n n k) a a = ((∏ i, u i ^ w a i : kˣ) : k)) :
    KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint g) := by
  let χ : Multiplicative (DiagM.{u} r) →* kˣ :=
    { toFun := fun v => ∏ i, (u i) ^ (v.toAdd.down i)
      map_one' := by simp
      map_mul' := fun v w => by
        simp only [toAdd_mul, ULift.add_down, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  let φ : AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k :=
    (AddMonoidAlgebra.lift k k (DiagM.{u} r)) ((Units.coeHom k).comp χ)
  have hφ : ∀ v : DiagM.{u} r, φ (AddMonoidAlgebra.single v (1 : k)) =
      ((∏ i, (u i) ^ (v.down i) : kˣ) : k) := by
    intro v
    simp [φ, AddMonoidAlgebra.lift_single, χ]
  have hg : g = wtPoint w φ := by
    apply Units.ext
    rw [wtPoint_coe]
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, hφ, hu]; rfl
    · rw [Matrix.diagonal_apply_ne _ hab, hoff a b hab]
  rw [hg]
  exact killsIdeal_wtPoint w φ

end Points

/-! ### Groups between `SL_n` and `GL_n` -/

/-- `S ≤ GL_n(k)` is a Zariski closed union of fibres of `det`, and its diagonal elements are the
points of the diagonal torus with weights `w`, which are distinct and span `ℤ^r`. -/
structure IsLinearSplit {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
    {r : ℕ} (S : Subgroup (Matrix.GeneralLinearGroup n k)) (w : n → (Fin r → ℤ)) : Prop where
  closure_eq : AddSubgroup.closure (Set.range w) = ⊤
  injective : Function.Injective w
  mem_of_det_eq : ∀ g ∈ S, ∀ h : Matrix.GeneralLinearGroup n k,
    (h : Matrix n n k).det = (g : Matrix n n k).det → h ∈ S
  mem_of_kills : ∀ g, KillsIdeal k (GLHopf k n) (matrixGroupIdeal k n S) (GLHopf.glPoint g) → g ∈ S
  mem_of_torus : ∀ g, KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint g) → g ∈ S
  torus_of_diagonal : ∀ g ∈ S, (∀ i j, i ≠ j → (g : Matrix n n k) i j = 0) →
    KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint g)

namespace IsLinearSplit

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
  {S : Subgroup (Matrix.GeneralLinearGroup n k)} {w : n → (Fin r → ℤ)}

lemma transvectionGL_mem (h : IsLinearSplit S w) {i j : n} (hij : i ≠ j) (c : k) :
    transvectionGL hij c ∈ S :=
  h.mem_of_det_eq 1 (one_mem _) _ (by rw [det_transvectionGL]; simp)

/-- The curve `1 + X E_ij` lies in `S`. -/
lemma isCurveIn (h : IsLinearSplit S w) {i j : n} (hij : i ≠ j) :
    IsCurveIn S (1 + (Polynomial.X : k[X]) • (Matrix.single i j (1 : k)).map Polynomial.C) where
  at_zero := by
    ext a b
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.single_apply]
    split_ifs <;> simp
  mem t := ⟨transvectionGL hij t, h.transvectionGL_mem hij t, by
    ext a b
    change Matrix.transvection i j t a b = _
    simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp⟩

/-- `E_ij ∈ Lie S` for `i ≠ j`. -/
lemma inLieOf_single (h : IsLinearSplit S w) {i j : n} (hij : i ≠ j) :
    InLieOf (matrixGroupIdeal k n S) (Matrix.single i j (1 : k)) := by
  have := inLieOf_curve (h.isCurveIn hij)
  convert this using 1
  ext a b
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.single_apply, Matrix.of_apply]
  by_cases h2 : i = a ∧ j = b <;> rcases eq_or_ne a b with rfl | h1 <;> simp [*]

/-- The diagonal torus lies in `S`. -/
lemma le_wtTorusIdeal (h : IsLinearSplit S w) :
    matrixGroupIdeal k n S ≤ wtTorusIdeal.{u} k w := by
  have : IsDomain (GLHopf k n ⧸ wtTorusIdeal.{u} k w) :=
    (isTorusIdeal_wtTorusIdeal.{u} k h.closure_eq).isDomain
  intro f hf
  refine mem_of_forall_killsIdeal (k := k) _ fun x hx => ?_
  rw [← glPoint_pointsEquiv x] at hx ⊢
  exact killsIdeal_matrixGroupIdeal_of_mem (h.mem_of_torus _ hx) f hf

/-- **`S` is connected**: it is generated by transvections and its diagonal torus. -/
theorem matrixGroupIdeal_eq (h : IsLinearSplit S w) :
    matrixGroupIdeal k n S = matrixIdentityIdeal k n S := by
  refine le_antisymm (matrixGroupIdeal_le_matrixIdentityIdeal k n S) fun f hf => ?_
  set J := matrixIdentityIdeal k n S
  have hJT : J ≤ wtTorusIdeal.{u} k w := matrixIdentityIdeal_le_ker_of_bialgHom S
    (wtBialgHom.{u} k w) h.le_wtTorusIdeal
  rw [matrixGroupIdeal, mem_vanishingIdeal_iff]
  rintro _ ⟨g, hg, rfl⟩
  suffices H : ∃ g' : Matrix.GeneralLinearGroup n k, GLHopf.glPoint g' ∈ killSubgroup (k := k) J ∧
      (g' : Matrix n n k) = g by
    obtain ⟨g', h1, h2⟩ := H
    rw [Units.ext h2] at h1
    exact (mem_killSubgroup_iff J _).1 h1 f hf
  have hgdet : (g : Matrix n n k).det ≠ 0 := (Matrix.isUnit_det_of_invertible _).ne_zero
  refine Matrix.diagonal_transvection_induction
    (fun M => ∃ g' : Matrix.GeneralLinearGroup n k, GLHopf.glPoint g' ∈ killSubgroup (k := k) J ∧
      (g' : Matrix n n k) = M) (g : Matrix n n k) ?_ ?_ ?_
  · intro D hD
    let d : Matrix.GeneralLinearGroup n k :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal D) (by rw [hD]; exact hgdet)
    have hdS : d ∈ S := h.mem_of_det_eq g hg d hD
    refine ⟨d, (mem_killSubgroup_iff J _).2 fun x hx => ?_, rfl⟩
    exact h.torus_of_diagonal d hdS (fun i j hij => Matrix.diagonal_apply_ne _ hij) x (hJT hx)
  · intro t
    refine ⟨transvectionGL t.hij t.c, (mem_killSubgroup_iff J _).2 fun x hx => ?_, rfl⟩
    have hc := h.isCurveIn t.hij
    have h0 := curveMap_eq_zero_of_mem_matrixIdentityIdeal hc hx
    have h1 := eval_curveMap (hu := hc.isUnit_det) t.c (transvectionGL t.hij t.c) (by
      ext a b
      change Matrix.transvection t.i t.j t.c a b = _
      simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.single_apply]
      split_ifs <;> simp) x
    rw [h0] at h1
    exact h1.symm.trans Polynomial.eval_zero
  · rintro A B ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [GLHopf.glPoint_mul]; exact mul_mem ha hb, rfl⟩

theorem isDomain (h : IsLinearSplit S w) : IsDomain (GLHopf k n ⧸ matrixGroupIdeal k n S) := by
  rw [h.matrixGroupIdeal_eq]
  have : (matrixIdentityIdeal k n S).IsPrime := by
    unfold matrixIdentityIdeal; exact RingHom.ker_isPrime _
  exact Ideal.Quotient.isDomain _

/-- A matrix commuting with the diagonal torus is diagonal. -/
lemma eq_zero_of_commute (h : IsLinearSplit S w) (g : Matrix.GeneralLinearGroup n k)
    (hcomm : ∀ t : Matrix.GeneralLinearGroup n k,
      KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint t) → t * g = g * t)
    (i j : n) (hij : i ≠ j) : (g : Matrix n n k) i j = 0 := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨φ, hφ⟩ := Orth.exists_char_sep (k := k) w fun e => hij (h.injective e)
  have h1 := congrFun (congrFun (congrArg (fun M : Matrix.GeneralLinearGroup n k =>
    (M : Matrix n n k)) (hcomm _ (killsIdeal_wtPoint w φ))) i) j
  simp only [Units.val_mul, wtPoint_coe, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
  have h2 : (φ (AddMonoidAlgebra.single (wtVec.{u} w i) (1 : k)) -
      φ (AddMonoidAlgebra.single (wtVec.{u} w j) (1 : k))) * (g : Matrix n n k) i j = 0 := by
    linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hφ)

/-- **The diagonal torus of `S` is maximal.** -/
theorem isMaxTorusIdeal (h : IsLinearSplit S w) :
    IsMaxTorusIdeal k (GLHopf k n ⧸ matrixGroupIdeal k n S)
      ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk (matrixGroupIdeal k n S))) :=
  isMaxTorusIdeal_map_wtTorusIdeal h.closure_eq _ h.le_wtTorusIdeal
    (fun g _ hcomm => h.eq_zero_of_commute g hcomm)
    ⟨1, one_pos, fun g hg hdiag =>
      ⟨g, h.torus_of_diagonal g (h.mem_of_kills g hg) hdiag, by simp⟩⟩

/-- **`S` is reductive**: `k^n` is an irreducible `S`-module. -/
theorem isReductive (h : IsLinearSplit S w) :
    IsReductive k (Spec[k] (GLHopf k n ⧸ matrixGroupIdeal k n S)) := by
  have : Infinite k := IsAlgClosed.instInfinite
  refine isReductive_of_semisimple_natural (matrixGroupIdeal k n S) fun W hW => ?_
  have hstab : ∀ g ∈ S, ∀ v ∈ W, (g : Matrix n n k) *ᵥ v ∈ W := fun g hg v hv => by
    rw [← pointMatrix_glPoint g]
    exact hW _ (killsIdeal_matrixGroupIdeal_of_mem hg) v hv
  by_cases hbot : W = ⊥
  · exact ⟨⊤, by rw [hbot]; exact isCompl_bot_top, fun g _ w _ => Submodule.mem_top⟩
  · have htop : W = ⊤ := by
      refine Orth.eq_top_of_sep_reach (fun a b hab => ?_) (fun a b ha => ?_) hbot
      · obtain ⟨φ, hφ⟩ := Orth.exists_char_sep (k := k) w fun e => hab (h.injective e)
        refine ⟨fun a => φ (AddMonoidAlgebra.single (wtVec.{u} w a) (1 : k)), fun v hv => ?_, hφ⟩
        have := hstab _ (h.mem_of_torus _ (killsIdeal_wtPoint w φ)) v hv
        rw [wtPoint_coe] at this
        convert this using 1
        funext x
        rw [Matrix.mulVec_diagonal]
      · by_cases hab : b = a
        · rw [hab]; exact ha
        · have h1 := W.sub_mem (hstab _ (h.transvectionGL_mem hab 1) _ ha) ha
          convert h1 using 1
          change _ = Matrix.transvection b a (1 : k) *ᵥ _ - _
          rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left]
          funext x
          simp [Matrix.single_apply, Pi.single_apply, eq_comm]
    exact ⟨⊥, by rw [htop]; exact isCompl_top_bot, fun g _ w hw => by
      rw [Submodule.mem_bot] at hw ⊢; subst hw; simp⟩

instance isHopfIdeal_torus (S : Subgroup (Matrix.GeneralLinearGroup n k)) :
    ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk (matrixGroupIdeal k n S))).IsHopfIdeal k :=
  isHopfIdeal_map_wtTorusIdeal k w _

lemma isDomain_torus (h : IsLinearSplit S w) : IsDomain ((GLHopf k n ⧸ matrixGroupIdeal k n S) ⧸
    (wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk (matrixGroupIdeal k n S))) :=
  h.isMaxTorusIdeal.isDomain

/-- **The roots of `S`** are the differences `χ_i - χ_j`, `i ≠ j`. -/
theorem mem_rootSet_iff (h : IsLinearSplit S w)
    (α : CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk (matrixGroupIdeal k n S)))) :
    α ∈ rootSet _ h.isMaxTorusIdeal.isTorus ↔
      ∃ i j, i ≠ j ∧ α = wtChi h.closure_eq _ h.le_wtTorusIdeal i -
        wtChi h.closure_eq _ h.le_wtTorusIdeal j := by
  rw [mem_rootSet_wt_iff_matrix h.closure_eq _ h.le_wtTorusIdeal]
  constructor
  · rintro ⟨h0, X, -, i, j, hα, -⟩
    exact ⟨i, j, fun hij => h0 (by rw [hα, hij, sub_self]), hα⟩
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨fun h0 => hij ?_, _, h.inLieOf_single hij, i, j, rfl, by simp⟩
    have h1 := congrArg (wtPsi h.closure_eq _ h.le_wtTorusIdeal) (sub_eq_zero.1 h0)
    rw [wtPsi_wtChi, wtPsi_wtChi] at h1
    exact h.injective (congrArg ULift.down h1)

end IsLinearSplit

/-! ### `GL_n` -/

section GeneralLinear

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- The ideal of `GL_n` in its own coordinate ring is `0`. -/
theorem matrixGroupIdeal_top (n : Type) [Fintype n] [DecidableEq n] :
    matrixGroupIdeal k n ⊤ = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_bot]
  refine IsNilpotent.eq_zero (isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_)
  have h := killsIdeal_matrixGroupIdeal_of_mem
    (Subgroup.mem_top (GLHopf.pointsEquiv k k n (WithConv.toConv φ))) f hf
  rwa [glPoint_pointsEquiv] at h

/-- The standard weights `ε_i` of `GL_n`. -/
def glWeights (n : ℕ) : Fin n → (Fin n → ℤ) := ClassicalRoots.eps

theorem isLinearSplit_gl (n : ℕ) :
    IsLinearSplit (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) (glWeights n) where
  closure_eq := by
    rw [eq_top_iff]
    intro v _
    rw [← ClassicalRoots.sum_smul_eps v]
    exact AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  injective i j hij := by
    have := congrFun hij i
    by_contra hne
    simp [glWeights, ClassicalRoots.eps, hne] at this
  mem_of_det_eq _ _ _ _ := Subgroup.mem_top _
  mem_of_kills _ _ := Subgroup.mem_top _
  mem_of_torus _ _ := Subgroup.mem_top _
  torus_of_diagonal g _ hoff := by
    have hdet : ∏ i, (g : Matrix (Fin n) (Fin n) k) i i ≠ 0 := by
      have h1 : (g : Matrix (Fin n) (Fin n) k) = Matrix.diagonal fun i => g.1 i i := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · rw [Matrix.diagonal_apply_ne _ hab, hoff a b hab]
      rw [← Matrix.det_diagonal, ← h1]
      exact (Matrix.isUnit_det_of_invertible _).ne_zero
    rw [Finset.prod_ne_zero_iff] at hdet
    refine killsIdeal_wtTorusIdeal_of_diagonal hoff
      (fun i => Units.mk0 _ (hdet i (Finset.mem_univ i))) fun a => ?_
    rw [Finset.prod_eq_single a]
    · simp [glWeights, ClassicalRoots.eps]
    · intro b _ hb; simp [glWeights, ClassicalRoots.eps, hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-- `GLHopf k n ⧸ I(GL_n) ≃ GLHopf k n`. -/
noncomputable def glQuotEquiv (n : ℕ) :
    (GLHopf k (Fin n) ⧸ matrixGroupIdeal k (Fin n) ⊤) ≃ₐc[k] GLHopf k (Fin n) :=
  quotBialgEquivOfSurjective _ (BialgHom.id k (GLHopf k (Fin n))) Function.surjective_id
    (fun a => by rw [matrixGroupIdeal_top]; exact Ideal.mem_bot.symm)

/-- The ideal of the diagonal torus of `GL_n`. -/
noncomputable abbrev glTorusIdeal (n : ℕ) : Ideal (GLHopf k (Fin n)) :=
  wtTorusIdeal.{u} k (glWeights n)

lemma mem_glTorusIdeal_iff (n : ℕ) (a : GLHopf k (Fin n) ⧸ matrixGroupIdeal k (Fin n) ⊤) :
    a ∈ (wtTorusIdeal.{u} k (glWeights n)).map (Ideal.Quotient.mk (matrixGroupIdeal k (Fin n) ⊤)) ↔
      glQuotEquiv k n a ∈ glTorusIdeal k n := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have : (Ideal.Quotient.mk (matrixGroupIdeal k (Fin n) ⊤)) b ∈
      (wtTorusIdeal.{u} k (glWeights n)).map (Ideal.Quotient.mk (matrixGroupIdeal k (Fin n) ⊤)) ↔
      b ∈ Ideal.comap (Ideal.Quotient.mk _) ((wtTorusIdeal.{u} k (glWeights n)).map
        (Ideal.Quotient.mk (matrixGroupIdeal k (Fin n) ⊤))) := Iff.rfl
  rw [this, comap_map_mk_of_le (isLinearSplit_gl k n).le_wtTorusIdeal]
  rfl

instance isDomain_glHopf (n : ℕ) : IsDomain (GLHopf k (Fin n)) := by
  have := (isLinearSplit_gl k n).isDomain
  exact (glQuotEquiv k n).symm.toAlgEquiv.toMulEquiv.isDomain _

/-- **`GL_n` is reductive.** -/
theorem glHopf_isReductive (n : ℕ) :
    IsReductive k (Spec[k] (GLHopf k (Fin n))) :=
  isReductive_of_bialgEquiv (glQuotEquiv k n).symm (isLinearSplit_gl k n).isReductive

/-- **The diagonal torus of `GL_n` is maximal.** -/
theorem isMaxTorusIdeal_glTorus (n : ℕ) :
    IsMaxTorusIdeal k (GLHopf k (Fin n)) (glTorusIdeal k n) :=
  isMaxTorusIdeal_of_iff (glQuotEquiv k n) _ _ (mem_glTorusIdeal_iff k n)
    (isLinearSplit_gl k n).isMaxTorusIdeal

instance isDomain_glTorus (n : ℕ) : IsDomain (GLHopf k (Fin n) ⧸ glTorusIdeal k n) :=
  (isMaxTorusIdeal_glTorus k n).isDomain

instance isDomain_quot_top (n : ℕ) : IsDomain (GLHopf k (Fin n) ⧸ matrixGroupIdeal k (Fin n) ⊤) :=
  (isLinearSplit_gl k n).isDomain

/-- `GL_{n+1}` has type `A_n`, in the presentation of `GL_{n+1}` as the Zariski closure of
`GL_{n+1}(k)`. -/
theorem isOfDynkinType_gl' (n : ℕ) :
    have := (isLinearSplit_gl k (n + 1)).isDomain_torus
    IsOfDynkinType _ (isLinearSplit_gl k (n + 1)).isReductive
      (isLinearSplit_gl k (n + 1)).isMaxTorusIdeal (SimpleDynkinType.A n) := by
  have hs := isLinearSplit_gl k (n + 1)
  have := hs.isDomain_torus
  refine isOfDynkinType_A_of_weights _ _ _ (wtChi hs.closure_eq _ hs.le_wtTorusIdeal)
    hs.mem_rootSet_iff (fun i => (Pi.evalAddMonoidHom (fun _ => ℤ) i).comp
      (AddEquiv.ulift.toAddMonoidHom.comp (wtPsi hs.closure_eq _ hs.le_wtTorusIdeal).toAddMonoidHom))
    fun i j l => ?_
  change (wtPsi hs.closure_eq _ hs.le_wtTorusIdeal (wtChi _ _ _ l)).down i -
    (wtPsi hs.closure_eq _ hs.le_wtTorusIdeal (wtChi _ _ _ l)).down j = _
  rw [wtPsi_wtChi]
  simp [wtVec, glWeights, ClassicalRoots.eps, Pi.single_apply]

/-- **`GL_{n+1}` has type `A_n`** (empty root system for `n = 0`), in every characteristic. -/
theorem isOfDynkinType_gl (n : ℕ) :
    IsOfDynkinType (glTorusIdeal k (n + 1)) (glHopf_isReductive k (n + 1))
      (isMaxTorusIdeal_glTorus k (n + 1)) (SimpleDynkinType.A n) := by
  have := (isLinearSplit_gl k (n + 1)).isDomain_torus
  exact isOfDynkinType_of_iff (glQuotEquiv k (n + 1)) _ _ (mem_glTorusIdeal_iff k (n + 1)) _ _ _ _
    (isOfDynkinType_gl' k n)

end GeneralLinear

/-! ### `SL_n` -/

section SpecialLinear

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- The weights of the diagonal torus of `SL_{n+1}`: `ε_0, …, ε_{n-1}, -∑ ε_i` in `ℤ^n`. -/
def slWeights (n : ℕ) : Fin (n + 1) → (Fin n → ℤ) :=
  Fin.snoc (α := fun _ => Fin n → ℤ) ClassicalRoots.eps (fun _ => -1)

@[simp] lemma slWeights_castSucc (n : ℕ) (i : Fin n) :
    slWeights n i.castSucc = ClassicalRoots.eps i := by simp [slWeights]

@[simp] lemma slWeights_last (n : ℕ) : slWeights n (Fin.last n) = fun _ => -1 := by
  simp [slWeights]

lemma sum_slWeights (n : ℕ) : ∑ i, slWeights n i = 0 := by
  rw [Fin.sum_univ_castSucc]
  funext j
  simp [ClassicalRoots.eps, Finset.sum_apply, Pi.single_apply]

omit [IsAlgClosed k] in
lemma mem_slGroup_iff {n : Type} [Fintype n] [DecidableEq n] (g : Matrix.GeneralLinearGroup n k) :
    g ∈ slGroup k n ↔ (g : Matrix n n k).det = 1 := by
  rw [slGroup, MonoidHom.mem_ker, Units.ext_iff]; rfl

omit [IsAlgClosed k] in
/-- The value of `det` at a point of `GL_n`. -/
lemma glPoint_detPoly {n : Type} [Fintype n] [DecidableEq n] (g : Matrix.GeneralLinearGroup n k) :
    (GLHopf.glPoint g).ofConv (matToGL k n (detPoly k n)) = (g : Matrix n n k).det := by
  calc _ = ((((GLHopf.glPoint g).ofConv.comp (matToGL k n)).toRingHom.mapMatrix
        (genericMatrix k n))).det :=
        RingHom.map_det ((GLHopf.glPoint g).ofConv.comp (matToGL k n)).toRingHom (genericMatrix k n)
    _ = (pointMatrix (GLHopf.glPoint g)).det := by
        congr 1
    _ = _ := by rw [pointMatrix_glPoint]

omit [IsAlgClosed k] in
/-- `(det - 1) ≤ I(SL_n)`. -/
lemma slIdeal_le_slGroupIdeal (n : Type) [Fintype n] [DecidableEq n] :
    slIdeal k n ≤ slGroupIdeal k n := by
  rw [slIdeal, Ideal.span_le]
  rintro _ rfl
  rw [SetLike.mem_coe, slGroupIdeal, matrixGroupIdeal, mem_vanishingIdeal_iff]
  rintro _ ⟨g, hg, rfl⟩
  change (GLHopf.glPoint g).ofConv _ = 0
  rw [map_sub, map_one, glPoint_detPoly, (mem_slGroup_iff k g).1 hg, sub_self]

omit [IsAlgClosed k] in
lemma mem_slGroup_of_kills {n : Type} [Fintype n] [DecidableEq n] {J : Ideal (GLHopf k n)}
    (hJ : slIdeal k n ≤ J) (g : Matrix.GeneralLinearGroup n k)
    (h : KillsIdeal k (GLHopf k n) J (GLHopf.glPoint g)) : g ∈ slGroup k n := by
  have h1 := h _ (hJ (Ideal.subset_span rfl))
  rw [map_sub, map_one, glPoint_detPoly, sub_eq_zero] at h1
  exact (mem_slGroup_iff k g).2 h1

theorem isLinearSplit_sl (n : ℕ) : IsLinearSplit (slGroup k (Fin (n + 1))) (slWeights n) where
  closure_eq := by
    rw [eq_top_iff]
    intro v _
    rw [← ClassicalRoots.sum_smul_eps v]
    exact AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure
        (Set.mem_range.2 ⟨i.castSucc, slWeights_castSucc n i⟩)) _
  injective i j hij := by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        have := congrFun hij j
        simp [ClassicalRoots.eps] at this
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have := congrFun hij i
        simp [ClassicalRoots.eps] at this
      | cast j =>
        have := congrFun hij i
        by_contra hne
        have hne' : i ≠ j := fun h => hne (by rw [h])
        simp [ClassicalRoots.eps, hne'] at this
  mem_of_det_eq g hg h hgh := by
    rw [mem_slGroup_iff] at hg ⊢; rw [hgh, hg]
  mem_of_kills g hg := mem_slGroup_of_kills k (slIdeal_le_slGroupIdeal k _) g hg
  mem_of_torus g hg := mem_slGroup_of_kills k (slIdeal_le_wtTorusIdeal (sum_slWeights n)) g hg
  torus_of_diagonal g hg hoff := by
    have hdet : ∏ i, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i i = 1 := by
      have h1 : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = Matrix.diagonal fun i => g.1 i i := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · rw [Matrix.diagonal_apply_ne _ hab, hoff a b hab]
      rw [← Matrix.det_diagonal, ← h1]
      exact (mem_slGroup_iff k g).1 hg
    have hne : ∀ i, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i i ≠ 0 := fun i =>
      Finset.prod_ne_zero_iff.1 (hdet.trans_ne one_ne_zero) i (Finset.mem_univ i)
    refine killsIdeal_wtTorusIdeal_of_diagonal hoff (fun i => Units.mk0 _ (hne i.castSucc))
      fun a => ?_
    induction a using Fin.lastCases with
    | last =>
      rw [Fin.prod_univ_castSucc] at hdet
      simp only [slWeights_last, zpow_neg, zpow_one, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val,
        Units.coe_prod, Units.val_mk0]
      exact eq_inv_of_mul_eq_one_right hdet
    | cast a =>
      rw [Finset.prod_eq_single a]
      · simp [ClassicalRoots.eps]
      · intro b _ hb; simp [ClassicalRoots.eps, hb]
      · intro ha; exact absurd (Finset.mem_univ a) ha

/-- The ideal of the diagonal torus in the coordinate ring of `SL_{n+1}`. -/
noncomputable abbrev slTorusIdeal (n : ℕ) :
    Ideal (GLHopf k (Fin (n + 1)) ⧸ slGroupIdeal k (Fin (n + 1))) :=
  (wtTorusIdeal.{u} k (slWeights n)).map (Ideal.Quotient.mk (slGroupIdeal k (Fin (n + 1))))

/-- **`SL_n` is connected.** -/
instance isDomain_sl (n : ℕ) : IsDomain (GLHopf k (Fin n) ⧸ slGroupIdeal k (Fin n)) := by
  cases n with
  | zero =>
    have : slGroupIdeal k (Fin 0) = matrixGroupIdeal k (Fin 0) ⊤ := by
      rw [slGroupIdeal, show slGroup k (Fin 0) = ⊤ from
        eq_top_iff.2 fun g _ => (mem_slGroup_iff k g).2 (Matrix.det_isEmpty)]
    rw [this]; infer_instance
  | succ n => exact (isLinearSplit_sl k n).isDomain

/-- **`SL_n` is reductive.** -/
theorem isReductive_sl (n : ℕ) :
    IsReductive k (Spec[k] (GLHopf k (Fin n) ⧸ slGroupIdeal k (Fin n))) := by
  cases n with
  | zero =>
    have : slGroupIdeal k (Fin 0) = matrixGroupIdeal k (Fin 0) ⊤ := by
      rw [slGroupIdeal, show slGroup k (Fin 0) = ⊤ from
        eq_top_iff.2 fun g _ => (mem_slGroup_iff k g).2 (Matrix.det_isEmpty)]
    exact (isReductive_quotient_of_eq _ _ this.symm
      ⟨inferInstance, (isLinearSplit_gl k 0).isReductive⟩).2
  | succ n => exact (isLinearSplit_sl k n).isReductive

/-- **The diagonal torus of `SL_{n+1}` is maximal.** -/
theorem isMaxTorusIdeal_slTorus (n : ℕ) :
    IsMaxTorusIdeal k (GLHopf k (Fin (n + 1)) ⧸ slGroupIdeal k (Fin (n + 1))) (slTorusIdeal k n) :=
  (isLinearSplit_sl k n).isMaxTorusIdeal

instance isDomain_slTorus (n : ℕ) :
    IsDomain ((GLHopf k (Fin (n + 1)) ⧸ slGroupIdeal k (Fin (n + 1))) ⧸ slTorusIdeal k n) :=
  (isMaxTorusIdeal_slTorus k n).isDomain

/-- The homomorphisms `c_i : X(T) → ℤ` separating the weights of `SL_{n+1}`. -/
noncomputable def slCoord (n : ℕ) (i : Fin (n + 1)) : CharLattice k (slTorusIdeal k n) →+ ℤ :=
  (Fin.snoc (α := fun _ => (Fin n → ℤ) →+ ℤ) (fun i => Pi.evalAddMonoidHom (fun _ => ℤ) i) 0 i).comp
    (AddEquiv.ulift.toAddMonoidHom.comp (wtPsi (isLinearSplit_sl k n).closure_eq _
      (isLinearSplit_sl k n).le_wtTorusIdeal).toAddMonoidHom)

lemma slCoord_wtChi (n : ℕ) (i j l : Fin (n + 1)) :
    slCoord k n i (wtChi (isLinearSplit_sl k n).closure_eq _ (isLinearSplit_sl k n).le_wtTorusIdeal l) -
      slCoord k n j
        (wtChi (isLinearSplit_sl k n).closure_eq _ (isLinearSplit_sl k n).le_wtTorusIdeal l) =
      (if i = l then 1 else 0) - (if j = l then 1 else 0) := by
  set hs := isLinearSplit_sl k n
  have h1 : ∀ i, slCoord k n i (wtChi hs.closure_eq _ hs.le_wtTorusIdeal l) =
      Fin.snoc (α := fun _ => (Fin n → ℤ) →+ ℤ) (fun i => Pi.evalAddMonoidHom (fun _ => ℤ) i) 0 i
        (slWeights n l) := by
    intro i
    change Fin.snoc (α := fun _ => (Fin n → ℤ) →+ ℤ) (fun i => Pi.evalAddMonoidHom (fun _ => ℤ) i) 0 i
      (wtPsi hs.closure_eq _ hs.le_wtTorusIdeal (wtChi hs.closure_eq _ hs.le_wtTorusIdeal l)).down = _
    rw [wtPsi_wtChi]; rfl
  have h2 : ∀ i : Fin (n + 1), slCoord k n i (wtChi hs.closure_eq _ hs.le_wtTorusIdeal l) =
      (if i = l then 1 else 0) - (if Fin.last n = l then 1 else 0) := by
    intro i
    rw [h1]
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      induction l using Fin.lastCases with
      | last => simp [(Fin.castSucc_lt_last i).ne]
      | cast l => simp [ClassicalRoots.eps, Pi.single_apply, (Fin.castSucc_lt_last l).ne']
  rw [h2, h2]; ring

/-- **`SL_{n+1}` has type `A_n`** (empty root system for `n = 0`), in every characteristic. -/
theorem isOfDynkinType_sl (n : ℕ) :
    IsOfDynkinType (slTorusIdeal k n) (isReductive_sl k (n + 1)) (isMaxTorusIdeal_slTorus k n)
      (SimpleDynkinType.A n) :=
  isOfDynkinType_A_of_weights _ _ _ _ (isLinearSplit_sl k n).mem_rootSet_iff (slCoord k n)
    (slCoord_wtChi k n)

/-- **`SL_{n+1}` is simply connected.** -/
theorem isSimplyConnected_sl (n : ℕ) :
    IsSimplyConnected (slTorusIdeal k n) (isReductive_sl k (n + 1)) (isMaxTorusIdeal_slTorus k n) := by
  have hs := isLinearSplit_sl k n
  let ψ := wtPsi hs.closure_eq _ hs.le_wtTorusIdeal
  refine isSimplyConnected_A_of_weights _ _ _ _ hs.mem_rootSet_iff (slCoord k n)
    (slCoord_wtChi k n) ?_ ?_
  · have h1 : Set.range (wtChi hs.closure_eq _ hs.le_wtTorusIdeal) =
        ψ.symm '' Set.range (wtVec.{u} (slWeights n)) := by
      rw [← Set.range_comp]
      congr 1; funext i
      exact (ψ.symm_apply_eq.2 (wtPsi_wtChi hs.closure_eq _ hs.le_wtTorusIdeal i).symm).symm
    have h2 := AddMonoidHom.map_closure ψ.symm.toAddMonoidHom (Set.range (wtVec.{u} (slWeights n)))
    rw [closure_range_wtVec hs.closure_eq, AddSubgroup.map_top_of_surjective _ ψ.symm.surjective] at h2
    rw [h1]; exact h2.symm
  · apply ψ.injective
    rw [map_sum, map_zero, Finset.sum_congr rfl fun i _ =>
      wtPsi_wtChi hs.closure_eq _ hs.le_wtTorusIdeal i]
    have h3 := congrArg (AddEquiv.ulift.symm : (Fin n → ℤ) ≃+ DiagM.{u} n) (sum_slWeights n)
    rw [map_sum, map_zero] at h3
    exact h3

end SpecialLinear

end GroupScheme
end AlgebraicGeometry
