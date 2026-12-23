/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.MatrixGroup.DynamicBlocks
import AlgGroups.Structure.MatrixGroup.Reductive
import AlgGroups.Structure.MatrixGroup.RootSpaces
import AlgGroups.Structure.Subgroups.SubgroupClass
import CompleteReducibility.ClassicalGCR
import CompleteReducibility.LeviConjugate
import CompleteReducibility.UnipotentConjugacy

/-!
# Complete reducibility in `SL_n`

* `isReductive_slGroupIdeal`: `SL_n` is reductive, for an arbitrary finite index type;
* `sl_iff`: a closed subgroup of `SL_n` is `SL_n`-cr iff it is `GL_n`-cr;
* `isCRInClosed_slGroupIdeal_iff`: it is `SL_n`-cr iff the natural module is semisimple.

Nothing is assumed. The usual reference for `sl_iff` is Bate, Martin and Röhrle, J. reine angew. Math. 621 (2008),
Proposition 2.8. Here some power of a cocharacter of `GL_n` times a central cocharacter lies in `SL_n` and defines the same
subgroups `P_λ`, `L_λ` and `Q_λ`, and `Q_λ ≤ SL_n`.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SpecialLinear

theorem pm_eq {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    (x : WithConv (GLHopf k n →ₐ[k] k)) :
    ((GLHopf.pointsEquiv k k n x : Matrix.GeneralLinearGroup n k) : Matrix n n k) = pointMatrix x := by
  ext i j
  rfl

/-- A point of `GL_n` lies in `SL_n` iff its matrix has determinant one. -/
theorem kills_sl_iff {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    (x : WithConv (GLHopf k n →ₐ[k] k)) :
    KillsIdeal k (GLHopf k n) (slGroupIdeal k n) x ↔ (pointMatrix x).det = 1 := by
  constructor
  · intro h
    rw [← pm_eq]
    exact det_eq_one_of_killsIdeal_slGroupIdeal k n x h
  · intro h a ha
    have hx : x ∈ matrixPoints k n (slGroup k n) := by
      have : GLHopf.pointsEquiv k k n x ∈ slGroup k n := by
        rw [slGroup, MonoidHom.mem_ker]
        ext
        simpa [pm_eq] using h
      exact ⟨_, this, (GLHopf.pointsEquiv k k n).symm_apply_apply x⟩
    exact ha x hx

theorem pm_mul {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    (x y : WithConv (GLHopf k n →ₐ[k] k)) :
    pointMatrix (x * y) = pointMatrix x * pointMatrix y := by
  rw [← pm_eq, ← pm_eq, ← pm_eq, map_mul]; rfl

theorem det_conj {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    (g x : WithConv (GLHopf k n →ₐ[k] k)) :
    (pointMatrix (g⁻¹ * x * g)).det = (pointMatrix x).det := by
  have h : (pointMatrix g⁻¹).det * (pointMatrix g).det = 1 := by
    rw [← Matrix.det_mul, ← pm_mul, inv_mul_cancel, ← pm_eq, map_one]; simp
  rw [pm_mul, pm_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, h, one_mul]

/-- Block unitriangular matrices have determinant one. -/
theorem det_blockUni {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    (ν : n → ℤ) (M : Matrix n n k) (h1 : ∀ i j, ν i < ν j → M i j = 0)
    (h2 : ∀ i j, ν i = ν j → M i j = if i = j then 1 else 0) : M.det = 1 := by
  have hb : M.BlockTriangular (fun i => OrderDual.toDual (ν i)) := fun i j hij => h1 i j hij
  rw [hb.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : M.toSquareBlock (fun i => OrderDual.toDual (ν i)) a = 1 := by
    ext i j
    have hij : ν i = ν j := by
      have := i.2.trans j.2.symm
      exact this
    simp [h2 _ _ hij, Matrix.one_apply, Subtype.ext_iff]
  rw [this, Matrix.det_one]

theorem conj_unip_iff {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
    (g : WithConv (A →ₐ[k] k)) (c : Cocharacter k (Spec[k] A))
    (x : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (dynamicUnipotentIdeal k A (cocharConj g c)) x ↔
      KillsIdeal k A (dynamicUnipotentIdeal k A c) (g⁻¹ * x * g) := by
  rw [dynamicUnipotentIdeal_cocharConj]
  have key : ∀ a, (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) = x.ofConv a := fun a => by
    rw [ofConv_conjAlgEquiv_apply]; congr 2; group
  constructor
  · intro h b hb
    obtain ⟨a, rfl⟩ := (conjAlgEquiv g).surjective b
    rw [key]
    exact h a hb
  · intro h a ha
    rw [← key]
    exact h _ ha

theorem exists_diag {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    (c : Cocharacter k (Spec[k] (GLHopf k n))) :
    ∃ (g : WithConv (GLHopf k n →ₐ[k] k)) (ν : n → ℤ), c = cocharConj g (GL.cocharOfWeights k ν) := by
  obtain ⟨g, w, h⟩ := GL.exists_conj_cocharOfWeights k c
  exact ⟨(GLHopf.pointsEquiv k k n).symm g, w, h⟩

/-- `Q_λ(GL_n) ≤ SL_n`. -/
theorem unip_det {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    (c : Cocharacter k (Spec[k] (GLHopf k n))) (x : WithConv (GLHopf k n →ₐ[k] k))
    (hx : KillsIdeal k (GLHopf k n) (dynamicUnipotentIdeal k (GLHopf k n) c) x) :
    KillsIdeal k (GLHopf k n) (slGroupIdeal k n) x := by
  obtain ⟨g, ν, rfl⟩ := exists_diag c
  rw [conj_unip_iff, killsIdeal_dynamicUnipotentIdeal_cocharOfWeights_iff] at hx
  rw [kills_sl_iff, ← det_conj g]
  exact det_blockUni ν _ hx.1 hx.2

/-- A conjugate of a diagonal cocharacter of weight sum zero is a cocharacter of `SL_n`. -/
theorem factors_sl {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
    (g : WithConv (GLHopf k n →ₐ[k] k)) (ν : n → ℤ) (h0 : ∑ i, ν i = 0) :
    CocharFactorsThrough (slGroupIdeal k n) (cocharConj g (GL.cocharOfWeights k ν)) := by
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  intro lam
  rw [cocharEval_cocharConj, kills_sl_iff, ← det_conj g]
  have hw : CocharFactorsThrough (wtTorusIdeal.{u} k (fun i : n => fun _ : Fin 1 => ν i))
      (GL.cocharOfWeights k ν) :=
    cocharFactorsThrough_cocharOfWeights_wt (fun _ => 1) ν (by simp) _ le_rfl
  have hsum : ∑ i, (fun i : n => fun _ : Fin 1 => ν i) i = 0 := by
    ext j; simpa using h0
  have h1 := (cocharFactorsThrough_iff_forall_cocharEval _ _).1 hw lam
  have h2 := h1 _ (slIdeal_le_wtTorusIdeal hsum (Ideal.subset_span rfl))
  rw [map_sub, map_one, eval_detPoly, pm_eq, sub_eq_zero] at h2
  have e : g⁻¹ * (g * cocharEval (GL.cocharOfWeights k ν) lam * g⁻¹) * g =
      cocharEval (GL.cocharOfWeights k ν) lam := by group
  rw [e, h2]

/-- **`SL_n` is reductive**, for an arbitrary finite index type: its natural module is irreducible. -/
theorem isReductive_slGroupIdeal (k : Type u) [Field k] [IsAlgClosed k] (n : Type) [Fintype n] [DecidableEq n] :
    IsReductive k (Spec[k] (GLHopf k n ⧸ slGroupIdeal k n)) := by
  refine isReductive_of_semisimple_natural (slGroupIdeal k n) fun W hW => ?_
  by_cases h0 : W = ⊥
  · exact ⟨⊤, h0 ▸ isCompl_bot_top, fun _ _ _ _ => Submodule.mem_top⟩
  suffices htop : W = ⊤ by
    refine ⟨⊥, htop ▸ isCompl_top_bot, fun g _ w hw => ?_⟩
    rw [Submodule.mem_bot] at hw ⊢
    rw [hw, Matrix.mulVec_zero]
  -- `W` is stable under transvections
  have htr : ∀ i j, i ≠ j → ∀ w ∈ W, w j • (Pi.single i 1 : n → k) ∈ W := fun i j hij w hw => by
    have hdet : (Matrix.transvection i j (1 : k)).det = 1 := Matrix.det_transvection_of_ne i j hij 1
    let g : Matrix.GeneralLinearGroup n k :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j (1 : k)) (by rw [hdet]; exact one_ne_zero)
    have hpm : pointMatrix ((GLHopf.pointsEquiv k k n).symm g) = Matrix.transvection i j (1 : k) := by
      rw [← pm_eq, MulEquiv.apply_symm_apply]; rfl
    have h := hW ((GLHopf.pointsEquiv k k n).symm g) ((kills_sl_iff _).2 (by rw [hpm, hdet])) w hw
    rw [hpm, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec] at h
    have h2 := W.sub_mem h hw
    rw [add_sub_cancel_left] at h2
    convert h2 using 1
    ext l
    by_cases hl : l = i
    · subst hl; simp [Matrix.single_mulVec]
    · simp [Matrix.single_mulVec, hl]
  obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.1 h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  have hne : ∀ j, j ≠ i → (Pi.single j 1 : n → k) ∈ W := fun j hj => by
    have := W.smul_mem (w i)⁻¹ (htr j i hj w hw)
    rwa [smul_smul, inv_mul_cancel₀ hi, one_smul] at this
  have hall : ∀ j, (Pi.single j 1 : n → k) ∈ W := fun j => by
    by_cases hj : j = i
    · subst hj
      by_cases hex : ∃ l, l ≠ j
      · obtain ⟨l, hl⟩ := hex
        simpa using htr j l hl.symm _ (hne l hl)
      · push Not at hex
        have : w = w j • (Pi.single j 1 : n → k) := by
          ext l; rw [hex l]; simp
        rw [this] at hw
        have := W.smul_mem (w j)⁻¹ hw
        rwa [smul_smul, inv_mul_cancel₀ hi, one_smul] at this
    · exact hne j hj
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ' v]
  exact W.sum_mem fun j _ => W.smul_mem _ (by simpa [Pi.single_apply, eq_comm] using hall j)

/-- A closed subgroup of `SL_n` is `SL_n`-cr iff it is `GL_n`-cr. -/
theorem sl_iff {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
    (K' : Ideal (GLHopf k n ⧸ slGroupIdeal k n)) [K'.IsHopfIdeal k] :
    IsCRInClosed k n (slGroupIdeal k n) K' ↔ IsCRInGL k n (slGroupIdeal k n) K' := by
  constructor
  · intro h
    refine isGCompletelyReducible_of_forall_conj_le_leviSubgroup fun c hc => ?_
    obtain ⟨g, ν, rfl⟩ := exists_diag c
    by_cases hN : IsEmpty n
    · refine ⟨1, one_mem _, ?_⟩
      intro y _
      have : y = 1 := (GLHopf.pointsEquiv k k n).injective (Units.ext (Subsingleton.elim _ _))
      rw [this]; exact one_mem _
    rw [not_isEmpty_iff] at hN
    have hNpos : (0:ℤ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    -- replace `λ` by `λ ^ n` times a central cocharacter, to land in `SL_n`
    let ν' : n → ℤ := fun i => Fintype.card n * ν i - ∑ j, ν j
    have hlt : ∀ i j, ν' i < ν' j ↔ ν i < ν j := fun i j => by
      simp only [ν', sub_lt_sub_iff_right]; exact mul_lt_mul_iff_right₀ hNpos
    have heq : ∀ i j, ν' i = ν' j ↔ ν i = ν j := fun i j => by
      simp only [ν', sub_left_inj]; exact mul_right_inj' hNpos.ne'
    have h0 : ∑ i, ν' i = 0 := by
      simp [ν', Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hf := factors_sl g ν' h0
    obtain ⟨v, hv, hvl⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible
      (isReductive_slGroupIdeal k n) (cocharRestrict _ _ hf) (Y := killSubgroup K') (by
        intro y hy
        rw [← killsIdeal_parabolic_iff, ← map_mk_dynamicParabolicIdeal, killsIdeal_map_mk_iff,
          killsIdeal_dynamicParabolicIdeal_cocharConj_iff,
          killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff]
        have := hc (Subgroup.mem_map_of_mem _ hy)
        rw [← killsIdeal_parabolic_iff, killsIdeal_dynamicParabolicIdeal_cocharConj_iff,
          killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff] at this
        exact fun i j hij => this i j ((hlt i j).1 hij)) h
    refine ⟨(kPointsPullHom (Bialgebra.Quotient.mkBialgHom (slGroupIdeal k n)) v)⁻¹, inv_mem ?_, ?_⟩
    · rw [← killsIdeal_unipotent_iff, ← map_mk_dynamicUnipotentIdeal, killsIdeal_map_mk_iff,
        conj_unip_iff, killsIdeal_dynamicUnipotentIdeal_cocharOfWeights_iff] at hv
      rw [← killsIdeal_unipotent_iff, conj_unip_iff,
        killsIdeal_dynamicUnipotentIdeal_cocharOfWeights_iff]
      exact ⟨fun i j hij => hv.1 i j ((hlt i j).2 hij), fun i j hij => hv.2 i j ((heq i j).2 hij)⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have := hvl y hy
      rw [← killsIdeal_levi_iff, ← map_mk_dynamicLeviIdeal, killsIdeal_map_mk_iff,
        killsIdeal_dynamicLeviIdeal_cocharConj_iff,
        killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff] at this
      rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_cocharConj_iff,
        killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff]
      intro i j hij
      have h3 := this i j (fun h => hij ((heq i j).1 h))
      simpa [map_mul, map_inv] using h3
  · intro h
    refine isGCompletelyReducible_quotient_of_forall_conj_le_leviSubgroup _ _ fun c _ hc => ?_
    obtain ⟨v, hv, hvl⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible
      (isReductive_GLScheme k n) c hc h
    have hv' := inv_mem hv
    rw [← killsIdeal_unipotent_iff] at hv'
    refine ⟨v⁻¹, ?_, ?_⟩
    · have h1 := unip_det c _ hv'
      intro a ha
      have : slGroupIdeal k n ⊔ dynamicUnipotentIdeal k (GLHopf k n) c ≤
          RingHom.ker (v⁻¹).ofConv.toRingHom := sup_le (fun a ha => h1 a ha) (fun a ha => hv' a ha)
      exact this ha
    · rintro _ ⟨y, hy, rfl⟩
      simpa using hvl y hy

/-- **Complete reducibility in `SL(V)`**: a closed subgroup of `SL(V)` is `SL(V)`-completely reducible iff `V` is a semisimple
module for it. Nothing is assumed. -/
theorem isCRInClosed_slGroupIdeal_iff {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
    (K' : Ideal (GLHopf k n ⧸ slGroupIdeal k n)) [K'.IsHopfIdeal k] :
    IsCRInClosed k n (slGroupIdeal k n) K' ↔
      (GL.representation k (pullMatrixGroup k n (slGroupIdeal k n) K')).IsSemisimpleRepresentation :=
  (sl_iff K').trans (isCRInGL_iff_isSemisimpleRepresentation ..)

end SpecialLinear
end GroupScheme
end AlgebraicGeometry
