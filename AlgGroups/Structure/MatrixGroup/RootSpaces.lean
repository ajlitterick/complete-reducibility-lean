/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.MatrixGroup.WeightTorus
import AlgGroups.Foundations.MatrixGroup.Curves

/-!
# Root spaces of a matrix group containing a diagonal torus

Let `G = Spec (GLHopf k n ⧸ J)` be a closed subgroup of `GL_n` containing the diagonal torus
`T = wtTorusIdeal w` (so `J ≤ wtTorusIdeal w`), with `T`-weights `w_i ∈ ℤ^r` on `k^n`.
Write `χ_i ∈ X(T)` for the character corresponding to `w_i` (`wtCharEquiv`).

* `diagConjCoeff_glX`: for a bialgebra map `π : GLHopf k n → A` and a diagonalisable
  `φ : A → k[M]` with `φ(π X_ij) = δ_ij e_{χ_i}` (`IsDiagWeights`),
  `diagConjCoeff φ m (π X_ij) = [m = χ_i - χ_j] π X_ij`.
* `exists_isDiagWeights`, `wtPsi`, `wtChi`: `X(T) ≃ ℤ^r` with `χ_i ↦ w_i`, and `IsDiagWeights`.
* `torusWeightProj_wt_glX`: `(proj_α D)(X_ij) = [α = χ_i - χ_j] D(X_ij)`.
* `mem_rootSet_wt_iff`, `mem_rootSet_wt_iff_matrix`, `mem_rootSet_wt_iff_psi`: `α ∈ rootSet ↔ α ≠ 0 ∧`
  some `X ∈ Lie G ≤ gl_n` (`InLieOf J X`) has a nonzero entry `X_ij` of weight `α = w_i - w_j`.
* `rootSet_subset_wt_sub`, `mem_rootSet_of_inLieOf`: upper bound and lower bound.
* `inLieOf_curve`, `inLieOf_curve_identity`: tangent vectors of polynomial curves in `S` lie in `Lie`.
* `sl2_rootSet_wtPsi`: acceptance test, `rootSet(SL_2) = {±2e₁}`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section ConvEntries

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {A : Type u} [CommRing A] [HopfAlgebra k A]

lemma comul_map_glX (π : GLHopf k n →ₐc[k] A) (i j : n) :
    Coalgebra.comul (R := k) (π (glX k n i j)) =
      ∑ l : n, π (glX k n i l) ⊗ₜ[k] π (glX k n l j) := by
  have h := LinearMap.congr_fun π.map_comp_comul (glX k n i j)
  simp only [LinearMap.comp_apply] at h
  refine h.symm.trans ?_
  change TensorProduct.map π.toLinearMap π.toLinearMap (glComul k n (glX k n i j)) = _
  rw [glComul_glX, map_sum]
  rfl

lemma counit_map_glX (π : GLHopf k n →ₐc[k] A) (i j : n) :
    Coalgebra.counit (R := k) (π (glX k n i j)) = if i = j then 1 else 0 := by
  have h := LinearMap.congr_fun π.counit_comp (glX k n i j)
  simp only [LinearMap.comp_apply] at h
  refine h.trans ?_
  change glCounit k n (glX k n i j) = _
  rw [glCounit_glX]

/-- The convolution product evaluated on a matrix entry is the matrix product of the entries. -/
lemma convMul_map_glX {T : Type u} [CommRing T] [Algebra k T] (π : GLHopf k n →ₐc[k] A)
    (f g : WithConv (A →ₐ[k] T)) (i j : n) :
    (f * g).ofConv (π (glX k n i j)) =
      ∑ l : n, f.ofConv (π (glX k n i l)) * g.ofConv (π (glX k n l j)) := by
  let 𝓡 : Coalgebra.Repr k (π (glX k n i j)) n :=
    { index := Finset.univ
      left := fun l => π (glX k n i l)
      right := fun l => π (glX k n l j)
      eq := (comul_map_glX π i j).symm }
  have := Coalgebra.Repr.convMul_apply 𝓡 (toConv f.ofConv.toLinearMap)
    (toConv g.ofConv.toLinearMap)
  rw [← AlgHom.toLinearMap_convMul] at this
  exact this

end ConvEntries

section ConjEntries

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {A : Type u} [CommRing A] [HopfAlgebra k A] {M : Type u} [AddCommGroup M]
  (π : GLHopf k n →ₐc[k] A) (φ : A →ₐc[k] AddMonoidAlgebra k M) (χ : n → M)

/-- The weights `χ_i` of a diagonalisable morphism on the matrix entries: `φ(π X_ij) = δ_ij e_{χ_i}`. -/
def IsDiagWeights : Prop :=
  ∀ i j, φ (π (glX k n i j)) = if i = j then AddMonoidAlgebra.single (χ i) (1 : k) else 0

variable {π φ χ}

lemma diagCharT_glX (h : IsDiagWeights π φ χ) (i j : n) :
    (diagCharT A φ).ofConv (π (glX k n i j)) =
      if i = j then AddMonoidAlgebra.single (χ i) (1 : A) else 0 := by
  change AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ (π (glX k n i j))) = _
  rw [h i j]
  split_ifs
  · rw [AddMonoidAlgebra.mapAlgHom_single]; simp
  · simp

lemma diagCharT_inv_glX (h : IsDiagWeights π φ χ) (i j : n) :
    ((diagCharT A φ)⁻¹).ofConv (π (glX k n i j)) =
      if i = j then AddMonoidAlgebra.single (-χ i) (1 : A) else 0 := by
  have h1 := convMul_map_glX π ((diagCharT A φ)⁻¹) (diagCharT A φ) i j
  rw [inv_mul_cancel] at h1
  rw [Finset.sum_eq_single j] at h1
  · rw [diagCharT_glX h j j, ite_eq_left rfl] at h1
    have h2 : (1 : WithConv (A →ₐ[k] AddMonoidAlgebra A M)).ofConv (π (glX k n i j)) =
        if i = j then 1 else 0 := by
      change algebraMap k _ (Coalgebra.counit (R := k) (π (glX k n i j))) = _
      rw [counit_map_glX]
      split_ifs
      · exact (map_one (algebraMap k (AddMonoidAlgebra A M))).trans rfl
      · simp
    rw [h2] at h1
    have e : (AddMonoidAlgebra.single (χ j) (1 : A) * AddMonoidAlgebra.single (-χ j) (1 : A) :
        AddMonoidAlgebra A M) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
    calc ((diagCharT A φ)⁻¹).ofConv (π (glX k n i j))
        = ((diagCharT A φ)⁻¹).ofConv (π (glX k n i j)) *
            (AddMonoidAlgebra.single (χ j) (1 : A) * AddMonoidAlgebra.single (-χ j) (1 : A)) := by
          rw [e, mul_one]
      _ = (if i = j then 1 else 0) * AddMonoidAlgebra.single (-χ j) (1 : A) := by
          rw [← mul_assoc, h1]
      _ = _ := by
          by_cases hij : i = j
          · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
          · rw [ite_eq_right hij, ite_eq_right hij, zero_mul]
  · intro l _ hl
    rw [diagCharT_glX h l j, ite_eq_right hl, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Conjugation by a diagonalisable morphism on matrix entries.** -/
lemma diagUnivOrbit_glX (h : IsDiagWeights π φ χ) (i j : n) :
    diagUnivOrbit φ (π (glX k n i j)) =
      AddMonoidAlgebra.single (χ i - χ j) (π (glX k n i j)) := by
  have e : diagUnivOrbit φ = (diagCharT A φ * convPost k A AddMonoidAlgebra.singleZeroAlgHom
      (WithConv.toConv (AlgHom.id k A)) * (diagCharT A φ)⁻¹).ofConv := by
    rfl
  rw [e, convMul_map_glX π, Finset.sum_eq_single j]
  · rw [diagCharT_inv_glX h j j, ite_eq_left rfl, convMul_map_glX π, Finset.sum_eq_single i]
    · rw [diagCharT_glX h i i, ite_eq_left rfl]
      rw [convPost_ofConv_apply]
      change AddMonoidAlgebra.single (χ i) (1 : A) *
        AddMonoidAlgebra.singleZeroAlgHom (π (glX k n i j)) *
        AddMonoidAlgebra.single (-χ j) (1 : A) = _
      rw [show (AddMonoidAlgebra.singleZeroAlgHom (π (glX k n i j)) : AddMonoidAlgebra A M) =
        AddMonoidAlgebra.single 0 (π (glX k n i j)) from rfl]
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      simp [sub_eq_add_neg]
    · intro l _ hl
      rw [diagCharT_glX h i l, ite_eq_right (Ne.symm hl), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro l _ hl
    rw [diagCharT_inv_glX h l j, ite_eq_right hl, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

open Classical in
lemma diagConjCoeff_glX (h : IsDiagWeights π φ χ) (m : M) (i j : n) :
    diagConjCoeff φ m (π (glX k n i j)) =
      if m = χ i - χ j then π (glX k n i j) else 0 := by
  change (diagUnivOrbit φ (π (glX k n i j))).coeff m = _
  rw [diagUnivOrbit_glX h]
  rw [AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply]

end ConjEntries

section Weights

variable (k : Type u) [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
  (w : n → (Fin r → ℤ))

instance isHopfIdeal_map_wtTorusIdeal (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k] :
    ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)).IsHopfIdeal k :=
  isHopfIdeal_map_mk J _

/-- The composite `GL_n-coordinate ring → A → A / I'`, `A = GLHopf ⧸ J`, `I' = image of T`. -/
noncomputable def wtQuotHom (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k] :
    GLHopf k n →ₐc[k] ((GLHopf k n ⧸ J) ⧸ (wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)) :=
  (Bialgebra.Quotient.mkBialgHom (R := k) ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))).comp
    (Bialgebra.Quotient.mkBialgHom (R := k) J)

/-- `GL_n/T ≃ A/I'` as bialgebras (for `J ≤ wtTorusIdeal`). -/
noncomputable def wtQuotEquiv (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k]
    (hJ : J ≤ wtTorusIdeal.{u} k w) :
    (GLHopf k n ⧸ wtTorusIdeal.{u} k w) ≃ₐc[k]
      ((GLHopf k n ⧸ J) ⧸ (wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)) :=
  quotBialgEquivOfSurjective _ (wtQuotHom k w J)
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    (fun a => Ideal.Quotient.eq_zero_iff_mem.trans (by
      change a ∈ Ideal.comap (Ideal.Quotient.mk J) ((wtTorusIdeal.{u} k w).map
        (Ideal.Quotient.mk J)) ↔ a ∈ wtTorusIdeal.{u} k w
      rw [comap_map_mk_of_le hJ]))

omit [IsAlgClosed k] in
lemma wtQuotEquiv_mk (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k]
    (hJ : J ≤ wtTorusIdeal.{u} k w) (a : GLHopf k n) :
    wtQuotEquiv k w J hJ (Ideal.Quotient.mk _ a) = wtQuotHom k w J a := rfl

variable {k w}

lemma wtGroupLike_val (hw : AddSubgroup.closure (Set.range w) = ⊤) (i : n) :
    (Additive.toMul ((wtCharEquiv.{u} k hw).symm (wtVec.{u} w i))).val =
      Ideal.Quotient.mk (wtTorusIdeal.{u} k w) (glX k n i i) := by
  have h : wtTorusEquiv k hw (Ideal.Quotient.mk _ (glX k n i i)) =
      AddMonoidAlgebra.single (wtVec.{u} w i) (1 : k) := by
    rw [wtTorusEquiv_mk]
    change GLHopf.latticeBialgHom k (wtVec.{u} w) (glX k n i i) = _
    rw [GLHopf.latticeBialgHom_glX, ite_eq_left rfl]
  exact (wtTorusEquiv k hw).symm_apply_eq.2 h.symm

lemma mk_glX_eq_zero
    {k : Type u} [Field k] [IsAlgClosed k]
    {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
    (i j : n) (hij : i ≠ j) (w : n → (Fin r → ℤ)) :
    Ideal.Quotient.mk (wtTorusIdeal.{u} k w) (glX k n i j) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_wtTorusIdeal]
  change GLHopf.latticeBialgHom k (wtVec.{u} w) (glX k n i j) = 0
  rw [GLHopf.latticeBialgHom_glX, ite_eq_right hij]

end Weights

section ExistsWeights

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
  {w : n → (Fin r → ℤ)}

/-- **The characters `χ_i` of the diagonal torus.** For `T = wtTorusIdeal w ≥ J` the torus of
`G = Spec (GLHopf ⧸ J)` has `X(T) ≃ ℤ^r` (via `ψ`) and the comorphism `torusChar` sends `X_ij` to
`δ_ij e_{χ_i}`, with `ψ χ_i = w_i`. -/
theorem exists_isDiagWeights (hw : AddSubgroup.closure (Set.range w) = ⊤)
    (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k] (hJ : J ≤ wtTorusIdeal.{u} k w) :
    ∃ (ψ : CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)) ≃+ DiagM.{u} r)
      (χ : n → CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))),
      (∀ i, ψ (χ i) = wtVec.{u} w i) ∧
      IsDiagWeights (Bialgebra.Quotient.mkBialgHom (R := k) J)
        (torusChar ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))
          (isTorusIdeal_map_wtTorusIdeal k hw J hJ).isTorus) χ := by
  let e := wtQuotEquiv k w J hJ
  let E := MulEquiv.toAdditive (groupLikeMulEquiv e)
  refine ⟨E.symm.trans (wtCharEquiv k hw), fun i => E ((wtCharEquiv k hw).symm (wtVec w i)),
    fun i => by simp, fun i j => ?_⟩
  rw [torusChar_apply]
  change torusCharEquiv _ _ (wtQuotHom k w J (glX k n i j)) = _
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have h1 : wtQuotHom k w J (glX k n i i) =
        (groupLikeMap e.toBialgHom (Additive.toMul ((wtCharEquiv k hw).symm (wtVec w i)))).val := by
      change wtQuotHom k w J (glX k n i i) = e _
      rw [wtGroupLike_val hw]; rfl
    rw [h1, torusCharEquiv_groupLike]
    rfl
  · rw [ite_eq_right hij]
    have h1 : wtQuotHom k w J (glX k n i j) = 0 := by
      change e (Ideal.Quotient.mk _ (glX k n i j)) = 0
      rw [mk_glX_eq_zero i j hij w, map_zero]
    rw [h1, map_zero]

end ExistsWeights

section RootSet

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
  {w : n → (Fin r → ℤ)} (hw : AddSubgroup.closure (Set.range w) = ⊤)
  (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k] (hJ : J ≤ wtTorusIdeal.{u} k w)

/-- `X(T) ≃ ℤ^r` for the torus `T` of `G = Spec (GLHopf ⧸ J)` (image of `wtTorusIdeal`). -/
noncomputable def wtPsi :
    CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)) ≃+ DiagM.{u} r :=
  (exists_isDiagWeights hw J hJ).choose

/-- The character `χ_i ∈ X(T)` of the `i`-th diagonal entry. -/
noncomputable def wtChi (i : n) :
    CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)) :=
  (exists_isDiagWeights hw J hJ).choose_spec.choose i

lemma wtPsi_wtChi (i : n) : wtPsi hw J hJ (wtChi hw J hJ i) = wtVec.{u} w i :=
  (exists_isDiagWeights hw J hJ).choose_spec.choose_spec.1 i

lemma isDiagWeights_wtChi :
    IsDiagWeights (Bialgebra.Quotient.mkBialgHom (R := k) J)
      (torusChar ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))
        (isTorusIdeal_map_wtTorusIdeal k hw J hJ).isTorus) (wtChi hw J hJ) :=
  (exists_isDiagWeights hw J hJ).choose_spec.choose_spec.2

omit [IsAlgClosed k] in
/-- A point derivation of `GLHopf ⧸ J` vanishing on all `X_ij` is zero. -/
lemma pointDerivation_quot_eq_zero (E : PointDerivation k (GLHopf k n ⧸ J))
    (h : ∀ i j, E (Ideal.Quotient.mk J (glX k n i j)) = 0) : E = 0 := by
  have h1 : (pointDerivationQuotEquiv (k := k) J E).1 = 0 := by
    apply PointDerivation.glToMatrix_injective
    ext i j
    exact h i j
  have h2 : pointDerivationQuotEquiv (k := k) J E = pointDerivationQuotEquiv (k := k) J 0 :=
    Subtype.ext (by rw [h1]; rfl)
  exact (pointDerivationQuotEquiv (k := k) J).injective h2

open Classical in
/-- **Weight projections on matrix entries.** -/
lemma torusWeightProj_wt_glX (α : CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)))
    (D : PointDerivation k (GLHopf k n ⧸ J)) (i j : n) :
    torusWeightProj ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))
        (isTorusIdeal_map_wtTorusIdeal k hw J hJ).isTorus α D (Ideal.Quotient.mk J (glX k n i j)) =
      if α = wtChi hw J hJ i - wtChi hw J hJ j then D (Ideal.Quotient.mk J (glX k n i j)) else 0 := by
  rw [torusWeightProj_apply]
  have := diagConjCoeff_glX (isDiagWeights_wtChi hw J hJ) α i j
  change D (diagConjCoeff _ α ((Bialgebra.Quotient.mkBialgHom (R := k) J) (glX k n i j))) = _
  classical
  rw [this]
  split_ifs <;> simp

open Classical in
/-- **Roots of a matrix group in terms of matrix entries.** `α ∈ Φ(G, T)` iff `α ≠ 0` and some
`D ∈ Lie G` has a nonzero entry `D(X_ij)` with `α = χ_i - χ_j`. -/
theorem mem_rootSet_wt_iff
    (α : CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))) :
    α ∈ rootSet ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))
        (isTorusIdeal_map_wtTorusIdeal k hw J hJ).isTorus ↔
      α ≠ 0 ∧ ∃ (D : PointDerivation k (GLHopf k n ⧸ J)) (i j : n),
        α = wtChi hw J hJ i - wtChi hw J hJ j ∧ D (Ideal.Quotient.mk J (glX k n i j)) ≠ 0 := by
  classical
  rw [mem_rootSet_iff]
  refine and_congr_right fun _ => ?_
  rw [Ne, Submodule.eq_bot_iff, not_forall]
  simp only [not_imp]
  constructor
  · rintro ⟨E, hE, hne⟩
    rw [mem_pdWeightSpace_iff] at hE
    by_contra hcon
    push Not at hcon
    apply hne
    apply pointDerivation_quot_eq_zero J
    intro i j
    rw [← hE, torusWeightProj_wt_glX hw J hJ]
    split_ifs with h
    · exact hcon E i j h
    · rfl
  · rintro ⟨D, i, j, hα, hD⟩
    refine ⟨torusWeightProj _ _ α D, torusWeightProj_mem_pdWeightSpace _ _ α D, fun h0 => hD ?_⟩
    have := torusWeightProj_wt_glX hw J hJ α D i j
    rw [h0, ite_eq_left hα] at this
    exact this.symm

end RootSet

section RootSetMatrix

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
  {w : n → (Fin r → ℤ)} (hw : AddSubgroup.closure (Set.range w) = ⊤)
  (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k] (hJ : J ≤ wtTorusIdeal.{u} k w)

/-- A matrix `X ∈ gl_n(k)` lies in `Lie G`, `G = Spec (GLHopf ⧸ J)`, iff `glOfMatrix X` kills `J`. -/
def InLieOf (X : Matrix n n k) : Prop := ∀ f ∈ J, PointDerivation.glOfMatrix X f = 0

variable {J}

omit [IsAlgClosed k] in
lemma exists_inLieOf_of_pointDerivation (D : PointDerivation k (GLHopf k n ⧸ J)) :
    ∃ X : Matrix n n k, InLieOf J X ∧ ∀ i j, X i j = D (Ideal.Quotient.mk J (glX k n i j)) := by
  let E := pointDerivationQuotEquiv (k := k) J D
  refine ⟨PointDerivation.glToMatrix E.1, ?_, fun i j => rfl⟩
  have h : PointDerivation.glOfMatrix (PointDerivation.glToMatrix E.1) = E.1 :=
    PointDerivation.glToMatrix_injective (PointDerivation.glToMatrix_glOfMatrix _)
  intro f hf
  rw [h]; exact E.2 f hf

omit [IsAlgClosed k] in
lemma exists_pointDerivation_of_inLieOf {X : Matrix n n k} (hX : InLieOf J X) :
    ∃ D : PointDerivation k (GLHopf k n ⧸ J),
      ∀ i j, D (Ideal.Quotient.mk J (glX k n i j)) = X i j := by
  refine ⟨(pointDerivationQuotEquiv (k := k) J).symm ⟨PointDerivation.glOfMatrix X, hX⟩,
    fun i j => ?_⟩
  change PointDerivation.glOfMatrix X (glX k n i j) = X i j
  exact congrFun (congrFun (PointDerivation.glToMatrix_glOfMatrix X) i) j

variable (J)

/-- **Roots of a matrix group, matrix form.** `α ∈ Φ(G, T)` iff `α ≠ 0` and some `X ∈ Lie G ≤ gl_n`
has a nonzero entry `X_ij` with `α = χ_i - χ_j`. -/
theorem mem_rootSet_wt_iff_matrix
    (α : CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))) :
    α ∈ rootSet ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))
        (isTorusIdeal_map_wtTorusIdeal k hw J hJ).isTorus ↔
      α ≠ 0 ∧ ∃ (X : Matrix n n k), InLieOf J X ∧ ∃ i j : n,
        α = wtChi hw J hJ i - wtChi hw J hJ j ∧ X i j ≠ 0 := by
  rw [mem_rootSet_wt_iff hw J hJ]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨D, i, j, hα, hD⟩
    obtain ⟨X, hX, hXD⟩ := exists_inLieOf_of_pointDerivation D
    exact ⟨X, hX, i, j, hα, by rw [hXD]; exact hD⟩
  · rintro ⟨X, hX, i, j, hα, hne⟩
    obtain ⟨D, hD⟩ := exists_pointDerivation_of_inLieOf hX
    exact ⟨D, i, j, hα, by rw [hD]; exact hne⟩

/-- The same, in terms of the weights `w_i ∈ ℤ^r`, with `ψ : X(T) ≃ ℤ^r`. -/
theorem mem_rootSet_wt_iff_psi
    (α : CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))) :
    α ∈ rootSet ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))
        (isTorusIdeal_map_wtTorusIdeal k hw J hJ).isTorus ↔
      wtPsi hw J hJ α ≠ 0 ∧ ∃ (X : Matrix n n k), InLieOf J X ∧ ∃ i j : n,
        wtPsi hw J hJ α = wtVec.{u} w i - wtVec.{u} w j ∧ X i j ≠ 0 := by
  rw [mem_rootSet_wt_iff_matrix hw J hJ]
  have key : ∀ i j, α = wtChi hw J hJ i - wtChi hw J hJ j ↔
      wtPsi hw J hJ α = wtVec.{u} w i - wtVec.{u} w j := by
    intro i j
    rw [← wtPsi_wtChi hw J hJ i, ← wtPsi_wtChi hw J hJ j, ← map_sub]
    exact ⟨fun h => by rw [h], fun h => (wtPsi hw J hJ).injective h⟩
  simp only [key]
  exact and_congr_left' (by simp)

/-- **Roots lie among the weight differences.** -/
theorem rootSet_subset_wt_sub
    {α : CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))}
    (h : α ∈ rootSet ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))
        (isTorusIdeal_map_wtTorusIdeal k hw J hJ).isTorus) :
    ∃ i j : n, wtPsi hw J hJ α = wtVec.{u} w i - wtVec.{u} w j := by
  obtain ⟨-, X, -, i, j, h2, -⟩ := (mem_rootSet_wt_iff_psi hw J hJ α).1 h
  exact ⟨i, j, h2⟩

/-- **Lower bound for roots.** If `X ∈ Lie G` has a nonzero entry `X_ij` and
`α = χ_i - χ_j ≠ 0`, then `α` is a root. -/
theorem mem_rootSet_of_inLieOf {X : Matrix n n k} (hX : InLieOf J X) (i j : n)
    (hne : X i j ≠ 0) (α : CharLattice k ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)))
    (hα : α = wtChi hw J hJ i - wtChi hw J hJ j) (h0 : α ≠ 0) :
    α ∈ rootSet ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J))
        (isTorusIdeal_map_wtTorusIdeal k hw J hJ).isTorus :=
  (mem_rootSet_wt_iff_matrix hw J hJ α).2 ⟨h0, X, hX, i, j, hα, hne⟩

end RootSetMatrix

section CurveBounds

open Polynomial

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
  {S : Subgroup (Matrix.GeneralLinearGroup n k)} {γ : Matrix n n k[X]}

/-- The tangent vector of a curve in `S` lies in `Lie` of the identity component. -/
theorem glOfMatrix_derivative_eq_zero_of_mem_identity (h : IsCurveIn S γ) {f : GLHopf k n}
    (hf : f ∈ matrixIdentityIdeal k n S) :
    PointDerivation.glOfMatrix
      (Matrix.of fun i j => Polynomial.eval 0 (Polynomial.derivative (γ i j))) f = 0 := by
  rw [← curveDeriv_eq (hu := h.isUnit_det) h.at_zero]
  change Polynomial.eval 0 (Polynomial.derivative (curveMap γ h.isUnit_det f)) = 0
  rw [curveMap_eq_zero_of_mem_matrixIdentityIdeal h hf]; simp

/-- The tangent vector of a curve in `S` is in `InLieOf (matrixGroupIdeal S)`. -/
lemma inLieOf_curve (h : IsCurveIn S γ) :
    InLieOf (matrixGroupIdeal k n S)
      (Matrix.of fun i j => Polynomial.eval 0 (Polynomial.derivative (γ i j))) :=
  fun _ hf => glOfMatrix_derivative_eq_zero_of_mem h hf

lemma inLieOf_curve_identity (h : IsCurveIn S γ) :
    InLieOf (matrixIdentityIdeal k n S)
      (Matrix.of fun i j => Polynomial.eval 0 (Polynomial.derivative (γ i j))) :=
  fun _ hf => glOfMatrix_derivative_eq_zero_of_mem_identity h hf

end CurveBounds

section SpecialLinear

variable {k : Type u} [Field k]

/-- The diagonal torus with weights summing to zero lies in `SL_n`. -/
lemma slIdeal_le_wtTorusIdeal [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
    {w : n → (Fin r → ℤ)} (hsum : ∑ i, w i = 0) :
    slIdeal k n ≤ wtTorusIdeal.{u} k w := by
  rw [slIdeal, Ideal.span_le]
  rintro _ rfl
  rw [SetLike.mem_coe, mem_wtTorusIdeal]
  have h1 : wtBialgHom.{u} k w (matToGL k n (detPoly k n)) =
      latticeMatAlgHom k (wtVec.{u} w) (detPoly k n) :=
    glLift_matToGL k n (latticeMatAlgHom k (wtVec.{u} w)) (latticeDet_isUnit k (wtVec.{u} w))
      (detPoly k n)
  have h2 : (∑ i, wtVec.{u} w i : DiagM.{u} r) = 0 := by
    have := map_sum (AddEquiv.ulift : DiagM.{u} r ≃+ (Fin r → ℤ)).symm w Finset.univ
    change (AddEquiv.ulift : DiagM.{u} r ≃+ (Fin r → ℤ)).symm (∑ i, w i) = ∑ i, wtVec.{u} w i
      at this
    rw [← this, hsum, map_zero]
  change wtBialgHom.{u} k w (matToGL k n (detPoly k n) - 1) = 0
  rw [map_sub, map_one, h1, latticeMatAlgHom_detPoly, h2, sub_eq_zero]
  rfl

/-- A trace-zero matrix lies in `Lie SL_2`. -/
lemma inLieOf_slIdeal_fin_two (X : Matrix (Fin 2) (Fin 2) k) (htr : X 0 0 + X 1 1 = 0) :
    InLieOf (slIdeal k (Fin 2)) X := by
  intro f hf
  rw [slIdeal, Ideal.mem_span_singleton'] at hf
  obtain ⟨a, rfl⟩ := hf
  have hg : PointDerivation.glOfMatrix X (matToGL k (Fin 2) (detPoly k (Fin 2)) - 1) = 0 := by
    rw [map_sub, PointDerivation.apply_one, sub_zero, glOfMatrix_matToGL]
    simp [detPoly, genericMatrix, Matrix.det_fin_two, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, htr]
  have hε : Coalgebra.counit (R := k) (matToGL k (Fin 2) (detPoly k (Fin 2)) - 1) = 0 := by
    rw [map_sub, counit_matToGL]
    simp [detPoly, genericMatrix, Matrix.det_fin_two, Matrix.one_apply]
  rw [PointDerivation.apply_mul, hg, hε]; simp

end SpecialLinear

section SL2Test

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- The weights `(e₁, -e₁)` of the diagonal torus of `SL_2 = Sp_2` on `k²`. -/
def sl2Weights : Fin 2 → (Fin 1 → ℤ) := ![fun _ => 1, fun _ => -1]

lemma closure_sl2Weights : AddSubgroup.closure (Set.range sl2Weights) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have h1 : (fun _ : Fin 1 => (1 : ℤ)) ∈ AddSubgroup.closure (Set.range sl2Weights) :=
    AddSubgroup.subset_closure ⟨0, rfl⟩
  have hv : v = (v 0) • (fun _ : Fin 1 => (1 : ℤ)) := by
    funext i; fin_cases i; simp
  rw [hv]
  exact AddSubgroup.zsmul_mem _ h1 _

lemma slIdeal_le_sl2 : slIdeal k (Fin 2) ≤ wtTorusIdeal.{u} k sl2Weights :=
  slIdeal_le_wtTorusIdeal (by
    funext i; fin_cases i; simp [sl2Weights, Fin.sum_univ_two])

/-- **Acceptance test (`Sp_2 = SL_2`).** The roots of `SL_2` with respect to the diagonal torus are
`±2e₁`, with `ψ : X(T) ≃ ℤ`, `ψ χ₁ = 1`. -/
theorem sl2_rootSet_wtPsi (α : CharLattice k
      ((wtTorusIdeal.{u} k sl2Weights).map (Ideal.Quotient.mk (slIdeal k (Fin 2))))) :
    α ∈ rootSet ((wtTorusIdeal.{u} k sl2Weights).map (Ideal.Quotient.mk (slIdeal k (Fin 2))))
        (isTorusIdeal_map_wtTorusIdeal k (closure_sl2Weights) (slIdeal k (Fin 2))
          (slIdeal_le_sl2 k)).isTorus ↔
      wtPsi (closure_sl2Weights) (slIdeal k (Fin 2)) (slIdeal_le_sl2 k) α =
          (ULift.up (fun _ => 2) : DiagM.{u} 1) ∨
        wtPsi (closure_sl2Weights) (slIdeal k (Fin 2)) (slIdeal_le_sl2 k) α =
          (ULift.up (fun _ => -2) : DiagM.{u} 1) := by
  rw [mem_rootSet_wt_iff_psi closure_sl2Weights (slIdeal k (Fin 2)) (slIdeal_le_sl2 k)]
  constructor
  · rintro ⟨hne, X, -, i, j, h, hX⟩
    fin_cases i <;> fin_cases j
    · exact absurd (by rw [h]; simp) hne
    · left; rw [h]; apply ULift.ext; funext _; simp [wtVec, sl2Weights]
    · right; rw [h]; apply ULift.ext; funext _; simp [wtVec, sl2Weights]
    · exact absurd (by rw [h]; simp) hne
  · rintro (h | h)
    · refine ⟨by rw [h]; intro h'; have := congrArg (fun x : DiagM.{u} 1 => x.down 0) h'; simp at this,
        Matrix.single 0 1 1, inLieOf_slIdeal_fin_two _ (by simp), 0, 1, ?_, by simp⟩
      rw [h]; apply ULift.ext; funext _; simp [wtVec, sl2Weights]
    · refine ⟨by rw [h]; intro h'; have := congrArg (fun x : DiagM.{u} 1 => x.down 0) h'; simp at this,
        Matrix.single 1 0 1, inLieOf_slIdeal_fin_two _ (by simp), 1, 0, ?_, by simp⟩
      rw [h]; apply ULift.ext; funext _; simp [wtVec, sl2Weights]

end SL2Test

end GroupScheme
end AlgebraicGeometry
