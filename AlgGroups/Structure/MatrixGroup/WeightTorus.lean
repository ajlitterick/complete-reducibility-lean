/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.Roots

/-!
# Diagonal tori of matrix groups from a weight map

For a finite index type `n` and weights `w : n → ℤ^r` spanning `ℤ^r`, the diagonal matrices
`diag(χ(w_1), …, χ(w_n))` form a torus of `GL_n` of rank `r`, the image of `T_r = Hom(ℤ^r, 𝔾ₘ)`.

* `GLHopf.latticeBialgHom R w`: the bialgebra map `GLHopf R n →ₐc[R] R[M]`, `X_ij ↦ δ_ij e_{w_i}`.
* `wtTorusIdeal k w`: its kernel (for `M = ℤ^r`), `hw : AddSubgroup.closure (range w) = ⊤`.
* `wtTorusEquiv`: `GLHopf k n ⧸ wtTorusIdeal ≃ₐc[k] k[ℤ^r]`.
* `isTorusIdeal_wtTorusIdeal`: `wtTorusIdeal` is a torus ideal.
* `wtCharEquiv`: `CharLattice k (wtTorusIdeal) ≃+ ℤ^r`, and `torusChar_wtTorusIdeal_glX`: the
  comorphism `torusChar` sends `X_ij` to `δ_ij e_{w_i}` (up to `wtCharEquiv`).
* `isTorusIdeal_map_wtTorusIdeal`: transfer to a quotient `A = GLHopf ⧸ J` with `J ≤ wtTorusIdeal`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section Lattice

variable (R : Type u) [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
  {M : Type u} [AddCommGroup M]

/-- The images of the generic matrix entries `X_ij ↦ δ_ij e_{w_i}`. -/
noncomputable def latticeMatAlgHom (w : n → M) : MatBialg R n →ₐ[R] AddMonoidAlgebra R M :=
  MvPolynomial.aeval fun p : n × n =>
    if p.1 = p.2 then AddMonoidAlgebra.single (w p.1) (1 : R) else 0

lemma latticeMatAlgHom_detPoly (w : n → M) :
    latticeMatAlgHom R w (detPoly R n) = AddMonoidAlgebra.single (∑ i, w i) (1 : R) := by
  let ψ := latticeMatAlgHom R w
  calc ψ (detPoly R n)
      = (ψ.toRingHom.mapMatrix (genericMatrix R n)).det := RingHom.map_det ψ.toRingHom _
    _ = (Matrix.diagonal (fun i : n => (AddMonoidAlgebra.single (w i) (1 : R)))).det := by
        congr 1; ext i j; simp [genericMatrix, Matrix.diagonal_apply, ψ, latticeMatAlgHom]
    _ = ∏ i : n, (AddMonoidAlgebra.single (w i) (1 : R)) := Matrix.det_diagonal
    _ = AddMonoidAlgebra.single (∑ i, w i) (1 : R) := by
        induction (Finset.univ : Finset n) using Finset.cons_induction with
        | empty => simp [AddMonoidAlgebra.one_def]
        | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.sum_cons, ih, AddMonoidAlgebra.single_mul_single,
              mul_one]

lemma latticeDet_isUnit (w : n → M) :
    IsUnit (latticeMatAlgHom R w (detPoly R n)) := by
  rw [latticeMatAlgHom_detPoly]
  exact IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-(∑ i, w i)) (1 : R))
    (by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      AddMonoidAlgebra.one_def])

/-- The algebra map `GLHopf R n → R[M]` with `X_ij ↦ δ_ij e_{w_i}`. -/
noncomputable def GLHopf.latticeAlgHom (w : n → M) : GLHopf R n →ₐ[R] AddMonoidAlgebra R M :=
  glLift R n (latticeMatAlgHom R w) (latticeDet_isUnit R w)

@[simp]
lemma GLHopf.latticeAlgHom_glX (w : n → M) (i j : n) :
    GLHopf.latticeAlgHom R w (glX R n i j) =
      if i = j then AddMonoidAlgebra.single (w i) (1 : R) else 0 := by
  simp [GLHopf.latticeAlgHom, glX, latticeMatAlgHom]

/-- The bialgebra homomorphism `GLHopf R n →ₐc[R] R[M]`, `X_ij ↦ δ_ij e_{w_i}`: it corresponds to
the homomorphism `Hom(M, 𝔾ₘ) → GL_n`, `χ ↦ diag(χ(w_i))`. -/
noncomputable def GLHopf.latticeBialgHom (w : n → M) :
    GLHopf R n →ₐc[R] AddMonoidAlgebra R M :=
  let φ := GLHopf.latticeAlgHom R w
  { __ := φ
    map_smul' := fun r x => map_smul φ r x
    counit_comp := by
      have h : (Bialgebra.counitAlgHom R (AddMonoidAlgebra R M)).comp φ =
          Bialgebra.counitAlgHom R (GLHopf R n) := by
        apply glHopf_algHom_ext R n
        intro i j
        simp only [AlgHom.comp_apply, φ, GLHopf.latticeAlgHom_glX, Bialgebra.counitAlgHom_apply]
        change Coalgebra.counit (R := R) (if i = j then AddMonoidAlgebra.single (w i) (1 : R)
          else 0) = glCounit R n (glX R n i j)
        rw [glCounit_glX]
        split_ifs with hij
        · simp
        · simp
      exact congrArg AlgHom.toLinearMap h
    map_comp_comul := by
      have h : (Bialgebra.comulAlgHom R (AddMonoidAlgebra R M)).comp φ =
          (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R (GLHopf R n)) := by
        apply glHopf_algHom_ext R n
        intro i j
        simp only [AlgHom.comp_apply, φ, GLHopf.latticeAlgHom_glX, Bialgebra.comulAlgHom_apply]
        change Coalgebra.comul (R := R) (if i = j then AddMonoidAlgebra.single (w i) (1 : R)
            else 0) =
          Algebra.TensorProduct.map φ φ (glComul R n (glX R n i j))
        rw [glComul_glX, map_sum]
        split_ifs with hij
        · subst hij
          rw [Finset.sum_eq_single i]
          · rw [Algebra.TensorProduct.map_tmul]
            simp only [φ, GLHopf.latticeAlgHom_glX, ↓reduceIte]
            rw [AddMonoidAlgebra.comul_single]; rfl
          · intro k _ hki
            rw [Algebra.TensorProduct.map_tmul]
            simp only [φ, GLHopf.latticeAlgHom_glX, Ne.symm hki, ↓reduceIte,
              TensorProduct.zero_tmul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [map_zero]
          symm
          apply Finset.sum_eq_zero
          intro k _
          rw [Algebra.TensorProduct.map_tmul]
          simp only [φ, GLHopf.latticeAlgHom_glX]
          by_cases hik : i = k
          · subst hik
            simp only [hij, ↓reduceIte, TensorProduct.tmul_zero]
          · simp only [hik, ↓reduceIte, TensorProduct.zero_tmul]
      apply LinearMap.ext; intro x
      exact (AlgHom.congr_fun h x).symm }

@[simp]
lemma GLHopf.latticeBialgHom_glX (w : n → M) (i j : n) :
    GLHopf.latticeBialgHom R w (glX R n i j) =
      if i = j then AddMonoidAlgebra.single (w i) (1 : R) else 0 :=
  GLHopf.latticeAlgHom_glX R w i j

/-- If the weights `w_i` generate `M` as a group, `GLHopf.latticeBialgHom` is surjective. -/
lemma GLHopf.latticeBialgHom_surjective (w : n → M)
    (hw : AddSubgroup.closure (Set.range w) = ⊤) :
    Function.Surjective (GLHopf.latticeBialgHom R w) := by
  let f := GLHopf.latticeBialgHom R w
  -- the image of the inverse matrix
  have hinv : ∀ i, f (glInvMatrix R n i i) = AddMonoidAlgebra.single (-w i) (1 : R) := by
    intro i
    have hG : f.toAlgHom.toRingHom.mapMatrix (glGenericMatrix R n) =
        Matrix.diagonal (fun i => (AddMonoidAlgebra.single (w i) (1 : R))) := by
      refine Matrix.ext fun a b => ?_
      change f (glX R n a b) = Matrix.diagonal _ a b
      rw [GLHopf.latticeBialgHom_glX, Matrix.diagonal_apply]
    have h1 := congrArg f.toAlgHom.toRingHom.mapMatrix (glInvMatrix_mul_glGenericMatrix R n)
    rw [map_mul, map_one, hG] at h1
    have h2 := congrFun (congrFun h1 i) i
    rw [Matrix.mul_diagonal] at h2
    simp only [Matrix.one_apply_eq, RingHom.mapMatrix_apply, Matrix.map_apply] at h2
    change f (glInvMatrix R n i i) * _ = 1 at h2
    have e : (AddMonoidAlgebra.single (w i) 1 * AddMonoidAlgebra.single (-w i) 1 :
        AddMonoidAlgebra R M) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
    calc f (glInvMatrix R n i i)
        = f (glInvMatrix R n i i) * (AddMonoidAlgebra.single (w i) 1 *
            AddMonoidAlgebra.single (-w i) 1) := by rw [e, mul_one]
      _ = AddMonoidAlgebra.single (-w i) 1 := by rw [← mul_assoc, h2, one_mul]
  have hP : ∀ v ∈ AddSubgroup.closure (Set.range w),
      AddMonoidAlgebra.single v (1 : R) ∈ Set.range f ∧
        AddMonoidAlgebra.single (-v) (1 : R) ∈ Set.range f := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨⟨glX R n i i, by rw [GLHopf.latticeBialgHom_glX, ite_eq_left rfl]⟩, ⟨glInvMatrix R n i i, hinv i⟩⟩
    | zero => exact ⟨⟨1, by rw [map_one, AddMonoidAlgebra.one_def]⟩,
        ⟨1, by rw [map_one, neg_zero, AddMonoidAlgebra.one_def]⟩⟩
    | add a b _ _ ha hb =>
        obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := ha
        obtain ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩ := hb
        exact ⟨⟨x * y, by rw [map_mul, hx, hy, AddMonoidAlgebra.single_mul_single, mul_one]⟩,
          ⟨x' * y', by rw [map_mul, hx', hy', AddMonoidAlgebra.single_mul_single, mul_one,
            neg_add]⟩⟩
    | neg a _ ha => exact ⟨by simpa using ha.2, by simpa using ha.1⟩
  have hall : ∀ v : M, AddMonoidAlgebra.single v (1 : R) ∈ Set.range f := fun v =>
    (hP v (hw ▸ AddSubgroup.mem_top v)).1
  intro y
  refine AddMonoidAlgebra.induction_on (motive := fun y => y ∈ Set.range f) y ?_ ?_ ?_
  · intro m
    rw [AddMonoidAlgebra.of_apply]
    exact hall m
  · rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  · rintro c a ⟨x, rfl⟩
    exact ⟨c • x, map_smul _ _ _⟩

end Lattice

section WeightTorus

variable (k : Type u) [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}

/-- The weights `w_i ∈ ℤ^r`, as elements of the universe-`u` lattice `DiagM r`. -/
def wtVec (w : n → (Fin r → ℤ)) : n → DiagM.{u} r := fun i => ULift.up (w i)

/-- The bialgebra map `GLHopf k n → k[ℤ^r]`, `X_ij ↦ δ_ij e_{w_i}`. -/
noncomputable def wtBialgHom (w : n → (Fin r → ℤ)) :
    GLHopf k n →ₐc[k] AddMonoidAlgebra k (DiagM.{u} r) :=
  GLHopf.latticeBialgHom k (wtVec.{u} w)

/-- The ideal of the diagonal torus `{diag(χ(w_1), …, χ(w_n)) : χ ∈ Hom(ℤ^r, 𝔾ₘ)}` of `GL_n`. -/
noncomputable def wtTorusIdeal (w : n → (Fin r → ℤ)) : Ideal (GLHopf k n) :=
  RingHom.ker (wtBialgHom.{u} k w).toAlgHom.toRingHom

instance isHopfIdeal_wtTorusIdeal (w : n → (Fin r → ℤ)) :
    (wtTorusIdeal.{u} k w).IsHopfIdeal k :=
  isHopfIdeal_ker_bialgHom _

omit [IsAlgClosed k] in
lemma mem_wtTorusIdeal (w : n → (Fin r → ℤ)) (a : GLHopf k n) :
    a ∈ wtTorusIdeal.{u} k w ↔ wtBialgHom.{u} k w a = 0 :=
  RingHom.mem_ker

omit [Fintype n] [DecidableEq n] in
lemma closure_range_wtVec {w : n → (Fin r → ℤ)} (hw : AddSubgroup.closure (Set.range w) = ⊤) :
    AddSubgroup.closure (Set.range (wtVec.{u} w)) = ⊤ := by
  let f : (Fin r → ℤ) →+ DiagM.{u} r := (AddEquiv.ulift : DiagM.{u} r ≃+ (Fin r → ℤ)).symm.toAddMonoidHom
  have h1 : Set.range (wtVec.{u} w) = f '' Set.range w := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨w i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  rw [h1, ← AddMonoidHom.map_closure, hw]
  exact AddSubgroup.map_top_of_surjective f
    (AddEquiv.ulift : DiagM.{u} r ≃+ (Fin r → ℤ)).symm.surjective

omit [IsAlgClosed k] in
lemma wtBialgHom_surjective {w : n → (Fin r → ℤ)} (hw : AddSubgroup.closure (Set.range w) = ⊤) :
    Function.Surjective (wtBialgHom.{u} k w) :=
  GLHopf.latticeBialgHom_surjective k _ (closure_range_wtVec hw)

/-- `GLHopf k n ⧸ wtTorusIdeal ≃ k[ℤ^r]` as bialgebras. -/
noncomputable def wtTorusEquiv {w : n → (Fin r → ℤ)} (hw : AddSubgroup.closure (Set.range w) = ⊤) :
    (GLHopf k n ⧸ wtTorusIdeal.{u} k w) ≃ₐc[k] AddMonoidAlgebra k (DiagM.{u} r) :=
  quotBialgEquivOfSurjective _ (wtBialgHom k w) (wtBialgHom_surjective k hw)
    (fun a => (mem_wtTorusIdeal k w a).symm)

lemma wtTorusEquiv_mk
    (k : Type u) [Field k] [IsAlgClosed k]
    {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
    {w : n → (Fin r → ℤ)} (hw : AddSubgroup.closure (Set.range w) = ⊤)
    (a : GLHopf k n) :
    wtTorusEquiv k hw (Ideal.Quotient.mk _ a) = wtBialgHom k w a := rfl

/-- **The diagonal torus attached to a spanning weight map is a torus ideal** of `GL_n`. -/
theorem isTorusIdeal_wtTorusIdeal {w : n → (Fin r → ℤ)}
    (hw : AddSubgroup.closure (Set.range w) = ⊤) :
    IsTorusIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) :=
  ⟨inferInstance,
    MulEquiv.isDomain (AddMonoidAlgebra k (DiagM.{u} r)) (wtTorusEquiv k hw).toAlgEquiv.toMulEquiv,
    isTorus_iff_exists_bialgEquiv.2 ⟨r, ⟨wtTorusEquiv k hw⟩⟩⟩

/-- Transfer to a closed subgroup `A = GL_n ⧸ J` containing the torus (`J ≤ wtTorusIdeal`): the
image of `wtTorusIdeal` is a torus ideal of `A`. -/
theorem isTorusIdeal_map_wtTorusIdeal {w : n → (Fin r → ℤ)}
    (hw : AddSubgroup.closure (Set.range w) = ⊤) (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k]
    (hJ : J ≤ wtTorusIdeal.{u} k w) :
    IsTorusIdeal k (GLHopf k n ⧸ J) ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)) :=
  (isTorusIdeal_wtTorusIdeal k hw).map_mk J hJ

/-- `X(T) ≃ ℤ^r` for the torus `wtTorusIdeal`. -/
noncomputable def wtCharEquiv {w : n → (Fin r → ℤ)} (hw : AddSubgroup.closure (Set.range w) = ⊤) :
    CharLattice k (wtTorusIdeal.{u} k w) ≃+ DiagM.{u} r :=
  MulEquiv.toAdditiveLeft
    ((groupLikeMulEquiv (wtTorusEquiv k hw)).trans (groupLikeAddMonoidAlgebraEquiv k (DiagM.{u} r)))

/-- The comorphism `torusChar` of `T ⊆ GL_n` sends `X_ij` to `δ_ij e_{χ_i}`, where `χ_i ∈ X(T)`
corresponds to `w_i ∈ ℤ^r` under `wtCharEquiv`. -/
theorem torusChar_wtTorusIdeal_glX {w : n → (Fin r → ℤ)}
    (hw : AddSubgroup.closure (Set.range w) = ⊤) (i j : n) :
    torusChar (wtTorusIdeal.{u} k w) (isTorusIdeal_wtTorusIdeal k hw).isTorus (glX k n i j) =
      if i = j then
        AddMonoidAlgebra.single ((wtCharEquiv k hw).symm (wtVec.{u} w i)) (1 : k) else 0 := by
  rw [torusChar_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    let x : GroupLike k (GLHopf k n ⧸ wtTorusIdeal.{u} k w) :=
      (groupLikeMulEquiv (wtTorusEquiv k hw)).symm
        ((groupLikeAddMonoidAlgebraEquiv k (DiagM.{u} r)).symm
          (Multiplicative.ofAdd (wtVec.{u} w i)))
    have hx : x.val = Ideal.Quotient.mk _ (glX k n i i) := by
      have h : wtTorusEquiv k hw (Ideal.Quotient.mk _ (glX k n i i)) =
          AddMonoidAlgebra.single (wtVec.{u} w i) (1 : k) := by
        rw [wtTorusEquiv_mk]
        change GLHopf.latticeBialgHom k (wtVec.{u} w) (glX k n i i) = _
        rw [GLHopf.latticeBialgHom_glX, ite_eq_left rfl]
      exact (wtTorusEquiv k hw).symm_apply_eq.2 h.symm
    rw [← hx, torusCharEquiv_groupLike]
    rfl
  · rw [ite_eq_right hij]
    have : Ideal.Quotient.mk (wtTorusIdeal.{u} k w) (glX k n i j) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_wtTorusIdeal]
      change GLHopf.latticeBialgHom k (wtVec.{u} w) (glX k n i j) = 0
      rw [GLHopf.latticeBialgHom_glX, ite_eq_right hij]
    rw [this, map_zero]

/-- Acceptance test (`Sp_2 = SL_2`): the weights `(e₁, -e₁)` of `Fin 2` in `ℤ^1` span, so the
diagonal torus of `SL_2 ≤ GL_2` is a torus ideal, with `X(T) ≃ ℤ`. -/
example (k : Type u) [Field k] [IsAlgClosed k] :
    IsTorusIdeal k (GLHopf k (Fin 2))
      (wtTorusIdeal.{u} k (r := 1) (![fun _ => 1, fun _ => -1] : Fin 2 → (Fin 1 → ℤ))) := by
  refine isTorusIdeal_wtTorusIdeal k ?_
  rw [eq_top_iff]
  intro v _
  have h1 : (fun _ : Fin 1 => (1 : ℤ)) ∈ AddSubgroup.closure
      (Set.range (![fun _ => 1, fun _ => -1] : Fin 2 → (Fin 1 → ℤ))) :=
    AddSubgroup.subset_closure ⟨0, rfl⟩
  have hv : v = (v 0) • (fun _ : Fin 1 => (1 : ℤ)) := by
    funext i; fin_cases i; simp
  rw [hv]
  exact AddSubgroup.zsmul_mem _ h1 _

end WeightTorus

end GroupScheme
end AlgebraicGeometry
