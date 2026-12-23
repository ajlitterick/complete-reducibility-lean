/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Tori.SolvableConjugacy

/-!
# The variety of complete flags

The exterior wedge map, the variety `ℱ(V)` of complete flags of `V = k^n` embedded in projective space, and the solvability of the stabiliser of a
flag. Used for the existence and conjugacy of Borel subgroups in `AlgGroups.Structure.Borel.BorelSubgroups`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-! ## Exterior Wedge Map, Complete Flags, and the Flag Variety `ℱ(V)` -/

section FlagVariety

variable {k : Type u} [Field k]

/-- Erasing `J.emb r` from a `(d + 1)`-element subset `J : PowCard n (d + 1)` yields a
`d`-element subset `PowCard n d`. -/
def powCardErase {n d : ℕ} (J : PowCard n (d + 1)) (r : Fin (d + 1)) : PowCard n d :=
  ⟨J.1.erase (J.emb r), by
    rw [Finset.card_erase_of_mem (J.emb_mem r), J.2]
    omega⟩

/-- The strictly increasing enumeration of `J \ {J.emb r}` is `J.emb ∘ r.succAbove`. -/
lemma powCardErase_emb {n d : ℕ} (J : PowCard n (d + 1)) (r : Fin (d + 1)) (j : Fin d) :
    (powCardErase J r).emb j = J.emb (r.succAbove j) := by
  let f : Fin d ↪o Fin n := (Fin.succAboveOrderEmb r).trans J.emb
  have hrange : Set.range f = ((powCardErase J r).1 : Set (Fin n)) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, powCardErase, Finset.mem_erase, f,
      RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨J.emb.injective.ne (Fin.succAbove_ne r i), J.emb_mem _⟩
    · rintro ⟨hne, hxJ⟩
      have hx_img : x ∈ Finset.image J.emb Finset.univ := by rwa [J.range_emb]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx_img
      have hir : i ≠ r := fun h => hne (by rw [h])
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hir
      exact ⟨j', by change J.emb (r.succAbove j') = J.emb i; rw [hj']⟩
  have hEq : (powCardErase J r).emb = f := by
    have h1 := Finset.orderEmbOfFin_unique (powCardErase J r).2
      (f := fun i => f i)
      (fun i => by
        have : f i ∈ ((powCardErase J r).1 : Set (Fin n)) := hrange ▸ ⟨i, rfl⟩
        exact this)
      f.strictMono
    exact RelEmbedding.ext (congrFun h1.symm)
  exact congrFun (congrArg DFunLike.coe hEq) j

/-- Explicit wedge product `v ∧ ω : PowCard n (d + 1) → k` of a vector `v : Fin n → k` with a
`d`-vector `ω : PowCard n d → k`, defined by Laplace expansion along column 0:
`(v ∧ ω)(J) = ∑ r : Fin (d + 1), (-1)^r · v(J.emb r) · ω(J \ {J.emb r})`. -/
def wedgeVec {n d : ℕ} (v : Fin n → k) (ω : PowCard n d → k) : PowCard n (d + 1) → k :=
  fun J => ∑ r : Fin (d + 1), (-1 : k) ^ (r : ℕ) * v (J.emb r) * ω (powCardErase J r)

lemma wedgeVec_add_left {n d : ℕ} (v₁ v₂ : Fin n → k) (ω : PowCard n d → k) :
    wedgeVec (v₁ + v₂) ω = wedgeVec v₁ ω + wedgeVec v₂ ω := by
  ext J
  simp only [wedgeVec, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma wedgeVec_smul_left {n d : ℕ} (c : k) (v : Fin n → k) (ω : PowCard n d → k) :
    wedgeVec (c • v) ω = c • wedgeVec v ω := by
  ext J
  simp only [wedgeVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma wedgeVec_add_right {n d : ℕ} (v : Fin n → k) (ω₁ ω₂ : PowCard n d → k) :
    wedgeVec v (ω₁ + ω₂) = wedgeVec v ω₁ + wedgeVec v ω₂ := by
  ext J
  simp only [wedgeVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma wedgeVec_smul_right {n d : ℕ} (c : k) (v : Fin n → k) (ω : PowCard n d → k) :
    wedgeVec v (c • ω) = c • wedgeVec v ω := by
  ext J
  simp only [wedgeVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- The linear map `v ↦ v ∧ ω` attached to a `d`-vector `ω : PowCard n d → k`. -/
def wedgeLin {n d : ℕ} (ω : PowCard n d → k) : (Fin n → k) →ₗ[k] (PowCard n (d + 1) → k) where
  toFun v := wedgeVec v ω
  map_add' v₁ v₂ := wedgeVec_add_left v₁ v₂ ω
  map_smul' c v := wedgeVec_smul_left c v ω

/-- The annihilating subspace `W(ω) = {v ∈ k^n | v ∧ ω = 0}` of a `d`-vector `ω`. -/
def wedgeKer {n d : ℕ} (ω : PowCard n d → k) : Submodule k (Fin n → k) :=
  LinearMap.ker (wedgeLin ω)

lemma mem_wedgeKer_iff {n d : ℕ} (ω : PowCard n d → k) (v : Fin n → k) :
    v ∈ wedgeKer ω ↔ wedgeVec v ω = 0 :=
  Iff.rfl

/-- Elementary alternating coordinate expansion for `(d + 1)`-forms (local helper for equivariance). -/
private lemma altForm_det_submatrix_expand {n d : ℕ}
    (M : Matrix (Fin n) (Fin n) k) (B : Matrix (Fin n) (Fin (d + 1)) k) (J : PowCard n (d + 1)) :
    ((M * B).submatrix J.emb id).det =
      ∑ K : PowCard n (d + 1), compoundMatrix k (d + 1) M J K * (B.submatrix K.emb id).det := by
  classical
  -- Extend `B` to an `n × n` matrix? Even easier: apply Cauchy–Binet to `M` and `B'` if `d+1 ≤ n`,
  -- or expand `det ((M * B).submatrix J.emb id)` directly by multilinearity in columns.
  -- Actually `((M * B).submatrix J.emb id)ᵀ = Bᵀ * (M.submatrix J.emb id)ᵀ`, and rows of `M` form
  -- a `(d+1)`-alternating form `v ↦ det (Matrix.of fun i j => v j (B ...))`.
  let colVec (i : Fin (d + 1)) : Fin n → k := fun a => M (J.emb i) a
  -- Define alternating map `α : (Fin n → k) [⋀^Fin (d+1)]→ₗ[k] k` by `α(u) = det (u_i · B_{*, j})`.
  let L : (Fin n → k) →ₗ[k] (Fin (d + 1) → k) := Matrix.mulVecLin Bᵀ
  let α : (Fin n → k) [⋀^Fin (d + 1)]→ₗ[k] k := Matrix.detRowAlternating.compLinearMap L
  have hL_eval : α colVec = ((M * B).submatrix J.emb id).det := by
    rw [AlternatingMap.compLinearMap_apply]
    change (Matrix.of fun i j => (Matrix.mulVecLin Bᵀ (colVec i)) j).det = _
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, colVec]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hbasis : ∀ K : PowCard n (d + 1),
      α (fun i => Pi.single (K.emb i) (1 : k)) = (B.submatrix K.emb id).det := fun K => by
    rw [AlternatingMap.compLinearMap_apply]
    change (Matrix.of fun i j => (Matrix.mulVecLin Bᵀ (Pi.single (K.emb i) (1 : k))) j).det = _
    congr 1
    ext i j
    simp [Matrix.submatrix_apply]
  -- Expand `α colVec` using `colVec i = ∑ a, M (J.emb i) a • e_a` (exact same 15 lines as Cauchy–Binet).
  have hcol_eq : colVec = fun i => ∑ a : Fin n, M (J.emb i) a • (Pi.single a (1 : k) : Fin n → k) := by
    ext i b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp [colVec]
    · intro a _ hab; simp [hab.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [← hL_eval]
  conv_lhs => rw [hcol_eq]
  change α.toMultilinearMap (fun i => ∑ a : Fin n, M (J.emb i) a • (Pi.single a (1 : k) : Fin n → k)) = _
  rw [MultilinearMap.map_sum_finset]
  have hterm : ∀ f : Fin (d + 1) → Fin n,
      α.toMultilinearMap (fun i => M (J.emb i) (f i) • (Pi.single (f i) (1 : k) : Fin n → k)) =
        (∏ i : Fin (d + 1), M (J.emb i) (f i)) * α (fun i => Pi.single (f i) (1 : k)) := fun f => by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]; rfl
  simp_rw [hterm]
  let pairToFun : PowCard n (d + 1) × Equiv.Perm (Fin (d + 1)) → (Fin (d + 1) → Fin n) :=
    fun p i => p.1.emb (p.2 i)
  have hpair_inj : Function.Injective pairToFun := by
    rintro ⟨K₁, σ₁⟩ ⟨K₂, σ₂⟩ h
    have himg : K₁.1 = K₂.1 := by
      rw [← K₁.range_emb, ← K₂.range_emb]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; refine ⟨σ₂ (σ₁.symm i), ?_⟩
        have h1 := congrFun h (σ₁.symm i); simp only [pairToFun, Equiv.apply_symm_apply] at h1; exact h1.symm
      · rintro ⟨j, rfl⟩; refine ⟨σ₁ (σ₂.symm j), ?_⟩
        have h1 := congrFun h (σ₂.symm j); simp only [pairToFun, Equiv.apply_symm_apply] at h1; exact h1
    have hKeq : K₁ = K₂ := Subtype.ext himg
    subst hKeq
    congr 1; apply Equiv.ext; intro i; exact K₁.emb.injective (congrFun h i)
  have hpair_mem : ∀ f : Fin (d + 1) → Fin n, Function.Injective f →
      f ∈ Finset.image pairToFun Finset.univ := by
    intro f hf
    let s : Finset (Fin n) := Finset.image f Finset.univ
    have hcard : s.card = d + 1 := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let K : PowCard n (d + 1) := ⟨s, hcard⟩
    have hbij : ∀ i : Fin (d + 1), ∃! j : Fin (d + 1), K.emb j = f i := fun i => by
      have hfi : f i ∈ K.1 := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [← K.range_emb] at hfi
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hfi
      exact ⟨j, hj, fun j' hj' => K.emb.injective (hj'.trans hj.symm)⟩
    let σFun : Fin (d + 1) → Fin (d + 1) := fun i => (hbij i).choose
    have hσ_spec : ∀ i, K.emb (σFun i) = f i := fun i => (hbij i).choose_spec.1
    have hσ_inj : Function.Injective σFun := fun i₁ i₂ h =>
      hf (by rw [← hσ_spec i₁, ← hσ_spec i₂, h])
    exact Finset.mem_image.mpr
      ⟨(K, Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)), Finset.mem_univ _,
        funext hσ_spec⟩
  have hsum_sub :
      (∑ f ∈ (Finset.univ : Finset (Fin (d + 1) → Fin n)),
          (∏ i, M (J.emb i) (f i)) * α (fun i => Pi.single (f i) (1 : k))) =
      ∑ f ∈ Finset.image pairToFun Finset.univ,
        (∏ i, M (J.emb i) (f i)) * α (fun i => Pi.single (f i) (1 : k)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf_not => ?_
    have hnot : ¬ Function.Injective f := fun hinj => hf_not (hpair_mem f hinj)
    unfold Function.Injective at hnot; push Not at hnot
    obtain ⟨i₁, i₂, heq, hne⟩ := hnot
    rw [α.map_eq_zero_of_eq _ (by simp [heq]) hne, mul_zero]
  rw [Fintype.piFinset_univ, hsum_sub, Finset.sum_image (fun _ _ _ _ h => hpair_inj h),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← hbasis K, compoundMatrix_apply, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hperm : α (fun i => Pi.single (K.emb (σ i)) (1 : k)) =
      Equiv.Perm.sign σ • α (fun i => Pi.single (K.emb i) (1 : k)) :=
    α.map_perm (fun i => Pi.single (K.emb i) (1 : k)) σ
  have hprod : (∏ i : Fin (d + 1), (M.submatrix J.emb K.emb)ᵀ (σ i) i) =
      ∏ i : Fin (d + 1), M (J.emb i) (K.emb (σ i)) := rfl
  rw [hprod]
  change (∏ i, M (J.emb i) (K.emb (σ i))) * α (fun i => Pi.single (K.emb (σ i)) (1 : k)) =
    ((Equiv.Perm.sign σ : ℤ) * ∏ i, M (J.emb i) (K.emb (σ i))) *
      α (fun i => Pi.single (K.emb i) (1 : k))
  rw [hperm, Units.smul_def, zsmul_eq_mul]
  ring

/-- **GL-Equivariance of the Wedge Product**: for any `M : Matrix (Fin n) (Fin n) k`,
`v : Fin n → k`, and `ω : PowCard n d → k`,
`(Λ^{d+1} M) (v ∧ ω) = (M v) ∧ ((Λ^d M) ω)`. -/
theorem compoundMatrix_mulVec_wedgeVec {n d : ℕ}
    (M : Matrix (Fin n) (Fin n) k) (v : Fin n → k) (ω : PowCard n d → k) :
    (compoundMatrix k (d + 1) M).mulVec (wedgeVec v ω) =
      wedgeVec (M.mulVec v) ((compoundMatrix k d M).mulVec ω) := by
  classical
  -- Reduce to `ω = Pi.single I 1` by linearity in `ω`.
  have hω_sum : ω = ∑ I : PowCard n d, ω I • (Pi.single I (1 : k) : PowCard n d → k) := by
    ext I; rw [Finset.sum_apply, Finset.sum_eq_single I]
    · simp
    · intro K _ hKI; simp [hKI.symm]
    · intro hI; exact absurd (Finset.mem_univ I) hI
  suffices hsingle : ∀ I : PowCard n d,
      (compoundMatrix k (d + 1) M).mulVec (wedgeVec v (Pi.single I 1)) =
        wedgeVec (M.mulVec v) ((compoundMatrix k d M).mulVec (Pi.single I 1)) by
    conv_lhs => rw [hω_sum]
    conv_rhs => rw [hω_sum]
    have hL : wedgeVec v (∑ I : PowCard n d, ω I • Pi.single I (1 : k)) =
        ∑ I : PowCard n d, ω I • wedgeVec v (Pi.single I 1) := by
      ext J
      simp only [wedgeVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun r _ => by ring
    have hR : (compoundMatrix k d M).mulVec (∑ I : PowCard n d, ω I • Pi.single I (1 : k)) =
        ∑ I : PowCard n d, ω I • (compoundMatrix k d M).mulVec (Pi.single I 1) := by
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    have hR2 : wedgeVec (M.mulVec v) (∑ I : PowCard n d, ω I • (compoundMatrix k d M).mulVec (Pi.single I 1)) =
        ∑ I : PowCard n d, ω I • wedgeVec (M.mulVec v) ((compoundMatrix k d M).mulVec (Pi.single I 1)) := by
      ext J
      simp only [wedgeVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hL, hR, hR2, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Matrix.mulVec_smul, hsingle I]
  intro I
  -- Build the `n × (d + 1)` matrix `B` with col 0 = `v` and col `j.succ` = `e_{I.emb j}`.
  let B : Matrix (Fin n) (Fin (d + 1)) k := Matrix.of fun a c =>
    Fin.cases (v a) (fun j => (Pi.single (I.emb j) (1 : k) : Fin n → k) a) c
  have hB_det : ∀ K : PowCard n (d + 1),
      (B.submatrix K.emb id).det = wedgeVec v (Pi.single I 1) K := fun K => by
    rw [Matrix.det_succ_column_zero, wedgeVec]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcol0 : (B.submatrix K.emb id) r 0 = v (K.emb r) := rfl
    have hminor : ((B.submatrix K.emb id).submatrix r.succAbove Fin.succ).det =
        (Pi.single I (1 : k) : PowCard n d → k) (powCardErase K r) := by
      have hsub : (B.submatrix K.emb id).submatrix r.succAbove Fin.succ =
          (1 : Matrix (Fin n) (Fin n) k).submatrix (powCardErase K r).emb I.emb := by
        ext i j
        simp only [Matrix.submatrix_apply, id_eq, B, Matrix.of_apply, Fin.cases_succ,
          powCardErase_emb, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hsub]
      change compoundMatrix k d (1 : Matrix (Fin n) (Fin n) k) (powCardErase K r) I = _
      rw [compoundMatrix_one, Matrix.one_apply, Pi.single_apply]
    rw [hcol0, hminor]
  ext J
  have hCB := altForm_det_submatrix_expand M B J
  have hLHS : ((compoundMatrix k (d + 1) M).mulVec (wedgeVec v (Pi.single I 1))) J =
      ((M * B).submatrix J.emb id).det := by
    rw [hCB, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun K _ => by rw [hB_det K]
  rw [hLHS, Matrix.det_succ_column_zero, wedgeVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcol0 : ((M * B).submatrix J.emb id) r 0 = M.mulVec v (J.emb r) := by
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct, B,
      Matrix.of_apply, Fin.cases_zero]
  have hminor : (((M * B).submatrix J.emb id).submatrix r.succAbove Fin.succ).det =
      ((compoundMatrix k d M).mulVec (Pi.single I 1)) (powCardErase J r) := by
    have hsub : ((M * B).submatrix J.emb id).submatrix r.succAbove Fin.succ =
        M.submatrix (powCardErase J r).emb I.emb := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, B, Matrix.of_apply,
        Fin.cases_succ, powCardErase_emb]
      rw [Finset.sum_eq_single (I.emb j)]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsub]
    change compoundMatrix k d M (powCardErase J r) I = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single I]
    · simp
    · intro K _ hKI; simp [hKI]
    · intro h; exact absurd (Finset.mem_univ I) h
  rw [hcol0, hminor]

/-- For any nonzero `d`-vector `ω : PowCard n d → k`, the annihilator `W(ω) = ker(v ↦ v ∧ ω)`
has dimension at most `d`. -/
theorem finrank_wedgeKer_le {n d : ℕ} {ω : PowCard n d → k} (hω : ω ≠ 0) :
    Module.finrank k (wedgeKer ω) ≤ d := by
  have hex : ∃ I : PowCard n d, ω I ≠ 0 := by
    by_contra h; push Not at h; exact hω (funext h)
  obtain ⟨I, hI⟩ := hex
  let res : wedgeKer ω →ₗ[k] (Fin d → k) :=
    { toFun := fun v j => v.1 (I.emb j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ hres0
    apply Subtype.ext; ext a
    by_cases haI : a ∈ I.1
    · rw [← I.range_emb] at haI
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp haI
      exact congrFun hres0 j
    · let J : PowCard n (d + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem haI, I.2]⟩
      have hvJ : wedgeVec v ω J = 0 := congrFun hv J
      have ha_img : a ∈ Finset.image J.emb Finset.univ := by
        rw [J.range_emb]; exact Finset.mem_insert_self a I.1
      obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp ha_img
      rw [wedgeVec, Finset.sum_eq_single r₀] at hvJ
      · have herase : powCardErase J r₀ = I := by
          apply Subtype.ext
          change (insert a I.1).erase (J.emb r₀) = I.1
          rw [hr₀, Finset.erase_insert haI]
        rw [hr₀, herase] at hvJ
        have hsign : (-1 : k) ^ (r₀ : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        have h1 : (-1 : k) ^ (r₀ : ℕ) * v a = 0 := (mul_eq_zero.mp hvJ).resolve_right hI
        exact (mul_eq_zero.mp h1).resolve_left hsign
      · intro r _ hrr₀
        have hne_a : J.emb r ≠ a := fun h => hrr₀ (J.emb.injective (h.trans hr₀.symm))
        have hmem_I : J.emb r ∈ I.1 := (Finset.mem_insert.mp (J.emb_mem r)).resolve_left hne_a
        rw [← I.range_emb] at hmem_I
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem_I
        have hv0 : v (J.emb r) = 0 := hj ▸ congrFun hres0 j
        rw [hv0, mul_zero, zero_mul]
      · intro hr; exact absurd (Finset.mem_univ r₀) hr
  have hle := LinearMap.finrank_le_finrank_of_injective hres_inj
  rwa [Module.finrank_fin_fun] at hle

/-- For `d = n - 1` (`n ≥ 1`), every nonzero `(n - 1)`-vector `ω : PowCard n (n - 1) → k`
automatically satisfies `dim W(ω) = n - 1`. -/
theorem finrank_wedgeKer_top {n : ℕ} (hn : 1 ≤ n) {ω : PowCard n (n - 1) → k} (hω : ω ≠ 0) :
    Module.finrank k (wedgeKer ω) = n - 1 := by
  have hle : Module.finrank k (wedgeKer ω) ≤ n - 1 := finrank_wedgeKer_le hω
  have hcard : Fintype.card (PowCard n (n - 1 + 1)) = 1 := by
    have hnn : n - 1 + 1 = n := by omega
    let univPC : PowCard n (n - 1 + 1) := ⟨Finset.univ, by rw [Finset.card_fin, hnn]⟩
    refine Fintype.card_eq_one_iff.mpr ⟨univPC, fun J => Subtype.ext ?_⟩
    exact Finset.eq_univ_of_card J.1 (by rw [J.2, Fintype.card_fin, hnn])
  have hrange_le : Module.finrank k (LinearMap.range (wedgeLin ω)) ≤ 1 := by
    calc Module.finrank k (LinearMap.range (wedgeLin ω))
        ≤ Module.finrank k (PowCard n (n - 1 + 1) → k) := Submodule.finrank_le _
      _ = Fintype.card (PowCard n (n - 1 + 1)) := Module.finrank_fintype_fun_eq_card k
      _ = 1 := hcard
  have hrn := LinearMap.finrank_range_add_finrank_ker (wedgeLin ω)
  rw [Module.finrank_fin_fun] at hrn
  change Module.finrank k (LinearMap.range (wedgeLin ω)) + Module.finrank k (wedgeKer ω) = n at hrn
  omega

/-- If a subgroup `H` acts linearly on a finite-dimensional vector space `V` (`dim V = n`) and
stabilises a complete flag `0 = W_0 < W_1 < … < W_n = V` (`dim W_d = d`), then `H` is solvable. -/
theorem isSolvable_of_stabilises_completeFlag {H : Type*} [Group H]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (act : H →* V ≃ₗ[k] V)
    (hfaith : Function.Injective act)
    (W : Fin (Module.finrank k V + 1) → Submodule k V)
    (hW_dim : ∀ i : Fin (Module.finrank k V + 1), Module.finrank k (W i) = i.1)
    (hW_mono : Monotone W)
    (hW_inv : ∀ (h : H) (i : Fin (Module.finrank k V + 1)) (v : V), v ∈ W i → act h v ∈ W i) :
    Group.IsSolvable H := by
  classical
  -- Reduce to `act.range : Subgroup (V ≃ₗ[k] V)` so `H` and `V` live in the same universe `u`.
  suffices hall : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      Module.finrank k V = n →
      ∀ (G : Subgroup (V ≃ₗ[k] V)) (W : Fin (n + 1) → Submodule k V),
        (∀ i : Fin (n + 1), Module.finrank k (W i) = i.1) →
        Monotone W →
        (∀ (g : G) (i : Fin (n + 1)) (v : V), v ∈ W i → g.1 v ∈ W i) →
        Group.IsSolvable G by
    have hRng : Group.IsSolvable act.range :=
      hall (Module.finrank k V) V rfl act.range W hW_dim hW_mono
        (by rintro ⟨_, h, rfl⟩ i v hv; exact hW_inv h i v hv)
    let e : H ≃* act.range := MulEquiv.ofBijective act.rangeRestrict
      ⟨fun a b hab => hfaith (congrArg Subtype.val hab), act.rangeRestrict_surjective⟩
    exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hdim G _ _ _ _
    have _ : Subsingleton V := Module.finrank_zero_iff.mp hdim
    exact Group.isSolvable_of_comm fun _ _ =>
      Subtype.ext (LinearEquiv.ext fun _ => Subsingleton.elim _ _)
  | succ m ih =>
    intro V _ _ _ hdim G W hW_dim hW_mono hW_inv
    let mFin : Fin (m + 2) := ⟨m, by omega⟩
    let Wm : Submodule k V := W mFin
    have hWm_dim : Module.finrank k Wm = m := hW_dim mFin
    -- Restriction homomorphism `res : G →* (Wm ≃ₗ[k] Wm)`.
    let resFun : G → (Wm ≃ₗ[k] Wm) := fun h =>
      LinearEquiv.ofLinearMap
        { toFun := fun v => ⟨h.1 v.1, hW_inv h mFin v.1 v.2⟩
          map_add' := fun u v => Subtype.ext (map_add h.1 u.1 v.1)
          map_smul' := fun c v => Subtype.ext (map_smul h.1 c v.1) }
        { toFun := fun v => ⟨h⁻¹.1 v.1, hW_inv h⁻¹ mFin v.1 v.2⟩
          map_add' := fun u v => Subtype.ext (map_add h⁻¹.1 u.1 v.1)
          map_smul' := fun c v => Subtype.ext (map_smul h⁻¹.1 c v.1) }
        (LinearMap.ext fun v => Subtype.ext (by
          change (h * h⁻¹).1 v.1 = v.1; rw [mul_inv_cancel]; rfl))
        (LinearMap.ext fun v => Subtype.ext (by
          change (h⁻¹ * h).1 v.1 = v.1; rw [inv_mul_cancel]; rfl))
    let res : G →* (Wm ≃ₗ[k] Wm) :=
      { toFun := resFun
        map_one' := LinearEquiv.ext fun v => Subtype.ext rfl
        map_mul' := fun _ _ => LinearEquiv.ext fun v => Subtype.ext rfl }
    -- Image `res.range` acts on `Wm` (`dim = m`) preserving the subflag `W_0 < … < W_m`.
    have _ : Group.IsSolvable res.range := by
      let W' : Fin (m + 1) → Submodule k Wm := fun i =>
        (W ⟨i.1, Nat.lt_succ_of_lt i.2⟩).comap Wm.subtype
      have hW'_dim : ∀ i : Fin (m + 1), Module.finrank k (W' i) = i.1 := fun i => by
        have hle : W ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≤ Wm :=
          hW_mono (show (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 2)) ≤ mFin from
            Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp i.2))
        let e : W' i ≃ₗ[k] W ⟨i.1, Nat.lt_succ_of_lt i.2⟩ :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [LinearEquiv.finrank_eq e, hW_dim]
      have hW'_mono : Monotone W' := fun i j hij =>
        Submodule.comap_mono (hW_mono (Fin.mk_le_mk.mpr hij))
      have hW'_inv : ∀ (g : res.range) (i : Fin (m + 1)) (v : Wm), v ∈ W' i → g.1 v ∈ W' i := by
        rintro ⟨_, h, rfl⟩ i v hv
        exact hW_inv h ⟨i.1, Nat.lt_succ_of_lt i.2⟩ v.1 hv
      exact ih Wm hWm_dim res.range W' hW'_dim hW'_mono hW'_inv
    -- Kernel `res.ker` fixes `Wm` pointwise and acts on `V ⧸ Wm` via a character `χ : res.ker →* kˣ`,
    -- whose kernel `χ.ker` is abelian.
    have _ : Group.IsSolvable res.ker := by
      have hne_top : Wm ≠ ⊤ := fun h => by
        have h1 : Module.finrank k Wm = Module.finrank k (⊤ : Submodule k V) := by rw [h]
        rw [hWm_dim, finrank_top, hdim] at h1; omega
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ∉ Wm := by
        by_contra hall; push Not at hall
        exact hne_top (eq_top_iff.mpr fun v _ => hall v)
      have hspan : Wm ⊔ Submodule.span k {v₀} = ⊤ := by
        have hgt : Module.finrank k Wm < Module.finrank k ↥(Wm ⊔ Submodule.span k {v₀}) := by
          apply Submodule.finrank_lt_finrank_of_lt
          refine lt_of_le_of_ne le_sup_left fun h => hv₀ ?_
          rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₀)
        have hle : Module.finrank k ↥(Wm ⊔ Submodule.span k {v₀}) ≤ m + 1 := by
          rw [← hdim]; exact Submodule.finrank_le _
        have heq : Module.finrank k ↥(Wm ⊔ Submodule.span k {v₀}) = Module.finrank k V := by omega
        exact Submodule.eq_top_of_finrank_eq heq
      have hdecomp : ∀ v : V, ∃! p : Wm × k, p.1.1 + p.2 • v₀ = v := fun v => by
        have hv : v ∈ Wm ⊔ Submodule.span k {v₀} := hspan.symm ▸ Submodule.mem_top
        obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        refine ⟨(⟨w, hw⟩, c), rfl, ?_⟩
        rintro ⟨⟨w', hw'⟩, c'⟩ h
        have hdiff : (c' - c) • v₀ = w - w' := by
          rw [sub_smul]
          have h1 : w' + c' • v₀ = w + c • v₀ := h
          exact eq_sub_of_add_eq (by
            calc (c' • v₀ - c • v₀) + w' = (w' + c' • v₀) - c • v₀ := by abel
              _ = (w + c • v₀) - c • v₀ := by rw [h1]
              _ = w := by abel)
        have hc : c' = c := by
          by_contra hne
          have hv₀_mem : v₀ ∈ Wm := by
            have : v₀ = (c' - c)⁻¹ • (w - w') := by
              rw [← hdiff, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
            rw [this]; exact Wm.smul_mem _ (Wm.sub_mem hw hw')
          exact hv₀ hv₀_mem
        subst hc
        have hw_eq : w' = w := add_right_cancel h
        subst hw_eq; rfl
      have hK_fix : ∀ (g : res.ker) (w : Wm), g.1.1 w.1 = w.1 := fun g w =>
        congrArg (fun e : Wm ≃ₗ[k] Wm => (e w).1) g.2
      let pairOf (g : res.ker) : Wm × k := (hdecomp (g.1.1 v₀)).choose
      have hpair_spec (g : res.ker) : (pairOf g).1.1 + (pairOf g).2 • v₀ = g.1.1 v₀ :=
        (hdecomp (g.1.1 v₀)).choose_spec.1
      have hpair_uniq (g : res.ker) (w : Wm) (c : k) (h : w.1 + c • v₀ = g.1.1 v₀) :
          (w, c) = pairOf g :=
        (hdecomp (g.1.1 v₀)).choose_spec.2 (w, c) h
      have hpair_mul (g₁ g₂ : res.ker) :
          pairOf (g₁ * g₂) = ((pairOf g₂).1 + (pairOf g₂).2 • (pairOf g₁).1,
            (pairOf g₂).2 * (pairOf g₁).2) := by
        symm
        apply hpair_uniq
        have h1 : (g₁ * g₂).1.1 v₀ = g₁.1.1 (g₂.1.1 v₀) := rfl
        rw [h1, ← hpair_spec g₂, map_add, map_smul, hK_fix g₁ (pairOf g₂).1, ← hpair_spec g₁,
          smul_add, smul_smul]
        simp only [Submodule.coe_add, SetLike.val_smul, add_assoc]
      have hpair_one : pairOf 1 = (0, 1) := by
        symm; apply hpair_uniq
        change (0 : V) + (1 : k) • v₀ = v₀
        rw [zero_add, one_smul]
      have hχ_ne : ∀ g : res.ker, (pairOf g).2 ≠ 0 := fun g h0 => by
        have h1 := hpair_mul g⁻¹ g
        rw [inv_mul_cancel, hpair_one] at h1
        have h2 := congrArg Prod.snd h1
        simp only [h0, zero_mul] at h2
        exact one_ne_zero h2
      let χ : res.ker →* kˣ :=
        { toFun := fun g => Units.mk0 (pairOf g).2 (hχ_ne g)
          map_one' := Units.ext (by change (pairOf 1).2 = 1; rw [hpair_one])
          map_mul' := fun g₁ g₂ => Units.ext (by
            change (pairOf (g₁ * g₂)).2 = (pairOf g₁).2 * (pairOf g₂).2
            rw [hpair_mul, mul_comm]) }
      have hχker_comm : ∀ g₁ g₂ : χ.ker, g₁ * g₂ = g₂ * g₁ := fun g₁ g₂ => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        apply LinearEquiv.ext; intro v
        obtain ⟨⟨w, c⟩, rfl, _⟩ := hdecomp v
        have hact_eq : ∀ g : χ.ker, g.1.1.1 (w.1 + c • v₀) = w.1 + c • (pairOf g.1).1.1 + c • v₀ := fun g => by
          have hc1 : (pairOf g.1).2 = 1 := congrArg Units.val g.2
          rw [map_add, map_smul, hK_fix g.1 w, ← hpair_spec g.1, hc1, one_smul, smul_add, add_assoc]
        have h12 : (pairOf (g₁.1 * g₂.1)).1 = (pairOf g₁.1).1 + (pairOf g₂.1).1 := by
          have hc2 : (pairOf g₂.1).2 = 1 := congrArg Units.val g₂.2
          rw [hpair_mul, hc2, one_smul, add_comm]
        have h21 : (pairOf (g₂.1 * g₁.1)).1 = (pairOf g₁.1).1 + (pairOf g₂.1).1 := by
          have hc1 : (pairOf g₁.1).2 = 1 := congrArg Units.val g₁.2
          rw [hpair_mul, hc1, one_smul]
        change (g₁ * g₂).1.1.1 (w.1 + c • v₀) = (g₂ * g₁).1.1.1 (w.1 + c • v₀)
        rw [hact_eq (g₁ * g₂), hact_eq (g₂ * g₁)]
        change w.1 + c • (pairOf (g₁.1 * g₂.1)).1.1 + c • v₀ =
          w.1 + c • (pairOf (g₂.1 * g₁.1)).1.1 + c • v₀
        rw [h12, h21]
      have _ : Group.IsSolvable χ.ker := Group.isSolvable_of_comm hχker_comm
      have _ : Group.IsSolvable χ.range := Group.isSolvable_of_comm fun a b => mul_comm a b
      exact Group.isSolvable_of_ker_le_range χ.ker.subtype χ.rangeRestrict
        (fun x hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩)
    exact Group.isSolvable_of_ker_le_range res.ker.subtype res.rangeRestrict
      (fun x hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩)

/-- Index type for `W_flag(n) = ⨂_{d=1}^{n-1} Λ^d (k^n)` (`n ≥ 2`). -/
abbrev FlagIdx (n : ℕ) : Type := (d : Fin (n - 1)) → PowCard n (d.1 + 1)

/-- The comodule `⨂_{d=1}^{n-1} Λ^d (k^n)` attached to a comodule `ρ : Comodule k A (Fin n → k)`. -/
noncomputable def flagTensorComodule {A : Type u} [CommRing A] [HopfAlgebra k A]
    {n : ℕ} (ρ : Comodule k A (Fin n → k)) :
    Comodule k A (FlagIdx n → k) :=
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ρ.matrixCoeff (Pi.basisFun k (Fin n)) i j
  let C : Matrix (FlagIdx n) (FlagIdx n) A :=
    Matrix.of fun f₁ f₂ => ∏ d : Fin (n - 1), compoundMatrix A (d.1 + 1) M (f₁ d) (f₂ d)
  comoduleOfMatrix C
    (by
      intro f₁ f₂
      simp only [C]
      change (Bialgebra.counitAlgHom k A) (∏ d : Fin (n - 1), compoundMatrix A (d.1 + 1) M (f₁ d) (f₂ d)) = _
      rw [map_prod, Matrix.one_apply]
      have hfac : ∀ d : Fin (n - 1),
          (Bialgebra.counitAlgHom k A) (compoundMatrix A (d.1 + 1) M (f₁ d) (f₂ d)) =
            if f₁ d = f₂ d then (1 : k) else 0 := fun d => by
        have hmap := congrFun (congrFun (compoundMatrix_map (Bialgebra.counitAlgHom k A).toRingHom (d.1 + 1) M) (f₁ d)) (f₂ d)
        have hM1 : M.map (Bialgebra.counitAlgHom k A).toRingHom = 1 := by
          ext i j
          change Coalgebra.counit (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin n)) i j) =
            (1 : Matrix (Fin n) (Fin n) k) i j
          rw [Matrix.one_apply]
          exact ρ.counit_matrixCoeff (Pi.basisFun k (Fin n)) i j
        change (compoundMatrix A (d.1 + 1) M).map (Bialgebra.counitAlgHom k A).toRingHom (f₁ d) (f₂ d) = _
        rw [hmap, hM1, compoundMatrix_one, Matrix.one_apply]
      simp_rw [hfac]
      by_cases h : f₁ = f₂
      · subst h; simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ d : Fin (n - 1), f₁ d ≠ f₂ d := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨d₀, hd₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀]))
    (by
      intro f₁ f₂
      simp only [C]
      change (Bialgebra.comulAlgHom k A) (∏ d : Fin (n - 1), compoundMatrix A (d.1 + 1) M (f₁ d) (f₂ d)) = _
      rw [map_prod]
      have hfac : ∀ d : Fin (n - 1),
          (Bialgebra.comulAlgHom k A) (compoundMatrix A (d.1 + 1) M (f₁ d) (f₂ d)) =
            ∑ K : PowCard n (d.1 + 1),
              compoundMatrix A (d.1 + 1) M (f₁ d) K ⊗ₜ[k] compoundMatrix A (d.1 + 1) M K (f₂ d) := fun d => by
        have hcom := (extPowComodule ρ (Pi.basisFun k (Fin n)) (d.1 + 1)).comul_matrixCoeff
          (Pi.basisFun k (PowCard n (d.1 + 1))) (f₁ d) (f₂ d)
        simp only [extPowComodule_matrixCoeff] at hcom
        exact hcom
      simp_rw [hfac]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      -- `∏ d, (a d ⊗ₜ b d) = (∏ d, a d) ⊗ₜ (∏ d, b d)`.
      have hprod_tmul : ∀ (s : Finset (Fin (n - 1))) (a b : Fin (n - 1) → A),
          (∏ d ∈ s, (a d ⊗ₜ[k] b d)) = (∏ d ∈ s, a d) ⊗ₜ[k] (∏ d ∈ s, b d) := by
        intro s a b
        classical
        induction s using Finset.induction_on with
        | empty => simp [Algebra.TensorProduct.one_def]
        | insert x s hx ih =>
          rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, ih,
            Algebra.TensorProduct.tmul_mul_tmul]
      exact hprod_tmul Finset.univ _ _)

/-- Action of `g ∈ G(k)` on a pure tensor `⊗_d ω_d` in `flagTensorComodule ρ` is
`⊗_d ((Λ^{d+1} M(g)) ω_d)`. -/
lemma flagTensorComodule_toAutHom_pure {A : Type u} [CommRing A] [HopfAlgebra k A]
    {n : ℕ} (ρ : Comodule k A (Fin n → k))
    (g : WithConv (A →ₐ[k] k))
    (ω : ∀ d : Fin (n - 1), PowCard n (d.1 + 1) → k) :
    let Mg : Matrix (Fin n) (Fin n) k :=
      Matrix.of fun i j => g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin n)) i j)
    (flagTensorComodule ρ).toAutHom g (fun f => ∏ d, ω d (f d)) =
      fun f => ∏ d, ((compoundMatrix k (d.1 + 1) Mg).mulVec (ω d)) (f d) := by
  intro Mg
  ext f
  rw [flagTensorComodule, comoduleOfMatrix_toAutHom_apply]
  have hterm : ∀ f₂ : FlagIdx n,
      g.ofConv ((Matrix.of fun (a b : FlagIdx n) =>
        ∏ d : Fin (n - 1),
          compoundMatrix A (d.1 + 1) (Matrix.of fun i j => ρ.matrixCoeff (Pi.basisFun k (Fin n)) i j)
            (a d) (b d)) f f₂) * (∏ d, ω d (f₂ d)) =
      ∏ d : Fin (n - 1), compoundMatrix k (d.1 + 1) Mg (f d) (f₂ d) * ω d (f₂ d) := fun f₂ => by
    rw [Matrix.of_apply, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d _ => ?_
    congr 1
    have hmap := congrFun (congrFun
      (compoundMatrix_map g.ofConv.toRingHom (d.1 + 1)
        (Matrix.of fun i j => ρ.matrixCoeff (Pi.basisFun k (Fin n)) i j)) (f d)) (f₂ d)
    exact hmap
  simp_rw [hterm]
  have hR : (∏ d : Fin (n - 1), ((compoundMatrix k (d.1 + 1) Mg).mulVec (ω d)) (f d)) =
      ∏ d : Fin (n - 1), ∑ I : PowCard n (d.1 + 1),
        compoundMatrix k (d.1 + 1) Mg (f d) I * ω d I := rfl
  rw [hR, Fintype.prod_sum]

/-- **Segre Pure Tensor Characterisation**: a nonzero `z : FlagIdx n → k` is a pure tensor
`z(f) = ∏ d, ω d (f d)` iff all `2 × 2` Segre minors vanish. -/
lemma pureTensor_iff_segre_minors {n : ℕ} (hn : 2 ≤ n) (z : FlagIdx n → k) (hz : z ≠ 0) :
    (∃ ω : ∀ d : Fin (n - 1), PowCard n (d.1 + 1) → k,
      (∀ d, ω d ≠ 0) ∧ z = fun f => ∏ d, ω d (f d)) ↔
    (∀ (d : Fin (n - 1)) (I₁ I₂ : PowCard n (d.1 + 1)) (f₁ f₂ : FlagIdx n),
      z (Function.update f₁ d I₁) * z (Function.update f₂ d I₂) =
        z (Function.update f₁ d I₂) * z (Function.update f₂ d I₁)) := by
  classical
  constructor
  · rintro ⟨ω, _, rfl⟩ d I₁ I₂ f₁ f₂
    have hsplit : ∀ (f : FlagIdx n) (I : PowCard n (d.1 + 1)),
        (∏ j : Fin (n - 1), ω j (Function.update f d I j)) =
          ω d I * ∏ j ∈ Finset.univ.erase d, ω j (f j) := fun f I => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    dsimp only
    rw [hsplit f₁ I₁, hsplit f₂ I₂, hsplit f₁ I₂, hsplit f₂ I₁]; ring
  · intro hsegre
    have hex : ∃ f₀ : FlagIdx n, z f₀ ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    obtain ⟨f₀, hf₀⟩ := hex
    -- By induction on the Hamming distance `|{d | f d ≠ f₀ d}|`, prove
    -- `(z f₀)^(n - 2) * z f = ∏ d, z (Function.update f₀ d (f d))` (actually even cleaner:
    -- `z f = z f₀ * ∏ d, (z (update f₀ d (f d)) / z f₀)`).
    have hprod_eq : ∀ f : FlagIdx n,
        z f = z f₀ * ∏ d : Fin (n - 1), (z (Function.update f₀ d (f d)) / z f₀) := by
      intro f
      suffices h : ∀ (m : ℕ) (f : FlagIdx n),
          (Finset.univ.filter fun d : Fin (n - 1) => f d ≠ f₀ d).card = m →
          z f = z f₀ * ∏ d : Fin (n - 1), (z (Function.update f₀ d (f d)) / z f₀) by
        exact h _ f rfl
      intro m
      induction m with
      | zero =>
        intro f hcard
        have hf_eq : f = f₀ := by
          apply funext; intro d
          by_contra hne
          have hmem : d ∈ Finset.univ.filter (fun d => f d ≠ f₀ d) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ d, hne⟩
          have hpos : 0 < (Finset.univ.filter (fun d => f d ≠ f₀ d)).card :=
            Finset.card_pos.mpr ⟨d, hmem⟩
          omega
        subst hf_eq
        have h1 : ∀ d : Fin (n - 1), z (Function.update f d (f d)) / z f = 1 := fun d => by
          rw [Function.update_eq_self, div_self hf₀]
        simp_rw [h1]; simp
      | succ m ih =>
        intro f hcard
        have hne_empty : (Finset.univ.filter fun d : Fin (n - 1) => f d ≠ f₀ d).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨d₀, hd₀⟩ := hne_empty
        have hd₀_ne : f d₀ ≠ f₀ d₀ := (Finset.mem_filter.mp hd₀).2
        let f' : FlagIdx n := Function.update f d₀ (f₀ d₀)
        have hf'_filt : (Finset.univ.filter fun d : Fin (n - 1) => f' d ≠ f₀ d) =
            (Finset.univ.filter fun d : Fin (n - 1) => f d ≠ f₀ d).erase d₀ := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, f']
          by_cases hd : d = d₀
          · subst hd; simp
          · simp [hd]
        have hf'_card : (Finset.univ.filter fun d : Fin (n - 1) => f' d ≠ f₀ d).card = m := by
          rw [hf'_filt, Finset.card_erase_of_mem hd₀, hcard]; omega
        have hih := ih f' hf'_card
        -- Segre relation: `z f * z f₀ = z f' * z (update f₀ d₀ (f d₀))`.
        have hrel := hsegre d₀ (f d₀) (f₀ d₀) f f₀
        rw [Function.update_eq_self, Function.update_eq_self] at hrel
        change z f * z f₀ = z f' * z (Function.update f₀ d₀ (f d₀)) at hrel
        have hzf : z f = z f' * (z (Function.update f₀ d₀ (f d₀)) / z f₀) := by
          rw [← mul_div_assoc, eq_div_iff hf₀]; exact hrel
        rw [hzf, hih]
        have hprod_split :
            (∏ d : Fin (n - 1), z (Function.update f₀ d (f d)) / z f₀) =
            (z (Function.update f₀ d₀ (f d₀)) / z f₀) *
              ∏ d ∈ Finset.univ.erase d₀, z (Function.update f₀ d (f d)) / z f₀ :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d₀)).symm
        have hprod_f' :
            (∏ d : Fin (n - 1), z (Function.update f₀ d (f' d)) / z f₀) =
              ∏ d ∈ Finset.univ.erase d₀, z (Function.update f₀ d (f d)) / z f₀ := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d₀)]
          have h0 : z (Function.update f₀ d₀ (f' d₀)) / z f₀ = 1 := by
            simp only [f', Function.update_self, Function.update_eq_self, div_self hf₀]
          rw [h0, one_mul]
          refine Finset.prod_congr rfl fun d hd => by
            simp only [f', Function.update_of_ne (Finset.ne_of_mem_erase hd)]
        rw [hprod_split, hprod_f']; ring
    let d0 : Fin (n - 1) := ⟨0, by omega⟩
    let ω : ∀ d : Fin (n - 1), PowCard n (d.1 + 1) → k := fun d I =>
      if d = d0 then z (Function.update f₀ d I) else z (Function.update f₀ d I) / z f₀
    refine ⟨ω, ?_, ?_⟩
    · intro d hω0
      have hval := congrFun hω0 (f₀ d)
      simp only [ω, Function.update_eq_self, Pi.zero_apply] at hval
      split_ifs at hval
      · exact hf₀ hval
      · exact div_ne_zero hf₀ hf₀ hval
    · ext f
      rw [hprod_eq f]
      rw [← Finset.mul_prod_erase Finset.univ (fun d => ω d (f d)) (Finset.mem_univ d0)]
      rw [← Finset.mul_prod_erase Finset.univ (fun d => z (Function.update f₀ d (f d)) / z f₀)
        (Finset.mem_univ d0)]
      have hd0_ω : ω d0 (f d0) = z (Function.update f₀ d0 (f d0)) := by simp [ω]
      have hrest : (∏ d ∈ Finset.univ.erase d0, ω d (f d)) =
          ∏ d ∈ Finset.univ.erase d0, z (Function.update f₀ d (f d)) / z f₀ :=
        Finset.prod_congr rfl fun d hd => by simp [ω, Finset.ne_of_mem_erase hd]
      rw [hd0_ω, hrest, ← mul_assoc, mul_div_cancel₀ _ hf₀]

/-- **Flag Cone `flagCone k n ⊆ (FlagIdx n → k)`** (`n ≥ 2`): the set of nonzero pure tensors
`z = ⊗_{d=1}^{n-1} ω_d` such that `W(ω_1) ≤ W(ω_2) ≤ … ≤ W(ω_{n-1})` with `dim W(ω_d) = d`. -/
def flagCone (k : Type u) [Field k] (n : ℕ) : Set (FlagIdx n → k) :=
  { z | ∃ ω : ∀ d : Fin (n - 1), PowCard n (d.1 + 1) → k,
      (∀ d, ω d ≠ 0) ∧
      (∀ d : Fin (n - 1), Module.finrank k (wedgeKer (ω d)) = d.1 + 1) ∧
      (∀ (d : Fin (n - 1)) (h : d.1 + 1 < n - 1),
        wedgeKer (ω d) ≤ wedgeKer (ω ⟨d.1 + 1, h⟩)) ∧
      z = fun f => ∏ d, ω d (f d) }

/-- The line stabiliser subgroup `Stab_G([x]) = {g ∈ G(k) | ∃ c ≠ 0, ρ(g) x = c • x}` in `G(k)`. -/
def stabLineSubgroup {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (x : Fin m → k) :
    Subgroup (WithConv (A →ₐ[k] k)) where
  carrier := { g | ∃ c : k, c ≠ 0 ∧ ρ.toAutHom g x = c • x }
  one_mem' := ⟨1, one_ne_zero, by rw [map_one, one_smul]; rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    have hmul : ρ.toAutHom (g₁ * g₂) x = ρ.toAutHom g₁ (ρ.toAutHom g₂ x) := by
      rw [map_mul]; rfl
    rw [hmul, h₂, map_smul, h₁, smul_smul, mul_comm]
  inv_mem' := by
    rintro g ⟨c, hc, hg⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    have h1 := congrArg (ρ.toAutHom g⁻¹) hg
    have hL : ρ.toAutHom g⁻¹ (ρ.toAutHom g x) = x := by
      change (ρ.toAutHom g⁻¹ * ρ.toAutHom g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hL, map_smul] at h1
    have h2 := congrArg (fun v => c⁻¹ • v) h1.symm
    rw [inv_smul_smul₀ hc] at h2
    exact h2

/-- Cleaner exact minor rank criterion: `finrank (range M.mulVecLin) < s` iff every `s × s`
submatrix of `M` has determinant `0`. -/
lemma finrank_range_mulVecLin_lt_iff_minors_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β k) (s : ℕ) :
    Module.finrank k (LinearMap.range M.mulVecLin) < s ↔
      ∀ (rows : Fin s → α) (cols : Fin s → β), (M.submatrix rows cols).det = 0 := by
  classical
  constructor
  · intro hlt rows cols
    -- The `s` columns of `M.submatrix rows cols` lie in the image of `res ∘ M.mulVecLin`, which
    -- has dimension `< s`, so `M.submatrix rows cols` is not invertible, hence has `det = 0`.
    by_contra hdet
    have hunit : IsUnit (M.submatrix rows cols).det := isUnit_iff_ne_zero.mpr hdet
    let res : (α → k) →ₗ[k] (Fin s → k) :=
      { toFun := fun w i => w (rows i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let inc : (Fin s → k) →ₗ[k] (β → k) :=
      { toFun := fun u b => ∑ j : Fin s, if cols j = b then u j else 0
        map_add' := fun u₁ u₂ => by
          ext b; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        map_smul' := fun c u => by
          ext b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring }
    have hcomp : res.comp (M.mulVecLin.comp inc) = (M.submatrix rows cols).mulVecLin := by
      apply LinearMap.ext; intro u; ext i
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, res, inc,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (cols j)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hinj : Function.Injective (M.submatrix rows cols).mulVecLin := by
      have hker := (Matrix.ker_mulVecLin_eq_bot_iff (M := M.submatrix rows cols)).mpr
        (by
          intro v hv
          have := congrArg (M.submatrix rows cols)⁻¹.mulVec hv
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
          exact this)
      exact LinearMap.ker_eq_bot.mp hker
    have hle1 : s ≤ Module.finrank k (LinearMap.range (M.mulVecLin.comp inc)) := by
      have hinj2 : Function.Injective (M.mulVecLin.comp inc) := fun u₁ u₂ h =>
        hinj (by rw [← hcomp]; exact congrArg res h)
      have := LinearMap.finrank_range_of_inj hinj2
      rw [Module.finrank_fin_fun] at this; omega
    have hle2 : Module.finrank k (LinearMap.range (M.mulVecLin.comp inc)) ≤
        Module.finrank k (LinearMap.range M.mulVecLin) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range inc M.mulVecLin)
    omega
  · intro hminors
    by_contra hge
    push Not at hge
    -- Pick `s` linearly independent columns `cols : Fin s → β` of `M` (since `span(cols) = range M`
    -- has `finrank ≥ s`).
    have hspan : Submodule.span k (Set.range fun j : β => fun i : α => M i j) =
        LinearMap.range M.mulVecLin := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨Pi.single j 1, ?_⟩
        ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [hxj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · rintro _ ⟨u, rfl⟩
        have hu : M.mulVec u = ∑ j : β, u j • (fun i : α => M i j) := by
          ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [Matrix.mulVecLin_apply, hu]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    -- Extract `s` linearly independent columns of `M`.
    obtain ⟨t, ht_ind, ht_card⟩ : ∃ t : Finset β,
        LinearIndependent k (fun j : t => fun i : α => M i j.1) ∧ t.card = s := by
      -- Since `dim(span(range col)) ≥ s`, choose a maximal linearly independent subset of `β`
      -- (it spans `range M`, so its card `≥ s`), then take a subset of size `s`.
      obtain ⟨bSet, hb_sub, hb_span, hb_ind⟩ :=
        exists_linearIndependent k (Set.range fun j : β => fun i : α => M i j)
      have hb_fin : bSet.Finite := Set.Finite.subset (Set.finite_range _) hb_sub
      let bFin : Finset (α → k) := hb_fin.toFinset
      have hbFin_coe : (bFin : Set (α → k)) = bSet := hb_fin.coe_toFinset
      have _ : Fintype bSet := hb_fin.fintype
      have hb_card : s ≤ bFin.card := by
        have hdim_eq : Module.finrank k (Submodule.span k (bFin : Set (α → k))) = bFin.card := by
          rw [hbFin_coe, finrank_span_set_eq_card (s := bSet) hb_ind]
          exact congrArg Finset.card (Finset.ext fun x => by simp [bFin])
        have hsp : Submodule.span k (bFin : Set (α → k)) = LinearMap.range M.mulVecLin := by
          rw [hbFin_coe, hb_span, hspan]
        rw [hsp] at hdim_eq; omega
      obtain ⟨bSub, hbSub_le, hbSub_card⟩ := Finset.exists_subset_card_eq hb_card
      have hchoose : ∀ v : bSub, ∃ j : β, (fun i => M i j) = v.1 := fun v =>
        hb_sub (hb_fin.mem_toFinset.mp (hbSub_le v.2))
      let pick : bSub → β := fun v => (hchoose v).choose
      have hpick_spec : ∀ v : bSub, (fun i => M i (pick v)) = v.1 := fun v => (hchoose v).choose_spec
      have hpick_inj : Function.Injective pick := fun v₁ v₂ h =>
        Subtype.ext (by rw [← hpick_spec v₁, ← hpick_spec v₂, h])
      let t : Finset β := Finset.univ.image pick
      have ht_card : t.card = s := by
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe, hbSub_card]
      have ht_ind : LinearIndependent k (fun j : t => fun i : α => M i j.1) := by
        have hind_sub : LinearIndependent k (fun v : bSub => v.1) :=
          hb_ind.comp (fun v : bSub => (⟨v.1, hb_fin.mem_toFinset.mp (hbSub_le v.2)⟩ : bSet))
            (fun v₁ v₂ h => Subtype.ext (congrArg (Subtype.val : bSet → α → k) h))
        let fBij : bSub → t := fun v => ⟨pick v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
        let e : t ≃ bSub :=
          (Equiv.ofBijective fBij
            ⟨fun v₁ v₂ h => hpick_inj (congrArg Subtype.val h),
             fun ⟨j, hj⟩ => by
               obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
               exact ⟨v, rfl⟩⟩).symm
        have he_eq : (fun j : t => fun i : α => M i j.1) = (fun v : bSub => v.1) ∘ e := by
          ext ⟨j, hj⟩ i
          have h1 : pick (e ⟨j, hj⟩) = j := congrArg (Subtype.val : t → β) (e.symm_apply_apply ⟨j, hj⟩)
          rw [Function.comp_apply, ← hpick_spec (e ⟨j, hj⟩), h1]
        rw [he_eq]
        exact hind_sub.comp e e.injective
      exact ⟨t, ht_ind, ht_card⟩
    let cols : Fin s → β := fun j => (t.equivFinOfCardEq ht_card).symm j
    have hcols_ind : LinearIndependent k (fun j : Fin s => fun i : α => M i (cols j)) := by
      exact ht_ind.comp (t.equivFinOfCardEq ht_card).symm (Equiv.injective _)
    let N : Matrix α (Fin s) k := Matrix.of fun i j => M i (cols j)
    have hN_inj : Function.Injective N.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hlin : ∑ j : Fin s, u j • (fun i : α => M i (cols j)) = 0 := by
        ext i; have hi := congrFun hu i
        change ∑ j : Fin s, M i (cols j) * u j = 0 at hi
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
      have h0 := Fintype.linearIndependent_iff.mp hcols_ind u hlin
      exact funext h0
    have hNT_surj : Function.Surjective Nᵀ.mulVecLin := by
      have hrank : Module.finrank k (LinearMap.range Nᵀ.mulVecLin) = s := by
        have hdual : ∀ φ : Fin s → k, ∃ w : α → k, Nᵀ.mulVec w = φ := by
          intro φ
          let f : (Fin s → k) →ₗ[k] k :=
            { toFun := fun u => dotProduct φ u
              map_add' := fun u₁ u₂ => dotProduct_add φ u₁ u₂
              map_smul' := fun c u => by simp [dotProduct_smul] }
          let eRng : (Fin s → k) ≃ₗ[k] LinearMap.range N.mulVecLin :=
            LinearEquiv.ofInjective N.mulVecLin hN_inj
          let fRng : LinearMap.range N.mulVecLin →ₗ[k] k := f.comp eRng.symm.toLinearMap
          obtain ⟨g, hg⟩ := fRng.exists_extend
          refine ⟨fun i => g (Pi.single i 1), ?_⟩
          ext j
          have hj : g (N.mulVecLin (Pi.single j 1)) = f (Pi.single j 1) := by
            have h1 := LinearMap.congr_fun hg ⟨N.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
            have h2 : eRng.symm ⟨N.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ = Pi.single j 1 :=
              eRng.symm_apply_apply (Pi.single j 1)
            change g (N.mulVecLin (Pi.single j 1)) = f (eRng.symm ⟨N.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩) at h1
            rw [h2] at h1; exact h1
          have hL : g (N.mulVecLin (Pi.single j 1)) = Nᵀ.mulVec (fun i => g (Pi.single i 1)) j := by
            have hvec : N.mulVecLin (Pi.single j 1) = ∑ i : α, N i j • (Pi.single i (1 : k) : α → k) := by
              ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
              · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
                change ∑ x : Fin s, N i x * (Pi.single j (1 : k) : Fin s → k) x = N i j
                rw [Finset.sum_eq_single j]
                · simp
                · intro x _ hxj; simp [hxj]
                · intro h; exact absurd (Finset.mem_univ j) h
              · intro a _ hai; simp [hai.symm]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            rw [hvec, map_sum]
            simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          have hR : f (Pi.single j 1) = φ j := by
            change ∑ x : Fin s, φ x * (Pi.single j (1 : k) : Fin s → k) x = φ j
            rw [Finset.sum_eq_single j]
            · simp
            · intro x _ hxj; simp [hxj]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [← hL, hj, hR]
        have htop : LinearMap.range Nᵀ.mulVecLin = ⊤ :=
          eq_top_iff.mpr fun φ _ => hdual φ
        rw [htop, finrank_top, Module.finrank_fin_fun]
      intro φ
      have htop : LinearMap.range Nᵀ.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
      have : φ ∈ LinearMap.range Nᵀ.mulVecLin := htop.symm ▸ Submodule.mem_top
      exact this
    have hNT_span : Submodule.span k (Set.range fun i : α => fun j : Fin s => N i j) = ⊤ := by
      rw [eq_top_iff]; intro φ _
      obtain ⟨w, rfl⟩ := hNT_surj φ
      have hw : Nᵀ.mulVecLin w = ∑ i : α, w i • (fun j : Fin s => N i j) := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hw]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨rSet, hr_sub, hr_span, hr_ind⟩ :=
      exists_linearIndependent k (Set.range fun i : α => fun j : Fin s => N i j)
    have hr_fin : rSet.Finite := Set.Finite.subset (Set.finite_range _) hr_sub
    let rFin : Finset (Fin s → k) := hr_fin.toFinset
    have hrFin_coe : (rFin : Set (Fin s → k)) = rSet := hr_fin.coe_toFinset
    have _ : Fintype rSet := hr_fin.fintype
    have hr_card : rFin.card = s := by
      have hdim_eq : Module.finrank k (Submodule.span k (rFin : Set (Fin s → k))) = rFin.card := by
        rw [hrFin_coe, finrank_span_set_eq_card (s := rSet) hr_ind]
        exact congrArg Finset.card (Finset.ext fun x => by simp [rFin])
      have hsp : Submodule.span k (rFin : Set (Fin s → k)) = ⊤ := by
        rw [hrFin_coe, hr_span, hNT_span]
      rw [hsp, finrank_top, Module.finrank_fin_fun] at hdim_eq
      exact hdim_eq.symm
    have hchoose_r : ∀ v : rFin, ∃ i : α, (fun j => N i j) = v.1 := fun v =>
      hr_sub (hr_fin.mem_toFinset.mp v.2)
    let rows : Fin s → α := fun a => (hchoose_r ((rFin.equivFinOfCardEq hr_card).symm a)).choose
    have hrows_spec : ∀ a : Fin s, (fun j => N (rows a) j) = ((rFin.equivFinOfCardEq hr_card).symm a).1 :=
      fun a => (hchoose_r _).choose_spec
    have hrows_ind : LinearIndependent k (fun a : Fin s => fun j : Fin s => (M.submatrix rows cols) a j) := by
      have hind_fin : LinearIndependent k (fun a : Fin s => ((rFin.equivFinOfCardEq hr_card).symm a).1) :=
        hr_ind.comp (fun a : Fin s => (⟨((rFin.equivFinOfCardEq hr_card).symm a).1,
          hr_fin.mem_toFinset.mp ((rFin.equivFinOfCardEq hr_card).symm a).2⟩ : rSet))
          (fun a₁ a₂ h => (rFin.equivFinOfCardEq hr_card).symm.injective
            (Subtype.ext (congrArg (Subtype.val : rSet → Fin s → k) h)))
      convert hind_fin using 1
      ext a j; exact congrFun (hrows_spec a) j
    have hdet_ne : (M.submatrix rows cols).det ≠ 0 := by
      intro h0
      have hker := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      -- Transpose: `det (M.submatrix rows cols)ᵀ = 0`, so its rows (columns of transpose) are linearly dependent.
      have h0T : (M.submatrix rows cols)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact h0
      obtain ⟨c, hc_ne, hc_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0T
      have hlin : ∑ a : Fin s, c a • (fun j : Fin s => (M.submatrix rows cols) a j) = 0 := by
        ext j; have hj := congrFun hc_eq j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
      exact hc_ne (funext (Fintype.linearIndependent_iff.mp hrows_ind c hlin))
    exact hdet_ne (hminors rows cols)

/-- Reindexed comodule `flagTensorComoduleFin ρ : Comodule k A (Fin m → k)` on
`m = Fintype.card (FlagIdx n)` via `eIdx := Fintype.equivFin (FlagIdx n)`. -/
noncomputable def flagTensorComoduleFin {A : Type u} [CommRing A] [HopfAlgebra k A]
    {n : ℕ} (ρ : Comodule k A (Fin n → k)) :
    Comodule k A (Fin (Fintype.card (FlagIdx n)) → k) :=
  let eIdx := Fintype.equivFin (FlagIdx n)
  let σ := flagTensorComodule ρ
  let C : Matrix (Fin (Fintype.card (FlagIdx n))) (Fin (Fintype.card (FlagIdx n))) A :=
    Matrix.of fun i j => σ.matrixCoeff (Pi.basisFun k (FlagIdx n)) (eIdx.symm i) (eIdx.symm j)
  comoduleOfMatrix C
    (fun i j => by
      simp only [C, Matrix.of_apply, Matrix.one_apply]
      rw [σ.counit_matrixCoeff]
      by_cases h : i = j
      · subst h; simp
      · simp [h, eIdx.symm.injective.ne h])
    (fun i j => by
      simp only [C, Matrix.of_apply]
      rw [σ.comul_matrixCoeff]
      exact (Equiv.sum_comp eIdx.symm fun f =>
        σ.matrixCoeff (Pi.basisFun k (FlagIdx n)) (eIdx.symm i) f ⊗ₜ[k]
          σ.matrixCoeff (Pi.basisFun k (FlagIdx n)) f (eIdx.symm j)).symm)

lemma flagTensorComoduleFin_toAutHom {A : Type u} [CommRing A] [HopfAlgebra k A]
    {n : ℕ} (ρ : Comodule k A (Fin n → k)) (g : WithConv (A →ₐ[k] k))
    (x : Fin (Fintype.card (FlagIdx n)) → k) :
    ((flagTensorComoduleFin ρ).toAutHom g x) ∘ Fintype.equivFin (FlagIdx n) =
      (flagTensorComodule ρ).toAutHom g (x ∘ Fintype.equivFin (FlagIdx n)) := by
  let eIdx := Fintype.equivFin (FlagIdx n)
  ext f
  rw [Function.comp_apply, flagTensorComoduleFin, comoduleOfMatrix_toAutHom_apply]
  have hR : (flagTensorComodule ρ).toAutHom g (x ∘ eIdx) f =
      ∑ f' : FlagIdx n,
        g.ofConv ((flagTensorComodule ρ).matrixCoeff (Pi.basisFun k (FlagIdx n)) f f') * x (eIdx f') := by
    rw [flagTensorComodule, comoduleOfMatrix_toAutHom_apply]
    refine Finset.sum_congr rfl fun f' _ => ?_
    congr 1
    rw [comoduleOfMatrix_matrixCoeff]
  rw [hR]
  conv_rhs => rw [← Equiv.sum_comp eIdx.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]; rfl

/-- **Polynomial Characterisation of the Flag Variety `ℱ(V)`**:
`Z := {x : Fin m → k | x ∘ eIdx ∈ flagCone k n}` (`n ≥ 2`) is:
1. Projective Zariski-closed (`IsProjectiveClosed Z`),
2. `G(k)`-invariant under `flagTensorComoduleFin ρ`,
3. Every `x ∈ Z` has a **solvable** line stabiliser `stabLineSubgroup (flagTensorComoduleFin ρ) x`. -/
theorem flagCone_properties {A : Type u} [CommRing A] [HopfAlgebra k A]
    {n : ℕ} (hn : 2 ≤ n) (ρ : Comodule k A (Fin n → k))
    (hfaith : Function.Injective ρ.toAutHom) :
    let eIdx : FlagIdx n ≃ Fin (Fintype.card (FlagIdx n)) := Fintype.equivFin (FlagIdx n)
    let m : ℕ := Fintype.card (FlagIdx n)
    let ρF : Comodule k A (Fin m → k) := flagTensorComoduleFin ρ
    let Z : Set (Fin m → k) := { x | x ∘ eIdx ∈ flagCone k n }
    IsProjectiveClosed Z ∧
    (∀ (g : WithConv (A →ₐ[k] k)) (x : Fin m → k), x ∈ Z → ρF.toAutHom g x ∈ Z) ∧
    (∀ x ∈ Z, Group.IsSolvable (stabLineSubgroup ρF x)) := by
  classical
  intro eIdx m ρF Z
  -- Helper: standard basis flag `ωStd d = e_{{0, ..., d}}` lies in `flagCone k n`.
  let stdSubset (d : Fin (n - 1)) : PowCard n (d.1 + 1) :=
    ⟨Finset.univ.filter fun a : Fin n => a.1 < d.1 + 1, by
      let fInj : Fin (d.1 + 1) → Fin n := fun j => ⟨j.1, by omega⟩
      have hbij : Finset.univ.filter (fun a : Fin n => a.1 < d.1 + 1) =
          Finset.univ.image fInj := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fInj]
        exact ⟨fun h => ⟨⟨a.1, h⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
      have hfInj : Function.Injective fInj := fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      rw [hbij, Finset.card_image_of_injective Finset.univ hfInj, Finset.card_fin]⟩
  let ωStd : ∀ d : Fin (n - 1), PowCard n (d.1 + 1) → k :=
    fun d => Pi.single (stdSubset d) (1 : k)
  have hωStd_ker : ∀ (d : Fin (n - 1)) (v : Fin n → k),
      v ∈ wedgeKer (ωStd d) ↔ ∀ a : Fin n, d.1 + 1 ≤ a.1 → v a = 0 := by
    intro d v
    rw [mem_wedgeKer_iff]
    constructor
    · intro hv a ha
      have ha_not : a ∉ (stdSubset d).1 := by
        simp only [stdSubset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      let J : PowCard n (d.1 + 1 + 1) :=
        ⟨insert a (stdSubset d).1, by rw [Finset.card_insert_of_notMem ha_not, (stdSubset d).2]⟩
      have ha_img : a ∈ Finset.image J.emb Finset.univ := by
        rw [J.range_emb]; exact Finset.mem_insert_self a _
      obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp ha_img
      have hvJ := congrFun hv J
      rw [wedgeVec, Finset.sum_eq_single r₀] at hvJ
      · have herase : powCardErase J r₀ = stdSubset d := by
          apply Subtype.ext
          change (insert a (stdSubset d).1).erase (J.emb r₀) = (stdSubset d).1
          rw [hr₀, Finset.erase_insert ha_not]
        rw [hr₀, herase] at hvJ
        have h1 : ωStd d (stdSubset d) = 1 := Pi.single_eq_same _ _
        rw [h1, mul_one] at hvJ
        exact (mul_eq_zero.mp hvJ).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      · intro r _ hrr₀
        have hne : powCardErase J r ≠ stdSubset d := fun heq => by
          have ha_mem : a ∈ (powCardErase J r).1 := by
            simp only [powCardErase, Finset.mem_erase]
            exact ⟨fun h => hrr₀ (J.emb.injective (h.symm.trans hr₀.symm)),
              Finset.mem_insert_self a _⟩
          rw [heq] at ha_mem; exact ha_not ha_mem
        have h0 : ωStd d (powCardErase J r) = 0 := Pi.single_eq_of_ne hne _
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · intro hv
      ext J
      rw [wedgeVec, Pi.zero_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases heq : powCardErase J r = stdSubset d
      · have hnot : J.emb r ∉ (stdSubset d).1 := by
          rw [← heq]; exact Finset.notMem_erase (J.emb r) J.1
        have hge : d.1 + 1 ≤ (J.emb r).1 := by
          simp only [stdSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
        rw [hv _ hge, mul_zero, zero_mul]
      · rw [show ωStd d (powCardErase J r) = 0 from Pi.single_eq_of_ne heq _, mul_zero]
  have hωStd_mem : (fun f : FlagIdx n => ∏ d, ωStd d (f d)) ∈ flagCone k n := by
    refine ⟨ωStd, fun d h0 => (one_ne_zero (α := k)) (by simpa [ωStd] using congrFun h0 (stdSubset d)),
      fun d => ?_, fun d hd v hv => ?_, rfl⟩
    · let eW : wedgeKer (ωStd d) ≃ₗ[k] (Fin (d.1 + 1) → k) :=
        { toFun := fun v j => v.1 ⟨j.1, by omega⟩
          invFun := fun u => ⟨fun a => if h : a.1 < d.1 + 1 then u ⟨a.1, h⟩ else 0,
            (hωStd_ker d _).mpr fun a ha => by split_ifs with h <;> [omega; rfl]⟩
          left_inv := fun ⟨v, hv⟩ => Subtype.ext (funext fun a => by
            dsimp only
            split_ifs with h
            · rfl
            · exact ((hωStd_ker d v).mp hv a (by omega)).symm)
          right_inv := fun u => funext fun j => by simp [j.2]
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [LinearEquiv.finrank_eq eW, Module.finrank_fin_fun]
    · rw [hωStd_ker] at hv ⊢
      intro a ha; exact hv a (by dsimp only at ha; omega)
  -- Helper: matrix of the combined wedge map `v ↦ (v ∧ slice_lo, v ∧ slice_hi)` as polynomials in `X`.
  let slicePoly (d : Fin (n - 1)) (f₀ : FlagIdx n) (I : PowCard n (d.1 + 1)) :
      MvPolynomial (Fin m) k :=
    MvPolynomial.X (eIdx (Function.update f₀ d I))
  let wedgePolyEntry {d : ℕ} (hd : d < n - 1) (f₀ : FlagIdx n)
      (J : PowCard n (d + 1 + 1)) (a : Fin n) : MvPolynomial (Fin m) k :=
    ∑ r : Fin (d + 1 + 1),
      if J.emb r = a then
        MvPolynomial.C ((-1 : k) ^ (r : ℕ)) * slicePoly ⟨d, hd⟩ f₀ (powCardErase J r)
      else 0
  have hwedgePoly_eval : ∀ {d : ℕ} (hd : d < n - 1) (f₀ : FlagIdx n) (x : Fin m → k)
      (J : PowCard n (d + 1 + 1)) (v : Fin n → k),
      ∑ a : Fin n, MvPolynomial.eval x (wedgePolyEntry hd f₀ J a) * v a =
        wedgeVec v (fun I => (x ∘ eIdx) (Function.update f₀ ⟨d, hd⟩ I)) J := by
    intro d hd f₀ x J v
    simp only [wedgePolyEntry, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [wedgeVec]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (J.emb r)]
    · simp only [↓reduceIte, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, slicePoly,
        Function.comp_apply]
      ring
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Combined matrix `ΨPoly` for `d : Fin (n - 2)` and `f₀ : FlagIdx n` over `MvPolynomial (Fin m) k`:
  let ΨPoly (d : Fin (n - 2)) (f₀ : FlagIdx n) :
      Matrix (PowCard n (d.1 + 1 + 1) ⊕ PowCard n (d.1 + 2 + 1)) (Fin n) (MvPolynomial (Fin m) k) :=
    Matrix.of fun row a =>
      Sum.casesOn row
        (fun J₁ => wedgePolyEntry (by omega : d.1 < n - 1) f₀ J₁ a)
        (fun J₂ => wedgePolyEntry (by omega : d.1 + 1 < n - 1) f₀ J₂ a)
  let ΨEval (d : Fin (n - 2)) (f₀ : FlagIdx n) (x : Fin m → k) :
      Matrix (PowCard n (d.1 + 1 + 1) ⊕ PowCard n (d.1 + 2 + 1)) (Fin n) k :=
    (ΨPoly d f₀).map (MvPolynomial.eval x)
  have hΨEval_ker : ∀ (d : Fin (n - 2)) (f₀ : FlagIdx n) (x : Fin m → k),
      LinearMap.ker (ΨEval d f₀ x).mulVecLin =
        wedgeKer (fun (I : PowCard n (d.1 + 1)) => (x ∘ eIdx) (Function.update f₀ ⟨d.1, by omega⟩ I)) ⊓
        wedgeKer (fun (J : PowCard n (d.1 + 2)) => (x ∘ eIdx) (Function.update f₀ ⟨d.1 + 1, by omega⟩ J)) := by
    intro d f₀ x
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_inf, mem_wedgeKer_iff]
    constructor
    · intro hv
      constructor
      · ext J₁
        have h1 := congrFun hv (Sum.inl J₁)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ΨEval, Matrix.map_apply,
          ΨPoly, Matrix.of_apply, Pi.zero_apply] at h1
        rwa [hwedgePoly_eval] at h1
      · ext J₂
        have h2 := congrFun hv (Sum.inr J₂)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ΨEval, Matrix.map_apply,
          ΨPoly, Matrix.of_apply, Pi.zero_apply] at h2
        rwa [hwedgePoly_eval] at h2
    · rintro ⟨h1, h2⟩
      ext row
      rcases row with J₁ | J₂
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ΨEval, Matrix.map_apply,
          ΨPoly, Matrix.of_apply, Pi.zero_apply]
        rw [hwedgePoly_eval]; exact congrFun h1 J₁
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ΨEval, Matrix.map_apply,
          ΨPoly, Matrix.of_apply, Pi.zero_apply]
        rw [hwedgePoly_eval]; exact congrFun h2 J₂
  -- Define the polynomial set `F` = Segre `2 × 2` minors ∪ `(n - d) × (n - d)` minors of `ΨPoly d f₀`.
  let FSegre : Set (MvPolynomial (Fin m) k) :=
    { p | ∃ (d : Fin (n - 1)) (I₁ I₂ : PowCard n (d.1 + 1)) (f₁ f₂ : FlagIdx n),
        p = MvPolynomial.X (eIdx (Function.update f₁ d I₁)) *
            MvPolynomial.X (eIdx (Function.update f₂ d I₂)) -
            MvPolynomial.X (eIdx (Function.update f₁ d I₂)) *
            MvPolynomial.X (eIdx (Function.update f₂ d I₁)) }
  let FInc : Set (MvPolynomial (Fin m) k) :=
    { p | ∃ (d : Fin (n - 2)) (f₀ : FlagIdx n)
        (rows : Fin (n - d.1) → PowCard n (d.1 + 1 + 1) ⊕ PowCard n (d.1 + 2 + 1))
        (cols : Fin (n - d.1) → Fin n),
        p = ((ΨPoly d f₀).submatrix rows cols).det }
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- Nonempty:
    refine ⟨(fun f => ∏ d, ωStd d (f d)) ∘ eIdx.symm, ?_⟩
    change ((fun f => ∏ d, ωStd d (f d)) ∘ eIdx.symm) ∘ eIdx ∈ flagCone k n
    convert hωStd_mem using 1
    ext f; simp
  · -- `x ∈ Z → x ≠ 0`:
    rintro x ⟨ω, hω_ne, _, _, hxeq⟩ hx0
    have hchoose : ∀ d : Fin (n - 1), ∃ I : PowCard n (d.1 + 1), ω d I ≠ 0 := fun d => by
      by_contra h; push Not at h; exact hω_ne d (funext h)
    let f : FlagIdx n := fun d => (hchoose d).choose
    have hprod_ne : ∏ d : Fin (n - 1), ω d (f d) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun d _ => (hchoose d).choose_spec
    have hval := congrFun hxeq f
    simp only [Function.comp_apply, hx0, Pi.zero_apply] at hval
    exact hprod_ne hval.symm
  · -- Cone (`c ≠ 0 → x ∈ Z → c • x ∈ Z`):
    rintro c hc x ⟨ω, hω_ne, hω_dim, hω_nest, hxeq⟩
    let d0 : Fin (n - 1) := ⟨0, by omega⟩
    let ω' : ∀ d : Fin (n - 1), PowCard n (d.1 + 1) → k := fun d =>
      if d = d0 then c • ω d else ω d
    have hker_eq : ∀ d : Fin (n - 1), wedgeKer (ω' d) = wedgeKer (ω d) := fun d => by
      ext v; simp only [mem_wedgeKer_iff, ω']
      split_ifs
      · rw [wedgeVec_smul_right]
        exact ⟨fun h => by simpa [hc] using congrArg (c⁻¹ • ·) h, fun h => by rw [h, smul_zero]⟩
      · rfl
    refine ⟨ω', fun d => ?_, fun d => by rw [hker_eq]; exact hω_dim d,
      fun d hd => by rw [hker_eq, hker_eq]; exact hω_nest d hd, ?_⟩
    · dsimp only [ω']; split_ifs
      · exact smul_ne_zero hc (hω_ne d)
      · exact hω_ne d
    · ext f
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := congrFun hxeq f
      simp only [Function.comp_apply] at h1
      rw [h1, ← Finset.mul_prod_erase Finset.univ (fun d => ω' d (f d)) (Finset.mem_univ d0),
        ← Finset.mul_prod_erase Finset.univ (fun d => ω d (f d)) (Finset.mem_univ d0)]
      have hd0_eq : ω' d0 (f d0) = c * ω d0 (f d0) := by simp [ω']
      have hrest : (∏ d ∈ Finset.univ.erase d0, ω' d (f d)) =
          ∏ d ∈ Finset.univ.erase d0, ω d (f d) :=
        Finset.prod_congr rfl fun d hd => by simp [ω', Finset.ne_of_mem_erase hd]
      rw [hd0_eq, hrest, mul_assoc]
  · -- Cut out by `FSegre ∪ FInc`.
    refine ⟨FSegre ∪ FInc, fun x hx0 => ?_⟩
    have hzx_ne : x ∘ eIdx ≠ 0 := fun h => hx0 (funext fun i => by
      have := congrFun h (eIdx.symm i); simpa using this)
    constructor
    · rintro ⟨ω, hω_ne, hω_dim, hω_nest, hxeq⟩ p hp
      rcases hp with ⟨d, I₁, I₂, f₁, f₂, rfl⟩ | ⟨d, f₀, rows, cols, rfl⟩
      · -- Segre minor vanishes:
        have hseg := (pureTensor_iff_segre_minors hn (x ∘ eIdx) hzx_ne).mp ⟨ω, hω_ne, hxeq⟩
          d I₁ I₂ f₁ f₂
        simp only [map_sub, map_mul, MvPolynomial.eval_X]
        exact sub_eq_zero.mpr hseg
      · -- Incidence minor vanishes:
        have heval_det : MvPolynomial.eval x (((ΨPoly d f₀).submatrix rows cols).det) =
            ((ΨEval d f₀ x).submatrix rows cols).det := by
          rw [RingHom.map_det]
          rfl
        rw [heval_det]
        refine (finrank_range_mulVecLin_lt_iff_minors_zero (ΨEval d f₀ x) (n - d.1)).mp ?_ rows cols
        have hrn := LinearMap.finrank_range_add_finrank_ker (ΨEval d f₀ x).mulVecLin
        rw [Module.finrank_fin_fun] at hrn
        -- `W(ω d) ≤ ker(ΨEval d f₀ x)` because each slice is a scalar multiple of `ω d` / `ω (d+1)`.
        have hle_ker : wedgeKer (ω ⟨d.1, by omega⟩) ≤ LinearMap.ker (ΨEval d f₀ x).mulVecLin := by
          rw [hΨEval_ker]
          refine le_inf ?_ ?_
          · intro v hv
            rw [mem_wedgeKer_iff] at hv ⊢
            let d_lo : Fin (n - 1) := ⟨d.1, by omega⟩
            have hslice : (fun I => (x ∘ eIdx) (Function.update f₀ d_lo I)) =
                (∏ j ∈ Finset.univ.erase d_lo, ω j (f₀ j)) • ω d_lo := by
              ext I
              rw [hxeq]; dsimp only
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d_lo),
                Function.update_self, Pi.smul_apply, smul_eq_mul, mul_comm]
              congr 1
              exact Finset.prod_congr rfl fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hslice, wedgeVec_smul_right, hv, smul_zero]
          · intro v hv
            have hd_lt : d.1 + 1 < n - 1 := by have := d.2; omega
            let d_hi : Fin (n - 1) := ⟨d.1 + 1, hd_lt⟩
            have hv2 : v ∈ wedgeKer (ω d_hi) :=
              hω_nest ⟨d.1, by omega⟩ hd_lt hv
            rw [mem_wedgeKer_iff] at hv2 ⊢
            have hslice : (fun J => (x ∘ eIdx) (Function.update f₀ d_hi J)) =
                (∏ j ∈ Finset.univ.erase d_hi, ω j (f₀ j)) • ω d_hi := by
              ext J
              rw [hxeq]; dsimp only
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d_hi),
                Function.update_self, Pi.smul_apply, smul_eq_mul, mul_comm]
              congr 1
              exact Finset.prod_congr rfl fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hslice, wedgeVec_smul_right, hv2, smul_zero]
        have hker_ge : d.1 + 1 ≤ Module.finrank k (LinearMap.ker (ΨEval d f₀ x).mulVecLin) := by
          have hd_dim : Module.finrank k (wedgeKer (ω ⟨d.1, by omega⟩)) = d.1 + 1 :=
            hω_dim ⟨d.1, by omega⟩
          have hmono := Submodule.finrank_mono hle_ker
          omega
        omega
    · intro hall
      have hseg : ∀ (d : Fin (n - 1)) (I₁ I₂ : PowCard n (d.1 + 1)) (f₁ f₂ : FlagIdx n),
          (x ∘ eIdx) (Function.update f₁ d I₁) * (x ∘ eIdx) (Function.update f₂ d I₂) =
            (x ∘ eIdx) (Function.update f₁ d I₂) * (x ∘ eIdx) (Function.update f₂ d I₁) := by
        intro d I₁ I₂ f₁ f₂
        have h0 := hall _ (Or.inl ⟨d, I₁, I₂, f₁, f₂, rfl⟩)
        simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero] at h0
        exact h0
      obtain ⟨ω, hω_ne, hxeq⟩ := (pureTensor_iff_segre_minors hn (x ∘ eIdx) hzx_ne).mpr hseg
      have hf₀_ex : ∃ f₀ : FlagIdx n, (x ∘ eIdx) f₀ ≠ 0 := by
        by_contra h; push Not at h; exact hzx_ne (funext h)
      obtain ⟨f₀, hf₀⟩ := hf₀_ex
      have hslice_ker : ∀ d : Fin (n - 1),
          wedgeKer (fun I => (x ∘ eIdx) (Function.update f₀ d I)) = wedgeKer (ω d) := fun d => by
        have hcf_ne : (∏ j ∈ Finset.univ.erase d, ω j (f₀ j)) ≠ 0 := by
          intro h0
          apply hf₀
          rw [hxeq]; dsimp only
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d), h0, mul_zero]
        have hslice : (fun I => (x ∘ eIdx) (Function.update f₀ d I)) =
            (∏ j ∈ Finset.univ.erase d, ω j (f₀ j)) • ω d := by
          ext I
          rw [hxeq]; dsimp only
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
            Function.update_self, Pi.smul_apply, smul_eq_mul, mul_comm]
          congr 1
          exact Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        ext v; simp only [mem_wedgeKer_iff, hslice, wedgeVec_smul_right]
        exact ⟨fun h => by simpa [hcf_ne] using congrArg ((∏ j ∈ Finset.univ.erase d, ω j (f₀ j))⁻¹ • ·) h,
          fun h => by rw [h, smul_zero]⟩
      have hinf_ge : ∀ (d : Fin (n - 1)) (hd : d.1 + 1 < n - 1),
          d.1 + 1 ≤ Module.finrank k ↥(wedgeKer (ω d) ⊓ wedgeKer (ω ⟨d.1 + 1, hd⟩)) := by
        intro d hd
        let d' : Fin (n - 2) := ⟨d.1, by omega⟩
        have hminors : ∀ (rows : Fin (n - d'.1) → PowCard n (d'.1 + 1 + 1) ⊕ PowCard n (d'.1 + 2 + 1))
            (cols : Fin (n - d'.1) → Fin n), ((ΨEval d' f₀ x).submatrix rows cols).det = 0 := by
          intro rows cols
          have h0 := hall _ (Or.inr ⟨d', f₀, rows, cols, rfl⟩)
          have heval_det : MvPolynomial.eval x (((ΨPoly d' f₀).submatrix rows cols).det) =
              ((ΨEval d' f₀ x).submatrix rows cols).det := by
            rw [RingHom.map_det]; rfl
          rwa [heval_det] at h0
        have hrng := (finrank_range_mulVecLin_lt_iff_minors_zero (ΨEval d' f₀ x) (n - d'.1)).mpr hminors
        have hrn := LinearMap.finrank_range_add_finrank_ker (ΨEval d' f₀ x).mulVecLin
        rw [Module.finrank_fin_fun] at hrn
        have hker_eq : LinearMap.ker (ΨEval d' f₀ x).mulVecLin =
            wedgeKer (ω d) ⊓ wedgeKer (ω ⟨d.1 + 1, hd⟩) := by
          rw [hΨEval_ker]
          exact congrArg₂ (· ⊓ ·) (hslice_ker d) (hslice_ker ⟨d.1 + 1, hd⟩)
        rw [hker_eq] at hrn
        have hd'_val : d'.1 = d.1 := rfl
        omega
      refine ⟨ω, hω_ne, ?_, ?_, hxeq⟩
      · intro d
        by_cases hd : d.1 + 1 < n - 1
        · have hge := hinf_ge d hd
          have hle1 : Module.finrank k ↥(wedgeKer (ω d) ⊓ wedgeKer (ω ⟨d.1 + 1, hd⟩)) ≤
              Module.finrank k (wedgeKer (ω d)) := Submodule.finrank_mono inf_le_left
          have hle2 : Module.finrank k (wedgeKer (ω d)) ≤ d.1 + 1 := finrank_wedgeKer_le (hω_ne d)
          omega
        · have hle : Module.finrank k (wedgeKer (ω d)) ≤ d.1 + 1 := finrank_wedgeKer_le (hω_ne d)
          have hcard : Fintype.card (PowCard n (d.1 + 1 + 1)) = 1 := by
            have hnn : d.1 + 1 + 1 = n := by omega
            let univPC : PowCard n (d.1 + 1 + 1) := ⟨Finset.univ, by rw [Finset.card_fin, hnn]⟩
            refine Fintype.card_eq_one_iff.mpr ⟨univPC, fun J => Subtype.ext ?_⟩
            exact Finset.eq_univ_of_card J.1 (by rw [J.2, Fintype.card_fin, hnn])
          have hrange_le : Module.finrank k (LinearMap.range (wedgeLin (ω d))) ≤ 1 := by
            calc Module.finrank k (LinearMap.range (wedgeLin (ω d)))
                ≤ Module.finrank k (PowCard n (d.1 + 1 + 1) → k) := Submodule.finrank_le _
              _ = Fintype.card (PowCard n (d.1 + 1 + 1)) := Module.finrank_fintype_fun_eq_card k
              _ = 1 := hcard
          have hrn := LinearMap.finrank_range_add_finrank_ker (wedgeLin (ω d))
          rw [Module.finrank_fin_fun] at hrn
          change Module.finrank k (LinearMap.range (wedgeLin (ω d))) +
            Module.finrank k (wedgeKer (ω d)) = n at hrn
          omega
      · intro d hd
        have hge := hinf_ge d hd
        have hle : Module.finrank k (wedgeKer (ω d)) ≤ d.1 + 1 := finrank_wedgeKer_le (hω_ne d)
        have heq_dim : Module.finrank k ↥(wedgeKer (ω d) ⊓ wedgeKer (ω ⟨d.1 + 1, hd⟩)) =
            Module.finrank k (wedgeKer (ω d)) :=
          le_antisymm (Submodule.finrank_mono inf_le_left) (by omega)
        have hinf_eq : wedgeKer (ω d) ⊓ wedgeKer (ω ⟨d.1 + 1, hd⟩) = wedgeKer (ω d) :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left heq_dim
        exact inf_eq_left.mp hinf_eq
  · -- `G(k)`-invariance of `Z`:
    rintro g x ⟨ω, hω_ne, hω_dim, hω_nest, hxeq⟩
    change (ρF.toAutHom g x) ∘ eIdx ∈ flagCone k n
    rw [flagTensorComoduleFin_toAutHom, hxeq, flagTensorComodule_toAutHom_pure]
    let Mg : Matrix (Fin n) (Fin n) k :=
      Matrix.of fun i j => g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin n)) i j)
    let Mginv : Matrix (Fin n) (Fin n) k :=
      Matrix.of fun i j => g⁻¹.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin n)) i j)
    have hM_mulVec : ∀ v : Fin n → k, Mg.mulVec v = ρ.toAutHom g v := fun v => by
      ext i
      rw [Matrix.mulVec, dotProduct]
      have hv : v = ∑ j : Fin n, v j • (Pi.basisFun k (Fin n) j) := by
        ext l; rw [Finset.sum_apply, Finset.sum_eq_single l]
        · simp
        · intro j _ hjl; simp [hjl.symm]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      conv_rhs => rw [hv, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      change g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin n)) i j) =
        ρ.toAutHom g (Pi.basisFun k (Fin n) j) i
      change _ = (TensorProduct.rid k (Fin n → k))
        (g.ofConv.toLinearMap.lTensor (Fin n → k) (ρ.coact (Pi.basisFun k (Fin n) j))) i
      rw [ρ.coact_basis (Pi.basisFun k (Fin n)) j, map_sum, map_sum, Finset.sum_apply,
        Finset.sum_eq_single i]
      · simp [TensorProduct.rid_tmul]
      · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hMinv_mulVec : ∀ v : Fin n → k, Mginv.mulVec v = ρ.toAutHom g⁻¹ v := fun v => by
      ext i
      rw [Matrix.mulVec, dotProduct]
      have hv : v = ∑ j : Fin n, v j • (Pi.basisFun k (Fin n) j) := by
        ext l; rw [Finset.sum_apply, Finset.sum_eq_single l]
        · simp
        · intro j _ hjl; simp [hjl.symm]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      conv_rhs => rw [hv, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      change g⁻¹.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin n)) i j) =
        ρ.toAutHom g⁻¹ (Pi.basisFun k (Fin n) j) i
      change _ = (TensorProduct.rid k (Fin n → k))
        (g⁻¹.ofConv.toLinearMap.lTensor (Fin n → k) (ρ.coact (Pi.basisFun k (Fin n) j))) i
      rw [ρ.coact_basis (Pi.basisFun k (Fin n)) j, map_sum, map_sum, Finset.sum_apply,
        Finset.sum_eq_single i]
      · simp [TensorProduct.rid_tmul]
      · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hM_inv : Mginv * Mg = 1 := by
      ext i j
      have h1 := congrFun (by
        rw [← Matrix.mulVec_mulVec, hM_mulVec, hMinv_mulVec]
        change (ρ.toAutHom g⁻¹ * ρ.toAutHom g) (Pi.single j 1) = Pi.single j 1
        rw [← map_mul, inv_mul_cancel, map_one]; rfl :
        (Mginv * Mg).mulVec (Pi.single j 1) = Pi.single j 1) i
      change ∑ x : Fin n, (Mginv * Mg) i x * (Pi.single j (1 : k) : Fin n → k) x =
        (Pi.single j (1 : k) : Fin n → k) i at h1
      rw [Finset.sum_eq_single j] at h1
      · simp only [Pi.single_eq_same, mul_one, Pi.single_apply] at h1
        rw [Matrix.one_apply, h1]
      · intro x _ hxj; simp [hxj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hC_inj : ∀ (r : ℕ), Function.Injective (compoundMatrix k r Mg).mulVec := fun r u₁ u₂ h => by
      have h1 := congrArg (compoundMatrix k r Mginv).mulVec h
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← compoundMatrix_mul, hM_inv,
        compoundMatrix_one, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    have hker_map : ∀ d : Fin (n - 1),
        wedgeKer ((compoundMatrix k (d.1 + 1) Mg).mulVec (ω d)) =
          Submodule.map (ρ.toAutHom g).toLinearMap (wedgeKer (ω d)) := fun d => by
      ext u
      simp only [mem_wedgeKer_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      constructor
      · intro hu
        refine ⟨ρ.toAutHom g⁻¹ u, ?_, ?_⟩
        · have heq := compoundMatrix_mulVec_wedgeVec Mg (ρ.toAutHom g⁻¹ u) (ω d)
          have hgu : Mg.mulVec (ρ.toAutHom g⁻¹ u) = u := by
            rw [hM_mulVec]
            change (ρ.toAutHom g * ρ.toAutHom g⁻¹) u = u
            rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [hgu, hu] at heq
          exact hC_inj (d.1 + 1 + 1) (heq.trans (Matrix.mulVec_zero _).symm)
        · change (ρ.toAutHom g * ρ.toAutHom g⁻¹) u = u
          rw [← map_mul, mul_inv_cancel, map_one]; rfl
      · rintro ⟨v, hv, rfl⟩
        have heq := compoundMatrix_mulVec_wedgeVec Mg v (ω d)
        rw [hv, Matrix.mulVec_zero, hM_mulVec] at heq
        exact heq.symm
    refine ⟨fun d => (compoundMatrix k (d.1 + 1) Mg).mulVec (ω d), ?_, ?_, ?_, rfl⟩
    · intro d h0
      exact hω_ne d (hC_inj (d.1 + 1) (h0.trans (Matrix.mulVec_zero _).symm))
    · intro d
      rw [hker_map d, LinearEquiv.finrank_map_eq, hω_dim d]
    · intro d hd
      rw [hker_map d, hker_map ⟨d.1 + 1, hd⟩]
      exact Submodule.map_mono (hω_nest d hd)
  · -- Solvability of `stabLineSubgroup ρF x` for `x ∈ Z`:
    rintro x ⟨ω, hω_ne, hω_dim, hω_nest, hxeq⟩
    -- Build the complete flag `W : Fin (n + 1) → Submodule k (Fin n → k)` with `W 0 = ⊥`,
    -- `W (d + 1) = wedgeKer (ω d)` (`d < n - 1`), `W n = ⊤`.
    let W : Fin (Module.finrank k (Fin n → k) + 1) → Submodule k (Fin n → k) := fun i =>
      if h0 : i.1 = 0 then ⊥
      else if htop : i.1 < n then wedgeKer (ω ⟨i.1 - 1, by
        have : i.1 < n + 1 := by simpa [Module.finrank_fin_fun] using i.2
        omega⟩)
      else ⊤
    have hW_dim : ∀ i : Fin (Module.finrank k (Fin n → k) + 1), Module.finrank k (W i) = i.1 := by
      intro i
      have hi : i.1 < n + 1 := by simpa [Module.finrank_fin_fun] using i.2
      by_cases h0 : i.1 = 0
      · have hW : W i = ⊥ := by simp only [W, h0, ↓reduceDIte]
        rw [hW, finrank_bot, h0]
      · by_cases htop : i.1 < n
        · have hW : W i = wedgeKer (ω ⟨i.1 - 1, by omega⟩) := by simp only [W, h0, htop, ↓reduceDIte]
          rw [hW, hω_dim]; dsimp only; omega
        · have hW : W i = ⊤ := by simp only [W, h0, htop, ↓reduceDIte]
          have hfr : Module.finrank k (Fin n → k) = n := Module.finrank_fin_fun k
          rw [hW, finrank_top]; omega
    have hW_mono : Monotone W := by
      have hnest_le : ∀ (d₁ d₂ : Fin (n - 1)), d₁.1 ≤ d₂.1 → wedgeKer (ω d₁) ≤ wedgeKer (ω d₂) := by
        intro d₁ d₂ hle
        obtain ⟨k_step, hk⟩ := Nat.exists_eq_add_of_le hle
        induction k_step generalizing d₂ with
        | zero =>
          have : d₁ = d₂ := Fin.ext (by omega)
          subst this; exact le_rfl
        | succ s ih =>
          have hd_prev : d₁.1 + s < n - 1 := by omega
          let dPrev : Fin (n - 1) := ⟨d₁.1 + s, hd_prev⟩
          have h1 : wedgeKer (ω d₁) ≤ wedgeKer (ω dPrev) := ih dPrev (by dsimp [dPrev]; omega) rfl
          have h2 : wedgeKer (ω dPrev) ≤ wedgeKer (ω ⟨dPrev.1 + 1, by dsimp [dPrev]; omega⟩) :=
            hω_nest dPrev (by dsimp [dPrev]; omega)
          have heq : (⟨dPrev.1 + 1, by dsimp [dPrev]; omega⟩ : Fin (n - 1)) = d₂ :=
            Fin.ext (by dsimp [dPrev]; omega)
          rw [heq] at h2
          exact h1.trans h2
      intro i j hij
      have hi : i.1 < n + 1 := by simpa [Module.finrank_fin_fun] using i.2
      have hj : j.1 < n + 1 := by simpa [Module.finrank_fin_fun] using j.2
      dsimp only [W]
      split_ifs with hi0 hit hj0 hjt
      · exact le_rfl
      · exact bot_le
      · exact bot_le
      · omega
      · exact hnest_le _ _ (by dsimp only; omega)
      · exact le_top
      · omega
      · omega
      · exact le_rfl
    have hW_inv : ∀ (g : stabLineSubgroup ρF x) (i : Fin (Module.finrank k (Fin n → k) + 1))
        (v : Fin n → k), v ∈ W i → ρ.toAutHom g.1 v ∈ W i := by
      rintro ⟨g, c, hc, hg⟩ i v hv
      have hi : i.1 < n + 1 := by simpa [Module.finrank_fin_fun] using i.2
      dsimp only [W] at hv ⊢
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte, Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero]
      · by_cases htop : i.1 < n
        · simp only [h0, htop, ↓reduceDIte] at hv ⊢
          let Mg : Matrix (Fin n) (Fin n) k :=
            Matrix.of fun a b => g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin n)) a b)
          have hM_mulVec : ∀ u : Fin n → k, Mg.mulVec u = ρ.toAutHom g u := fun u => by
            ext a
            rw [Matrix.mulVec, dotProduct]
            have hu : u = ∑ b : Fin n, u b • (Pi.basisFun k (Fin n) b) := by
              ext l; rw [Finset.sum_apply, Finset.sum_eq_single l]
              · simp
              · intro b _ hbl; simp [hbl.symm]
              · intro hl; exact absurd (Finset.mem_univ l) hl
            conv_rhs => rw [hu, map_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
            congr 1
            change g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin n)) a b) =
              (TensorProduct.rid k (Fin n → k))
                (g.ofConv.toLinearMap.lTensor (Fin n → k) (ρ.coact (Pi.basisFun k (Fin n) b))) a
            rw [ρ.coact_basis (Pi.basisFun k (Fin n)) b, map_sum, map_sum, Finset.sum_apply,
              Finset.sum_eq_single a]
            · simp [TensorProduct.rid_tmul]
            · intro l _ hla; simp [TensorProduct.rid_tmul, hla.symm]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          have hcomp_eq : (fun f : FlagIdx n => ∏ d, ((compoundMatrix k (d.1 + 1) Mg).mulVec (ω d)) (f d)) =
              fun f : FlagIdx n => c * ∏ d, ω d (f d) := by
            have h1 := congrArg (fun y : Fin m → k => y ∘ eIdx) hg
            rw [flagTensorComoduleFin_toAutHom, hxeq, flagTensorComodule_toAutHom_pure] at h1
            exact h1.trans (by
              ext f
              change c * (x ∘ eIdx) f = c * ∏ d, ω d (f d)
              rw [hxeq])
          let d0 : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
          have hchoose : ∀ d : Fin (n - 1), ∃ I : PowCard n (d.1 + 1), ω d I ≠ 0 := fun d => by
            by_contra h; push Not at h; exact hω_ne d (funext h)
          let f₀ : FlagIdx n := fun d => (hchoose d).choose
          have hf₀_ne : ∏ d : Fin (n - 1), ω d (f₀ d) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun d _ => (hchoose d).choose_spec
          have hprod_g_ne : ∏ d : Fin (n - 1), ((compoundMatrix k (d.1 + 1) Mg).mulVec (ω d)) (f₀ d) ≠ 0 := by
            rw [congrFun hcomp_eq f₀]; exact mul_ne_zero hc hf₀_ne
          have hrest_g_ne : ∏ d ∈ Finset.univ.erase d0,
              ((compoundMatrix k (d.1 + 1) Mg).mulVec (ω d)) (f₀ d) ≠ 0 := by
            intro h0; apply hprod_g_ne
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d0), h0, mul_zero]
          let lam : k := (c * ∏ d ∈ Finset.univ.erase d0, ω d (f₀ d)) /
            (∏ d ∈ Finset.univ.erase d0, ((compoundMatrix k (d.1 + 1) Mg).mulVec (ω d)) (f₀ d))
          have hlam_ne : lam ≠ 0 := div_ne_zero
            (mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun d _ => (hchoose d).choose_spec))
            hrest_g_ne
          have hscale : (compoundMatrix k (d0.1 + 1) Mg).mulVec (ω d0) = lam • ω d0 := by
            ext I
            have hval := congrFun hcomp_eq (Function.update f₀ d0 I)
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d0),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d0),
              Function.update_self] at hval
            have hLrest : (∏ d ∈ Finset.univ.erase d0,
                ((compoundMatrix k (d.1 + 1) Mg).mulVec (ω d)) (Function.update f₀ d0 I d)) =
                ∏ d ∈ Finset.univ.erase d0, ((compoundMatrix k (d.1 + 1) Mg).mulVec (ω d)) (f₀ d) :=
              Finset.prod_congr rfl fun d hd => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
            have hRrest : (∏ d ∈ Finset.univ.erase d0, ω d (Function.update f₀ d0 I d)) =
                ∏ d ∈ Finset.univ.erase d0, ω d (f₀ d) :=
              Finset.prod_congr rfl fun d hd => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
            rw [hLrest, hRrest] at hval
            rw [Pi.smul_apply, smul_eq_mul, show lam * ω d0 I =
              (c * (ω d0 I * ∏ d ∈ Finset.univ.erase d0, ω d (f₀ d))) /
              (∏ d ∈ Finset.univ.erase d0, ((compoundMatrix k (d.1 + 1) Mg).mulVec (ω d)) (f₀ d)) by
                dsimp only [lam]; ring]
            exact (eq_div_iff hrest_g_ne).mpr hval
          rw [mem_wedgeKer_iff] at hv ⊢
          have heq := compoundMatrix_mulVec_wedgeVec Mg v (ω d0)
          rw [hv, Matrix.mulVec_zero, hM_mulVec, hscale, wedgeVec_smul_right] at heq
          have h2 := congrArg (lam⁻¹ • ·) heq.symm
          simpa [hlam_ne] using h2
        · simp only [h0, htop, ↓reduceDIte]; trivial
    exact isSolvable_of_stabilises_completeFlag
      (ρ.toAutHom.comp (stabLineSubgroup ρF x).subtype)
      (hfaith.comp Subtype.val_injective)
      W hW_dim hW_mono hW_inv

end FlagVariety

end GroupScheme

end AlgebraicGeometry
