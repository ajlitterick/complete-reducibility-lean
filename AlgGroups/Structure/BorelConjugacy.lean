import AlgGroups.Structure.SolvableTori

/-!
# Borel Subgroups, Conjugacy of Maximal Tori, and the Covering Theorem

This file establishes the foundational structure theorems for connected linear algebraic groups
`G = Spec A` (`[IsDomain A]`, `[HopfAlgebra k A]`, `[Algebra.FiniteType k A]`) over an
algebraically closed field `k = k̄`, following Borel (*Linear Algebraic Groups*, Ch. III–IV),
Humphreys (*Linear Algebraic Groups*, Ch. VIII), and Springer (*Linear Algebraic Groups*, Ch. 6):

1. **Flag variety `ℱ(V)`** embedded in `ℙ(⨂_{d=1}^{n-1} Λ^d V)` via explicit Segre `2 × 2` minors
   and incidence/decomposability minors of the wedge map `v ↦ (v ∧ ω_d, v ∧ ω_{d+1})`. Every point
   of `ℱ(V)(k)` corresponds to a complete flag `0 ⊂ W₁ ⊂ … ⊂ W_{n-1} ⊂ k^n` and has a solvable
   stabilizer in `GL_n(k)`.
2. **Closed Orbit Lemma**: any rational `G`-action on a nonempty projective Zariski-closed subset
   `Z ⊆ ℙ(k^m)` has a Zariski-closed orbit (attained at a point maximizing stabilizer dimension).
3. **Existence and Conjugacy of Borel Subgroups** (`exists_borelIdeal_and_conjugate_le`,
   `borelIdeals_conjugate`): every connected solvable closed subgroup of `G` is conjugate into
   any Borel subgroup `B`.
4. **Theorem (1) — Conjugacy of Maximal Tori** (`maximalTori_conjugate`,
   `maximalTori_conjugate_closedSubgroupScheme`): any two maximal tori of `G` are `G(k)`-conjugate.
5. **Projective quotient `G/B`**, the unipotence criterion (`isUnipotent_of_trivial_maximalTorus`),
   the **Covering Theorem** (`exists_conj_mem_borel`: `G(k) = ⋃_{g ∈ G(k)} g B(k) g⁻¹`), and
   **Theorem (2)** (`exists_maximalTorus_mem_of_isSemisimple`: every semisimple element of `G(k)`
   lies in a maximal torus of `G`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-! ## Section 1: Exterior Wedge Map, Complete Flags, and the Flag Variety `ℱ(V)` -/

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
  -- or expand `det ((M * B).submatrix J.emb id)` directly by multilinearity in columns!
  -- Actually `((M * B).submatrix J.emb id)ᵀ = Bᵀ * (M.submatrix J.emb id)ᵀ`, and rows of `M` form
  -- a `(d+1)`-alternating form `v ↦ det (Matrix.of fun i j => v j (B ...))`!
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
  -- Reduce to `ω = Pi.single I 1` by linearity in `ω`!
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

/-- For `d = n - 1` (`n ≥ 1`), EVERY nonzero `(n - 1)`-vector `ω : PowCard n (n - 1) → k`
automatically satisfies `dim W(ω) = n - 1`! -/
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
stabilizes a complete flag `0 = W_0 < W_1 < … < W_n = V` (`dim W_d = d`), then `H` is solvable! -/
theorem isSolvable_of_stabilizes_completeFlag {H : Type*} [Group H]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (act : H →* V ≃ₗ[k] V)
    (hfaith : Function.Injective act)
    (W : Fin (Module.finrank k V + 1) → Submodule k V)
    (hW_dim : ∀ i : Fin (Module.finrank k V + 1), Module.finrank k (W i) = i.1)
    (hW_mono : Monotone W)
    (hW_inv : ∀ (h : H) (i : Fin (Module.finrank k V + 1)) (v : V), v ∈ W i → act h v ∈ W i) :
    Group.IsSolvable H := by
  classical
  -- Reduce to `act.range : Subgroup (V ≃ₗ[k] V)` so `H` and `V` live in the same universe `u`!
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
    -- whose kernel `χ.ker` is abelian!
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

/-- **Segre Pure Tensor Characterization**: a nonzero `z : FlagIdx n → k` is a pure tensor
`z(f) = ∏ d, ω d (f d)` iff all `2 × 2` Segre minors vanish! -/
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
    -- `z f = z f₀ * ∏ d, (z (update f₀ d (f d)) / z f₀)`!).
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

/-- The line stabilizer subgroup `Stab_G([x]) = {g ∈ G(k) | ∃ c ≠ 0, ρ(g) x = c • x}` in `G(k)`. -/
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
submatrix of `M` has determinant `0`! -/
lemma finrank_range_mulVecLin_lt_iff_minors_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β k) (s : ℕ) :
    Module.finrank k (LinearMap.range M.mulVecLin) < s ↔
      ∀ (rows : Fin s → α) (cols : Fin s → β), (M.submatrix rows cols).det = 0 := by
  classical
  constructor
  · intro hlt rows cols
    -- The `s` columns of `M.submatrix rows cols` lie in the image of `res ∘ M.mulVecLin`, which
    -- has dimension `< s`, so `M.submatrix rows cols` is not invertible, hence has `det = 0`!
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
    -- has `finrank ≥ s`)!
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
      -- (it spans `range M`, so its card `≥ s`), then take a subset of size `s`!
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
      -- Transpose: `det (M.submatrix rows cols)ᵀ = 0`, so its rows (columns of transpose) are linearly dependent!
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

/-- **Polynomial Characterization of the Flag Variety `ℱ(V)`**:
`Z := {x : Fin m → k | x ∘ eIdx ∈ flagCone k n}` (`n ≥ 2`) is:
1. Projective Zariski-closed (`IsProjectiveClosed Z`),
2. `G(k)`-invariant under `flagTensorComoduleFin ρ`,
3. Every `x ∈ Z` has a **solvable** line stabilizer `stabLineSubgroup (flagTensorComoduleFin ρ) x`! -/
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
  -- Helper: standard basis flag `ωStd d = e_{{0, ..., d}}` lies in `flagCone k n`!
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
  -- Helper: matrix of the combined wedge map `v ↦ (v ∧ slice_lo, v ∧ slice_hi)` as polynomials in `X`!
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
  -- Define the polynomial set `F` = Segre `2 × 2` minors ∪ `(n - d) × (n - d)` minors of `ΨPoly d f₀`!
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
  · -- Cut out by `FSegre ∪ FInc`!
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
        -- `W(ω d) ≤ ker(ΨEval d f₀ x)` because each slice is a scalar multiple of `ω d` / `ω (d+1)`!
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
    -- `W (d + 1) = wedgeKer (ω d)` (`d < n - 1`), `W n = ⊤`!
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
    exact isSolvable_of_stabilizes_completeFlag
      (ρ.toAutHom.comp (stabLineSubgroup ρF x).subtype)
      (hfaith.comp Subtype.val_injective)
      W hW_dim hW_mono hW_inv

end FlagVariety

/-! ## Section 2: Closed Orbit Lemma, Borel Subgroups, and Conjugacy of Maximal Tori -/

section ClosedOrbitAndBorelConjugacy

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- Every finitely generated Hopf algebra `A` over a field `k` admits a finite-dimensional
faithful comodule `ρ : Comodule k A (Fin n → k)` (`ρ.toAutHom` injective on `G(k)`). -/
theorem exists_faithful_fin_comodule {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] :
    ∃ (n : ℕ) (ρ : Comodule k A (Fin n → k)), Function.Injective ρ.toAutHom := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  have _ : Module.Finite k W.toSubmodule := hWfin
  have _ : Module.Free k W.toSubmodule := Module.Free.of_divisionRing k W.toSubmodule
  let b := Module.finBasis k W.toSubmodule
  let n := Module.finrank k W.toSubmodule
  let ρ : Comodule k A (Fin n → k) := subcomoduleCoords W b
  refine ⟨n, ρ, ?_⟩
  rw [injective_iff_map_eq_one]
  intro g hg
  refine eq_one_of_toAutHom_eq_one_on_generating hS W hSW ?_
  apply LinearEquiv.ext; intro v
  apply Subtype.ext
  have h1 := subcomoduleCoords_toAutHom W b g (b.equivFun v)
  have hW_act : ((W.toComodule.toAutHom g v) : A) = (regularComodule k A).toAutHom g v.1 := by
    have hco := W.toComodule_coact v
    have hm : W.toSubmodule.subtype ∘ₗ (TensorProduct.rid k W.toSubmodule).toLinearMap ∘ₗ
          g.ofConv.toLinearMap.lTensor W.toSubmodule =
        (TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A ∘ₗ
          W.toSubmodule.subtype.rTensor A := by
      apply TensorProduct.ext'; intro u x; simp [TensorProduct.rid_tmul]
    have h2 := LinearMap.congr_fun hm (W.toComodule.coact v)
    simp only [LinearMap.comp_apply, hco] at h2
    exact h2
  rw [hW_act]
  have h2 : (ρ.toAutHom g) (b.equivFun v) = b.equivFun v := by rw [hg]; rfl
  rw [h2, LinearEquiv.symm_apply_apply] at h1
  exact h1.symm

omit [IsAlgClosed k] in
/-- For a comodule `ρ : Comodule k A (Fin m → k)` and a vector `v : Fin m → k`,
`orbitCoord ρ v i ∈ A` is the `i`-th coordinate function `g ↦ (ρ(g) v)_i`. -/
noncomputable def orbitCoord {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) (i : Fin m) : A :=
  ∑ j : Fin m, ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j * algebraMap k A (v j)

omit [IsAlgClosed k] in
lemma eval_orbitCoord {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) (g : WithConv (A →ₐ[k] k)) (i : Fin m) :
    g.ofConv (orbitCoord ρ v i) = ρ.toAutHom g v i := by
  rw [orbitCoord, map_sum]
  have hv : v = ∑ j : Fin m, v j • (Pi.basisFun k (Fin m) j) := by
    ext l; rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro j _ hjl; simp [hjl.symm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  conv_rhs => rw [hv, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, AlgHom.commutes, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  change g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) =
    (TensorProduct.rid k (Fin m → k))
      (g.ofConv.toLinearMap.lTensor (Fin m → k) (ρ.coact (Pi.basisFun k (Fin m) j))) i
  rw [ρ.coact_basis (Pi.basisFun k (Fin m)) j, map_sum, map_sum, Finset.sum_apply,
    Finset.sum_eq_single i]
  · simp [TensorProduct.rid_tmul]
  · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [IsAlgClosed k] in
/-- The `2 × 2`-minor ideal cutting out the line stabilizer `Stab_G([v])` in `Spec A`. -/
noncomputable def stabLineIdeal (A : Type u) [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) : Ideal A :=
  Ideal.span { a : A | ∃ i j : Fin m,
    a = orbitCoord ρ v i * algebraMap k A (v j) - orbitCoord ρ v j * algebraMap k A (v i) }

omit [IsAlgClosed k] in
lemma killsIdeal_stabLineIdeal_iff {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) {v : Fin m → k} (hv : v ≠ 0)
    (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (stabLineIdeal A ρ v) g ↔ g ∈ stabLineSubgroup ρ v := by
  constructor
  · intro hg
    have hex : ∃ j₀ : Fin m, v j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    let c : k := ρ.toAutHom g v j₀ / v j₀
    have hmul : ∀ i : Fin m, ρ.toAutHom g v i = c * v i := fun i => by
      have h0 := hg _ (Ideal.subset_span ⟨i, j₀, rfl⟩)
      rw [map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
        eval_orbitCoord, eval_orbitCoord, sub_eq_zero] at h0
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h0
      dsimp only [c]
      rw [div_mul_eq_mul_div, eq_div_iff hj₀]
      exact h0
    have hc : c ≠ 0 := fun hc0 => by
      have hgv0 : ρ.toAutHom g v = 0 := funext fun i => by rw [hmul i, hc0, zero_mul]; rfl
      exact hv ((ρ.toAutHom g).injective (hgv0.trans (map_zero _).symm))
    exact ⟨c, hc, funext hmul⟩
  · rintro ⟨c, _, hg⟩ a ha
    refine Submodule.span_induction ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
    rintro _ ⟨i, j, rfl⟩
    rw [map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      eval_orbitCoord, eval_orbitCoord, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring

omit [IsAlgClosed k] in
/-- The reduced Hopf ideal cutting out the line stabilizer `Stab_G([v])`. -/
noncomputable def stabLineHopfIdeal (A : Type u) [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) : Ideal A :=
  vanishingIdeal k A (stabLineSubgroup ρ v)

omit [IsAlgClosed k] in
instance isHopfIdeal_stabLineHopfIdeal {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) :
    (stabLineHopfIdeal A ρ v).IsHopfIdeal k :=
  isHopfIdeal_vanishingIdeal k A (stabLineSubgroup ρ v)

omit [IsAlgClosed k] in
instance isReduced_stabLineHopfIdeal {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) :
    _root_.IsReduced (A ⧸ stabLineHopfIdeal A ρ v) := by
  refine ⟨fun x ⟨r, hr⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
  rw [Ideal.Quotient.eq_zero_iff_mem]
  intro g hg
  have h1 := hr g hg
  rw [map_pow] at h1
  exact IsNilpotent.eq_zero ⟨r, h1⟩

omit [IsAlgClosed k] in
lemma killsIdeal_stabLineHopfIdeal_iff {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (ρ : Comodule k A (Fin m → k)) {v : Fin m → k} (hv : v ≠ 0)
    (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (stabLineHopfIdeal A ρ v) g ↔ g ∈ stabLineSubgroup ρ v := by
  constructor
  · intro hg
    rw [← killsIdeal_stabLineIdeal_iff ρ hv]
    intro a ha
    apply hg a
    intro h hh
    exact (killsIdeal_stabLineIdeal_iff ρ hv h).mpr hh a ha
  · intro hg a ha
    exact ha g hg

omit [IsAlgClosed k] in
/-- Localizing a nontrivial finitely generated `k`-algebra at an element `f` cannot increase
`algDim` (assuming `Localization.Away f` is nontrivial). -/
lemma algDim_localization_away_le {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (f : B) [Nontrivial (Localization.Away f)] :
    algDim (Localization.Away f) ≤ algDim B := by
  have _ : Nontrivial B := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h1 : (0 : Localization.Away f) = 1 := by
      rw [← map_zero (algebraMap B (Localization.Away f)), h, map_one]
    exact zero_ne_one h1
  have _ : Algebra.FiniteType k (Localization.Away f) :=
    Algebra.FiniteType.trans (R := k) (S := B) (A := Localization.Away f) inferInstance inferInstance
  rw [← Nat.cast_le (α := WithBot ℕ∞), ← ringKrullDim_eq_algDim (k := k),
    ← ringKrullDim_eq_algDim (k := k)]
  let oIso := IsLocalization.orderIsoOfPrime (Submonoid.powers f) (Localization.Away f)
  let emb : PrimeSpectrum (Localization.Away f) → PrimeSpectrum B :=
    fun P => ⟨(oIso ⟨P.asIdeal, P.isPrime⟩).1, (oIso ⟨P.asIdeal, P.isPrime⟩).2.1⟩
  have hemb_strict : StrictMono emb := fun P Q hlt => by
    have hlt' : (⟨P.asIdeal, P.isPrime⟩ : {I : Ideal (Localization.Away f) // I.IsPrime}) <
        ⟨Q.asIdeal, Q.isPrime⟩ := hlt
    exact oIso.strictMono hlt'
  exact Order.krullDim_le_of_strictMono emb hemb_strict

/-- **Orbit Chart Dimension Identity**: if `orbitCoord ρ v i₀ ≠ 0` in the integral domain `A`,
then the affine chart subalgebra `R := (X_j ↦ w_j / w_{i₀}).range ⊆ A[1 / w_{i₀}]` satisfies
`algDim R + algDim (A ⧸ stabLineHopfIdeal A ρ v) = algDim A`! -/
theorem algDim_orbitChart_add_stabLine {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (ρ : Comodule k A (Fin m → k)) {v : Fin m → k} (hv : v ≠ 0)
    (i₀ : Fin m) (hwi₀ : orbitCoord ρ v i₀ ≠ 0) :
    let Aloc := Localization.Away (orbitCoord ρ v i₀)
    let chartHom : MvPolynomial (Fin m) k →ₐ[k] Aloc :=
      MvPolynomial.aeval fun j =>
        algebraMap A Aloc (orbitCoord ρ v j) * IsLocalization.Away.invSelf (orbitCoord ρ v i₀)
    algDim chartHom.range + algDim (A ⧸ stabLineHopfIdeal A ρ v) = algDim A := by
  classical
  intro Aloc chartHom
  have hAloc_dom : IsDomain Aloc :=
    IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hwi₀))
  have _ : Algebra.FiniteType k Aloc :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := Aloc) inferInstance inferInstance
  have hAloc_dim : algDim Aloc = algDim A := algDim_localization_away (k := k) hwi₀
  let R := chartHom.range
  have _ : IsDomain R := Subalgebra.isDomain R
  have _ : Algebra.FiniteType k R :=
    Algebra.FiniteType.of_surjective chartHom.rangeRestrict chartHom.rangeRestrict_surjective
  -- Apply `fiber_dimension_generic` and `exists_basicOpen_subset_range_algHom` to `R.val : R →ₐ[k] Aloc`!
  obtain ⟨s, hs_ne, hfib⟩ := fiber_dimension_generic (k := k) R.val Subtype.val_injective
  obtain ⟨b, hb_ne, hopen⟩ := exists_basicOpen_subset_range_algHom (k := k) R.val Subtype.val_injective
  have hsb_ne : (s * b : R) ≠ 0 := mul_ne_zero hs_ne hb_ne
  have hsb_Aloc : ((s * b : R) : Aloc) ≠ 0 := fun h => hsb_ne (Subtype.ext h)
  -- Pick a `k`-point `x₀ : Aloc →ₐ[k] k` with `x₀ (s * b) ≠ 0` (by Nullstellensatz on `Aloc`)!
  have hex_x0 : ∃ x₀ : Aloc →ₐ[k] k, x₀ ((s * b : R) : Aloc) ≠ 0 := by
    by_contra hall; push Not at hall
    have hnil : IsNilpotent ((s * b : R) : Aloc) :=
      isNilpotent_of_forall_algHom_eq_zero (k := k) hall
    exact hsb_Aloc hnil.eq_zero
  obtain ⟨x₀, hx₀⟩ := hex_x0
  let y₀ : R →ₐ[k] k := x₀.comp R.val
  have hy₀_s : y₀ s ≠ 0 := fun h => hx₀ (by
    change y₀ (s * b) = 0; rw [map_mul, h, zero_mul])
  obtain ⟨hIy₀_top, hdim_eq⟩ := hfib y₀ hy₀_s
  let Iy₀ : Ideal Aloc := Ideal.map R.val.toRingHom (RingHom.ker y₀.toRingHom)
  -- Recover `g₀ ∈ G(k)` from `x₀ : Aloc →ₐ[k] k`.
  let g₀ : WithConv (A →ₐ[k] k) := WithConv.toConv (x₀.comp (IsScalarTower.toAlgHom k A Aloc))
  have hg₀_wi₀ : g₀.ofConv (orbitCoord ρ v i₀) ≠ 0 := by
    intro h0
    have h1 : x₀ (algebraMap A Aloc (orbitCoord ρ v i₀) *
        IsLocalization.Away.invSelf (orbitCoord ρ v i₀)) = 1 := by
      rw [IsLocalization.Away.mul_invSelf, map_one]
    rw [map_mul] at h1
    have h2 : x₀ (algebraMap A Aloc (orbitCoord ρ v i₀)) = 0 := h0
    rw [h2, zero_mul] at h1
    exact zero_ne_one h1
  -- Show `algDim (Aloc ⧸ Iy₀) = algDim (A ⧸ stabLineHopfIdeal A ρ v)` via left translation by `g₀`!
  have hfib_dim : algDim (Aloc ⧸ Iy₀) = algDim (A ⧸ stabLineHopfIdeal A ρ v) := by
    rw [← algDim_quotient_radical Iy₀]
    let f : A := leftTransAlgHom g₀ (orbitCoord ρ v i₀)
    have hf_one : (1 : WithConv (A →ₐ[k] k)).ofConv f ≠ 0 := by
      have h1 := AlgHom.congr_fun (comp_leftTransAlgHom (k := k) (A := A) 1 g₀) (orbitCoord ρ v i₀)
      change (1 : WithConv (A →ₐ[k] k)).ofConv f = (g₀ * 1).ofConv (orbitCoord ρ v i₀) at h1
      rw [h1, mul_one]; exact hg₀_wi₀
    have hf_ne : f ≠ 0 := fun h => hf_one (by rw [h, map_zero])
    let Af := Localization.Away f
    have _ : IsDomain Af :=
      IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf_ne))
    have _ : Algebra.FiniteType k Af :=
      Algebra.FiniteType.trans (R := k) (S := A) (A := Af) inferInstance inferInstance
    let toAf_alg : A →ₐ[k] Af := (IsScalarTower.toAlgHom k A Af).comp (leftTransAlgHom g₀)
    let toAf : Aloc →ₐ[k] Af :=
      IsLocalization.liftAlgHom (M := Submonoid.powers (orbitCoord ρ v i₀))
        (f := toAf_alg) (by
          rintro ⟨_, n, rfl⟩
          change IsUnit (algebraMap A Af (leftTransAlgHom g₀ (orbitCoord ρ v i₀ ^ n)))
          rw [map_pow]
          exact IsLocalization.map_units Af (⟨f ^ n, n, rfl⟩ : Submonoid.powers f))
    let toAloc_alg : A →ₐ[k] Aloc := (IsScalarTower.toAlgHom k A Aloc).comp (leftTransAlgHom g₀⁻¹)
    let toAloc : Af →ₐ[k] Aloc :=
      IsLocalization.liftAlgHom (M := Submonoid.powers f)
        (f := toAloc_alg) (by
          rintro ⟨_, n, rfl⟩
          have hcancel : leftTransAlgHom g₀⁻¹ f = orbitCoord ρ v i₀ := by
            change ((leftTransAlgHom g₀⁻¹).comp (leftTransAlgHom g₀)) (orbitCoord ρ v i₀) = _
            rw [← leftTransAlgHom_mul, mul_inv_cancel, leftTransAlgHom_one]; rfl
          change IsUnit (algebraMap A Aloc (leftTransAlgHom g₀⁻¹ (f ^ n)))
          rw [map_pow, hcancel]
          exact IsLocalization.map_units Aloc
            (⟨orbitCoord ρ v i₀ ^ n, n, rfl⟩ : Submonoid.powers (orbitCoord ρ v i₀)))
    let eLoc : Aloc ≃ₐ[k] Af := AlgEquiv.ofAlgHom toAf toAloc
      (by
        apply IsLocalization.algHom_ext (Submonoid.powers f)
        apply AlgHom.ext; intro a
        change toAf (toAloc (algebraMap A Af a)) = algebraMap A Af a
        have h1 : toAloc (algebraMap A Af a) = algebraMap A Aloc (leftTransAlgHom g₀⁻¹ a) :=
          IsLocalization.lift_eq _ a
        have h2 : toAf (algebraMap A Aloc (leftTransAlgHom g₀⁻¹ a)) =
            algebraMap A Af (leftTransAlgHom g₀ (leftTransAlgHom g₀⁻¹ a)) :=
          IsLocalization.lift_eq _ _
        have hcomp : leftTransAlgHom g₀ (leftTransAlgHom g₀⁻¹ a) = a := by
          change ((leftTransAlgHom g₀).comp (leftTransAlgHom g₀⁻¹)) a = a
          rw [← leftTransAlgHom_mul, inv_mul_cancel, leftTransAlgHom_one]; rfl
        rw [h1, h2, hcomp])
      (by
        apply IsLocalization.algHom_ext (Submonoid.powers (orbitCoord ρ v i₀))
        apply AlgHom.ext; intro a
        change toAloc (toAf (algebraMap A Aloc a)) = algebraMap A Aloc a
        have h1 : toAf (algebraMap A Aloc a) = algebraMap A Af (leftTransAlgHom g₀ a) :=
          IsLocalization.lift_eq _ a
        have h2 : toAloc (algebraMap A Af (leftTransAlgHom g₀ a)) =
            algebraMap A Aloc (leftTransAlgHom g₀⁻¹ (leftTransAlgHom g₀ a)) :=
          IsLocalization.lift_eq _ _
        have hcomp : leftTransAlgHom g₀⁻¹ (leftTransAlgHom g₀ a) = a := by
          change ((leftTransAlgHom g₀⁻¹).comp (leftTransAlgHom g₀)) a = a
          rw [← leftTransAlgHom_mul, mul_inv_cancel, leftTransAlgHom_one]; rfl
        rw [h1, h2, hcomp])
    -- Under `eLoc`, `Iy₀.radical` corresponds to `(stabLineHopfIdeal A ρ v).map (algebraMap A Af)`!
    let Iv : Ideal A := stabLineHopfIdeal A ρ v
    let Iv_f : Ideal Af := Ideal.map (algebraMap A Af) Iv
    have hIv_f_rad : Iv_f.IsRadical := by
      intro z ⟨r, hr⟩
      obtain ⟨a, s, hza⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) z
      have hspec : algebraMap A Af s.1 * z = algebraMap A Af a := by
        rw [← hza]; exact IsLocalization.mk'_spec' Af a s
      have hpow : algebraMap A Af (a ^ r) ∈ Iv_f := by
        have h1 : algebraMap A Af (s.1 ^ r) * z ^ r ∈ Iv_f := Iv_f.mul_mem_left _ hr
        have h2 : algebraMap A Af (s.1 ^ r) * z ^ r = algebraMap A Af (a ^ r) := by
          rw [map_pow, ← mul_pow, hspec, map_pow]
        rwa [h2] at h1
      rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Af] at hpow
      rcases hpow with ⟨⟨c_pair, t⟩, hcd⟩
      have hinj : Function.Injective (algebraMap A Af) :=
        IsLocalization.injective Af (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf_ne))
      have hta : t.1 * a ^ r ∈ Iv := by
        have hEq : algebraMap A Af (t.1 * a ^ r) = algebraMap A Af c_pair.1 := by
          rw [map_mul, mul_comm]; exact hcd
        rw [hinj hEq]; exact c_pair.2
      obtain ⟨d, hd⟩ := t.2
      have hfa : f ^ d * a ^ r ∈ Iv := by
        have hd' : f ^ d = t.1 := hd
        rw [hd']; exact hta
      have hfa_rad : f * a ∈ Iv := by
        have hpow_mem : (f * a) ^ (d + r) ∈ Iv := by
          rw [mul_pow, pow_add, pow_add]
          have : f ^ d * f ^ r * (a ^ d * a ^ r) = (f ^ r * a ^ d) * (f ^ d * a ^ r) := by ring
          rw [this]; exact Iv.mul_mem_left _ hfa
        have hnil : IsNilpotent (Ideal.Quotient.mk Iv (f * a)) := ⟨d + r, by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hpow_mem⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      have hmem_fa : algebraMap A Af (f * a) ∈ Iv_f := Ideal.mem_map_of_mem _ hfa_rad
      have hu_sf : IsUnit (algebraMap A Af (f * s.1)) := by
        rw [map_mul]
        exact (IsLocalization.map_units Af (⟨f, 1, pow_one f⟩ : Submonoid.powers f)).mul
          (IsLocalization.map_units Af s)
      obtain ⟨u, hu⟩ := hu_sf
      have hz_eq : z = (u⁻¹ : Afˣ).1 * algebraMap A Af (f * a) := by
        calc z = 1 * z := (one_mul z).symm
          _ = (u⁻¹ : Afˣ).1 * ((u : Af) * z) := by rw [← mul_assoc, Units.inv_mul]
          _ = (u⁻¹ : Afˣ).1 * algebraMap A Af (f * a) := by
            rw [hu, map_mul, map_mul, mul_assoc, hspec]
      rw [hz_eq]; exact Iv_f.mul_mem_left _ hmem_fa
    -- Check `Ideal.map eLoc.toRingHom Iy₀.radical = Iv_f` by comparing `k`-points via Nullstellensatz!
    have hmap_eq : Ideal.map eLoc.toRingHom Iy₀.radical = Iv_f := by
      have hmem_map : ∀ z : Af, z ∈ Ideal.map eLoc.toRingHom Iy₀.radical ↔ eLoc.symm z ∈ Iy₀.radical := fun z => by
        rw [Ideal.mem_map_iff_of_surjective eLoc.toRingHom eLoc.surjective]
        exact ⟨fun ⟨u, hu, heq⟩ => by
            rw [← heq]; change eLoc.symm (eLoc u) ∈ Iy₀.radical
            rw [eLoc.symm_apply_apply]; exact hu,
          fun hz => ⟨eLoc.symm z, hz, eLoc.apply_symm_apply z⟩⟩
      have hradL : (Ideal.map eLoc.toRingHom Iy₀.radical).IsRadical := by
        intro z ⟨r, hr⟩
        rw [hmem_map] at hr ⊢
        rw [map_pow] at hr
        exact Ideal.radical_idem Iy₀ ▸ (⟨r, hr⟩ : eLoc.symm z ∈ Iy₀.radical.radical)
      have hpts : ∀ (φ : Af →ₐ[k] k),
          (∀ z ∈ Ideal.map eLoc.toRingHom Iy₀.radical, φ z = 0) ↔ (∀ z ∈ Iv_f, φ z = 0) := by
        intro φ
        let h : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (IsScalarTower.toAlgHom k A Af))
        have hL_iff : (∀ z ∈ Ideal.map eLoc.toRingHom Iy₀.radical, φ z = 0) ↔
            (φ.comp eLoc.toAlgHom).comp R.val = y₀ := by
          constructor
          · intro hkill
            apply AlgHom.ext; intro r
            have hr_mem : (r : Aloc) - algebraMap k Aloc (y₀ r) ∈ Iy₀ := by
              have hker : r - algebraMap k R (y₀ r) ∈ RingHom.ker y₀.toRingHom := by
                change y₀ (r - algebraMap k R (y₀ r)) = 0
                rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
              exact Ideal.mem_map_of_mem _ hker
            have h0 := hkill (eLoc ((r : Aloc) - algebraMap k Aloc (y₀ r)))
              (Ideal.mem_map_of_mem _ (Ideal.le_radical hr_mem))
            rw [map_sub, AlgEquiv.commutes, map_sub, AlgHom.commutes,
              Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h0
            exact h0
          · intro hcomp z hz
            rw [hmem_map] at hz
            obtain ⟨r, hr⟩ := hz
            have h0 : (φ.comp eLoc.toAlgHom) (eLoc.symm z ^ r) = 0 := by
              refine Submodule.span_induction ?_ (map_zero _)
                (fun u₁ u₂ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
                (fun s u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hr
              rintro _ ⟨q, hq, rfl⟩
              change (φ.comp eLoc.toAlgHom) (R.val q) = 0
              have := AlgHom.congr_fun hcomp q
              exact this.trans hq
            rw [map_pow, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eLoc.apply_symm_apply] at h0
            exact IsNilpotent.eq_zero ⟨r, h0⟩
        have hR_iff : (∀ z ∈ Iv_f, φ z = 0) ↔ h ∈ stabLineSubgroup ρ v := by
          rw [← killsIdeal_stabLineHopfIdeal_iff ρ hv h]
          constructor
          · intro hkill a ha; exact hkill (algebraMap A Af a) (Ideal.mem_map_of_mem _ ha)
          · intro hkill z hz
            refine Submodule.span_induction ?_ (map_zero _)
              (fun u₁ u₂ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
              (fun s u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
            rintro _ ⟨a, ha, rfl⟩
            exact hkill a ha
        rw [hL_iff, hR_iff]
        let g : WithConv (A →ₐ[k] k) := WithConv.toConv ((φ.comp eLoc.toAlgHom).comp (IsScalarTower.toAlgHom k A Aloc))
        have hg_eq : g = g₀ * h := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
          change φ (eLoc (algebraMap A Aloc a)) = (g₀ * h).ofConv a
          have he : eLoc (algebraMap A Aloc a) = algebraMap A Af (leftTransAlgHom g₀ a) := by
            change toAf (algebraMap A Aloc a) = _
            exact IsLocalization.lift_eq _ a
          rw [he]
          exact AlgHom.congr_fun (comp_leftTransAlgHom (k := k) (A := A) h g₀) a
        have hg_wi₀ : g.ofConv (orbitCoord ρ v i₀) ≠ 0 := fun h0 => by
          have h1 : (φ.comp eLoc.toAlgHom) (algebraMap A Aloc (orbitCoord ρ v i₀) *
              IsLocalization.Away.invSelf (orbitCoord ρ v i₀)) = 1 := by
            rw [IsLocalization.Away.mul_invSelf, map_one]
          rw [map_mul] at h1
          have h2 : (φ.comp eLoc.toAlgHom) (algebraMap A Aloc (orbitCoord ρ v i₀)) = 0 := h0
          rw [h2, zero_mul] at h1; exact zero_ne_one h1
        have hchart_eval : ∀ (ψ : Aloc →ₐ[k] k) (q : WithConv (A →ₐ[k] k)),
            q = WithConv.toConv (ψ.comp (IsScalarTower.toAlgHom k A Aloc)) →
            q.ofConv (orbitCoord ρ v i₀) ≠ 0 →
            ∀ j : Fin m, ψ (chartHom (MvPolynomial.X j)) = ρ.toAutHom q v j / ρ.toAutHom q v i₀ := by
          intro ψ q hq hqi j
          have hx : chartHom (MvPolynomial.X j) =
              algebraMap A Aloc (orbitCoord ρ v j) * IsLocalization.Away.invSelf (orbitCoord ρ v i₀) :=
            MvPolynomial.aeval_X _ j
          rw [hx, map_mul]
          have hinv : ψ (IsLocalization.Away.invSelf (orbitCoord ρ v i₀)) =
              (ψ (algebraMap A Aloc (orbitCoord ρ v i₀)))⁻¹ := by
            apply eq_inv_of_mul_eq_one_right
            rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
          rw [hinv, ← div_eq_mul_inv]
          have hq_ev : ∀ l : Fin m, ψ (algebraMap A Aloc (orbitCoord ρ v l)) = ρ.toAutHom q v l := fun l => by
            rw [← eval_orbitCoord, hq]; rfl
          rw [hq_ev j, hq_ev i₀]
        constructor
        · intro hcomp
          have hrat : ∀ j : Fin m, ρ.toAutHom g v j / ρ.toAutHom g v i₀ =
              ρ.toAutHom g₀ v j / ρ.toAutHom g₀ v i₀ := fun j => by
            have h1 := AlgHom.congr_fun hcomp ⟨chartHom (MvPolynomial.X j), ⟨MvPolynomial.X j, rfl⟩⟩
            change (φ.comp eLoc.toAlgHom) (chartHom (MvPolynomial.X j)) = x₀ (chartHom (MvPolynomial.X j)) at h1
            rw [hchart_eval (φ.comp eLoc.toAlgHom) g rfl hg_wi₀ j,
              hchart_eval x₀ g₀ rfl hg₀_wi₀ j] at h1
            exact h1
          let c : k := ρ.toAutHom g v i₀ / ρ.toAutHom g₀ v i₀
          have hc : c ≠ 0 := div_ne_zero (by rwa [← eval_orbitCoord]) (by rwa [← eval_orbitCoord])
          have hgv : ρ.toAutHom g v = c • ρ.toAutHom g₀ v := by
            ext j
            rw [Pi.smul_apply, smul_eq_mul]
            have h1 := hrat j
            have hgi : ρ.toAutHom g v i₀ ≠ 0 := by rwa [← eval_orbitCoord]
            have hg0i : ρ.toAutHom g₀ v i₀ ≠ 0 := by rwa [← eval_orbitCoord]
            dsimp only [c]
            have h2 : ρ.toAutHom g v j = (ρ.toAutHom g₀ v j / ρ.toAutHom g₀ v i₀) * ρ.toAutHom g v i₀ :=
              (div_eq_iff hgi).mp h1
            rw [h2]; ring
          refine ⟨c, hc, ?_⟩
          have hgh : ρ.toAutHom g₀ (ρ.toAutHom h v) = ρ.toAutHom g v := by
            rw [hg_eq, map_mul]; rfl
          rw [hgv] at hgh
          apply (ρ.toAutHom g₀).injective
          rw [map_smul]; exact hgh
        · rintro ⟨c, hc, hh⟩
          apply AlgHom.ext
          rintro ⟨_, p, rfl⟩
          change ((φ.comp eLoc.toAlgHom).comp chartHom) p = (x₀.comp chartHom) p
          suffices heq : (φ.comp eLoc.toAlgHom).comp chartHom = x₀.comp chartHom by
            exact AlgHom.congr_fun heq p
          apply MvPolynomial.algHom_ext; intro j
          change (φ.comp eLoc.toAlgHom) (chartHom (MvPolynomial.X j)) = x₀ (chartHom (MvPolynomial.X j))
          rw [hchart_eval (φ.comp eLoc.toAlgHom) g rfl hg_wi₀ j,
            hchart_eval x₀ g₀ rfl hg₀_wi₀ j]
          have hgv : ρ.toAutHom g v = c • ρ.toAutHom g₀ v := by
            rw [hg_eq, map_mul]; change ρ.toAutHom g₀ (ρ.toAutHom h v) = _; rw [hh, map_smul]
          rw [hgv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc]
      apply le_antisymm
      · intro z hz
        have _ : Algebra.FiniteType k (Af ⧸ Iv_f) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iv_f) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk Iv_f z) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
          let φ : Af →ₐ[k] k := ψ.comp (Ideal.Quotient.mkₐ k Iv_f)
          have hφ_R : ∀ w ∈ Iv_f, φ w = 0 := fun w hw => by
            change ψ (Ideal.Quotient.mk Iv_f w) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hw, map_zero]
          exact ((hpts φ).mpr hφ_R) z hz
        obtain ⟨r, hr⟩ := hnil
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
        exact hIv_f_rad ⟨r, hr⟩
      · intro z hz
        let IL := Ideal.map eLoc.toRingHom Iy₀.radical
        have _ : Algebra.FiniteType k (Af ⧸ IL) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IL) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk IL z) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
          let φ : Af →ₐ[k] k := ψ.comp (Ideal.Quotient.mkₐ k IL)
          have hφ_L : ∀ w ∈ IL, φ w = 0 := fun w hw => by
            change ψ (Ideal.Quotient.mk IL w) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hw, map_zero]
          exact ((hpts φ).mp hφ_L) z hz
        obtain ⟨r, hr⟩ := hnil
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
        exact hradL ⟨r, hr⟩
    let eQ₁ : (Aloc ⧸ Iy₀.radical) ≃+* (Af ⧸ Iv_f) :=
      Ideal.quotientEquiv Iy₀.radical Iv_f eLoc.toRingEquiv (by
        rw [← hmap_eq]; rfl)
    let fQ : A ⧸ Iv := Ideal.Quotient.mk Iv f
    let Qf := Localization.Away fQ
    let mkQf : A →+* Qf := (algebraMap (A ⧸ Iv) Qf).comp (Ideal.Quotient.mk Iv)
    let toQf_Af : Af →+* Qf := IsLocalization.lift (M := Submonoid.powers f) (g := mkQf) (by
      rintro ⟨_, n, rfl⟩
      change IsUnit (algebraMap (A ⧸ Iv) Qf (fQ ^ n))
      exact IsLocalization.map_units Qf (⟨fQ ^ n, n, rfl⟩ : Submonoid.powers fQ))
    let toQf : (Af ⧸ Iv_f) →+* Qf := Ideal.Quotient.lift Iv_f toQf_Af (fun z hz => by
      refine Submodule.span_induction ?_ (map_zero _)
        (fun u₁ u₂ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
        (fun s u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
      rintro _ ⟨a, ha, rfl⟩
      change toQf_Af (algebraMap A Af a) = 0
      rw [IsLocalization.lift_eq]
      change algebraMap (A ⧸ Iv) Qf (Ideal.Quotient.mk Iv a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])
    let mkAfQ : (A ⧸ Iv) →+* (Af ⧸ Iv_f) :=
      Ideal.Quotient.lift Iv ((Ideal.Quotient.mk Iv_f).comp (algebraMap A Af)) (fun a ha => by
        change Ideal.Quotient.mk Iv_f (algebraMap A Af a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
    let fromQf : Qf →+* (Af ⧸ Iv_f) := IsLocalization.lift (M := Submonoid.powers fQ) (g := mkAfQ) (by
      rintro ⟨_, n, rfl⟩
      change IsUnit (Ideal.Quotient.mk Iv_f (algebraMap A Af (f ^ n)))
      exact (IsLocalization.map_units Af (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)).map (Ideal.Quotient.mk Iv_f))
    let eQ₂ : (Af ⧸ Iv_f) ≃+* Qf := RingEquiv.ofRingHom toQf fromQf
      (by
        apply IsLocalization.ringHom_ext (Submonoid.powers fQ)
        apply Ideal.Quotient.ringHom_ext
        ext a
        change toQf (fromQf (algebraMap (A ⧸ Iv) Qf (Ideal.Quotient.mk Iv a))) =
          algebraMap (A ⧸ Iv) Qf (Ideal.Quotient.mk Iv a)
        simp only [fromQf, IsLocalization.lift_eq, mkAfQ, Ideal.Quotient.lift_mk, RingHom.comp_apply,
          toQf, toQf_Af, mkQf])
      (by
        apply Ideal.Quotient.ringHom_ext
        apply IsLocalization.ringHom_ext (Submonoid.powers f)
        ext a
        change fromQf (toQf (Ideal.Quotient.mk Iv_f (algebraMap A Af a))) =
          Ideal.Quotient.mk Iv_f (algebraMap A Af a)
        simp only [toQf, Ideal.Quotient.lift_mk, toQf_Af, IsLocalization.lift_eq, RingHom.comp_apply,
          fromQf, mkQf, mkAfQ])
    rw [algDim_eq_of_ringEquiv (eQ₁.trans eQ₂)]
    have _ : Algebra.FiniteType k (A ⧸ Iv) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iv) Ideal.Quotient.mk_surjective
    let ev1Q : (A ⧸ Iv) →ₐ[k] k :=
      Ideal.Quotient.liftₐ Iv (1 : WithConv (A →ₐ[k] k)).ofConv (fun a ha => ha 1 (stabLineSubgroup ρ v).one_mem)
    have hev1_fQ : ev1Q fQ ≠ 0 := hf_one
    let ev1Qf : Qf →ₐ[k] k := IsLocalization.liftAlgHom (M := Submonoid.powers fQ) (f := ev1Q) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero n hev1_fQ))
    have _ : Nontrivial Qf := ⟨⟨0, 1, fun h => zero_ne_one (by
      have := congrArg ev1Qf h; rwa [map_zero, map_one] at this)⟩⟩
    have hle : algDim Qf ≤ algDim (A ⧸ Iv) := algDim_localization_away_le (k := k) fQ
    let I0 := identityComponentIdeal k (A ⧸ Iv)
    let Q₀ := (A ⧸ Iv) ⧸ I0
    have _ : IsDomain Q₀ := isDomain_quotient_identityComponentIdeal k (A ⧸ Iv)
    have _ : Algebra.FiniteType k Q₀ :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I0) Ideal.Quotient.mk_surjective
    have hQ₀_dim : algDim Q₀ = algDim (A ⧸ Iv) :=
      algDim_quotient_identityComponentIdeal (k := k) (A := A ⧸ Iv)
    let fQ₀ : Q₀ := Ideal.Quotient.mk I0 fQ
    have hfQ₀_ne : fQ₀ ≠ 0 := fun h0 => by
      have hmem : fQ ∈ I0 := Ideal.Quotient.eq_zero_iff_mem.mp h0
      have h1_counit : ev1Q = Bialgebra.counitAlgHom k (A ⧸ Iv) := by
        apply AlgHom.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) a = Coalgebra.counit (R := k) (Ideal.Quotient.mk Iv a)
        rw [Bialgebra.Quotient.counit_mk]
      have h0' : ev1Q fQ = 0 := by
        rw [h1_counit]
        exact Submodule.IsCoideal.counit_eq_zero (I := I0.restrictScalars k) hmem
      exact hev1_fQ h0'
    let Q₀f := Localization.Away fQ₀
    have hQ₀f_dim : algDim Q₀f = algDim Q₀ := algDim_localization_away (k := k) hfQ₀_ne
    let projLoc : Qf →ₐ[k] Q₀f :=
      IsLocalization.liftAlgHom (M := Submonoid.powers fQ)
        (f := (IsScalarTower.toAlgHom k Q₀ Q₀f).comp (Ideal.Quotient.mkₐ k I0)) (by
          rintro ⟨_, n, rfl⟩
          change IsUnit (algebraMap Q₀ Q₀f (fQ₀ ^ n))
          exact IsLocalization.map_units Q₀f (⟨fQ₀ ^ n, n, rfl⟩ : Submonoid.powers fQ₀))
    have hproj_surj : Function.Surjective projLoc := by
      intro z
      obtain ⟨q, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers fQ₀) z
      obtain ⟨n, hn⟩ := s.2
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      let sQ : Submonoid.powers fQ := ⟨fQ ^ n, n, rfl⟩
      refine ⟨IsLocalization.mk' Qf x sQ, ?_⟩
      apply (IsLocalization.map_units Q₀f s).mul_left_cancel
      have h1 : algebraMap Q₀ Q₀f s.1 = projLoc (algebraMap (A ⧸ Iv) Qf sQ.1) := by
        rw [← hn]
        change algebraMap Q₀ Q₀f (fQ₀ ^ n) = projLoc (algebraMap (A ⧸ Iv) Qf (fQ ^ n))
        simp only [projLoc, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, map_pow]; rfl
      rw [h1, ← map_mul, IsLocalization.mk'_spec', IsLocalization.liftAlgHom_apply,
        IsLocalization.lift_eq]
      change algebraMap Q₀ Q₀f (Ideal.Quotient.mk I0 x) = _
      rw [← h1, IsLocalization.mk'_spec']
    have hge : algDim Q₀f ≤ algDim Qf := by
      let eQuot := Ideal.quotientKerAlgEquivOfSurjective (f := projLoc) hproj_surj
      have _ : Algebra.FiniteType k Qf :=
        Algebra.FiniteType.trans (R := k) (S := A ⧸ Iv) (A := Qf) inferInstance inferInstance
      have _ : IsDomain Q₀f :=
        IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hfQ₀_ne))
      have hker_ne_top : RingHom.ker projLoc.toRingHom ≠ ⊤ := by
        intro htop
        have h1 : (1 : Qf) ∈ RingHom.ker projLoc.toRingHom := htop ▸ Submodule.mem_top
        simp only [RingHom.mem_ker, map_one] at h1
        exact one_ne_zero h1
      rw [← algDim_eq_of_ringEquiv eQuot.toRingEquiv]
      exact algDim_quotient_le (k := k) (RingHom.ker projLoc.toRingHom) hker_ne_top
    exact le_antisymm hle (hQ₀_dim ▸ hQ₀f_dim ▸ hge)
  dsimp only [R, Iy₀] at hdim_eq hfib_dim
  omega

/-- **Maximal-Stabilizer Orbit Closedness**: if `v₀ ∈ Z` maximizes stabilizer dimension
`algDim (A ⧸ stabLineHopfIdeal A ρ v)` among all points of a `G(k)`-invariant projective
Zariski-closed cone `Z`, then the orbit cone of `v₀` is itself projective Zariski-closed
(`IsProjectiveClosed O`)! -/
theorem orbit_isProjectiveClosed_of_max_stabLine {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k))
    {Z : Set (Fin m → k)} (hZ : IsProjectiveClosed Z)
    (hZ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ Z → ρ.toAutHom g v ∈ Z)
    {v₀ : Fin m → k} (hv₀_Z : v₀ ∈ Z)
    (hv₀_max : ∀ w ∈ Z, algDim (A ⧸ stabLineHopfIdeal A ρ w) ≤
      algDim (A ⧸ stabLineHopfIdeal A ρ v₀)) :
    let O : Set (Fin m → k) :=
      { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ.toAutHom g v₀ }
    IsProjectiveClosed O ∧ O ⊆ Z ∧
    (∀ (g : WithConv (A →ₐ[k] k)) (u : Fin m → k), u ∈ O → ρ.toAutHom g u ∈ O) := by
  classical
  let O : Set (Fin m → k) :=
    { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ.toAutHom g v₀ }
  have hO_sub : O ⊆ Z := by
    rintro u ⟨c, g, hc, rfl⟩
    exact hZ.smul_mem c hc _ (hZ_inv g v₀ hv₀_Z)
  have hO_inv : ∀ (g : WithConv (A →ₐ[k] k)) (u : Fin m → k), u ∈ O → ρ.toAutHom g u ∈ O := by
    rintro g u ⟨c, h, hc, rfl⟩
    refine ⟨c, g * h, hc, ?_⟩
    rw [map_smul]; congr 1; rw [map_mul]; rfl
  let F : Set (MvPolynomial (Fin m) k) := { p | ∀ u ∈ O, MvPolynomial.eval u p = 0 }
  have hO_closed : IsProjectiveClosed O := by
    refine ⟨⟨v₀, 1, 1, one_ne_zero, by rw [map_one, one_smul]; rfl⟩,
      fun u hu => hZ.ne_zero u (hO_sub hu),
      by rintro c hc u ⟨c', g, hc', rfl⟩; exact ⟨c * c', g, mul_ne_zero hc hc', by rw [smul_smul]⟩,
      ⟨F, fun w hw0 => ⟨fun hwO p hp => hp w hwO, fun hwall => ?_⟩⟩⟩
    -- Prove `w ∈ O` by contradiction!
    by_contra hw_notO
    -- First note `w ∈ Z` (since every polynomial cutting out `Z` lies in `F`).
    have hw_Z : w ∈ Z := by
      obtain ⟨FZ, hFZ⟩ := hZ.exists_polys
      rw [hFZ w hw0]
      intro p hp
      exact hwall p (fun u hu => (hFZ u (hZ.ne_zero u (hO_sub hu))).mp (hO_sub hu) p hp)
    -- Also every `G(k)`-translate of `w` satisfies `hwall` (hence lies in `Obar \ O`)!
    have hw_orb_bar : ∀ (g : WithConv (A →ₐ[k] k)) (p : MvPolynomial (Fin m) k),
        p ∈ F → MvPolynomial.eval (ρ.toAutHom g w) p = 0 := by
      intro g p hp
      let linPoly : Fin m → MvPolynomial (Fin m) k := fun i =>
        ∑ j : Fin m, MvPolynomial.C (g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j)) * MvPolynomial.X j
      have hlin_eval : ∀ (u : Fin m → k) (i : Fin m),
          MvPolynomial.eval u (linPoly i) = ρ.toAutHom g u i := fun u i => by
        dsimp only [linPoly]
        rw [map_sum]
        have hu : u = ∑ j : Fin m, u j • (Pi.basisFun k (Fin m) j) := by
          ext l; rw [Finset.sum_apply, Finset.sum_eq_single l]
          · simp
          · intro j _ hjl; simp [hjl.symm]
          · intro hl; exact absurd (Finset.mem_univ l) hl
        conv_rhs => rw [hu, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, Pi.smul_apply, smul_eq_mul,
          mul_comm]
        congr 1
        change g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) =
          (TensorProduct.rid k (Fin m → k))
            (g.ofConv.toLinearMap.lTensor (Fin m → k) (ρ.coact (Pi.basisFun k (Fin m) j))) i
        rw [ρ.coact_basis (Pi.basisFun k (Fin m)) j, map_sum, map_sum, Finset.sum_apply,
          Finset.sum_eq_single i]
        · simp [TensorProduct.rid_tmul]
        · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      let p' : MvPolynomial (Fin m) k := MvPolynomial.aeval linPoly p
      have hp'_eval : ∀ u : Fin m → k, MvPolynomial.eval u p' = MvPolynomial.eval (ρ.toAutHom g u) p := by
        intro u
        have hcomp : (MvPolynomial.aeval u).comp (MvPolynomial.aeval linPoly) =
            MvPolynomial.aeval (ρ.toAutHom g u) := by
          apply MvPolynomial.algHom_ext; intro i
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
          exact hlin_eval u i
        exact AlgHom.congr_fun hcomp p
      rw [← hp'_eval w]
      exact hwall p' (fun u hu => by rw [hp'_eval u]; exact hp _ (hO_inv g u hu))
    have hw_orb_notO : ∀ g : WithConv (A →ₐ[k] k), ρ.toAutHom g w ∉ O := fun g hmem => by
      have := hO_inv g⁻¹ _ hmem
      have hback : ρ.toAutHom g⁻¹ (ρ.toAutHom g w) = w := by
        change (ρ.toAutHom g⁻¹ * ρ.toAutHom g) w = w
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hback] at this; exact hw_notO this
    -- Pick a coordinate `i₀ : Fin m` with `w i₀ ≠ 0`.
    have hex_i0 : ∃ i₀ : Fin m, w i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    obtain ⟨i₀, hwi₀_ne⟩ := hex_i0
    -- `orbitCoord ρ v₀ i₀ ≠ 0` (otherwise `X i₀ ∈ F`, contradicting `w i₀ ≠ 0`)!
    have hv₀_coord_ne : orbitCoord ρ v₀ i₀ ≠ 0 := by
      intro h0
      have hX_mem : MvPolynomial.X i₀ ∈ F := by
        rintro u ⟨c, g, _, rfl⟩
        rw [MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, ← eval_orbitCoord, h0, map_zero, mul_zero]
      exact hwi₀_ne (by simpa using hwall (MvPolynomial.X i₀) hX_mem)
    -- `orbitCoord ρ w i₀ ≠ 0` (since at `g = 1`, its value is `w i₀ ≠ 0`)!
    have hw_coord_ne : orbitCoord ρ w i₀ ≠ 0 := fun h0 => by
      have h1 := eval_orbitCoord ρ w (1 : WithConv (A →ₐ[k] k)) i₀
      rw [h0, map_zero, map_one] at h1; exact hwi₀_ne h1.symm
    -- Set up the two affine orbit charts `R_v₀ ⊆ A[1 / w_{v₀, i₀}]` and `R_w ⊆ A[1 / w_{w, i₀}]`!
    let Aloc_v := Localization.Away (orbitCoord ρ v₀ i₀)
    let chart_v : MvPolynomial (Fin m) k →ₐ[k] Aloc_v :=
      MvPolynomial.aeval fun j =>
        algebraMap A Aloc_v (orbitCoord ρ v₀ j) * IsLocalization.Away.invSelf (orbitCoord ρ v₀ i₀)
    let Rv := chart_v.range
    have _ : IsDomain Aloc_v :=
      IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hv₀_coord_ne))
    have _ : Algebra.FiniteType k Aloc_v :=
      Algebra.FiniteType.trans (R := k) (S := A) (A := Aloc_v) inferInstance inferInstance
    have _ : IsDomain Rv := Subalgebra.isDomain Rv
    have _ : Algebra.FiniteType k Rv :=
      Algebra.FiniteType.of_surjective chart_v.rangeRestrict chart_v.rangeRestrict_surjective
    -- Basic open `D(h) ⊆ Spec Rv` contained in the image of `Spec Aloc_v → Spec Rv`!
    obtain ⟨hR, hhR_ne, hopen⟩ := exists_basicOpen_subset_range_algHom (k := k) Rv.val Subtype.val_injective
    -- Homogenization helper: for any `p ∈ ker chart_v`, `(X i₀)^(totalDegree p + 1) · p(X / X i₀) ∈ F`!
    have hker_vanish : ∀ (p : MvPolynomial (Fin m) k), chart_v p = 0 →
        ∀ (u : Fin m → k), (∀ q ∈ F, MvPolynomial.eval u q = 0) → u i₀ ≠ 0 →
        MvPolynomial.eval (fun j => u j / u i₀) p = 0 := by
      intro p hp u huF hui0
      let D : ℕ := p.totalDegree + 1
      let phom : MvPolynomial (Fin m) k :=
        ∑ α ∈ p.support, MvPolynomial.C (p.coeff α) *
          (∏ j : Fin m, (MvPolynomial.X j) ^ (α j)) *
          (MvPolynomial.X i₀) ^ (D - α.sum fun _ e => e)
      have hphom_eval : ∀ z : Fin m → k, z i₀ ≠ 0 →
          MvPolynomial.eval z phom = (z i₀) ^ D * MvPolynomial.eval (fun j => z j / z i₀) p := by
        intro z hzi0
        dsimp only [phom]
        rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hdeg_le : (α.sum fun _ e => e) ≤ D := by
          have hle : (α.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hα
          omega
        simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X,
          div_pow, Finset.prod_div_distrib]
        have hprod_pow : (∏ j : Fin m, (z i₀) ^ (α j)) = (z i₀) ^ (α.sum fun _ e => e) := by
          rw [Finset.prod_pow_eq_pow_sum]; congr 1
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rw [hprod_pow]
        have hpow_split : (z i₀) ^ D = (z i₀) ^ (D - α.sum fun _ e => e) * (z i₀) ^ (α.sum fun _ e => e) := by
          rw [← pow_add, Nat.sub_add_cancel hdeg_le]
        have hne : (z i₀) ^ (α.sum fun _ e => e) ≠ 0 := pow_ne_zero _ hzi0
        rw [hpow_split]; field_simp [hne]
      have hphom_mem : phom ∈ F := by
        rintro z ⟨c, g, hc, rfl⟩
        by_cases hzi0 : (c • ρ.toAutHom g v₀) i₀ = 0
        · -- Since `D = totalDegree p + 1`, every term in `phom` has positive exponent in `X i₀`!
          dsimp only [phom]
          rw [map_sum]
          refine Finset.sum_eq_zero fun α hα => ?_
          have hpos : 1 ≤ D - α.sum fun _ e => e := by
            have hle : (α.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hα
            omega
          simp only [map_mul, map_pow, MvPolynomial.eval_X, hzi0, zero_pow (by omega : D - α.sum (fun _ e => e) ≠ 0),
            mul_zero]
        · rw [hphom_eval _ hzi0]
          -- Show `eval (fun j => (c • ρ(g) v₀) j / (c • ρ(g) v₀) i₀) p = 0` from `chart_v p = 0`!
          have hgi0 : g.ofConv (orbitCoord ρ v₀ i₀) ≠ 0 := by
            rw [eval_orbitCoord]; intro h0; apply hzi0; simp [h0]
          let xg : Aloc_v →ₐ[k] k :=
            IsLocalization.liftAlgHom (M := Submonoid.powers (orbitCoord ρ v₀ i₀)) (f := g.ofConv) (by
              rintro ⟨_, n, rfl⟩; rw [map_pow]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero n hgi0))
          have hcomp : xg.comp chart_v = MvPolynomial.aeval (fun j => (c • ρ.toAutHom g v₀) j / (c • ρ.toAutHom g v₀) i₀) := by
            apply MvPolynomial.algHom_ext; intro j
            simp only [AlgHom.comp_apply, chart_v, MvPolynomial.aeval_X, map_mul]
            have hinv : xg (IsLocalization.Away.invSelf (orbitCoord ρ v₀ i₀)) =
                (xg (algebraMap A Aloc_v (orbitCoord ρ v₀ i₀)))⁻¹ := by
              apply eq_inv_of_mul_eq_one_right
              rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
            rw [hinv, ← div_eq_mul_inv]
            have hev : ∀ l : Fin m, xg (algebraMap A Aloc_v (orbitCoord ρ v₀ l)) = ρ.toAutHom g v₀ l := fun l => by
              simp only [xg, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
              exact eval_orbitCoord ρ v₀ g l
            rw [hev j, hev i₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
              mul_div_mul_left _ _ hc]
          have hval := AlgHom.congr_fun hcomp p
          simp only [AlgHom.comp_apply, hp, map_zero] at hval
          change _ * (MvPolynomial.aeval (fun j => (c • ρ.toAutHom g v₀) j / (c • ρ.toAutHom g v₀) i₀) p) = 0
          rw [← hval, mul_zero]
      have h0 := huF phom hphom_mem
      rw [hphom_eval u hui0] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero D hui0)
    -- Every `g ∈ G(k)` with `(ρ(g) w) i₀ ≠ 0` gives `ev_{ρ(g) w} : Rv →ₐ[k] k` which MUST kill `hR`!
    obtain ⟨p_h, hp_h⟩ := hR.2
    have hph_vanish : ∀ g : WithConv (A →ₐ[k] k), (ρ.toAutHom g w) i₀ ≠ 0 →
        MvPolynomial.eval (fun j => (ρ.toAutHom g w) j / (ρ.toAutHom g w) i₀) p_h = 0 := by
      intro g hgi0
      let evG_poly : MvPolynomial (Fin m) k →ₐ[k] k :=
        MvPolynomial.aeval (fun j => (ρ.toAutHom g w) j / (ρ.toAutHom g w) i₀)
      have hker_le : RingHom.ker chart_v.rangeRestrict.toRingHom ≤ RingHom.ker evG_poly.toRingHom :=
        fun p hp => hker_vanish p (congrArg Subtype.val hp) (ρ.toAutHom g w) (hw_orb_bar g) hgi0
      let eRv := Ideal.quotientKerAlgEquivOfSurjective (f := chart_v.rangeRestrict) chart_v.rangeRestrict_surjective
      let evG : Rv →ₐ[k] k :=
        (Ideal.Quotient.liftₐ (RingHom.ker chart_v.rangeRestrict.toRingHom) evG_poly hker_le).comp
          eRv.symm.toAlgHom
      have hevG_apply : ∀ p : MvPolynomial (Fin m) k, evG (chart_v.rangeRestrict p) = evG_poly p := fun p => by
        have hsymm : eRv.symm (chart_v.rangeRestrict p) = Ideal.Quotient.mk _ p :=
          eRv.symm_apply_eq.mpr rfl
        change (Ideal.Quotient.liftₐ (RingHom.ker chart_v.rangeRestrict.toRingHom) evG_poly hker_le)
          (eRv.symm (chart_v.rangeRestrict p)) = _
        rw [hsymm]; rfl
      by_contra hne0
      have hhR_ne0 : evG hR ≠ 0 := by
        have : chart_v.rangeRestrict p_h = hR := Subtype.ext hp_h
        rw [← this, hevG_apply]; exact hne0
      obtain ⟨x, hx⟩ := hopen evG hhR_ne0
      let g' : WithConv (A →ₐ[k] k) := WithConv.toConv (x.comp (IsScalarTower.toAlgHom k A Aloc_v))
      have hg'i0 : g'.ofConv (orbitCoord ρ v₀ i₀) ≠ 0 := fun h0 => by
        have h1 : x (algebraMap A Aloc_v (orbitCoord ρ v₀ i₀) *
            IsLocalization.Away.invSelf (orbitCoord ρ v₀ i₀)) = 1 := by
          rw [IsLocalization.Away.mul_invSelf, map_one]
        rw [map_mul] at h1
        have h2 : x (algebraMap A Aloc_v (orbitCoord ρ v₀ i₀)) = 0 := h0
        rw [h2, zero_mul] at h1; exact zero_ne_one h1
      have hrat : ∀ j : Fin m, ρ.toAutHom g' v₀ j / ρ.toAutHom g' v₀ i₀ =
          ρ.toAutHom g w j / ρ.toAutHom g w i₀ := fun j => by
        have h1 := AlgHom.congr_fun hx (chart_v.rangeRestrict (MvPolynomial.X j))
        rw [hevG_apply] at h1
        have h1' : x (chart_v (MvPolynomial.X j)) = ρ.toAutHom g w j / ρ.toAutHom g w i₀ := by
          simpa [evG_poly] using h1
        have hL : x (chart_v (MvPolynomial.X j)) = ρ.toAutHom g' v₀ j / ρ.toAutHom g' v₀ i₀ := by
          rw [MvPolynomial.aeval_X, map_mul]
          have hinv : x (IsLocalization.Away.invSelf (orbitCoord ρ v₀ i₀)) =
              (x (algebraMap A Aloc_v (orbitCoord ρ v₀ i₀)))⁻¹ := by
            apply eq_inv_of_mul_eq_one_right
            rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
          rw [hinv, ← div_eq_mul_inv]
          have hev : ∀ l : Fin m, x (algebraMap A Aloc_v (orbitCoord ρ v₀ l)) = ρ.toAutHom g' v₀ l := fun l => by
            rw [← eval_orbitCoord]; rfl
          rw [hev j, hev i₀]
        exact hL.symm.trans h1'
      have hg'v0 : ρ.toAutHom g' v₀ i₀ ≠ 0 := by rwa [← eval_orbitCoord]
      let c : k := ρ.toAutHom g w i₀ / ρ.toAutHom g' v₀ i₀
      have hc : c ≠ 0 := div_ne_zero hgi0 hg'v0
      have hmemO : ρ.toAutHom g w ∈ O := ⟨c, g', hc, funext fun j => by
        rw [Pi.smul_apply, smul_eq_mul]
        have h1 := hrat j
        have h2 : ρ.toAutHom g w j = (ρ.toAutHom g' v₀ j / ρ.toAutHom g' v₀ i₀) * ρ.toAutHom g w i₀ :=
          ((div_eq_iff hgi0).mp h1.symm)
        rw [h2]; dsimp only [c]; ring⟩
      exact hw_orb_notO g hmemO
    let Aloc_w := Localization.Away (orbitCoord ρ w i₀)
    let chart_w : MvPolynomial (Fin m) k →ₐ[k] Aloc_w :=
      MvPolynomial.aeval fun j =>
        algebraMap A Aloc_w (orbitCoord ρ w j) * IsLocalization.Away.invSelf (orbitCoord ρ w i₀)
    let Rw := chart_w.range
    have _ : IsDomain Aloc_w :=
      IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hw_coord_ne))
    have _ : Algebra.FiniteType k Aloc_w :=
      Algebra.FiniteType.trans (R := k) (S := A) (A := Aloc_w) inferInstance inferInstance
    have _ : IsDomain Rw := Subalgebra.isDomain Rw
    have _ : Algebra.FiniteType k Rw :=
      Algebra.FiniteType.of_surjective chart_w.rangeRestrict chart_w.rangeRestrict_surjective
    have hchart_w_eval : ∀ (φ : Aloc_w →ₐ[k] k) (p : MvPolynomial (Fin m) k),
        let g : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (IsScalarTower.toAlgHom k A Aloc_w))
        (ρ.toAutHom g w) i₀ ≠ 0 ∧
        φ (chart_w p) = MvPolynomial.eval (fun j => (ρ.toAutHom g w) j / (ρ.toAutHom g w) i₀) p := by
      intro φ p g
      have hgi0 : (ρ.toAutHom g w) i₀ ≠ 0 := by
        rw [← eval_orbitCoord]; intro h0
        have h1 : φ (algebraMap A Aloc_w (orbitCoord ρ w i₀) *
            IsLocalization.Away.invSelf (orbitCoord ρ w i₀)) = 1 := by
          rw [IsLocalization.Away.mul_invSelf, map_one]
        rw [map_mul] at h1
        have h2 : φ (algebraMap A Aloc_w (orbitCoord ρ w i₀)) = 0 := h0
        rw [h2, zero_mul] at h1; exact zero_ne_one h1
      refine ⟨hgi0, ?_⟩
      have hcomp : φ.comp chart_w = MvPolynomial.aeval (fun j => (ρ.toAutHom g w) j / (ρ.toAutHom g w) i₀) := by
        apply MvPolynomial.algHom_ext; intro j
        simp only [AlgHom.comp_apply, chart_w, MvPolynomial.aeval_X, map_mul]
        have hinv : φ (IsLocalization.Away.invSelf (orbitCoord ρ w i₀)) =
            (φ (algebraMap A Aloc_w (orbitCoord ρ w i₀)))⁻¹ := by
          apply eq_inv_of_mul_eq_one_right
          rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
        rw [hinv, ← div_eq_mul_inv]
        have hev : ∀ l : Fin m, φ (algebraMap A Aloc_w (orbitCoord ρ w l)) = ρ.toAutHom g w l := fun l => by
          rw [← eval_orbitCoord]; rfl
        rw [hev j, hev i₀]
      exact AlgHom.congr_fun hcomp p
    have hker_sub : ∀ p : MvPolynomial (Fin m) k, p ∈ RingHom.ker (chart_v.rangeRestrict : MvPolynomial (Fin m) k →+* chart_v.range) →
        chart_w.rangeRestrict p = 0 := by
      intro p hp
      apply Subtype.ext
      change chart_w p = 0
      have hnil : IsNilpotent (chart_w p) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
        obtain ⟨hgi0, hev⟩ := hchart_w_eval φ p
        rw [hev]
        exact hker_vanish p (congrArg Subtype.val hp) _ (hw_orb_bar _) hgi0
      exact hnil.eq_zero
    have hph_ker_w : chart_w p_h = 0 := by
      have hnil : IsNilpotent (chart_w p_h) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
        obtain ⟨hgi0, hev⟩ := hchart_w_eval φ p_h
        rw [hev]; exact hph_vanish _ hgi0
      exact hnil.eq_zero
    let eRv := Ideal.quotientKerAlgEquivOfSurjective (f := chart_v.rangeRestrict) chart_v.rangeRestrict_surjective
    let π : Rv →ₐ[k] Rw :=
      (Ideal.Quotient.liftₐ (RingHom.ker (chart_v.rangeRestrict : MvPolynomial (Fin m) k →+* chart_v.range)) chart_w.rangeRestrict
        hker_sub).comp eRv.symm.toAlgHom
    have hπ_apply : ∀ p : MvPolynomial (Fin m) k, π (chart_v.rangeRestrict p) = chart_w.rangeRestrict p := fun p => by
      have hsymm : eRv.symm (chart_v.rangeRestrict p) = Ideal.Quotient.mk _ p :=
        eRv.symm_apply_eq.mpr rfl
      change (Ideal.Quotient.liftₐ (RingHom.ker (chart_v.rangeRestrict : MvPolynomial (Fin m) k →+* chart_v.range)) chart_w.rangeRestrict hker_sub)
        (eRv.symm (chart_v.rangeRestrict p)) = _
      rw [hsymm]; rfl
    have hπ_surj : Function.Surjective π := by
      rintro ⟨_, p, rfl⟩
      exact ⟨chart_v.rangeRestrict p, hπ_apply p⟩
    have hker_ne_bot : RingHom.ker π.toRingHom ≠ ⊥ := by
      intro hbot
      have hmem : hR ∈ RingHom.ker π.toRingHom := by
        have h1 : chart_v.rangeRestrict p_h = hR := Subtype.ext hp_h
        change π hR = 0
        rw [← h1, hπ_apply]
        exact Subtype.ext hph_ker_w
      rw [hbot, Ideal.mem_bot] at hmem
      exact hhR_ne hmem
    have hker_ne_top : RingHom.ker π.toRingHom ≠ ⊤ := fun htop =>
      one_ne_zero (α := Rw) (by simpa using (htop ▸ Submodule.mem_top : (1 : Rv) ∈ RingHom.ker π.toRingHom))
    have hdim_lt : algDim Rw < algDim Rv := by
      let eQ := Ideal.quotientKerAlgEquivOfSurjective (f := π) hπ_surj
      have hdim_eq : algDim (Rv ⧸ RingHom.ker π.toRingHom) = algDim Rw :=
        algDim_eq_of_ringEquiv (A := Rv ⧸ RingHom.ker π.toRingHom) (B := Rw) eQ.toRingEquiv
      rw [← hdim_eq]
      exact algDim_quotient_lt_of_ne_bot (k := k) (I := RingHom.ker π.toRingHom) hker_ne_bot hker_ne_top
    have hdim_v : algDim Rv + algDim (A ⧸ stabLineHopfIdeal A ρ v₀) = algDim A :=
      algDim_orbitChart_add_stabLine ρ (hZ.ne_zero v₀ hv₀_Z) i₀ hv₀_coord_ne
    have hdim_w : algDim Rw + algDim (A ⧸ stabLineHopfIdeal A ρ w) = algDim A :=
      algDim_orbitChart_add_stabLine ρ hw0 i₀ hw_coord_ne
    have hmax := hv₀_max w hw_Z
    omega
  exact ⟨hO_closed, hO_sub, hO_inv⟩

/-- **Closed Orbit Lemma**: for any rational action `ρ : Comodule k A (Fin m → k)` of a connected
linear algebraic group `G = Spec A` (`[IsDomain A]`, `[Algebra.FiniteType k A]`) on a nonempty
`G(k)`-invariant projective Zariski-closed cone `Z ⊆ (Fin m → k)`, there exists `v₀ ∈ Z` whose
projective orbit cone `O = {c • ρ(g) v₀ | c ≠ 0, g ∈ G(k)}` is itself projective Zariski-closed
(`IsProjectiveClosed O`)! -/
theorem exists_closed_orbit_of_isProjectiveClosed {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k))
    {Z : Set (Fin m → k)} (hZ : IsProjectiveClosed Z)
    (hZ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ Z → ρ.toAutHom g v ∈ Z) :
    ∃ v₀ ∈ Z,
      let O : Set (Fin m → k) :=
        { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ.toAutHom g v₀ }
      IsProjectiveClosed O ∧ O ⊆ Z ∧
      (∀ (g : WithConv (A →ₐ[k] k)) (u : Fin m → k), u ∈ O → ρ.toAutHom g u ∈ O) := by
  classical
  have hleA : ∀ v ∈ Z, algDim (A ⧸ stabLineHopfIdeal A ρ v) ≤ algDim A := fun v _ => by
    have hne_top : stabLineHopfIdeal A ρ v ≠ ⊤ := fun htop => by
      have h1 : (1 : A) ∈ stabLineHopfIdeal A ρ v := htop ▸ Submodule.mem_top
      have h0 := h1 1 (stabLineSubgroup ρ v).one_mem
      rw [map_one] at h0; exact one_ne_zero h0
    exact algDim_quotient_le (k := k) (stabLineHopfIdeal A ρ v) hne_top
  have hex_codim : ∃ d : ℕ, ∃ v ∈ Z, algDim A - algDim (A ⧸ stabLineHopfIdeal A ρ v) = d := by
    obtain ⟨v, hv⟩ := hZ.nonempty
    exact ⟨_, v, hv, rfl⟩
  let dMin := Nat.find hex_codim
  obtain ⟨v₀, hv₀_Z, hv₀_codim⟩ := Nat.find_spec hex_codim
  have hv₀_max : ∀ w ∈ Z, algDim (A ⧸ stabLineHopfIdeal A ρ w) ≤
      algDim (A ⧸ stabLineHopfIdeal A ρ v₀) := fun w hw => by
    have hge : dMin ≤ algDim A - algDim (A ⧸ stabLineHopfIdeal A ρ w) :=
      Nat.find_min' hex_codim ⟨w, hw, rfl⟩
    have h1 := hleA v₀ hv₀_Z
    have h2 := hleA w hw
    omega
  exact ⟨v₀, hv₀_Z, orbit_isProjectiveClosed_of_max_stabLine ρ hZ hZ_inv hv₀_Z hv₀_max⟩

/-- On a reduced finite-type Hopf algebra `A` over `k = k̄`, `conjAlgEquiv (g₁ * g₂)` equals
`(conjAlgEquiv g₂) ∘ (conjAlgEquiv g₁)`. -/
lemma conjAlgEquiv_mul {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g₁ g₂ : WithConv (A →ₐ[k] k)) (a : A) :
    conjAlgEquiv (g₁ * g₂) a = conjAlgEquiv g₂ (conjAlgEquiv g₁ a) := by
  have hnil : IsNilpotent (conjAlgEquiv (g₁ * g₂) a - conjAlgEquiv g₂ (conjAlgEquiv g₁ a)) := by
    refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
    let h : WithConv (A →ₐ[k] k) := WithConv.toConv f
    have hL := AlgHom.congr_fun (comp_conjAlgEquiv h (g₁ * g₂)) a
    have hR1 := AlgHom.congr_fun (comp_conjAlgEquiv h g₂) (conjAlgEquiv g₁ a)
    have hR2 := AlgHom.congr_fun (comp_conjAlgEquiv (g₂ * h * g₂⁻¹) g₁) a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hL hR1 hR2
    have heq : (g₁ * g₂) * h * (g₁ * g₂)⁻¹ = g₁ * (g₂ * h * g₂⁻¹) * g₁⁻¹ := by group
    rw [map_sub]
    change h.ofConv (conjAlgEquiv (g₁ * g₂) a) - h.ofConv (conjAlgEquiv g₂ (conjAlgEquiv g₁ a)) = 0
    rw [hL, hR1, hR2, heq, sub_self]
  exact sub_eq_zero.mp hnil.eq_zero

/-- On a reduced finite-type Hopf algebra `A` over `k = k̄`, `(conjAlgEquiv g).symm = conjAlgEquiv g⁻¹`. -/
lemma conjAlgEquiv_symm_eq_inv {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g : WithConv (A →ₐ[k] k)) (a : A) :
    (conjAlgEquiv g).symm a = conjAlgEquiv g⁻¹ a := by
  have hnil : IsNilpotent ((conjAlgEquiv g).symm a - conjAlgEquiv g⁻¹ a) := by
    refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
    let h : WithConv (A →ₐ[k] k) := WithConv.toConv f
    have hL := AlgHom.congr_fun (comp_conjAlgEquiv_symm h g) a
    have hR := AlgHom.congr_fun (comp_conjAlgEquiv h g⁻¹) a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hL hR
    rw [map_sub]
    change h.ofConv ((conjAlgEquiv g).symm a) - h.ofConv (conjAlgEquiv g⁻¹ a) = 0
    rw [hL, hR, inv_inv, sub_self]
  exact sub_eq_zero.mp hnil.eq_zero

lemma conjAlgEquiv_inv_apply {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g : WithConv (A →ₐ[k] k)) (a : A) :
    conjAlgEquiv g⁻¹ (conjAlgEquiv g a) = a := by
  rw [← conjAlgEquiv_symm_eq_inv, AlgEquiv.symm_apply_apply]

lemma conjAlgEquiv_apply_inv {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g : WithConv (A →ₐ[k] k)) (a : A) :
    conjAlgEquiv g (conjAlgEquiv g⁻¹ a) = a := by
  rw [← conjAlgEquiv_symm_eq_inv, AlgEquiv.apply_symm_apply]

/-- A Hopf ideal `I` of `A` defines a **Borel subgroup** of the connected linear algebraic group
`G = Spec A` (`[IsDomain A]`, `[Algebra.FiniteType k A]`) if `Spec (A ⧸ I)` is a maximal connected
solvable closed subgroup of `G` (equivalently, `I` is a minimal prime Hopf ideal with
`Group.IsSolvable (WithConv ((A ⧸ I) →ₐ[k] k))`). -/
def IsBorelIdeal (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] (I : Ideal A) : Prop :=
  ∃ (_ : I.IsHopfIdeal k), IsDomain (A ⧸ I) ∧ Group.IsSolvable (WithConv ((A ⧸ I) →ₐ[k] k)) ∧
  ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
    Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k)) → J ≤ I → J = I

/-- Helper: conjugating a prime Hopf ideal `I` by `g ∈ G(k)` preserves being a prime Hopf ideal,
`algDim`, solvability, and being a torus! -/
lemma conj_hopfIdeal_properties {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g : WithConv (A →ₐ[k] k)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] :
    let I' : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom I
    ∃ (_ : I'.IsHopfIdeal k), IsDomain (A ⧸ I') ∧ algDim (A ⧸ I') = algDim (A ⧸ I) ∧
    (∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I' x ↔ KillsIdeal k A I (g⁻¹ * x * g)) ∧
    (Group.IsSolvable (WithConv ((A ⧸ I) →ₐ[k] k)) → Group.IsSolvable (WithConv ((A ⧸ I') →ₐ[k] k))) ∧
    (IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) → IsTorus k ((Spec ↧(A ⧸ I')).asOver (Spec ↧k))) := by
  intro I'
  let cB : A ≃ₐc[k] A := conjBialgEquiv g
  let φ : A →ₐc[k] (A ⧸ I) := (Bialgebra.Quotient.mkBialgHom I).comp cB.toBialgHom
  have hker : RingHom.ker φ.toAlgHom.toRingHom = I' := by
    ext a
    change Ideal.Quotient.mk I (conjAlgEquiv g a) = 0 ↔ conjAlgEquiv g a ∈ I
    exact Ideal.Quotient.eq_zero_iff_mem
  have hhopf : I'.IsHopfIdeal k := hker ▸ isHopfIdeal_ker_bialgHom φ
  let eAlg : (A ⧸ I') ≃ₐ[k] (A ⧸ I) :=
    Ideal.quotientEquivAlgOfEq k hker.symm |>.trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φ.toAlgHom) (Ideal.Quotient.mk_surjective.comp cB.surjective))
  have hdom : IsDomain (A ⧸ I') := Function.Injective.isDomain eAlg.toRingHom eAlg.injective
  have hdim : algDim (A ⧸ I') = algDim (A ⧸ I) := algDim_eq_of_ringEquiv eAlg.toRingEquiv
  have hkills : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I' x ↔ KillsIdeal k A I (g⁻¹ * x * g) := by
    intro x
    have hcomp := comp_conjAlgEquiv_symm x g
    constructor
    · intro hx a ha
      have h1 := AlgHom.congr_fun hcomp a
      change x.ofConv ((conjAlgEquiv g).symm a) = (g⁻¹ * x * g).ofConv a at h1
      rw [← h1]
      exact hx _ (by change conjAlgEquiv g ((conjAlgEquiv g).symm a) ∈ I; rwa [AlgEquiv.apply_symm_apply])
    · intro hx a ha
      have h1 := AlgHom.congr_fun hcomp (conjAlgEquiv g a)
      change x.ofConv ((conjAlgEquiv g).symm (conjAlgEquiv g a)) = (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) at h1
      rw [AlgEquiv.symm_apply_apply] at h1
      rw [h1]; exact hx _ ha
  let eB : (A ⧸ I') ≃ₐc[k] (A ⧸ I) :=
    { __ := eAlg
      map_smul' := map_smul eAlg
      counit_comp := by
        apply LinearMap.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        have he : eAlg (Ideal.Quotient.mk I' a) = Ideal.Quotient.mk I (conjAlgEquiv g a) := rfl
        change Coalgebra.counit (R := k) (eAlg (Ideal.Quotient.mk I' a)) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk I' a)
        rw [he, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        exact LinearMap.congr_fun cB.toBialgHom.counit_comp a
      map_comp_comul := by
        apply LinearMap.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        have he : eAlg (Ideal.Quotient.mk I' a) = Ideal.Quotient.mk I (conjAlgEquiv g a) := rfl
        change TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I' a)) =
          Coalgebra.comul (R := k) (eAlg (Ideal.Quotient.mk I' a))
        rw [he, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hcomp : TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I').toLinearMap (Ideal.Quotient.mkₐ k I').toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ
            TensorProduct.map cB.toBialgHom.toLinearMap cB.toBialgHom.toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        have h1 := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a)
        have h2 := LinearMap.congr_fun cB.toBialgHom.map_comp_comul a
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2]; rfl }
  refine ⟨hhopf, hdom, hdim, hkills, fun hsolv => ?_, fun hT => ?_⟩
  · have hsurj : Function.Surjective (kPointsPullHom (k := k) eB.toBialgHom) := fun y =>
      ⟨kPointsPullHom (k := k) eB.symm.toBialgHom y, by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        change y.ofConv (eB.symm (eB z)) = y.ofConv z; rw [eB.symm_apply_apply]⟩
    exact Group.isSolvable_of_surjective hsurj
  · obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) (B := A ⧸ I) hT
    exact (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr
      (isSplitTorus_of_bialgEquiv_diagM (eB.trans eD))

/-- **Existence of Borel Subgroups and Borel's Fixed-Point Conjugacy**:
every connected linear algebraic group `G = Spec A` (`[IsDomain A]`, `[Algebra.FiniteType k A]`)
possesses a Borel subgroup `I_B` (`IsBorelIdeal k A I_B`) such that EVERY connected solvable closed
subgroup `Spec (A ⧸ J)` of `G` is `G(k)`-conjugate into `Spec (A ⧸ I_B)`! -/
theorem exists_borelIdeal_and_conjugate_le {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] :
    ∃ I_B : Ideal A, IsBorelIdeal k A I_B ∧
      ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k)) →
        ∃ g : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv g).toRingHom I_B ≤ J := by
  classical
  obtain ⟨n, ρ, hfaith⟩ := exists_faithful_fin_comodule (k := k) (A := A)
  by_cases hn : 2 ≤ n
  · -- Main case `n ≥ 2`: take a minimal-dimension closed `G`-orbit `O = G · [v₀]` in the flag variety!
    obtain ⟨hZ_cl, hZ_inv, hZ_solv⟩ := flagCone_properties (k := k) hn ρ hfaith
    let ρF := flagTensorComoduleFin ρ
    obtain ⟨v₀, hv₀_Z, hO_cl, _, hO_inv⟩ :=
      exists_closed_orbit_of_isProjectiveClosed ρF hZ_cl hZ_inv
    let O : Set (Fin (Fintype.card (FlagIdx n)) → k) :=
      { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀ }
    let I_H : Ideal A := stabLineHopfIdeal A ρF v₀
    have _ : Algebra.FiniteType k (A ⧸ I_H) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
    obtain ⟨hIB_hopf, hIB_dom, hIH_le_IB, _, hIB_le_prime⟩ :=
      identityComponentPull_properties (k := k) I_H
    let I_B : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H) (identityComponentIdeal k (A ⧸ I_H))
    have hIB_solv : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k)) := by
      have _ : Group.IsSolvable (stabLineSubgroup ρF v₀) := hZ_solv v₀ hv₀_Z
      let emb : WithConv ((A ⧸ I_B) →ₐ[k] k) →* stabLineSubgroup ρF v₀ :=
        { toFun := fun x =>
            ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x,
              (killsIdeal_stabLineHopfIdeal_iff ρF (hZ_cl.ne_zero v₀ hv₀_Z) _).mp fun a ha => by
                change x.ofConv (Ideal.Quotient.mk I_B a) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIH_le_IB ha), map_zero]⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun x y => Subtype.ext (map_mul _ x y) }
      have hemb_inj : Function.Injective emb := fun x₁ x₂ h => by
        have h1 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x₁ =
            kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x₂ :=
          congrArg Subtype.val h
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact AlgHom.congr_fun (congrArg WithConv.ofConv h1) a
      let eRng : WithConv ((A ⧸ I_B) →ₐ[k] k) ≃* emb.range :=
        MulEquiv.ofBijective emb.rangeRestrict
          ⟨fun _ _ h => hemb_inj (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩
      exact Group.isSolvable_of_surjective (f := eRng.symm.toMonoidHom) eRng.symm.surjective
    have hconj_le : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k)) →
        ∃ g : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv g).toRingHom I_B ≤ J := by
      intro J _ _ hJ_solv
      have _ : Algebra.FiniteType k (A ⧸ J) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
      let ρJ : Comodule k (A ⧸ J) (Fin (Fintype.card (FlagIdx n)) → k) :=
        comoduleMap ρF (Bialgebra.Quotient.mkBialgHom J)
      have hO_J_inv : ∀ (h : WithConv ((A ⧸ J) →ₐ[k] k)) u, u ∈ O → ρJ.toAutHom h u ∈ O := by
        intro h u hu
        rw [comoduleMap_toAutHom]
        exact hO_inv _ u hu
      obtain ⟨u, ⟨c₀, g, hc₀, rfl⟩, hfix⟩ := borel_fixed_point hJ_solv ρJ hO_cl hO_J_inv
      refine ⟨g, ?_⟩
      let J_back : Ideal A := Ideal.comap (conjAlgEquiv g⁻¹).toRingHom J
      have hIH_le_Jback : I_H ≤ J_back := by
        intro a ha
        change conjAlgEquiv g⁻¹ a ∈ J
        have hnil : IsNilpotent (Ideal.Quotient.mk J (conjAlgEquiv g⁻¹ a)) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let hQ : WithConv ((A ⧸ J) →ₐ[k] k) := WithConv.toConv f
          let h : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J) hQ
          obtain ⟨c, hc, hch⟩ := hfix hQ
          rw [comoduleMap_toAutHom] at hch
          have hh_eq : WithConv.toConv (hQ.ofConv.comp (Bialgebra.Quotient.mkBialgHom J).toAlgHom) = h := rfl
          rw [hh_eq] at hch
          have hgh : g⁻¹ * h * g ∈ stabLineSubgroup ρF v₀ := by
            refine ⟨c, hc, ?_⟩
            have h1 : ρF.toAutHom h (ρF.toAutHom g v₀) = c • ρF.toAutHom g v₀ := by
              rw [map_smul, smul_comm] at hch
              have := congrArg (c₀⁻¹ • ·) hch
              simpa [hc₀] using this
            calc ρF.toAutHom (g⁻¹ * h * g) v₀
                = ρF.toAutHom g⁻¹ (ρF.toAutHom h (ρF.toAutHom g v₀)) := by rw [map_mul, map_mul]; rfl
              _ = ρF.toAutHom g⁻¹ (c • ρF.toAutHom g v₀) := by rw [h1]
              _ = c • ρF.toAutHom g⁻¹ (ρF.toAutHom g v₀) := map_smul _ _ _
              _ = c • v₀ := by
                  congr 1; change (ρF.toAutHom g⁻¹ * ρF.toAutHom g) v₀ = v₀
                  rw [← map_mul, inv_mul_cancel, map_one]; rfl
          have hkill := ha (g⁻¹ * h * g) hgh
          have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv_symm h g) a
          change h.ofConv ((conjAlgEquiv g).symm a) = (g⁻¹ * h * g).ofConv a at hcomp
          rw [conjAlgEquiv_symm_eq_inv] at hcomp
          exact hcomp.trans hkill
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      obtain ⟨_, hJb_dom, _, _, _, _⟩ := conj_hopfIdeal_properties g⁻¹ J
      have hJb_prime : J_back.IsPrime := (Ideal.Quotient.isDomain_iff_prime J_back).mp hJb_dom
      have hJb_counit : J_back ≤ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
        intro a ha
        have h1 := Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars k) ha
        have h2 := LinearMap.congr_fun (conjBialgEquiv g⁻¹).toBialgHom.counit_comp a
        exact h2.symm.trans h1
      have hIB_le_Jb : I_B ≤ J_back := hIB_le_prime J_back hIH_le_Jback hJb_prime hJb_counit
      intro a ha
      have hmem := hIB_le_Jb (show conjAlgEquiv g a ∈ I_B from ha)
      change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ J at hmem
      rwa [conjAlgEquiv_inv_apply] at hmem
    refine ⟨I_B, ⟨hIB_hopf, hIB_dom, hIB_solv, ?_⟩, hconj_le⟩
    intro J _ _ hJ_solv hJ_le
    obtain ⟨g, hg⟩ := hconj_le J hJ_solv
    let I_B' := Ideal.comap (conjAlgEquiv g).toRingHom I_B
    obtain ⟨_, hIB'_dom, hIB'_dim, _, _, _⟩ := conj_hopfIdeal_properties g I_B
    have _ : Algebra.FiniteType k (A ⧸ I_B') :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B') Ideal.Quotient.mk_surjective
    have _ : Algebra.FiniteType k (A ⧸ J) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
    have _ : Algebra.FiniteType k (A ⧸ I_B) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
    let q₁ : (A ⧸ I_B') →ₐ[k] (A ⧸ J) := Ideal.Quotient.factorₐ k hg
    let q₂ : (A ⧸ J) →ₐ[k] (A ⧸ I_B) := Ideal.Quotient.factorₐ k hJ_le
    have hq₁_surj : Function.Surjective q₁ := Ideal.Quotient.factor_surjective hg
    have hq₂_surj : Function.Surjective q₂ := Ideal.Quotient.factor_surjective hJ_le
    have hle1 : algDim (A ⧸ J) ≤ algDim (A ⧸ I_B') := by
      let e₁0 := RingHom.quotientKerEquivOfSurjective (f := q₁.toRingHom) hq₁_surj
      let e₁ : ((A ⧸ I_B') ⧸ RingHom.ker q₁.toRingHom) ≃+* (A ⧸ J) :=
        { toEquiv := e₁0.toEquiv, map_mul' := e₁0.map_mul', map_add' := e₁0.map_add' }
      have hne : RingHom.ker q₁.toRingHom ≠ ⊤ := fun htop =>
        one_ne_zero (α := A ⧸ J) (by simpa using (htop ▸ Submodule.mem_top : (1 : A ⧸ I_B') ∈ RingHom.ker q₁.toRingHom))
      rw [← algDim_eq_of_ringEquiv e₁]
      exact algDim_quotient_le (k := k) _ hne
    have hle2 : algDim (A ⧸ I_B) ≤ algDim (A ⧸ J) := by
      let e₂0 := RingHom.quotientKerEquivOfSurjective (f := q₂.toRingHom) hq₂_surj
      let e₂ : ((A ⧸ J) ⧸ RingHom.ker q₂.toRingHom) ≃+* (A ⧸ I_B) :=
        { toEquiv := e₂0.toEquiv, map_mul' := e₂0.map_mul', map_add' := e₂0.map_add' }
      have hne : RingHom.ker q₂.toRingHom ≠ ⊤ := fun htop =>
        one_ne_zero (α := A ⧸ I_B) (by simpa using (htop ▸ Submodule.mem_top : (1 : A ⧸ J) ∈ RingHom.ker q₂.toRingHom))
      rw [← algDim_eq_of_ringEquiv e₂]
      exact algDim_quotient_le (k := k) _ hne
    have hIB'_dim' : algDim (A ⧸ I_B') = algDim (A ⧸ I_B) := hIB'_dim
    have hdim_eq : algDim (A ⧸ J) = algDim (A ⧸ I_B) := by omega
    let e₂0 := RingHom.quotientKerEquivOfSurjective (f := q₂.toRingHom) hq₂_surj
    let e₂ : ((A ⧸ J) ⧸ RingHom.ker q₂.toRingHom) ≃+* (A ⧸ I_B) :=
      { toEquiv := e₂0.toEquiv, map_mul' := e₂0.map_mul', map_add' := e₂0.map_add' }
    have hne2 : RingHom.ker q₂.toRingHom ≠ ⊤ := fun htop =>
      one_ne_zero (α := A ⧸ I_B) (by simpa using (htop ▸ Submodule.mem_top : (1 : A ⧸ J) ∈ RingHom.ker q₂.toRingHom))
    have hker_bot : RingHom.ker q₂.toRingHom = ⊥ :=
      eq_bot_of_algDim_quotient_eq (k := k) (I := RingHom.ker q₂.toRingHom) hne2
        (by rw [algDim_eq_of_ringEquiv e₂, hdim_eq])
    apply le_antisymm hJ_le
    intro a ha
    have hmem : Ideal.Quotient.mk J a ∈ RingHom.ker q₂.toRingHom := by
      change Ideal.Quotient.mk I_B a = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [hker_bot, Ideal.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  · have hG_comm : ∀ g₁ g₂ : WithConv (A →ₐ[k] k), g₁ * g₂ = g₂ * g₁ := fun g₁ g₂ => by
      apply hfaith; apply LinearEquiv.ext; intro v; ext i
      have hi : i.1 < n := i.2
      have hne : n = 1 := by omega
      have h0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [h0]
      have hsc : ∀ (g : WithConv (A →ₐ[k] k)) (w : Fin n → k),
          ρ.toAutHom g w ⟨0, by omega⟩ =
            ρ.toAutHom g (Pi.single ⟨0, by omega⟩ (1 : k)) ⟨0, by omega⟩ * w ⟨0, by omega⟩ := fun g w => by
        have hw : w = w ⟨0, by omega⟩ • (Pi.single ⟨0, by omega⟩ (1 : k) : Fin n → k) := by
          ext j; have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hj]; simp
        conv_lhs => rw [hw, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      have h12 : ρ.toAutHom (g₁ * g₂) v ⟨0, by omega⟩ =
          ρ.toAutHom g₁ (Pi.single ⟨0, by omega⟩ (1 : k)) ⟨0, by omega⟩ *
          (ρ.toAutHom g₂ (Pi.single ⟨0, by omega⟩ (1 : k)) ⟨0, by omega⟩ * v ⟨0, by omega⟩) := by
        rw [map_mul]; change ρ.toAutHom g₁ (ρ.toAutHom g₂ v) ⟨0, by omega⟩ = _
        rw [hsc g₁, hsc g₂]
      have h21 : ρ.toAutHom (g₂ * g₁) v ⟨0, by omega⟩ =
          ρ.toAutHom g₂ (Pi.single ⟨0, by omega⟩ (1 : k)) ⟨0, by omega⟩ *
          (ρ.toAutHom g₁ (Pi.single ⟨0, by omega⟩ (1 : k)) ⟨0, by omega⟩ * v ⟨0, by omega⟩) := by
        rw [map_mul]; change ρ.toAutHom g₂ (ρ.toAutHom g₁ v) ⟨0, by omega⟩ = _
        rw [hsc g₂, hsc g₁]
      rw [h12, h21]; ring
    have hbot_hopf : (⊥ : Ideal A).IsHopfIdeal k := by
      convert isHopfIdeal_ker_bialgHom (BialgHom.id k A); ext x; simp
    let eBot : (A ⧸ (⊥ : Ideal A)) ≃ₐ[k] A :=
      AlgEquiv.ofCommutes (RingEquiv.quotientBot A) (fun _ => rfl)
    have hbot_dom : IsDomain (A ⧸ (⊥ : Ideal A)) := Function.Injective.isDomain eBot.toRingHom eBot.injective
    have hbot_solv : Group.IsSolvable (WithConv ((A ⧸ (⊥ : Ideal A)) →ₐ[k] k)) := by
      refine Group.isSolvable_of_comm fun x₁ x₂ => ?_
      have h1 := hG_comm (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (⊥ : Ideal A)) x₁)
        (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (⊥ : Ideal A)) x₂)
      rw [← map_mul, ← map_mul] at h1
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact AlgHom.congr_fun (congrArg WithConv.ofConv h1) a
    refine ⟨⊥, ⟨hbot_hopf, hbot_dom, hbot_solv, fun J _ _ _ hle => le_antisymm hle bot_le⟩,
      fun J _ _ _ => ⟨1, fun a ha => by
        change conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) a ∈ (⊥ : Ideal A) at ha
        rw [Ideal.mem_bot] at ha
        have h0 : a = 0 := (conjAlgEquiv (1 : WithConv (A →ₐ[k] k))).injective (ha.trans (map_zero _).symm)
        rw [h0]; exact J.zero_mem⟩⟩

/-- **Conjugacy of Borel Subgroups**: any two Borel subgroups of a connected linear algebraic group
`G = Spec A` over `k = k̄` are `G(k)`-conjugate! -/
theorem borelIdeals_conjugate {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {I₁ I₂ : Ideal A}
    (hB₁ : IsBorelIdeal k A I₁) (hB₂ : IsBorelIdeal k A I₂) :
    ∃ g : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv g).toRingHom I₁ = I₂ := by
  obtain ⟨I₀, hB₀, hconj⟩ := exists_borelIdeal_and_conjugate_le (k := k) (A := A)
  obtain ⟨h1_h, h1_d, h1_s, h1_min⟩ := hB₁
  obtain ⟨h2_h, h2_d, h2_s, h2_min⟩ := hB₂
  obtain ⟨h0_h, h0_d, h0_s, _⟩ := hB₀
  obtain ⟨g₁, hg₁⟩ := hconj I₁ h1_s
  obtain ⟨g₂, hg₂⟩ := hconj I₂ h2_s
  obtain ⟨hc1_h, hc1_d, _, _, hc1_s, _⟩ := conj_hopfIdeal_properties g₁ I₀
  obtain ⟨hc2_h, hc2_d, _, _, hc2_s, _⟩ := conj_hopfIdeal_properties g₂ I₀
  have heq₁ : Ideal.comap (conjAlgEquiv g₁).toRingHom I₀ = I₁ :=
    h1_min _ (hc1_s h0_s) hg₁
  have heq₂ : Ideal.comap (conjAlgEquiv g₂).toRingHom I₀ = I₂ :=
    h2_min _ (hc2_s h0_s) hg₂
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  rw [← heq₂, ← heq₁]
  ext a
  change conjAlgEquiv g₁ (conjAlgEquiv (g₂ * g₁⁻¹) a) ∈ I₀ ↔ conjAlgEquiv g₂ a ∈ I₀
  rw [← conjAlgEquiv_mul (g₂ * g₁⁻¹) g₁ a, inv_mul_cancel_right]

/-- Every connected solvable closed subgroup of `G = Spec A` is contained in some Borel subgroup. -/
theorem exists_borelIdeal_le_of_solvable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hsolv : Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k))) :
    ∃ I_B : Ideal A, IsBorelIdeal k A I_B ∧ I_B ≤ J := by
  obtain ⟨I₀, hB₀, hconj⟩ := exists_borelIdeal_and_conjugate_le (k := k) (A := A)
  obtain ⟨g, hg⟩ := hconj J hsolv
  obtain ⟨h0_h, h0_d, h0_s, h0_min⟩ := hB₀
  obtain ⟨h_hopf, h_dom, _, _, h_solv, _⟩ := conj_hopfIdeal_properties g I₀
  let I_B := Ideal.comap (conjAlgEquiv g).toRingHom I₀
  refine ⟨I_B, ⟨h_hopf, h_dom, h_solv h0_s, ?_⟩, hg⟩
  intro K _ _ hK_solv hK_le
  obtain ⟨hK'_hopf, hK'_dom, _, _, hK'_solv, _⟩ := conj_hopfIdeal_properties g⁻¹ K
  let K' := Ideal.comap (conjAlgEquiv g⁻¹).toRingHom K
  have hK'_le : K' ≤ I₀ := fun a ha => by
    have hmem : conjAlgEquiv g⁻¹ a ∈ I_B := hK_le ha
    change conjAlgEquiv g (conjAlgEquiv g⁻¹ a) ∈ I₀ at hmem
    rwa [conjAlgEquiv_apply_inv] at hmem
  have hK'_eq : K' = I₀ := h0_min K' (hK'_solv hK_solv) hK'_le
  ext a
  constructor
  · intro ha
    have : conjAlgEquiv g a ∈ K' := by
      change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ K
      rwa [conjAlgEquiv_inv_apply]
    rwa [hK'_eq] at this
  · intro ha
    have : conjAlgEquiv g a ∈ K' := hK'_eq.symm ▸ ha
    change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ K at this
    rwa [conjAlgEquiv_inv_apply] at this

/-- Every torus of `G = Spec A` is contained in a Borel subgroup of `G`, and every torus of `G` is
conjugate into any given Borel subgroup `I_B`. -/
lemma torus_solvable {A : Type u} [CommRing A] [HopfAlgebra k A]
    (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    Group.IsSolvable (WithConv ((A ⧸ I) →ₐ[k] k)) := by
  obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) (B := A ⧸ I) hT
  refine Group.isSolvable_of_comm fun x₁ x₂ => ?_
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
  rw [← eD.symm_apply_apply y]; generalize eD y = f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ha hb => simp only [map_add, ha, hb]
  | single v c =>
    have hcom_f : Coalgebra.comul (R := k) (AddMonoidAlgebra.single v c) =
        c • (AddMonoidAlgebra.single v (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) := by
      have hsr : AddMonoidAlgebra.single v c = c • AddMonoidAlgebra.single v (1 : k) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
    have hcom : Coalgebra.comul (R := k) (eD.symm (AddMonoidAlgebra.single v c)) =
        c • (eD.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
          eD.symm (AddMonoidAlgebra.single v (1 : k))) := by
      have h1 := LinearMap.congr_fun eD.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v c)
      simp only [LinearMap.comp_apply] at h1
      change TensorProduct.map eD.symm.toBialgHom.toLinearMap eD.symm.toBialgHom.toLinearMap
        (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v c)) =
        Coalgebra.comul (R := k) (eD.symm (AddMonoidAlgebra.single v c)) at h1
      rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₁.ofConv x₂.ofConv)
      (Coalgebra.comul (R := k) (eD.symm (AddMonoidAlgebra.single v c)))) =
      (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₂.ofConv x₁.ofConv)
      (Coalgebra.comul (R := k) (eD.symm (AddMonoidAlgebra.single v c))))
    rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]

/-- **Theorem (1) — Conjugacy of Maximal Tori (Hopf-Ideal Form)**:
in any connected linear algebraic group `G = Spec A` (`[IsDomain A]`, `[Algebra.FiniteType k A]`)
over an algebraically closed field `k = k̄`, any two maximal tori `Spec (A ⧸ I₁)` and
`Spec (A ⧸ I₂)` are `G(k)`-conjugate! -/
theorem maximalTori_conjugate {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
    (I₁ : Ideal A) [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)]
    (hT₁ : IsTorus k ((Spec ↧(A ⧸ I₁)).asOver (Spec ↧k)))
    (hmax₁ : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
      IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I₁ → J = I₁)
    (I₂ : Ideal A) [I₂.IsHopfIdeal k] [IsDomain (A ⧸ I₂)]
    (hT₂ : IsTorus k ((Spec ↧(A ⧸ I₂)).asOver (Spec ↧k)))
    (hmax₂ : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
      IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I₂ → J = I₂) :
    ∃ g : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv g).toRingHom I₂ = I₁ := by
  classical
  obtain ⟨I_B, hB, hIB_le_1⟩ := exists_borelIdeal_le_of_solvable I₁ (torus_solvable I₁ hT₁)
  obtain ⟨hB_h, hB_d, hB_s, hB_min⟩ := hB
  obtain ⟨I_B₂, hB₂, hIB2_le_2⟩ := exists_borelIdeal_le_of_solvable I₂ (torus_solvable I₂ hT₂)
  obtain ⟨g₀, hg₀⟩ := borelIdeals_conjugate hB₂ ⟨hB_h, hB_d, hB_s, hB_min⟩
  let I₂' : Ideal A := Ideal.comap (conjAlgEquiv g₀).toRingHom I₂
  obtain ⟨hI2'_hopf, hI2'_dom, _, _, _, hI2'_tor⟩ := conj_hopfIdeal_properties g₀ I₂
  have hIB_le_2' : I_B ≤ I₂' := fun a ha => by
    rw [← hg₀] at ha
    exact hIB2_le_2 ha
  let B := A ⧸ I_B
  have _ : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  let J₁ : Ideal B := I₁.map (Ideal.Quotient.mk I_B)
  let J₂ : Ideal B := I₂'.map (Ideal.Quotient.mk I_B)
  have hpush : ∀ (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)],
      I_B ≤ I → IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) →
      (∀ (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)],
        IsTorus k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k)) → K ≤ I → K = I) →
      let J := I.map (Ideal.Quotient.mk I_B)
      ∃ (_ : J.IsHopfIdeal k), IsDomain (B ⧸ J) ∧
      IsTorus k ((Spec ↧(B ⧸ J)).asOver (Spec ↧k)) ∧
      (∀ (K : Ideal B) [K.IsHopfIdeal k] [IsDomain (B ⧸ K)],
        IsTorus k ((Spec ↧(B ⧸ K)).asOver (Spec ↧k)) → K ≤ J → K = J) := by
    intro I _ _ hle hTI hmaxI J
    let πI : B →ₐc[k] (A ⧸ I) :=
      { __ := Ideal.Quotient.factorₐ k hle
        map_smul' := map_smul (Ideal.Quotient.factorₐ k hle)
        counit_comp := by
          apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk I_B a)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.comp_apply]
          change TensorProduct.map (Ideal.Quotient.factorₐ k hle).toLinearMap
              (Ideal.Quotient.factorₐ k hle).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_B a)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map (Ideal.Quotient.factorₐ k hle).toLinearMap
              (Ideal.Quotient.factorₐ k hle).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_B).toLinearMap (Ideal.Quotient.mkₐ k I_B).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
    have hkerJ : RingHom.ker πI.toAlgHom.toRingHom = J := by
      ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      constructor
      · intro hx
        have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
        exact Ideal.mem_map_of_mem _ ha
      · intro hx
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
        obtain ⟨a', ha', heq⟩ := hx
        have hdiff : a' - a ∈ I_B := Ideal.Quotient.eq.mp heq
        have ha : a ∈ I := by
          have : a = a' - (a' - a) := by ring
          rw [this]; exact I.sub_mem ha' (hle hdiff)
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have hJ_hopf : J.IsHopfIdeal k := hkerJ ▸ isHopfIdeal_ker_bialgHom πI
    let eAlg : (B ⧸ J) ≃ₐ[k] (A ⧸ I) :=
      Ideal.quotientEquivAlgOfEq k hkerJ.symm |>.trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := πI.toAlgHom) (Ideal.Quotient.factor_surjective hle))
    have hJ_dom : IsDomain (B ⧸ J) := Function.Injective.isDomain eAlg.toRingHom eAlg.injective
    let eB : (B ⧸ J) ≃ₐc[k] (A ⧸ I) :=
      { __ := eAlg
        map_smul' := map_smul eAlg
        counit_comp := by
          apply LinearMap.ext; intro z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk J (Ideal.Quotient.mk I_B a))
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk J (Ideal.Quotient.mk I_B a))) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_B).toLinearMap (Ideal.Quotient.mkₐ k I_B).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
    obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) (B := A ⧸ I) hTI
    have hJ_tor : IsTorus k ((Spec ↧(B ⧸ J)).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eB.trans eD))
    refine ⟨hJ_hopf, hJ_dom, hJ_tor, fun K _ _ hKT hK_le => ?_⟩
    let K_A : Ideal A := Ideal.comap (Ideal.Quotient.mk I_B) K
    let φK : A →ₐc[k] (B ⧸ K) := (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I_B)
    have hkerKA : RingHom.ker φK.toAlgHom.toRingHom = K_A := by
      ext a; exact Ideal.Quotient.eq_zero_iff_mem
    have hKA_hopf : K_A.IsHopfIdeal k := hkerKA ▸ isHopfIdeal_ker_bialgHom φK
    let eKA_alg : (A ⧸ K_A) ≃ₐ[k] (B ⧸ K) :=
      Ideal.quotientEquivAlgOfEq k hkerKA.symm |>.trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom)
          (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
    have hKA_dom : IsDomain (A ⧸ K_A) := Function.Injective.isDomain eKA_alg.toRingHom eKA_alg.injective
    let eKA : (A ⧸ K_A) ≃ₐc[k] (B ⧸ K) :=
      { __ := eKA_alg
        map_smul' := map_smul eKA_alg
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk K (Ideal.Quotient.mk I_B a)) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk K_A a)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk K_A a)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk K (Ideal.Quotient.mk I_B a))
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k K_A).toLinearMap (Ideal.Quotient.mkₐ k K_A).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k K).toLinearMap (Ideal.Quotient.mkₐ k K).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_B).toLinearMap (Ideal.Quotient.mkₐ k I_B).toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
    obtain ⟨rK, ⟨eDK⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) (B := B ⧸ K) hKT
    have hKA_tor : IsTorus k ((Spec ↧(A ⧸ K_A)).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eKA.trans eDK))
    have hKA_le : K_A ≤ I := fun a ha => by
      have h1 : Ideal.Quotient.mk I_B a ∈ J := hK_le ha
      rw [← hkerJ] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hKA_eq : K_A = I := hmaxI K_A hKA_tor hKA_le
    apply le_antisymm hK_le
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← hkerJ] at hx
    have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [← hKA_eq] at ha; exact ha
  have hmax2' : ∀ (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)],
      IsTorus k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k)) → K ≤ I₂' → K = I₂' := by
    intro K _ _ hKT hKle
    obtain ⟨hK'_hopf, hK'_dom, _, _, _, hK'_tor⟩ := conj_hopfIdeal_properties g₀⁻¹ K
    let K' := Ideal.comap (conjAlgEquiv g₀⁻¹).toRingHom K
    have hK'_le : K' ≤ I₂ := fun a ha => by
      have hmem : conjAlgEquiv g₀⁻¹ a ∈ I₂' := hKle ha
      change conjAlgEquiv g₀ (conjAlgEquiv g₀⁻¹ a) ∈ I₂ at hmem
      rwa [conjAlgEquiv_apply_inv] at hmem
    have hK'_eq : K' = I₂ := hmax₂ K' (hK'_tor hKT) hK'_le
    ext a
    constructor
    · intro ha
      have : conjAlgEquiv g₀ a ∈ K' := by
        change conjAlgEquiv g₀⁻¹ (conjAlgEquiv g₀ a) ∈ K
        rwa [conjAlgEquiv_inv_apply]
      rwa [hK'_eq] at this
    · intro ha
      have : conjAlgEquiv g₀ a ∈ K' := hK'_eq.symm ▸ ha
      change conjAlgEquiv g₀⁻¹ (conjAlgEquiv g₀ a) ∈ K at this
      rwa [conjAlgEquiv_inv_apply] at this
  obtain ⟨hJ1_hopf, hJ1_dom, hJ1_tor, hJ1_max⟩ := hpush I₁ hIB_le_1 hT₁ hmax₁
  obtain ⟨hJ2_hopf, hJ2_dom, hJ2_tor, hJ2_max⟩ := hpush I₂' hIB_le_2' (hI2'_tor hT₂) hmax2'
  obtain ⟨uB, _, huB⟩ :=
    maximalTori_conjugate_in_solvable_of_maximal hB_s J₁ hJ1_tor hJ1_max J₂ hJ2_tor hJ2_max
  let u : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) uB
  refine ⟨u * g₀, ?_⟩
  have hmk_conj : ∀ a : A, Ideal.Quotient.mk I_B (conjAlgEquiv u a) =
      conjAlgEquiv uB (Ideal.Quotient.mk I_B a) := fun a => by
    have hnil : IsNilpotent (Ideal.Quotient.mk I_B (conjAlgEquiv u a) - conjAlgEquiv uB (Ideal.Quotient.mk I_B a)) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
      let yB : WithConv (B →ₐ[k] k) := WithConv.toConv f
      let y : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) yB
      have hL : f (Ideal.Quotient.mk I_B (conjAlgEquiv u a)) = (u * y * u⁻¹).ofConv a :=
        AlgHom.congr_fun (comp_conjAlgEquiv y u) a
      have hR : f (conjAlgEquiv uB (Ideal.Quotient.mk I_B a)) = (uB * yB * uB⁻¹).ofConv (Ideal.Quotient.mk I_B a) :=
        AlgHom.congr_fun (comp_conjAlgEquiv yB uB) (Ideal.Quotient.mk I_B a)
      have hmul : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) (uB * yB * uB⁻¹) = u * y * u⁻¹ := by
        rw [map_mul, map_mul, map_inv]
      rw [map_sub, hL, hR, ← hmul]; exact sub_self _
    exact sub_eq_zero.mp hnil.eq_zero
  ext a
  change conjAlgEquiv (u * g₀) a ∈ I₂ ↔ a ∈ I₁
  rw [conjAlgEquiv_mul u g₀ a]
  have hmem2' : conjAlgEquiv g₀ (conjAlgEquiv u a) ∈ I₂ ↔ conjAlgEquiv u a ∈ I₂' := Iff.rfl
  rw [hmem2']
  have hI2'_iff : ∀ x : A, x ∈ I₂' ↔ Ideal.Quotient.mk I_B x ∈ J₂ := fun x => by
    constructor
    · exact Ideal.mem_map_of_mem _
    · intro hx
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
      obtain ⟨y, hy, heq⟩ := hx
      have hdiff : y - x ∈ I_B := Ideal.Quotient.eq.mp heq
      have : x = y - (y - x) := by ring
      rw [this]; exact I₂'.sub_mem hy (hIB_le_2' hdiff)
  have hI1_iff : ∀ x : A, x ∈ I₁ ↔ Ideal.Quotient.mk I_B x ∈ J₁ := fun x => by
    constructor
    · exact Ideal.mem_map_of_mem _
    · intro hx
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
      obtain ⟨y, hy, heq⟩ := hx
      have hdiff : y - x ∈ I_B := Ideal.Quotient.eq.mp heq
      have : x = y - (y - x) := by ring
      rw [this]; exact I₁.sub_mem hy (hIB_le_1 hdiff)
  rw [hI2'_iff, hI1_iff, hmk_conj, ← huB]
  rfl

omit [IsAlgClosed k] in
/-- **Existence of Maximal Tori**: every connected linear algebraic group `G = Spec A` over
`k = k̄` possesses a maximal torus `I_T` (in fact, every torus of `G` is contained in a maximal
torus of `G`). -/
theorem exists_maximalTorus_le {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
    (I_S : Ideal A) [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k))) :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
      IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)) ∧ I_T ≤ I_S ∧
      ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I_T → J = I_T := by
  classical
  have hex : ∃ d : ℕ, ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)),
      IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) ∧ J ≤ I_S ∧
      algDim A - algDim (A ⧸ J) = d :=
    ⟨algDim A - algDim (A ⧸ I_S), I_S, inferInstance, inferInstance, hS, le_rfl, rfl⟩
  let dMin := Nat.find hex
  obtain ⟨I_T, hT_hopf, hT_dom, hT_tor, hT_le, hT_codim⟩ := Nat.find_spec hex
  refine ⟨I_T, hT_hopf, hT_dom, hT_tor, hT_le, ?_⟩
  intro J _ _ hJ_tor hJ_le
  have hle_A : algDim (A ⧸ J) ≤ algDim A :=
    algDim_quotient_le (k := k) J ((Ideal.Quotient.isDomain_iff_prime J).mp inferInstance).ne_top
  have hle_T : algDim (A ⧸ I_T) ≤ algDim A :=
    algDim_quotient_le (k := k) I_T ((Ideal.Quotient.isDomain_iff_prime I_T).mp inferInstance).ne_top
  have hge_d : dMin ≤ algDim A - algDim (A ⧸ J) :=
    Nat.find_min' hex ⟨J, inferInstance, inferInstance, hJ_tor, hJ_le.trans hT_le, rfl⟩
  let q : (A ⧸ J) →ₐ[k] (A ⧸ I_T) := Ideal.Quotient.factorₐ k hJ_le
  have hq_surj : Function.Surjective q := Ideal.Quotient.factor_surjective hJ_le
  let eQ0 := RingHom.quotientKerEquivOfSurjective (f := q.toRingHom) hq_surj
  let eQ : ((A ⧸ J) ⧸ RingHom.ker q.toRingHom) ≃+* (A ⧸ I_T) :=
    { toEquiv := eQ0.toEquiv, map_mul' := eQ0.map_mul', map_add' := eQ0.map_add' }
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_T) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_T) Ideal.Quotient.mk_surjective
  have hker_ne : RingHom.ker q.toRingHom ≠ ⊤ := fun htop =>
    one_ne_zero (α := A ⧸ I_T) (by simpa using (htop ▸ Submodule.mem_top : (1 : A ⧸ J) ∈ RingHom.ker q.toRingHom))
  have hle_TJ : algDim (A ⧸ I_T) ≤ algDim (A ⧸ J) := by
    rw [← algDim_eq_of_ringEquiv eQ]; exact algDim_quotient_le (k := k) _ hker_ne
  have hdim_eq : algDim (A ⧸ J) = algDim (A ⧸ I_T) := by omega
  have hker_bot : RingHom.ker q.toRingHom = ⊥ :=
    eq_bot_of_algDim_quotient_eq (k := k) (I := RingHom.ker q.toRingHom) hker_ne
      (by rw [algDim_eq_of_ringEquiv eQ, hdim_eq])
  apply le_antisymm hJ_le
  intro a ha
  have hmem : Ideal.Quotient.mk J a ∈ RingHom.ker q.toRingHom :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ha
  rw [hker_bot, Ideal.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

end ClosedOrbitAndBorelConjugacy

/-! ## Section 3: Projective Quotients, the Covering Theorem, and Semisimple Elements in Tori -/

section CoveringTheoremAndSemisimpleInTorus

open scoped HomogeneousIdeal

attribute [local instance] instGradedAlgebraMvPolynomialHomogeneous

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
private lemma weight_one_eq_sum {m : ℕ} (mon : Fin m →₀ ℕ) :
    Finsupp.weight (1 : Fin m → ℕ) mon = ∑ i : Fin m, mon i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

omit [IsAlgClosed k] in
private lemma algHom_comp_aeval {R S T σ : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T) (v : σ → S) (f : MvPolynomial σ R) :
    φ (MvPolynomial.aeval v f) = MvPolynomial.aeval (φ ∘ v) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [AlgHom.commutes]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Any projective Zariski-closed cone `Z ⊆ (Fin m → k)` is cut out by a set of **homogeneous**
polynomials of degree `≥ 1` (each vanishing at `0`). -/
lemma isProjectiveClosed_exists_homogeneous {m : ℕ} {Z : Set (Fin m → k)}
    (hZ : IsProjectiveClosed Z) :
    ∃ F : Set (MvPolynomial (Fin m) k),
      (∀ f ∈ F, ∃ d ≥ 1, f.IsHomogeneous d) ∧
      ∀ v : Fin m → k, v ≠ 0 → (v ∈ Z ↔ ∀ f ∈ F, MvPolynomial.eval v f = 0) := by
  classical
  obtain ⟨F₀, hF₀⟩ := hZ.exists_polys
  have heval_smul : ∀ (d : ℕ) (g : MvPolynomial (Fin m) k), g.IsHomogeneous d →
      ∀ (c : k) (v : Fin m → k), MvPolynomial.eval (c • v) g = c ^ d * MvPolynomial.eval v g := by
    intro d g hg c v
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun mon hmon => ?_
    have hdeg : ∑ i : Fin m, mon i = d := by
      rw [← weight_one_eq_sum]; exact hg (MvPolynomial.mem_support_iff.mp hmon)
    have hprod : (∏ i : Fin m, (c • v) i ^ mon i) = c ^ d * ∏ i : Fin m, v i ^ mon i := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hdeg]
    rw [hprod]; ring
  have hcomp_zero : ∀ f ∈ F₀, ∀ v ∈ Z, ∀ d : ℕ,
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent d f) = 0 := by
    intro f hf v hv d
    let P : Polynomial k :=
      ∑ i ∈ Finset.range (f.totalDegree + 1),
        Polynomial.C (MvPolynomial.eval v (MvPolynomial.homogeneousComponent i f)) * Polynomial.X ^ i
    have hP_eval : ∀ c : k, c ≠ 0 → P.eval c = 0 := by
      intro c hc
      have hcv : c • v ∈ Z := hZ.smul_mem c hc v hv
      have h0 : MvPolynomial.eval (c • v) f = 0 := (hF₀ (c • v) (hZ.ne_zero _ hcv)).mp hcv f hf
      have hsum : f = ∑ i ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent i f :=
        (MvPolynomial.sum_homogeneousComponent f).symm
      rw [hsum, map_sum] at h0
      have hP_eq : P.eval c =
          ∑ i ∈ Finset.range (f.totalDegree + 1),
            MvPolynomial.eval (c • v) (MvPolynomial.homogeneousComponent i f) := by
        change (Polynomial.evalRingHom c) P = _
        simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [heval_smul i _ (MvPolynomial.homogeneousComponent_isHomogeneous i f) c v, mul_comm]
      rw [hP_eq, h0]
    have hP_zero : P = 0 := by
      by_contra hPne
      have hinf : ({ c : k | c ≠ 0 }).Infinite := by
        have _ : Infinite k := infinite_of_isAlgClosed (k := k)
        have hEq : ({ c : k | c ≠ 0 } : Set k) = Set.univ \ {0} := by ext x; simp
        rw [hEq]
        exact Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))
      have hsub : { c : k | c ≠ 0 } ⊆ (P.roots.toFinset : Set k) := fun c hc => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
        exact hP_eval c hc
      exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)
    by_cases hd : d ≤ f.totalDegree
    · have hcoeff : P.coeff d = MvPolynomial.eval v (MvPolynomial.homogeneousComponent d f) := by
        change (Polynomial.lcoeff k d) P = _
        simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single d]
        · simp
        · intro i _ hid; simp [hid.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [← hcoeff, hP_zero, Polynomial.coeff_zero]
    · have h0 : MvPolynomial.homogeneousComponent d f = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero d f (by omega)
      rw [h0, map_zero]
  let F : Set (MvPolynomial (Fin m) k) :=
    { g | ∃ f ∈ F₀, ∃ d ≥ 1, g = MvPolynomial.homogeneousComponent d f }
  refine ⟨F, ?_, ?_⟩
  · rintro _ ⟨f, _, d, hd, rfl⟩
    exact ⟨d, hd, MvPolynomial.homogeneousComponent_isHomogeneous d f⟩
  · intro v hv
    constructor
    · rintro hvZ _ ⟨f, hf, d, _, rfl⟩
      exact hcomp_zero f hf v hvZ d
    · intro hall
      rw [hF₀ v hv]
      intro f hf
      obtain ⟨v₀, hv₀⟩ := hZ.nonempty
      have h0_deg0 : MvPolynomial.homogeneousComponent 0 f = 0 := by
        have hv0 := hcomp_zero f hf v₀ hv₀ 0
        have heq : MvPolynomial.homogeneousComponent 0 f = MvPolynomial.C (f.coeff 0) := by
          ext mon
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
          by_cases hm : mon = 0
          · subst hm; simp
          · have hdeg_ne : mon.degree ≠ 0 := by
              intro hd0
              have hsum0 : ∑ i : Fin m, mon i = 0 := by
                change mon.sum (fun _ n => n) = 0 at hd0
                rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd0
              apply hm; ext i
              exact Nat.eq_zero_of_le_zero (by
                rw [← hsum0]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
            simp [hdeg_ne, hm]
        rw [heq, MvPolynomial.eval_C] at hv0
        rw [heq, hv0, map_zero]
      have hsum : f = ∑ i ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent i f :=
        (MvPolynomial.sum_homogeneousComponent f).symm
      rw [hsum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = 0
      · subst hi; rw [h0_deg0, map_zero]
      · exact hall _ ⟨f, hf, i, Nat.pos_of_ne_zero hi, rfl⟩

/-- Tensor product of two finite-dimensional coordinate comodules `ρ₁` on `Fin m₁ → k` and `ρ₂` on
`Fin m₂ → k`, indexed on `Fin (m₁ * m₂) → k` via `finProdFinEquiv`. -/
noncomputable def tensorComoduleFin {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m₁ m₂ : ℕ} (ρ₁ : Comodule k A (Fin m₁ → k)) (ρ₂ : Comodule k A (Fin m₂ → k)) :
    Comodule k A (Fin (m₁ * m₂) → k) :=
  let M : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) A := Matrix.of fun p q =>
    ρ₁.matrixCoeff (Pi.basisFun k (Fin m₁)) (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      ρ₂.matrixCoeff (Pi.basisFun k (Fin m₂)) (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
  comoduleOfMatrix M
    (fun p q => by
      dsimp only [M, Matrix.of_apply]
      set a := finProdFinEquiv.symm p
      set b := finProdFinEquiv.symm q
      rw [Bialgebra.counit_mul, ρ₁.counit_matrixCoeff, ρ₂.counit_matrixCoeff]
      by_cases hpq : p = q
      · subst hpq; simp [a, b]
      · have hab : a ≠ b := fun h => hpq (finProdFinEquiv.symm.injective h)
        by_cases h1 : a.1 = b.1
        · have h2 : a.2 ≠ b.2 := fun h => hab (Prod.ext h1 h)
          simp [hpq, h2]
        · simp [hpq, h1])
    (fun p q => by
      set a := finProdFinEquiv.symm p
      set b := finProdFinEquiv.symm q
      have hsum : (∑ y : Fin m₁, ∑ x : Fin m₂,
          (ρ₁.matrixCoeff (Pi.basisFun k (Fin m₁)) a.1 y ⊗ₜ[k]
            ρ₁.matrixCoeff (Pi.basisFun k (Fin m₁)) y b.1) *
          (ρ₂.matrixCoeff (Pi.basisFun k (Fin m₂)) a.2 x ⊗ₜ[k]
            ρ₂.matrixCoeff (Pi.basisFun k (Fin m₂)) x b.2)) =
          ∑ r : Fin (m₁ * m₂), (M p r ⊗ₜ[k] M r q) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        simp only [M, Matrix.of_apply, Equiv.symm_apply_apply,
          Algebra.TensorProduct.tmul_mul_tmul, a, b]
      rw [← hsum]
      dsimp only [M, Matrix.of_apply]
      rw [Bialgebra.comul_mul, ρ₁.comul_matrixCoeff, ρ₂.comul_matrixCoeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum])

/-- Kronecker product of two coordinate vectors `v : Fin m₁ → k` and `w : Fin m₂ → k` indexed on
`Fin (m₁ * m₂) → k` via `finProdFinEquiv`. -/
def tensorVecFin {m₁ m₂ : ℕ} (v : Fin m₁ → k) (w : Fin m₂ → k) : Fin (m₁ * m₂) → k :=
  fun p => v (finProdFinEquiv.symm p).1 * w (finProdFinEquiv.symm p).2

omit [IsAlgClosed k] in
lemma tensorVecFin_ne_zero {m₁ m₂ : ℕ} {v : Fin m₁ → k} {w : Fin m₂ → k}
    (hv : v ≠ 0) (hw : w ≠ 0) : tensorVecFin v w ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
  intro h0
  have := congrFun h0 (finProdFinEquiv (i, j))
  simp [tensorVecFin] at this
  exact this.elim hi hj

omit [IsAlgClosed k] in
lemma tensorComoduleFin_toAutHom {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m₁ m₂ : ℕ} (ρ₁ : Comodule k A (Fin m₁ → k)) (ρ₂ : Comodule k A (Fin m₂ → k))
    (g : WithConv (A →ₐ[k] k)) (v : Fin m₁ → k) (w : Fin m₂ → k) :
    (tensorComoduleFin ρ₁ ρ₂).toAutHom g (tensorVecFin v w) =
      tensorVecFin (ρ₁.toAutHom g v) (ρ₂.toAutHom g w) := by
  ext p
  rw [tensorComoduleFin, comoduleOfMatrix_toAutHom_apply]
  simp only [Matrix.of_apply, tensorVecFin]
  set a := finProdFinEquiv.symm p
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hL : ∀ i j,
      g.ofConv (ρ₁.matrixCoeff (Pi.basisFun k (Fin m₁)) a.1 i *
        ρ₂.matrixCoeff (Pi.basisFun k (Fin m₂)) a.2 j) * (v i * w j) =
      (g.ofConv (ρ₁.matrixCoeff (Pi.basisFun k (Fin m₁)) a.1 i) * v i) *
      (g.ofConv (ρ₂.matrixCoeff (Pi.basisFun k (Fin m₂)) a.2 j) * w j) := fun i j => by
    rw [map_mul]; ring
  simp_rw [Equiv.symm_apply_apply, hL, ← Finset.mul_sum, ← Finset.sum_mul]
  have hcoord : ∀ {m : ℕ} (ρ : Comodule k A (Fin m → k)) (u : Fin m → k) (i : Fin m),
      (ρ.toAutHom g u) i = ∑ j : Fin m, g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) * u j := by
    intro m ρ u i
    rw [← eval_orbitCoord ρ u g i, orbitCoord, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hcoord ρ₁ v a.1, hcoord ρ₂ w a.2]

omit [IsAlgClosed k] in
lemma stabLineSubgroup_tensorVecFin {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m₁ m₂ : ℕ} (ρ₁ : Comodule k A (Fin m₁ → k)) (ρ₂ : Comodule k A (Fin m₂ → k))
    {v : Fin m₁ → k} {w : Fin m₂ → k} (hv : v ≠ 0) (hw : w ≠ 0) :
    stabLineSubgroup (tensorComoduleFin ρ₁ ρ₂) (tensorVecFin v w) =
      stabLineSubgroup ρ₁ v ⊓ stabLineSubgroup ρ₂ w := by
  ext g
  simp only [Subgroup.mem_inf, stabLineSubgroup, Subgroup.mem_mk,
    tensorComoduleFin_toAutHom]
  constructor
  · rintro ⟨c, hc_ne, hc⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, w j₀ ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
    have hpt : ∀ i j, (ρ₁.toAutHom g v) i * (ρ₂.toAutHom g w) j = c * (v i * w j) := fun i j => by
      have := congrFun hc (finProdFinEquiv (i, j))
      simpa [tensorVecFin] using this
    have hmul0 : (ρ₁.toAutHom g v) i₀ * (ρ₂.toAutHom g w) j₀ ≠ 0 := by
      rw [hpt i₀ j₀]; exact mul_ne_zero hc_ne (mul_ne_zero hi₀ hj₀)
    have h1_ne : (ρ₁.toAutHom g v) i₀ ≠ 0 := left_ne_zero_of_mul hmul0
    have h2_ne : (ρ₂.toAutHom g w) j₀ ≠ 0 := right_ne_zero_of_mul hmul0
    refine ⟨⟨c * w j₀ * ((ρ₂.toAutHom g w) j₀)⁻¹,
        mul_ne_zero (mul_ne_zero hc_ne hj₀) (inv_ne_zero h2_ne), ?_⟩,
      ⟨c * v i₀ * ((ρ₁.toAutHom g v) i₀)⁻¹,
        mul_ne_zero (mul_ne_zero hc_ne hi₀) (inv_ne_zero h1_ne), ?_⟩⟩
    · ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      have h := hpt i j₀
      calc (ρ₁.toAutHom g v) i
          = ((ρ₁.toAutHom g v) i * (ρ₂.toAutHom g w) j₀) * ((ρ₂.toAutHom g w) j₀)⁻¹ := by
              rw [mul_inv_cancel_right₀ h2_ne]
        _ = (c * (v i * w j₀)) * ((ρ₂.toAutHom g w) j₀)⁻¹ := by rw [h]
        _ = c * w j₀ * ((ρ₂.toAutHom g w) j₀)⁻¹ * v i := by ring
    · ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      have h := hpt i₀ j
      calc (ρ₂.toAutHom g w) j
          = ((ρ₁.toAutHom g v) i₀ * (ρ₂.toAutHom g w) j) * ((ρ₁.toAutHom g v) i₀)⁻¹ := by
              rw [mul_comm ((ρ₁.toAutHom g v) i₀), mul_inv_cancel_right₀ h1_ne]
        _ = (c * (v i₀ * w j)) * ((ρ₁.toAutHom g v) i₀)⁻¹ := by rw [h]
        _ = c * v i₀ * ((ρ₁.toAutHom g v) i₀)⁻¹ * w j := by ring
  · rintro ⟨⟨c₁, hc₁_ne, hc₁⟩, ⟨c₂, hc₂_ne, hc₂⟩⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁_ne hc₂_ne, ?_⟩
    ext p
    simp only [tensorVecFin, Pi.smul_apply, smul_eq_mul, hc₁, hc₂]
    ring

/-- **Borel closed-orbit representation**: for any Borel ideal `I_B` of a connected linear
algebraic group `G = Spec A`, there exists a rational representation `(mF, ρF, v₀)` (`0 < mF`,
`v₀ ≠ 0`) whose projective orbit cone `O_F = G · [v₀]` is Zariski-closed, with
`B(k) ≤ stabLineSubgroup ρF v₀` and `algDim (A ⧸ stabLineHopfIdeal A ρF v₀) = algDim (A ⧸ I_B)`. -/
theorem exists_borel_closed_orbit_rep {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) (hB : IsBorelIdeal k A I_B) :
    ∃ (mF : ℕ) (_ : 0 < mF) (ρF : Comodule k A (Fin mF → k)) (v₀ : Fin mF → k),
      v₀ ≠ 0 ∧
      IsProjectiveClosed { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀ } ∧
      (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g → g ∈ stabLineSubgroup ρF v₀) ∧
      algDim (A ⧸ stabLineHopfIdeal A ρF v₀) = algDim (A ⧸ I_B) := by
  classical
  obtain ⟨hB_hopf, hB_dom, hB_solv, hB_min⟩ := hB
  obtain ⟨n, ρ, hfaith⟩ := exists_faithful_fin_comodule (k := k) (A := A)
  by_cases hn : 2 ≤ n
  · obtain ⟨hZ_cl, hZ_inv, hZ_solv⟩ := flagCone_properties (k := k) hn ρ hfaith
    let ρF := flagTensorComoduleFin ρ
    obtain ⟨v₀, hv₀_Z, hO_cl, _, _⟩ := exists_closed_orbit_of_isProjectiveClosed ρF hZ_cl hZ_inv
    let I_H : Ideal A := stabLineHopfIdeal A ρF v₀
    have _ : Algebra.FiniteType k (A ⧸ I_H) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
    obtain ⟨hIB0_hopf, hIB0_dom, hIH_le_IB0, _, _⟩ :=
      identityComponentPull_properties (k := k) I_H
    let I_B₀ : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H) (identityComponentIdeal k (A ⧸ I_H))
    have hv₀_ne : v₀ ≠ 0 := hZ_cl.ne_zero v₀ hv₀_Z
    have hIB0_solv : Group.IsSolvable (WithConv ((A ⧸ I_B₀) →ₐ[k] k)) := by
      have _ : Group.IsSolvable (stabLineSubgroup ρF v₀) := hZ_solv v₀ hv₀_Z
      let emb : WithConv ((A ⧸ I_B₀) →ₐ[k] k) →* stabLineSubgroup ρF v₀ :=
        { toFun := fun x =>
            ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) x,
              (killsIdeal_stabLineHopfIdeal_iff ρF hv₀_ne _).mp
                (fun a ha => by
                  change x.ofConv (Ideal.Quotient.mk I_B₀ a) = 0
                  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIH_le_IB0 ha), map_zero])⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
      have hemb_inj : Function.Injective emb := fun x y hxy => by
        have h1 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) x =
            kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) y :=
          congrArg Subtype.val hxy
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact AlgHom.congr_fun (congrArg WithConv.ofConv h1) a
      let eRng := MonoidHom.ofInjective hemb_inj
      exact Group.isSolvable_of_surjective (f := eRng.symm.toMonoidHom) eRng.symm.surjective
    have hIB0_dim : algDim (A ⧸ I_B₀) = algDim (A ⧸ I_H) := by
      let q : (A ⧸ I_H) →ₐ[k] (A ⧸ I_B₀) := Ideal.Quotient.factorₐ k hIH_le_IB0
      have hker : RingHom.ker q.toRingHom = identityComponentIdeal k (A ⧸ I_H) := by
        ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem
      let e := (Ideal.quotientEquivAlgOfEq k hker.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := q) (Ideal.Quotient.factor_surjective hIH_le_IB0))
      rw [← algDim_eq_of_ringEquiv e.toRingEquiv]
      exact algDim_quotient_identityComponentIdeal (k := k) (A := A ⧸ I_H)
    have hIB0_borel : IsBorelIdeal k A I_B₀ := by
      refine ⟨hIB0_hopf, hIB0_dom, hIB0_solv, fun J _ _ hJ_solv hJ_le => ?_⟩
      let O := { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀ }
      have hO_inv : ∀ (g : WithConv (A →ₐ[k] k)) (u : Fin (Fintype.card (FlagIdx n)) → k),
          u ∈ O → ρF.toAutHom g u ∈ O := by
        rintro g _ ⟨c, h, hc, rfl⟩
        exact ⟨c, g * h, hc, by rw [map_smul, map_mul]; rfl⟩
      let ρJ := comoduleMap ρF (Bialgebra.Quotient.mkBialgHom J)
      have _ : Algebra.FiniteType k (A ⧸ J) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
      obtain ⟨u, huO, hufix⟩ := borel_fixed_point hJ_solv ρJ hO_cl (fun y v hv => by
        rw [comoduleMap_toAutHom]; exact hO_inv _ v hv)
      obtain ⟨c, g, hc, rfl⟩ := huO
      have hJ_le_conjH : Ideal.comap (conjAlgEquiv g).toRingHom I_H ≤ J := by
        intro a ha
        have hnil : IsNilpotent (Ideal.Quotient.mk J a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
          let y : WithConv ((A ⧸ J) →ₐ[k] k) := WithConv.toConv φ
          let x : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J) y
          obtain ⟨d, hd_ne, hd⟩ := hufix y
          rw [comoduleMap_toAutHom] at hd
          change ρF.toAutHom x (c • ρF.toAutHom g v₀) = d • c • ρF.toAutHom g v₀ at hd
          have hgx : g⁻¹ * x * g ∈ stabLineSubgroup ρF v₀ := by
            refine ⟨d, hd_ne, ?_⟩
            have h1 : ρF.toAutHom x (ρF.toAutHom g v₀) = d • ρF.toAutHom g v₀ := by
              have h2 : c • ρF.toAutHom x (ρF.toAutHom g v₀) = c • (d • ρF.toAutHom g v₀) := by
                rw [← map_smul, hd, smul_comm]
              exact smul_right_injective _ hc h2
            calc ρF.toAutHom (g⁻¹ * x * g) v₀
                = ρF.toAutHom g⁻¹ (ρF.toAutHom x (ρF.toAutHom g v₀)) := by rw [map_mul, map_mul]; rfl
              _ = ρF.toAutHom g⁻¹ (d • ρF.toAutHom g v₀) := by rw [h1]
              _ = d • ρF.toAutHom (g⁻¹ * g) v₀ := by rw [map_smul, map_mul]; rfl
              _ = d • v₀ := by rw [inv_mul_cancel, map_one]; rfl
          have hkill := (killsIdeal_stabLineHopfIdeal_iff ρF hv₀_ne (g⁻¹ * x * g)).mpr hgx
          have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv_symm x g) (conjAlgEquiv g a)
          change x.ofConv ((conjAlgEquiv g).symm (conjAlgEquiv g a)) =
            (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) at hcomp
          rw [AlgEquiv.symm_apply_apply] at hcomp
          change x.ofConv a = 0
          rw [hcomp]; exact hkill _ ha
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      let I_Hg : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom I_H
      have hdim_IHg : algDim (A ⧸ I_Hg) = algDim (A ⧸ I_H) := by
        let eH := Ideal.quotientEquiv I_Hg I_H (conjAlgEquiv g).toRingEquiv
          (Ideal.map_comap_of_surjective _ (conjAlgEquiv g).surjective I_H).symm
        exact algDim_eq_of_ringEquiv eH
      let q₁ : (A ⧸ I_Hg) →ₐ[k] (A ⧸ J) := Ideal.Quotient.factorₐ k hJ_le_conjH
      let eQ1 := Ideal.quotientKerAlgEquivOfSurjective (f := q₁) (Ideal.Quotient.factor_surjective hJ_le_conjH)
      have _ : Algebra.FiniteType k (A ⧸ I_Hg) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Hg) Ideal.Quotient.mk_surjective
      have _ : Nontrivial (A ⧸ I_Hg) := Ideal.Quotient.nontrivial_iff.mpr fun htop => by
        have h1 : (1 : A) ∈ I_Hg := htop ▸ Submodule.mem_top
        have h1' : (1 : A) ∈ I_H := by simpa [I_Hg] using h1
        have h0 := h1' 1 (stabLineSubgroup _ _).one_mem
        rw [map_one] at h0; exact one_ne_zero h0
      have hker1_ne : RingHom.ker q₁.toRingHom ≠ ⊤ := fun htop =>
        one_ne_zero (α := A ⧸ J) (by
          have h1 : (1 : A ⧸ I_Hg) ∈ RingHom.ker q₁.toRingHom := htop ▸ Submodule.mem_top
          simp only [RingHom.mem_ker, map_one] at h1; exact h1)
      have hdim_J_le : algDim (A ⧸ J) ≤ algDim (A ⧸ I_H) := by
        rw [← hdim_IHg, ← algDim_eq_of_ringEquiv eQ1.toRingEquiv]
        exact algDim_quotient_le (k := k) _ hker1_ne
      let q₂ : (A ⧸ J) →ₐ[k] (A ⧸ I_B₀) := Ideal.Quotient.factorₐ k hJ_le
      let eQ2 := Ideal.quotientKerAlgEquivOfSurjective (f := q₂) (Ideal.Quotient.factor_surjective hJ_le)
      have hker2_ne : RingHom.ker q₂.toRingHom ≠ ⊤ := fun htop =>
        one_ne_zero (α := A ⧸ I_B₀) (by
          have h1 : (1 : A ⧸ J) ∈ RingHom.ker q₂.toRingHom := htop ▸ Submodule.mem_top
          simp only [RingHom.mem_ker, map_one] at h1; exact h1)
      have hdim_B0_le : algDim (A ⧸ I_B₀) ≤ algDim (A ⧸ J) := by
        rw [← algDim_eq_of_ringEquiv eQ2.toRingEquiv]
        exact algDim_quotient_le (k := k) _ hker2_ne
      have hdim_eq : algDim (A ⧸ J) = algDim (A ⧸ I_B₀) := by omega
      have hker2_bot : RingHom.ker q₂.toRingHom = ⊥ :=
        eq_bot_of_algDim_quotient_eq (k := k) (I := RingHom.ker q₂.toRingHom) hker2_ne
          (by
            change algDim ((A ⧸ J) ⧸ RingHom.ker (q₂ : (A ⧸ J) →+* (A ⧸ I_B₀))) = algDim (A ⧸ J)
            rw [algDim_eq_of_ringEquiv eQ2.toRingEquiv, hdim_eq])
      apply le_antisymm hJ_le
      intro a ha
      have hmem : Ideal.Quotient.mk J a ∈ RingHom.ker q₂.toRingHom := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      rw [hker2_bot, Ideal.mem_bot] at hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
    obtain ⟨g₀, hg₀⟩ := borelIdeals_conjugate (k := k) (A := A) hIB0_borel ⟨hB_hopf, hB_dom, hB_solv, hB_min⟩
    let v₀' := ρF.toAutHom g₀ v₀
    have hv₀'_ne : v₀' ≠ 0 := fun h => hZ_cl.ne_zero v₀ hv₀_Z
      ((ρF.toAutHom g₀).injective (h.trans (map_zero _).symm))
    have hmF_pos : 0 < Fintype.card (FlagIdx n) := by
      have hne : Nonempty (FlagIdx n) := ⟨fun d =>
        ⟨Finset.univ.filter (fun j : Fin n => j.1 < d.1 + 1), by
          have hd_lt : d.1 + 1 ≤ n := by omega
          let emb : Fin (d.1 + 1) ↪ Fin n :=
            ⟨fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hd_lt⟩,
             fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hEq : Finset.univ.filter (fun j : Fin n => j.1 < d.1 + 1) = Finset.univ.map emb := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
            exact ⟨fun h => ⟨⟨j.1, h⟩, rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; exact x.2⟩
          rw [hEq, Finset.card_map, Finset.card_fin]⟩⟩
      exact Fintype.card_pos
    have hO_eq : { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀' } =
        { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀ } := by
      ext u; constructor
      · rintro ⟨c, g, hc, rfl⟩
        exact ⟨c, g * g₀, hc, by rw [map_mul]; rfl⟩
      · rintro ⟨c, g, hc, rfl⟩
        refine ⟨c, g * g₀⁻¹, hc, ?_⟩
        dsimp only [v₀']
        have hcomp : ρF.toAutHom (g * g₀⁻¹) (ρF.toAutHom g₀ v₀) = ρF.toAutHom ((g * g₀⁻¹) * g₀) v₀ := by
          change (ρF.toAutHom (g * g₀⁻¹) * ρF.toAutHom g₀) v₀ = _; rw [← map_mul]
        rw [hcomp, show g * g₀⁻¹ * g₀ = g by group]
    have hstab_conj : ∀ x : WithConv (A →ₐ[k] k),
        x ∈ stabLineSubgroup ρF v₀' ↔ g₀⁻¹ * x * g₀ ∈ stabLineSubgroup ρF v₀ := fun x => by
      constructor
      · rintro ⟨c, hc_ne, hc⟩
        refine ⟨c, hc_ne, ?_⟩
        calc ρF.toAutHom (g₀⁻¹ * x * g₀) v₀
            = ρF.toAutHom g₀⁻¹ (ρF.toAutHom x v₀') := by rw [map_mul, map_mul]; rfl
          _ = ρF.toAutHom g₀⁻¹ (c • v₀') := by rw [hc]
          _ = c • ρF.toAutHom (g₀⁻¹ * g₀) v₀ := by rw [map_smul, map_mul]; rfl
          _ = c • v₀ := by rw [inv_mul_cancel, map_one]; rfl
      · rintro ⟨c, hc_ne, hc⟩
        refine ⟨c, hc_ne, ?_⟩
        calc ρF.toAutHom x v₀'
            = ρF.toAutHom g₀ (ρF.toAutHom (g₀⁻¹ * x * g₀) v₀) := by
                dsimp only [v₀']
                have h1 : ρF.toAutHom g₀ (ρF.toAutHom (g₀⁻¹ * x * g₀) v₀) =
                    ρF.toAutHom (g₀ * (g₀⁻¹ * x * g₀)) v₀ := by
                  change (ρF.toAutHom g₀ * ρF.toAutHom (g₀⁻¹ * x * g₀)) v₀ = _; rw [← map_mul]
                have h2 : ρF.toAutHom x (ρF.toAutHom g₀ v₀) = ρF.toAutHom (x * g₀) v₀ := by
                  change (ρF.toAutHom x * ρF.toAutHom g₀) v₀ = _; rw [← map_mul]
                rw [h1, h2, show g₀ * (g₀⁻¹ * x * g₀) = x * g₀ by group]
          _ = ρF.toAutHom g₀ (c • v₀) := by rw [hc]
          _ = c • v₀' := by rw [map_smul]
    have hI_H'_eq : stabLineHopfIdeal A ρF v₀' = Ideal.comap (conjAlgEquiv g₀).toRingHom I_H := by
      ext a
      change (∀ x ∈ stabLineSubgroup ρF v₀', x.ofConv a = 0) ↔
        ∀ y ∈ stabLineSubgroup ρF v₀, y.ofConv (conjAlgEquiv g₀ a) = 0
      constructor
      · intro ha y hy
        have hx : g₀ * y * g₀⁻¹ ∈ stabLineSubgroup ρF v₀' := by
          rw [hstab_conj]; simpa [mul_assoc] using hy
        have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv y g₀) a
        change y.ofConv (conjAlgEquiv g₀ a) = (g₀ * y * g₀⁻¹).ofConv a at hcomp
        rw [hcomp]; exact ha _ hx
      · intro ha x hx
        have hy : g₀⁻¹ * x * g₀ ∈ stabLineSubgroup ρF v₀ := (hstab_conj x).mp hx
        have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv_symm x g₀) (conjAlgEquiv g₀ a)
        change x.ofConv ((conjAlgEquiv g₀).symm (conjAlgEquiv g₀ a)) =
          (g₀⁻¹ * x * g₀).ofConv (conjAlgEquiv g₀ a) at hcomp
        rw [AlgEquiv.symm_apply_apply] at hcomp
        rw [hcomp]; exact ha _ hy
    refine ⟨Fintype.card (FlagIdx n), hmF_pos, ρF, v₀', hv₀'_ne, hO_eq ▸ hO_cl, ?_, ?_⟩
    · intro g hg
      rw [hstab_conj]
      have hg0 : KillsIdeal k A I_B₀ (g₀⁻¹ * g * g₀) := by
        obtain ⟨_, _, _, hkills, _, _⟩ := conj_hopfIdeal_properties g₀ I_B₀
        exact (hkills g).mp (hg₀ ▸ hg)
      exact (killsIdeal_stabLineHopfIdeal_iff ρF hv₀_ne _).mp (fun a ha => hg0 a (hIH_le_IB0 ha))
    · rw [hI_H'_eq, ← hg₀]
      obtain ⟨_, _, hdim_B, _, _, _⟩ := conj_hopfIdeal_properties g₀ I_B₀
      rw [hdim_B, hIB0_dim]
      let eH := Ideal.quotientEquiv (Ideal.comap (conjAlgEquiv g₀).toRingHom I_H) I_H
        (conjAlgEquiv g₀).toRingEquiv
        (Ideal.map_comap_of_surjective _ (conjAlgEquiv g₀).surjective I_H).symm
      exact algDim_eq_of_ringEquiv eH
  · -- Degenerate case `n < 2`: `G` is commutative (hence solvable), so `I_B = ⊥`.
    have hG_solv : Group.IsSolvable (WithConv (A →ₐ[k] k)) := by
      refine Group.isSolvable_of_comm fun g₁ g₂ => ?_
      apply hfaith; ext v i
      have hn1 : n ≤ 1 := by omega
      have hcomm : ∀ (f₁ f₂ : (Fin n → k) ≃ₗ[k] (Fin n → k)), (f₁ * f₂) v i = (f₂ * f₁) v i := by
        intro f₁ f₂
        have hlin : ∀ (f : (Fin n → k) ≃ₗ[k] (Fin n → k)) (u : Fin n → k),
            f u i = f (Pi.single i 1) i * u i := fun f u => by
          have hu : u = u i • Pi.single i 1 := by
            ext j
            have hij : j = i := Fin.ext (by omega)
            subst hij; simp
          conv_lhs => rw [hu, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        change f₁ (f₂ v) i = f₂ (f₁ v) i
        rw [hlin f₁ (f₂ v), hlin f₂ v, hlin f₂ (f₁ v), hlin f₁ v]; ring
      rw [map_mul, map_mul]; exact hcomm (ρ.toAutHom g₁) (ρ.toAutHom g₂)
    have hbot_hopf : (⊥ : Ideal A).IsHopfIdeal k := by
      have : RingHom.ker (BialgHom.id k A).toAlgHom.toRingHom = ⊥ := by ext a; simp
      exact this ▸ isHopfIdeal_ker_bialgHom (BialgHom.id k A)
    have hbot_dom : IsDomain (A ⧸ (⊥ : Ideal A)) :=
      Function.Injective.isDomain (RingEquiv.quotientBot A).toRingHom (RingEquiv.quotientBot A).injective
    have hbot_solv : Group.IsSolvable (WithConv ((A ⧸ (⊥ : Ideal A)) →ₐ[k] k)) := by
      let eBotAlg : (A ⧸ (⊥ : Ideal A)) ≃ₐ[k] A :=
        AlgEquiv.ofCommutes (RingEquiv.quotientBot A) (fun _ => rfl)
      let eB : (A ⧸ (⊥ : Ideal A)) ≃ₐc[k] A :=
        { __ := eBotAlg
          map_smul' := map_smul eBotAlg
          counit_comp := by
            apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            change Coalgebra.counit (R := k) a = Coalgebra.counit (R := k) (Ideal.Quotient.mk ⊥ a)
            rw [Bialgebra.Quotient.counit_mk]
          map_comp_comul := by
            apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            simp only [LinearMap.comp_apply]
            change TensorProduct.map eBotAlg.toLinearMap eBotAlg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk ⊥ a)) = Coalgebra.comul (R := k) a
            rw [Bialgebra.Quotient.comul_mk]
            have hc : TensorProduct.map eBotAlg.toLinearMap eBotAlg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k (⊥ : Ideal A)).toLinearMap
                  (Ideal.Quotient.mkₐ k (⊥ : Ideal A)).toLinearMap = LinearMap.id := by
              apply TensorProduct.ext'; intro x y; rfl
            exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
      exact Group.isSolvable_of_surjective (f := kPointsPullHom (k := k) eB.toBialgHom) fun y =>
        ⟨kPointsPullHom (k := k) eB.symm.toBialgHom y, by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          change y.ofConv (eB.symm (eB z)) = y.ofConv z; rw [eB.symm_apply_apply]⟩
    have hIB_bot : I_B = ⊥ := (hB_min ⊥ hbot_solv bot_le).symm
    let ρ1 : Comodule k A (Fin 1 → k) :=
      comoduleOfMatrix (1 : Matrix (Fin 1) (Fin 1) A)
        (fun i j => by
          fin_cases i; fin_cases j
          change Coalgebra.counit (R := k) (1 : A) = 1
          exact Bialgebra.counit_one)
        (fun i j => by
          fin_cases i; fin_cases j
          change Coalgebra.comul (R := k) (1 : A) = ∑ l : Fin 1, (1 : Matrix (Fin 1) (Fin 1) A) 0 l ⊗ₜ[k]
            (1 : Matrix (Fin 1) (Fin 1) A) l 0
          rw [Fin.sum_univ_one]
          simp only [Matrix.one_apply_eq]
          exact Bialgebra.comul_one)
    let v1 : Fin 1 → k := fun _ => 1
    have hv1_ne : v1 ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hact1 : ∀ g : WithConv (A →ₐ[k] k), ρ1.toAutHom g v1 = v1 := fun g => by
      ext i; fin_cases i
      rw [comoduleOfMatrix_toAutHom_apply, Fin.sum_univ_one]
      change g.ofConv ((1 : Matrix (Fin 1) (Fin 1) A) 0 0) * 1 = 1
      simp
    have hstab_bot : stabLineHopfIdeal A ρ1 v1 = ⊥ := by
      rw [eq_bot_iff]; intro a ha
      have hnil : IsNilpotent a := isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ =>
        ha (WithConv.toConv φ) ⟨1, one_ne_zero, by rw [hact1, one_smul]⟩
      exact hnil.eq_zero
    refine ⟨1, Nat.one_pos, ρ1, v1, hv1_ne, ?_, fun g _ => ⟨1, one_ne_zero, by rw [hact1, one_smul]⟩,
      by rw [hstab_bot, hIB_bot]⟩
    refine ⟨⟨v1, 1, 1, one_ne_zero, by rw [hact1, one_smul]⟩, ?_, ?_, ⟨∅, ?_⟩⟩
    · rintro _ ⟨c, g, hc, rfl⟩ h0
      rw [hact1] at h0
      exact hc (by simpa [v1] using congrFun h0 0)
    · rintro d hd _ ⟨c, g, hc, rfl⟩
      exact ⟨d * c, g, mul_ne_zero hd hc, by rw [smul_smul]⟩
    · intro u hu
      simp only [Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, iff_true]
      exact ⟨u 0, 1, fun h0 => hu (funext fun i => by fin_cases i; exact h0),
        by ext i; fin_cases i; rw [hact1]; simp [v1]⟩

/-- **Exact Projective Quotient `G/B` in Tensor Representation**: given a Borel `I_B` of `G = Spec A`
and ANY representation `(m₁, ρ₁, w₀)` (`0 < m₁`, `w₀ ≠ 0`) whose line stabilizer is EXACTLY `B(k)`,
there exists `(mF, ρF, v₀)` (`0 < mF`, `v₀ ≠ 0`) such that the tensor product representation
`ρ_X := tensorComoduleFin ρF ρ₁` on `u₀ := tensorVecFin v₀ w₀` has:
1. EXACT line stabilizer `B(k)`, AND
2. Zariski-closed projective orbit cone `O_u = G · [u₀]` (`IsProjectiveClosed O_u`)! -/
theorem exists_closed_orbit_tensor_with_borel {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) (hB : IsBorelIdeal k A I_B)
    {m₁ : ℕ} (ρ₁ : Comodule k A (Fin m₁ → k))
    (w₀ : Fin m₁ → k) (hw₀ : w₀ ≠ 0)
    (hstab₁ : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ₁ w₀) :
    ∃ (mF : ℕ) (_ : 0 < mF) (ρF : Comodule k A (Fin mF → k)) (v₀ : Fin mF → k),
      v₀ ≠ 0 ∧
      (∀ g : WithConv (A →ₐ[k] k),
        KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup (tensorComoduleFin ρF ρ₁) (tensorVecFin v₀ w₀)) ∧
      IsProjectiveClosed { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)),
        c ≠ 0 ∧ u = c • (tensorComoduleFin ρF ρ₁).toAutHom g (tensorVecFin v₀ w₀) } := by
  classical
  obtain ⟨mF, hmF, ρF, v₀, hv₀_ne, hOF_cl, hB_le_stabF, hdim_F⟩ :=
    exists_borel_closed_orbit_rep I_B hB
  let O_F : Set (Fin mF → k) :=
    { v | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ v = c • ρF.toAutHom g v₀ }
  let ρ_X := tensorComoduleFin ρF ρ₁
  let u₀ := tensorVecFin v₀ w₀
  have hstab_u₀ : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ_X u₀ := fun g => by
    rw [stabLineSubgroup_tensorVecFin ρF ρ₁ hv₀_ne hw₀, Subgroup.mem_inf]
    exact ⟨fun hg => ⟨hB_le_stabF g hg, (hstab₁ g).mp hg⟩, fun ⟨_, h2⟩ => (hstab₁ g).mpr h2⟩
  -- Define the `G(k)`-invariant projective Zariski-closed cone `Z := { v ⊗ w | v ∈ O_F, w ≠ 0 }`!
  let Z : Set (Fin (mF * m₁) → k) :=
    { u | ∃ (v : Fin mF → k) (w : Fin m₁ → k), v ∈ O_F ∧ w ≠ 0 ∧ u = tensorVecFin v w }
  have hZ_cl : IsProjectiveClosed Z := by
    obtain ⟨F_hom, hF_deg, hF_eq⟩ := isProjectiveClosed_exists_homogeneous hOF_cl
    let segrePolys : Set (MvPolynomial (Fin (mF * m₁)) k) :=
      { p | ∃ (i₁ i₂ : Fin mF) (j₁ j₂ : Fin m₁),
        p = MvPolynomial.X (finProdFinEquiv (i₁, j₁)) * MvPolynomial.X (finProdFinEquiv (i₂, j₂)) -
            MvPolynomial.X (finProdFinEquiv (i₁, j₂)) * MvPolynomial.X (finProdFinEquiv (i₂, j₁)) }
    let slicePolys : Set (MvPolynomial (Fin (mF * m₁)) k) :=
      { p | ∃ f ∈ F_hom, ∃ j₀ : Fin m₁,
        p = MvPolynomial.aeval (fun i : Fin mF =>
          MvPolynomial.X (R := k) (finProdFinEquiv (i, j₀))) f }
    refine ⟨⟨u₀, v₀, w₀, ⟨1, 1, one_ne_zero, by simp⟩, hw₀, rfl⟩, ?_, ?_,
      ⟨segrePolys ∪ slicePolys, ?_⟩⟩
    · rintro _ ⟨v, w, hvO, hw, rfl⟩
      exact tensorVecFin_ne_zero (hOF_cl.ne_zero v hvO) hw
    · rintro c hc _ ⟨v, w, hvO, hw, rfl⟩
      refine ⟨c • v, w, hOF_cl.smul_mem c hc v hvO, hw, ?_⟩
      ext p; simp [tensorVecFin, mul_assoc]
    · intro u hu_ne
      constructor
      · rintro ⟨v, w, hvO, hw, rfl⟩ p (hp | hp)
        · rcases hp with ⟨i₁, i₂, j₁, j₂, rfl⟩
          simp [tensorVecFin]; ring
        · rcases hp with ⟨f, hf, j₀, rfl⟩
          have hev : MvPolynomial.eval (tensorVecFin v w)
              (MvPolynomial.aeval (fun i : Fin mF =>
                MvPolynomial.X (R := k) (finProdFinEquiv (i, j₀))) f) =
              MvPolynomial.eval (w j₀ • v) f := by
            change (MvPolynomial.aeval (tensorVecFin v w))
              ((MvPolynomial.aeval (fun i : Fin mF =>
                MvPolynomial.X (R := k) (finProdFinEquiv (i, j₀)))) f) =
              MvPolynomial.aeval (w j₀ • v) f
            rw [algHom_comp_aeval]
            congr 1; ext i; simp [tensorVecFin, mul_comm]
          rw [hev]
          by_cases hwj : w j₀ = 0
          · rw [hwj, zero_smul]
            obtain ⟨d, hd, hdeg⟩ := hF_deg f hf
            rw [MvPolynomial.eval_eq']
            refine Finset.sum_eq_zero fun mon hmon => ?_
            have hdeg_m : ∑ i : Fin mF, mon i = d := by
              rw [← weight_one_eq_sum]; exact hdeg (MvPolynomial.mem_support_iff.mp hmon)
            obtain ⟨i, hi⟩ : ∃ i : Fin mF, mon i ≠ 0 := by
              by_contra hall; push Not at hall
              have : ∑ i : Fin mF, mon i = 0 := Finset.sum_eq_zero fun j _ => hall j
              omega
            have hprod0 : (∏ j : Fin mF, (0 : Fin mF → k) j ^ mon j) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
            rw [hprod0, mul_zero]
          · exact (hF_eq _ (hOF_cl.ne_zero _ (hOF_cl.smul_mem _ hwj v hvO))).mp
              (hOF_cl.smul_mem _ hwj v hvO) f hf
      · intro hall
        obtain ⟨p₀, hp₀⟩ : ∃ p₀, u p₀ ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
        set i₀ := (finProdFinEquiv.symm p₀).1
        set j₀ := (finProdFinEquiv.symm p₀).2
        have hu0_ne : u (finProdFinEquiv (i₀, j₀)) ≠ 0 := by
          have : finProdFinEquiv (i₀, j₀) = p₀ := finProdFinEquiv.apply_symm_apply p₀
          rwa [this]
        let v : Fin mF → k := fun i => u (finProdFinEquiv (i, j₀))
        let w : Fin m₁ → k := fun j => (u (finProdFinEquiv (i₀, j₀)))⁻¹ * u (finProdFinEquiv (i₀, j))
        have hv_ne : v ≠ 0 := fun h => hu0_ne (congrFun h i₀)
        have hw_ne : w ≠ 0 := fun h => by
          have := congrFun h j₀
          simp [w, inv_mul_cancel₀ hu0_ne] at this
        have hu_eq : u = tensorVecFin v w := by
          ext p
          set i := (finProdFinEquiv.symm p).1
          set j := (finProdFinEquiv.symm p).2
          have hseg := hall _ (Or.inl ⟨i, i₀, j, j₀, rfl⟩)
          simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero] at hseg
          have hp_eq : finProdFinEquiv (i, j) = p := finProdFinEquiv.apply_symm_apply p
          rw [hp_eq] at hseg
          change u p = u (finProdFinEquiv (i, j₀)) * ((u (finProdFinEquiv (i₀, j₀)))⁻¹ * u (finProdFinEquiv (i₀, j)))
          calc u p = (u p * u (finProdFinEquiv (i₀, j₀))) * (u (finProdFinEquiv (i₀, j₀)))⁻¹ := by
                rw [mul_inv_cancel_right₀ hu0_ne]
            _ = (u (finProdFinEquiv (i, j₀)) * u (finProdFinEquiv (i₀, j))) * (u (finProdFinEquiv (i₀, j₀)))⁻¹ := by
                rw [hseg]
            _ = u (finProdFinEquiv (i, j₀)) * ((u (finProdFinEquiv (i₀, j₀)))⁻¹ * u (finProdFinEquiv (i₀, j))) := by
                ring
        have hv_OF : v ∈ O_F := by
          rw [hF_eq v hv_ne]
          intro f hf
          have hsl := hall _ (Or.inr ⟨f, hf, j₀, rfl⟩)
          have hev : MvPolynomial.eval u
              (MvPolynomial.aeval (fun i : Fin mF =>
                MvPolynomial.X (R := k) (finProdFinEquiv (i, j₀))) f) =
              MvPolynomial.eval v f := by
            change (MvPolynomial.aeval u)
              ((MvPolynomial.aeval (fun i : Fin mF =>
                MvPolynomial.X (R := k) (finProdFinEquiv (i, j₀)))) f) = MvPolynomial.aeval v f
            rw [algHom_comp_aeval]
            congr 1; ext i; simp [v]
          rwa [hev] at hsl
        exact ⟨v, w, hv_OF, hw_ne, hu_eq⟩
  have hZ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (u : Fin (mF * m₁) → k),
      u ∈ Z → ρ_X.toAutHom g u ∈ Z := by
    rintro g _ ⟨v, w, ⟨c, h, hc, rfl⟩, hw, rfl⟩
    refine ⟨ρF.toAutHom g (c • ρF.toAutHom h v₀), ρ₁.toAutHom g w, ?_, ?_,
      tensorComoduleFin_toAutHom ρF ρ₁ g _ w⟩
    · exact ⟨c, g * h, hc, by rw [map_smul, map_mul]; rfl⟩
    · exact fun h0 => hw ((ρ₁.toAutHom g).injective (h0.trans (map_zero _).symm))
  -- Check that `u₀ ∈ Z` MAXIMIZES stabilizer dimension among ALL `u ∈ Z`!
  have hI_u0_eq : stabLineHopfIdeal A ρ_X u₀ = I_B := by
    obtain ⟨hB_hopf, hB_dom, _, _⟩ := hB
    ext a
    change (∀ g ∈ stabLineSubgroup ρ_X u₀, g.ofConv a = 0) ↔ a ∈ I_B
    constructor
    · intro ha
      have hnil : IsNilpotent (Ideal.Quotient.mk I_B a) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
        let g := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) (WithConv.toConv φ)
        have hg : KillsIdeal k A I_B g := fun x hx => by
          change φ (Ideal.Quotient.mk I_B x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        exact ha g ((hstab_u₀ g).mp hg)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    · intro ha g hg
      exact (hstab_u₀ g).mpr hg a ha
  have hu₀_max : ∀ u ∈ Z,
      algDim (A ⧸ stabLineHopfIdeal A ρ_X u) ≤ algDim (A ⧸ stabLineHopfIdeal A ρ_X u₀) := by
    rintro u ⟨v, w, ⟨c, h, hc, rfl⟩, hw, rfl⟩
    rw [hI_u0_eq, ← hdim_F]
    have hv_ne : c • ρF.toAutHom h v₀ ≠ 0 := hOF_cl.ne_zero _ ⟨c, h, hc, rfl⟩
    have hsub_ideal : stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀) ≤
        stabLineHopfIdeal A ρ_X (tensorVecFin (c • ρF.toAutHom h v₀) w) := fun a ha g hg => by
      rw [stabLineSubgroup_tensorVecFin ρF ρ₁ hv_ne hw, Subgroup.mem_inf] at hg
      exact ha g hg.1
    have hdim_le : algDim (A ⧸ stabLineHopfIdeal A ρ_X (tensorVecFin (c • ρF.toAutHom h v₀) w)) ≤
        algDim (A ⧸ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀)) := by
      let q := Ideal.Quotient.factorₐ k hsub_ideal
      let eQ := Ideal.quotientKerAlgEquivOfSurjective (f := q) (Ideal.Quotient.factor_surjective hsub_ideal)
      have _ : Algebra.FiniteType k (A ⧸ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀)) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
      have hnt_F : Nontrivial (A ⧸ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀)) :=
        Ideal.Quotient.nontrivial_iff.mpr fun htop => by
          have h1 : (1 : A) ∈ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀) := htop ▸ Submodule.mem_top
          have h0 := h1 1 (stabLineSubgroup _ _).one_mem
          rw [map_one] at h0; exact one_ne_zero h0
      have hne_top : RingHom.ker q.toRingHom ≠ ⊤ := fun htop => by
        have h1 : (1 : A ⧸ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀)) ∈ RingHom.ker q.toRingHom :=
          htop ▸ Submodule.mem_top
        have h1' : (1 : A) ∈ stabLineHopfIdeal A ρ_X (tensorVecFin (c • ρF.toAutHom h v₀) w) :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [q] using h1)
        have h0 := h1' 1 (stabLineSubgroup _ _).one_mem
        rw [map_one] at h0; exact one_ne_zero h0
      rw [← algDim_eq_of_ringEquiv eQ.toRingEquiv]
      exact algDim_quotient_le (k := k) _ hne_top
    have hstab_eq : stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀) =
        Ideal.comap (conjAlgEquiv h).toRingHom (stabLineHopfIdeal A ρF v₀) := by
      have hpt : ∀ x : WithConv (A →ₐ[k] k),
          x ∈ stabLineSubgroup ρF (c • ρF.toAutHom h v₀) ↔
            h⁻¹ * x * h ∈ stabLineSubgroup ρF v₀ := fun x => by
        constructor
        · rintro ⟨d, hd_ne, hd⟩
          refine ⟨d, hd_ne, ?_⟩
          have h1 : ρF.toAutHom x (ρF.toAutHom h v₀) = d • ρF.toAutHom h v₀ := by
            apply smul_right_injective _ hc
            dsimp only
            have h2 : ρF.toAutHom x (c • ρF.toAutHom h v₀) = c • ρF.toAutHom x (ρF.toAutHom h v₀) :=
              map_smul _ c _
            rw [← h2, hd, smul_comm]
          calc ρF.toAutHom (h⁻¹ * x * h) v₀
              = ρF.toAutHom h⁻¹ (ρF.toAutHom x (ρF.toAutHom h v₀)) := by rw [map_mul, map_mul]; rfl
            _ = ρF.toAutHom h⁻¹ (d • ρF.toAutHom h v₀) := by rw [h1]
            _ = d • ρF.toAutHom (h⁻¹ * h) v₀ := by rw [map_smul, map_mul]; rfl
            _ = d • v₀ := by rw [inv_mul_cancel, map_one]; rfl
        · rintro ⟨d, hd_ne, hd⟩
          refine ⟨d, hd_ne, ?_⟩
          rw [map_smul]
          have h1 : ρF.toAutHom x (ρF.toAutHom h v₀) = d • ρF.toAutHom h v₀ := by
            calc ρF.toAutHom x (ρF.toAutHom h v₀)
                = ρF.toAutHom h (ρF.toAutHom (h⁻¹ * x * h) v₀) := by
                    have hc1 : ρF.toAutHom h (ρF.toAutHom (h⁻¹ * x * h) v₀) =
                        ρF.toAutHom (h * (h⁻¹ * x * h)) v₀ := by
                      change (ρF.toAutHom h * ρF.toAutHom (h⁻¹ * x * h)) v₀ = _; rw [← map_mul]
                    have hc2 : ρF.toAutHom x (ρF.toAutHom h v₀) = ρF.toAutHom (x * h) v₀ := by
                      change (ρF.toAutHom x * ρF.toAutHom h) v₀ = _; rw [← map_mul]
                    rw [hc1, hc2, show h * (h⁻¹ * x * h) = x * h by group]
              _ = ρF.toAutHom h (d • v₀) := by rw [hd]
              _ = d • ρF.toAutHom h v₀ := by rw [map_smul]
          rw [h1, smul_comm]
      ext a
      change (∀ x ∈ stabLineSubgroup ρF (c • ρF.toAutHom h v₀), x.ofConv a = 0) ↔
        ∀ y ∈ stabLineSubgroup ρF v₀, y.ofConv (conjAlgEquiv h a) = 0
      constructor
      · intro ha y hy
        have hx : h * y * h⁻¹ ∈ stabLineSubgroup ρF (c • ρF.toAutHom h v₀) := by
          rw [hpt]; simpa [mul_assoc] using hy
        have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv y h) a
        change y.ofConv (conjAlgEquiv h a) = (h * y * h⁻¹).ofConv a at hcomp
        rw [hcomp]; exact ha _ hx
      · intro ha x hx
        have hy := (hpt x).mp hx
        have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv_symm x h) (conjAlgEquiv h a)
        change x.ofConv ((conjAlgEquiv h).symm (conjAlgEquiv h a)) =
          (h⁻¹ * x * h).ofConv (conjAlgEquiv h a) at hcomp
        rw [AlgEquiv.symm_apply_apply] at hcomp
        rw [hcomp]; exact ha _ hy
    have hdim_conj : algDim (A ⧸ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀)) =
        algDim (A ⧸ stabLineHopfIdeal A ρF v₀) := by
      rw [hstab_eq]
      let eH := Ideal.quotientEquiv (Ideal.comap (conjAlgEquiv h).toRingHom (stabLineHopfIdeal A ρF v₀))
        (stabLineHopfIdeal A ρF v₀) (conjAlgEquiv h).toRingEquiv
        (Ideal.map_comap_of_surjective _ (conjAlgEquiv h).surjective (stabLineHopfIdeal A ρF v₀)).symm
      exact algDim_eq_of_ringEquiv eH
    omega
  have hu₀_Z : u₀ ∈ Z := ⟨v₀, w₀, ⟨1, 1, one_ne_zero, by simp⟩, hw₀, rfl⟩
  obtain ⟨hO_u_cl, _, _⟩ := orbit_isProjectiveClosed_of_max_stabLine ρ_X hZ_cl hZ_inv hu₀_Z hu₀_max
  exact ⟨mF, hmF, ρF, v₀, hv₀_ne, hstab_u₀, hO_u_cl⟩

omit [IsAlgClosed k] in
/-- For any homogeneous polynomial `p` of degree `d` over `k` and any vector `v : Fin (N + 1) → A`,
`projVecGradedHom v p = C (MvPolynomial.aeval v p) * (X 0) ^ d`. -/
lemma projVecGradedHom_of_isHomogeneous {N d : ℕ} {A : Type u} [CommRing A] [Algebra k A]
    (v : Fin (N + 1) → A) {p : MvPolynomial (Fin (N + 1)) k} (hp : p.IsHomogeneous d) :
    projVecGradedHom (k := k) v p =
      MvPolynomial.C (MvPolynomial.aeval v p) * (MvPolynomial.X (0 : Fin 1)) ^ d := by
  rw [projVecGradedHom_apply, MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun mon hmon => ?_
  have hdeg : ∑ i : Fin (N + 1), mon i = d := by
    rw [← weight_one_eq_sum]; exact hp (MvPolynomial.mem_support_iff.mp hmon)
  have hprod : (∏ i : Fin (N + 1), (MvPolynomial.C (v i) * MvPolynomial.X (0 : Fin 1)) ^ mon i) =
      MvPolynomial.C (∏ i : Fin (N + 1), v i ^ mon i) * (MvPolynomial.X (0 : Fin 1)) ^ d := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    congr 1
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => (map_pow MvPolynomial.C (v i) (mon i)).symm
  rw [hprod, map_mul]
  have hC : algebraMap k (MvPolynomial (Fin 1) A) (p.coeff mon) =
      MvPolynomial.C (algebraMap k A (p.coeff mon)) := rfl
  rw [hC]; ring

/-- Over `k = k̄`, every closed point `y` of `ℙ^N_k = projSpace k N` is a `k`-rational point
`(projPoint k N v hv).base (IsLocalRing.closedPoint k)` for some nonzero `v : Fin (N + 1) → k`! -/
theorem projSpace_closedPoint_eq_projPoint {N : ℕ} (y : projSpace k N)
    (hy : IsClosed ({y} : Set (projSpace k N))) :
    ∃ (v : Fin (N + 1) → k) (hv : v ≠ 0),
      y = (projPoint k N v hv).base (IsLocalRing.closedPoint k) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  let R := MvPolynomial (Fin (N + 1)) k
  -- Step 1: Some coordinate `X i₀` lies outside `y.asHomogeneousIdeal` (since `𝒜₊ ≰ y`).
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (N + 1), (MvPolynomial.X i₀ : R) ∉ y.asHomogeneousIdeal.toIdeal := by
    by_contra hall
    push Not at hall
    apply y.not_irrelevant_le
    change (𝒜₊).toIdeal ≤ y.asHomogeneousIdeal.toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro d hd f hf
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun mon hmon => ?_
    have hdeg : ∑ i : Fin (N + 1), mon i = d := by
      rw [← weight_one_eq_sum]; exact hf (MvPolynomial.mem_support_iff.mp hmon)
    obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1), mon i ≠ 0 := by
      by_contra h0; push Not at h0
      have : ∑ i : Fin (N + 1), mon i = 0 := Finset.sum_eq_zero fun j _ => h0 j
      omega
    have hmon_eq : MvPolynomial.monomial mon (f.coeff mon) =
        MvPolynomial.monomial (mon - Finsupp.single i 1) (f.coeff mon) * MvPolynomial.X i := by
      have hmon_add : mon - Finsupp.single i 1 + Finsupp.single i 1 = mon := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hji]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hmon_add]
    rw [hmon_eq]
    exact y.asHomogeneousIdeal.toIdeal.mul_mem_left _ (hall i)
  -- Step 2: `Q := y.asHomogeneousIdeal ⊔ ⟨X i₀ - 1⟩` is a proper ideal of `R`.
  let Q : Ideal R := y.asHomogeneousIdeal.toIdeal ⊔ Ideal.span {MvPolynomial.X i₀ - 1}
  have hQ_ne_top : Q ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Q := htop ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨p, hp, q, hq, hpq⟩ := h1
    rw [Ideal.mem_span_singleton] at hq
    obtain ⟨r, rfl⟩ := hq
    let S := Localization.Away (MvPolynomial.X i₀ : R)
    let ψ : R →ₐ[k] S := MvPolynomial.aeval fun j : Fin (N + 1) =>
      algebraMap R S (MvPolynomial.X j) * IsLocalization.Away.invSelf (MvPolynomial.X i₀ : R)
    have hψ_hom : ∀ (d : ℕ) (g : R), g.IsHomogeneous d →
        ψ g = algebraMap R S g * (IsLocalization.Away.invSelf (MvPolynomial.X i₀ : R)) ^ d := by
      intro d g hg
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      conv_rhs => rw [g.as_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun mon hmon => ?_
      have hdeg : ∑ i : Fin (N + 1), mon i = d := by
        rw [← weight_one_eq_sum]; exact hg (MvPolynomial.mem_support_iff.mp hmon)
      have hprod : (∏ j : Fin (N + 1),
          (algebraMap R S (MvPolynomial.X j) * IsLocalization.Away.invSelf (MvPolynomial.X i₀ : R)) ^ mon j) =
          algebraMap R S (∏ j : Fin (N + 1), (MvPolynomial.X j : R) ^ mon j) *
            (IsLocalization.Away.invSelf (MvPolynomial.X i₀ : R)) ^ d := by
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
        congr 1
        rw [map_prod]
        exact Finset.prod_congr rfl fun j _ => (map_pow (algebraMap R S) _ _).symm
      rw [hprod]
      have hmon_C : MvPolynomial.monomial mon (g.coeff mon) =
          MvPolynomial.C (g.coeff mon) * ∏ j : Fin (N + 1), (MvPolynomial.X j : R) ^ mon j := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [hmon_C, map_mul]
      have hC : algebraMap k S (g.coeff mon) = algebraMap R S (MvPolynomial.C (g.coeff mon)) := rfl
      rw [hC]; ring
    have hψ_p : ψ p ∈ Ideal.map (algebraMap R S) y.asHomogeneousIdeal.toIdeal := by
      rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
      refine Ideal.sum_mem _ fun d _ => ?_
      rw [hψ_hom d _ (MvPolynomial.homogeneousComponent_isHomogeneous d p)]
      have hpd : MvPolynomial.homogeneousComponent d p ∈ y.asHomogeneousIdeal.toIdeal := by
        have h1 := y.asHomogeneousIdeal.is_homogeneous' d hp
        have h2 : (((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) p) d : R)) =
            MvPolynomial.homogeneousComponent d p :=
          MvPolynomial.weightedDecomposition.decompose'_apply k (1 : Fin (N + 1) → ℕ) p d
        rwa [h2] at h1
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hpd)
    have hψ_sub : ψ (MvPolynomial.X i₀ - 1) = 0 := by
      simp only [ψ, map_sub, map_one]
      rw [MvPolynomial.aeval_X, IsLocalization.Away.mul_invSelf (MvPolynomial.X i₀ : R), sub_self]
    have h1_mem : (1 : S) ∈ Ideal.map (algebraMap R S) y.asHomogeneousIdeal.toIdeal := by
      have h1' := congrArg ψ hpq
      rw [map_add, map_mul, hψ_sub, zero_mul, add_zero, map_one] at h1'
      rwa [← h1']
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (MvPolynomial.X i₀ : R)) S] at h1_mem
    obtain ⟨⟨⟨a, ha⟩, ⟨_, n, rfl⟩⟩, hEq⟩ := h1_mem
    rw [one_mul] at hEq
    have hpow : ∃ m : ℕ, (MvPolynomial.X i₀ : R) ^ m * (MvPolynomial.X i₀ : R) ^ n =
        (MvPolynomial.X i₀ : R) ^ m * a := by
      have := (IsLocalization.eq_iff_exists (Submonoid.powers (MvPolynomial.X i₀ : R)) S).mp hEq
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := this
      exact ⟨m, hm⟩
    obtain ⟨m, hm⟩ := hpow
    have hmem_pow : (MvPolynomial.X i₀ : R) ^ (m + n) ∈ y.asHomogeneousIdeal.toIdeal := by
      rw [pow_add, hm]; exact y.asHomogeneousIdeal.toIdeal.mul_mem_left _ ha
    exact hi₀ (y.isPrime.mem_of_pow_mem (m + n) hmem_pow)
  -- Step 3: Nullstellensatz gives `ev : R →ₐ[k] k` killing `Q`, giving `v ≠ 0` and `y ≤ [v]`.
  obtain ⟨M, hM_max, hQM⟩ := Ideal.exists_le_maximal Q hQ_ne_top
  obtain ⟨ev, hev_ker⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) M
  have hev : ∀ x ∈ Q, ev x = 0 := fun x hx =>
    RingHom.mem_ker.mp (hev_ker.symm ▸ hQM hx)
  let v : Fin (N + 1) → k := fun i => ev (MvPolynomial.X i)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : ev (MvPolynomial.X i₀ - 1) = 0 := hev _ (Ideal.mem_sup_right (Ideal.subset_span rfl))
    rw [map_sub, map_one] at h1
    have hi0_zero : ev (MvPolynomial.X i₀) = 0 := congrFun hv0 i₀
    rw [hi0_zero, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  let z : projSpace k N := (projPoint k N v hv_ne).base (IsLocalRing.closedPoint k)
  have hev_eq : ∀ p : R, ev p = MvPolynomial.eval v p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; simp
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p i hp => simp [map_mul, hp, v]
  have hy_le_z : y.asHomogeneousIdeal.toIdeal ≤ z.asHomogeneousIdeal.toIdeal := by
    intro p hp
    rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Ideal.sum_mem _ fun d _ => ?_
    have hpd : MvPolynomial.homogeneousComponent d p ∈ y.asHomogeneousIdeal.toIdeal := by
      have h1 := y.asHomogeneousIdeal.is_homogeneous' d hp
      have h2 : (((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) p) d : R)) =
          MvPolynomial.homogeneousComponent d p :=
        MvPolynomial.weightedDecomposition.decompose'_apply k (1 : Fin (N + 1) → ℕ) p d
      rwa [h2] at h1
    have hev0 : MvPolynomial.eval v (MvPolynomial.homogeneousComponent d p) = 0 := by
      rw [← hev_eq]; exact hev _ (Ideal.mem_sup_left hpd)
    have hproj0 : projVecGradedHom (k := k) v (MvPolynomial.homogeneousComponent d p) = 0 := by
      rw [projVecGradedHom_of_isHomogeneous v (MvPolynomial.homogeneousComponent_isHomogeneous d p)]
      have : MvPolynomial.aeval v (MvPolynomial.homogeneousComponent d p) = 0 := hev0
      rw [this, map_zero, zero_mul]
    change projVecGradedHom (k := k) v (MvPolynomial.homogeneousComponent d p) ∈
      (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal
    rw [hproj0]; exact Ideal.zero_mem _
  -- Step 4: Since `{y}` is closed, `y ≤ z` implies `z ∈ closure {y} = {y}`, hence `y = z`!
  have hz_mem : z ∈ closure ({y} : Set (projSpace k N)) := by
    rw [mem_closure_iff]
    intro U hU hzU
    obtain ⟨_, ⟨f, rfl⟩, hzf, hfU⟩ :=
      (ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒜).exists_subset_of_mem_open hzU hU
    refine ⟨y, hfU ?_, Set.mem_singleton y⟩
    exact fun hyf => hzf (hy_le_z hyf)
  rw [hy.closure_eq, Set.mem_singleton_iff] at hz_mem
  exact ⟨v, hv_ne, hz_mem.symm⟩

/-- If `O` is a projective Zariski-closed cone containing every `ρ(g) u₀`, then every `k`-rational
point `[v]` lying in the Zariski closure of `Set.range (projSpaceOrbit ρ u₀ hu₀).base` satisfies
`v ∈ O`! -/
lemma mem_of_projPoint_mem_closure_projSpaceOrbit {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    {N : ℕ} (ρ : Comodule k A (Fin (N + 1) → k)) (u₀ : Fin (N + 1) → k) (hu₀ : u₀ ≠ 0)
    {O : Set (Fin (N + 1) → k)} (hO : IsProjectiveClosed O)
    (horb_sub : ∀ g : WithConv (A →ₐ[k] k), ρ.toAutHom g u₀ ∈ O)
    {v : Fin (N + 1) → k} (hv : v ≠ 0)
    (hmem : (projPoint k N v hv).base (IsLocalRing.closedPoint k) ∈
      closure (Set.range (projSpaceOrbit ρ u₀ hu₀).base)) :
    v ∈ O := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  obtain ⟨F_hom, hF_deg, hF_eq⟩ := isProjectiveClosed_exists_homogeneous hO
  rw [hF_eq v hv]
  intro f hf
  obtain ⟨d, _, hf_deg⟩ := hF_deg f hf
  let w : Fin (N + 1) → A := fun i =>
    ∑ j : Fin (N + 1), ρ.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j * algebraMap k A (u₀ j)
  have hwf_zero : MvPolynomial.aeval w f = 0 := by
    have hnil : IsNilpotent (MvPolynomial.aeval w f) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv φ
      have hgv : (fun i => φ (w i)) = ρ.toAutHom g u₀ := by
        ext i
        have := eval_orbitCoord ρ u₀ g i
        simpa [orbitCoord, w, g] using this
      have hmap : φ (MvPolynomial.aeval w f) = MvPolynomial.eval (fun i => φ (w i)) f := by
        change φ (MvPolynomial.aeval w f) = MvPolynomial.aeval (fun i => φ (w i)) f
        rw [algHom_comp_aeval]
        rfl
      rw [hmap, hgv]
      exact (hF_eq _ (hO.ne_zero _ (horb_sub g))).mp (horb_sub g) f hf
    exact hnil.eq_zero
  have hf_in_v : f ∈ ((projPoint k N v hv).base (IsLocalRing.closedPoint k)).asHomogeneousIdeal.toIdeal := by
    by_contra hnot
    have hopen : IsOpen (ProjectiveSpectrum.basicOpen 𝒜 f).1 :=
      (ProjectiveSpectrum.basicOpen 𝒜 f).isOpen
    obtain ⟨_, hp, p, rfl⟩ := (mem_closure_iff.mp hmem) _ hopen hnot
    apply hp
    change projVecGradedHom (k := k) w f ∈
      (((projSpaceUnitIso A).inv.base p).asHomogeneousIdeal).toIdeal
    rw [projVecGradedHom_of_isHomogeneous w hf_deg, hwf_zero, map_zero, zero_mul]
    exact Ideal.zero_mem _
  have hq0_X_not : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ∉
      (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal := by
    intro hX
    apply ((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).not_irrelevant_le
    change ((MvPolynomial.homogeneousSubmodule (Fin 1) k)₊).toIdeal ≤ _
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro e he g hg
    have hg_eq : g = MvPolynomial.C (g.coeff (Finsupp.single 0 e)) * (MvPolynomial.X 0) ^ e := by
      ext mon
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hmon : mon = Finsupp.single 0 (mon 0) := Finsupp.ext fun i => by fin_cases i; simp
      by_cases hme : mon 0 = e
      · have h1 : Finsupp.single (0 : Fin 1) e = mon := by rw [← hme, ← hmon]
        simp [h1]
      · have h1 : Finsupp.single (0 : Fin 1) e ≠ mon := fun h => hme (by simpa using congrArg (fun m => m 0) h.symm)
        simp only [Ne.symm h1, ↓reduceIte]
        by_contra hnz
        have hd0 : ∑ i : Fin 1, mon i = e := by
          rw [mul_zero] at hnz
          rw [← weight_one_eq_sum]; exact hg hnz
        rw [Fin.sum_univ_one] at hd0
        exact hme hd0
    rw [hg_eq, show e = (e - 1) + 1 by omega, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hX)
  change projVecGradedHom (k := k) v f ∈
    (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal at hf_in_v
  rw [projVecGradedHom_of_isHomogeneous v hf_deg] at hf_in_v
  have hC_mem : MvPolynomial.C (MvPolynomial.aeval v f) ∈
      (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal :=
    ((((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).isPrime).mem_or_mem hf_in_v).resolve_right
      (fun h => hq0_X_not (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).isPrime.mem_of_pow_mem d h))
  by_contra hne
  have hne' : MvPolynomial.aeval v f ≠ 0 := hne
  have h1 : (1 : MvPolynomial (Fin 1) k) ∈
      (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal := by
    have : (1 : MvPolynomial (Fin 1) k) =
        MvPolynomial.C (MvPolynomial.aeval v f)⁻¹ * MvPolynomial.C (MvPolynomial.aeval v f) := by
      rw [← map_mul, inv_mul_cancel₀ hne', map_one]
    rw [this]; exact Ideal.mul_mem_left _ _ hC_mem
  exact ((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- For any morphism `f : Y ⟶ X` with dense range into a reduced scheme `X`, the induced ring
homomorphism `f.app U : Γ(X, U) ⟶ Γ(Y, f ⁻¹ᵁ U)` is injective on every open `U`. -/
lemma app_injective_of_isReduced_of_denseRange {X Y : Scheme.{u}} [IsReduced X]
    (f : Y ⟶ X) (hd : DenseRange f.base) (U : X.Opens) :
    Function.Injective (f.app U).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
  by_contra hne
  have hne' : (X.basicOpen x : Set X).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun hemp => hne (SetLike.ext' hemp)
  obtain ⟨y, hy⟩ := hd.exists_mem_open (X.basicOpen x).isOpen hne'
  have hy' : y ∈ Y.basicOpen ((f.app U) x) := by
    rw [← Scheme.Hom.preimage_basicOpen]
    exact hy
  have hbot : Y.basicOpen ((f.app U) x) = ⊥ := by
    rw [hx, Scheme.basicOpen_zero]
  rw [hbot] at hy'
  exact hy'

/-- Pulling back a degree-0 constant `a ∈ A` from `Spec ↧A` to `Proj A[T] = projSpace A 0` and
restricting to `D₊(s)` (`s ∈ ℬ 1`) equals `Proj.awayToSection ℬ s (fromZeroRingHom ℬ _ (C a))`. -/
lemma awayToSection_fromZeroRingHom_eq {A : Type u} [CommRing A]
    (s : MvPolynomial (Fin 1) A) (hs : s ∈ MvPolynomial.homogeneousSubmodule (Fin 1) A 1)
    (a : A) :
    (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 1) A) s)
      (HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 1) A)
        (Submonoid.powers s) (projZeroEquiv A (Fin 1) a)) =
    ((projSpaceToSpec A 0).appLE ⊤
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 1) A) s) (by exact le_top))
      ((Scheme.ΓSpecIso ↧A).inv a) := by
  let ℬ := MvPolynomial.homogeneousSubmodule (Fin 1) A
  let V := Proj.basicOpen ℬ s
  have hι := Proj.awayι_toSpecZero ℬ s hs zero_lt_one
  have hcomp : Proj.awayι ℬ s hs zero_lt_one ≫ projSpaceToSpec A 0 =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s)).comp
          (projZeroEquiv A (Fin 1)).toRingHom)) := by
    change Proj.awayι ℬ s hs zero_lt_one ≫ Proj.toSpecZero ℬ ≫
      Spec.map (CommRingCat.ofHom (projZeroEquiv A (Fin 1)).toRingHom) = _
    rw [← Category.assoc, hι, ← Spec.map_comp]
    rfl
  have _ : IsIso (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop :=
    ⟨(Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).hom.appTop,
      by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]⟩
  apply (ConcreteCategory.bijective_of_isIso
    (V.topIso.inv ≫ (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop ≫ (Scheme.ΓSpecIso _).hom)).1
  have hRHS :
      (V.topIso.inv ≫ (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop ≫ (Scheme.ΓSpecIso _).hom)
        (((projSpaceToSpec A 0).appLE ⊤ V (by exact le_top)) ((Scheme.ΓSpecIso ↧A).inv a)) =
      HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s) (projZeroEquiv A (Fin 1) a) := by
    have happ := congrArg Scheme.Hom.appTop hcomp
    simp only [Scheme.Hom.comp_appTop, Proj.awayι] at happ
    have hfac : ((projSpaceToSpec A 0).appLE ⊤ V (by exact le_top)) ≫ V.topIso.inv =
        (projSpaceToSpec A 0).appTop ≫ V.ι.appTop := by
      simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, Scheme.Opens.topIso, Scheme.Opens.ι_appTop,
        Category.assoc]
      congr 1
    rw [← ConcreteCategory.comp_apply, ← Category.assoc, hfac]
    have h1 : (Scheme.ΓSpecIso ↧A).inv ≫ (projSpaceToSpec A 0).appTop ≫ V.ι.appTop ≫
        (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop ≫ (Scheme.ΓSpecIso _).hom =
        CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s)).comp
          (projZeroEquiv A (Fin 1)).toRingHom) := by
      rw [← Category.assoc (V.ι.appTop), ← Category.assoc (projSpaceToSpec A 0).appTop, happ,
        ← Category.assoc (Scheme.ΓSpecIso ↧A).inv, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 := ConcreteCategory.congr_hom h1 a
    exact h2
  have hLHS :
      (V.topIso.inv ≫ (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop ≫ (Scheme.ΓSpecIso _).hom)
        ((Proj.awayToSection ℬ s)
          (HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s) (projZeroEquiv A (Fin 1) a))) =
      HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s) (projZeroEquiv A (Fin 1) a) := by
    have h1 : Proj.awayToSection ℬ s ≫ V.topIso.inv ≫
        (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop ≫ (Scheme.ΓSpecIso _).hom = 𝟙 _ := by
      have hspec : (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).hom.appTop =
          (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection ℬ s ≫ V.topIso.inv :=
        Proj.basicOpenToSpec_app_top ℬ s
      have hcancel : Proj.awayToSection ℬ s ≫ V.topIso.inv =
          (Scheme.ΓSpecIso _).inv ≫ (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).hom.appTop := by
        rw [hspec, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [← Category.assoc (Proj.awayToSection ℬ s), hcancel, Category.assoc, ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom,
        ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
    exact ConcreteCategory.congr_hom h1 _
  rw [hLHS, hRHS]

omit [IsAlgClosed k] in
private lemma projVecGradedHom_irrelevant_aux {A : Type u} [CommRing A] [Algebra k A]
    {n : ℕ} (w : Fin (n + 1) → A) (hw : Ideal.span (Set.range w) = ⊤) :
    (MvPolynomial.homogeneousSubmodule (Fin 1) A)₊ ≤
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)₊.map (projVecGradedHom (k := k) w) := by
  change ((MvPolynomial.homogeneousSubmodule (Fin 1) A)₊).toIdeal ≤ _
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  have h1 : (1 : A) ∈ Ideal.span (Set.range w) := hw ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  have hX_mem : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A) ∈
      ((MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)₊.map
        (projVecGradedHom (k := k) w)).toIdeal := by
    have hX_eq : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A) =
        ∑ i : Fin (n + 1), MvPolynomial.C (c i) * (projVecGradedHom (k := k) w (MvPolynomial.X i)) := by
      have hsum : (∑ i : Fin (n + 1), MvPolynomial.C (c i) * (MvPolynomial.C (w i) * MvPolynomial.X (0 : Fin 1))) =
          MvPolynomial.C (∑ i : Fin (n + 1), c i * w i) * MvPolynomial.X (0 : Fin 1) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, mul_assoc]
      simp_rw [projVecGradedHom_apply, MvPolynomial.aeval_X]
      rw [hsum, hc, map_one, one_mul]
    rw [hX_eq]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ zero_lt_one
      (MvPolynomial.isHomogeneous_X k i))
  intro d hd p hp
  have hp_eq : p = MvPolynomial.C (p.coeff (Finsupp.single 0 d)) * (MvPolynomial.X 0) ^ d := by
    ext mon
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    have hmon : mon = Finsupp.single 0 (mon 0) := Finsupp.ext fun l => by fin_cases l; simp
    by_cases hme : mon 0 = d
    · have h1 : Finsupp.single (0 : Fin 1) d = mon := by rw [← hme, ← hmon]
      simp [h1]
    · have h1 : Finsupp.single (0 : Fin 1) d ≠ mon := fun h => hme (by simpa using congrArg (fun m => m 0) h.symm)
      simp only [Ne.symm h1, ↓reduceIte]
      by_contra hnz
      have hd0 : ∑ l : Fin 1, mon l = d := by
        rw [mul_zero] at hnz
        rw [← weight_one_eq_sum]; exact hp hnz
      rw [Fin.sum_univ_one] at hd0
      exact hme hd0
  rw [hp_eq, show d = (d - 1) + 1 by omega, pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hX_mem)

/-- **Unipotence Criterion (Borel–Chevalley)**: if a Borel subgroup `Spec (A ⧸ I_B)` of a connected
linear algebraic group `G = Spec A` consists entirely of unipotent elements, then `I_B = ⊥`, i.e.,
`G = B` is unipotent! -/
theorem isUnipotent_of_trivial_maximalTorus {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) (hB : IsBorelIdeal k A I_B)
    (hB_unip : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g → IsUnipotentPoint g) :
    I_B = ⊥ := by
  classical
  obtain ⟨hB_hopf, hB_dom, hB_solv, hB_min⟩ := hB
  -- Step 1: Chevalley semi-invariant `w₀` for `I_B`. Since `B` is unipotent, `B` FIXES `w₀`!
  obtain ⟨N₁, ρ₁, _, hchevk⟩ := chevalley_semi_invariant (k := k) (A := A) I_B
  let w₀ : Fin (N₁ + 1) → k := Pi.single (0 : Fin (N₁ + 1)) (1 : k)
  have hw₀_ne : w₀ ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [w₀] using congrFun h 0)
  have hfix : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B g ↔ ρ₁.toAutHom g w₀ = w₀ := fun g => by
    constructor
    · intro hg
      obtain ⟨c, hc⟩ := (hchevk g).mp hg
      have hunip : IsUnipotentElem (ρ₁.toAutHom g) := by
        have hgu : g = jordanUnipotent g := hB_unip g hg
        rw [hgu]; exact (jordan_comodule ρ₁ g).2.1
      obtain ⟨r, hr⟩ := hunip
      have hpow : ∀ m : ℕ, (((ρ₁.toAutHom g).toLinearMap - (1 : Module.End k (Fin (N₁ + 1) → k))) ^ m) w₀ =
          (c - 1) ^ m • w₀ := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, one_apply_eq_self]
          have hgw : (ρ₁.toAutHom g).toLinearMap w₀ = c • w₀ := hc
          rw [hgw, show c • w₀ - w₀ = (c - 1) • w₀ by rw [sub_smul, one_smul], smul_smul, pow_succ']
          ring_nf
      have h0 : (c - 1) ^ r • w₀ = 0 := by
        have hr' : ((ρ₁.toAutHom g).toLinearMap - (1 : Module.End k (Fin (N₁ + 1) → k))) ^ r = 0 := hr
        rw [← hpow r, hr']; rfl
      have hc1 : c = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hw₀_ne))
      rw [hc, hc1, one_smul]
    · intro hgw
      exact (hchevk g).mpr ⟨1, by rw [hgw, one_smul]⟩
  -- Step 2: Add a trivial 0-th coordinate to `ρ₁`, forming `ρ1_ext` on `Fin (N₁ + 2) → k` and `w0_ext = (1, w₀)`.
  let M_ext : Matrix (Fin (N₁ + 2)) (Fin (N₁ + 2)) A := Matrix.of fun i j =>
    Fin.cases
      (Fin.cases (1 : A) (fun _ => 0) j)
      (fun i' => Fin.cases (0 : A) (fun j' => ρ₁.matrixCoeff (Pi.basisFun k (Fin (N₁ + 1))) i' j') j)
      i
  let ρ1_ext : Comodule k A (Fin (N₁ + 2) → k) :=
    comoduleOfMatrix M_ext
      (fun i j => by
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [M_ext, Matrix.of_apply, Fin.cases_zero, Matrix.one_apply_eq]
          exact Bialgebra.counit_one
        · simp [M_ext, (Fin.succ_ne_zero j').symm]
        · simp [M_ext]
        · simp only [M_ext, Matrix.of_apply, Fin.cases_succ, Matrix.one_apply, Fin.succ_inj]
          exact ρ₁.counit_matrixCoeff (Pi.basisFun k (Fin (N₁ + 1))) i' j')
      (fun i j => by
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [M_ext, Matrix.of_apply, Fin.cases_zero, Fin.sum_univ_succ, Fin.cases_succ,
            TensorProduct.tmul_zero, Finset.sum_const_zero, add_zero]
          exact Bialgebra.comul_one
        · simp only [M_ext, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, map_zero,
            Fin.sum_univ_succ, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
            Finset.sum_const_zero, add_zero]
        · simp only [M_ext, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, map_zero,
            Fin.sum_univ_succ, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
            Finset.sum_const_zero, add_zero]
        · simp only [M_ext, Matrix.of_apply, Fin.cases_succ]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cases_zero, Fin.cases_succ, TensorProduct.zero_tmul, zero_add]
          exact ρ₁.comul_matrixCoeff (Pi.basisFun k (Fin (N₁ + 1))) i' j')
  let w0_ext : Fin (N₁ + 2) → k := Fin.cons 1 w₀
  have hw0_ext_ne : w0_ext ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [w0_ext] using congrFun h 0)
  have hact_ext : ∀ (g : WithConv (A →ₐ[k] k)),
      ρ1_ext.toAutHom g w0_ext = Fin.cons 1 (ρ₁.toAutHom g w₀) := fun g => by
    ext i
    rw [comoduleOfMatrix_toAutHom_apply]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [M_ext, w0_ext, Fin.sum_univ_succ]
    · simp only [M_ext, Matrix.of_apply, Fin.cases_succ]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, map_zero, zero_mul, zero_add, w0_ext, Fin.cons_succ]
      have := eval_orbitCoord ρ₁ w₀ g i'
      simpa [orbitCoord, map_sum, map_mul, AlgHom.commutes] using this
  have hstab_ext : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ1_ext w0_ext := fun g => by
    rw [hfix g]
    change _ ↔ ∃ c : k, c ≠ 0 ∧ ρ1_ext.toAutHom g w0_ext = c • w0_ext
    rw [hact_ext g]
    constructor
    · intro hg; exact ⟨1, one_ne_zero, by rw [hg, one_smul]⟩
    · rintro ⟨c, _, hc⟩
      have hc1 : c = 1 := by
        have := congrFun hc 0
        simpa [w0_ext] using this.symm
      ext j
      have := congrFun hc j.succ
      simpa [w0_ext, hc1] using this
  -- Step 3: Tensor with a closed Borel orbit `(mF, ρF, v₀)` to obtain a proper integral quotient `X`!
  obtain ⟨mF, hmF, ρF, v₀, hv₀_ne, _, hO_cl⟩ :=
    exists_closed_orbit_tensor_with_borel I_B ⟨hB_hopf, hB_dom, hB_solv, hB_min⟩
      ρ1_ext w0_ext hw0_ext_ne hstab_ext
  let M : ℕ := mF * (N₁ + 2)
  have hM_pos : 0 < M := Nat.mul_pos hmF (Nat.succ_pos _)
  let N : ℕ := M - 1
  have hN1 : N + 1 = M := Nat.sub_add_cancel hM_pos
  let eIdx : Fin mF × Fin (N₁ + 2) ≃ Fin (N + 1) := finProdFinEquiv.trans (finCongr hN1.symm)
  let ρ_raw := tensorComoduleFin ρF ρ1_ext
  let u_raw := tensorVecFin v₀ w0_ext
  let ρ_X : Comodule k A (Fin (N + 1) → k) :=
    comoduleOfMatrix
      (Matrix.of fun p q => ρ_raw.matrixCoeff (Pi.basisFun k (Fin M)) (finCongr hN1 p) (finCongr hN1 q))
      (fun p q => by
        dsimp only [Matrix.of_apply]
        rw [ρ_raw.counit_matrixCoeff]
        simp [Matrix.one_apply])
      (fun p q => by
        dsimp only [Matrix.of_apply]
        rw [ρ_raw.comul_matrixCoeff]
        exact (Equiv.sum_comp (finCongr hN1) _).symm)
  let u₀ : Fin (N + 1) → k := fun p => u_raw (finCongr hN1 p)
  have hu₀_ne : u₀ ≠ 0 := fun h => tensorVecFin_ne_zero hv₀_ne hw0_ext_ne
    (funext fun q => by simpa [u₀] using congrFun h (finCongr hN1.symm q))
  have hact_X : ∀ (g : WithConv (A →ₐ[k] k)) (p : Fin (N + 1)),
      (ρ_X.toAutHom g u₀) p = (ρ_raw.toAutHom g u_raw) (finCongr hN1 p) := fun g p => by
    rw [comoduleOfMatrix_toAutHom_apply]
    simp only [Matrix.of_apply, u₀]
    rw [Equiv.sum_comp (finCongr hN1)
      (fun l => g.ofConv (ρ_raw.matrixCoeff (Pi.basisFun k (Fin M)) (finCongr hN1 p) l) * u_raw l)]
    have := eval_orbitCoord ρ_raw u_raw g (finCongr hN1 p)
    simpa [orbitCoord, map_sum, map_mul, AlgHom.commutes] using this
  let O_X : Set (Fin (N + 1) → k) :=
    { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ_X.toAutHom g u₀ }
  have hOX_cl : IsProjectiveClosed O_X := by
    obtain ⟨F, hF⟩ := hO_cl.exists_polys
    let ren : MvPolynomial (Fin M) k →ₐ[k] MvPolynomial (Fin (N + 1)) k :=
      MvPolynomial.rename (finCongr hN1.symm)
    refine ⟨⟨u₀, 1, 1, one_ne_zero, by simp⟩, ?_, ?_, ⟨ren '' F, ?_⟩⟩
    · rintro _ ⟨c, g, hc, rfl⟩ h0
      exact hu₀_ne ((ρ_X.toAutHom g).injective ((smul_eq_zero.mp h0).resolve_left hc |>.trans (map_zero _).symm))
    · rintro d hd _ ⟨c, g, hc, rfl⟩
      exact ⟨d * c, g, mul_ne_zero hd hc, by rw [smul_smul]⟩
    · intro u hu_ne
      let u' : Fin M → k := fun q => u (finCongr hN1.symm q)
      have hu'_ne : u' ≠ 0 := fun h => hu_ne (funext fun p => by simpa [u'] using congrFun h (finCongr hN1 p))
      have hmem_iff : u ∈ O_X ↔ ∃ (c : k) (g : WithConv (A →ₐ[k] k)),
          c ≠ 0 ∧ u' = c • ρ_raw.toAutHom g u_raw := by
        constructor
        · rintro ⟨c, g, hc, rfl⟩
          refine ⟨c, g, hc, funext fun q => ?_⟩
          simp only [u', Pi.smul_apply, smul_eq_mul, hact_X]
          have hq : finCongr hN1 (finCongr hN1.symm q) = q := Fin.ext rfl
          rw [hq]
        · rintro ⟨c, g, hc, hEq⟩
          refine ⟨c, g, hc, funext fun p => ?_⟩
          have := congrFun hEq (finCongr hN1 p)
          simpa [u', hact_X] using this
      rw [hmem_iff]
      refine (hF u' hu'_ne).trans ?_
      constructor
      · rintro hall _ ⟨f, hf, rfl⟩
        rw [MvPolynomial.eval_rename]
        exact hall f hf
      · intro hall f hf
        have h1 := hall (ren f) ⟨f, hf, rfl⟩
        rwa [MvPolynomial.eval_rename] at h1
  -- Step 4: Form the proper integral subscheme `X ⊆ ℙ^N_k` with dominant `orb' : Spec A ⟶ X`!
  let orb : Spec ↧A ⟶ projSpace k N := projSpaceOrbit ρ_X u₀ hu₀_ne
  let Z_cl : TopologicalSpace.Closeds (projSpace k N) := ⟨closure (Set.range orb.base), isClosed_closure⟩
  let I_X := Scheme.IdealSheafData.vanishingIdeal Z_cl
  let X : Scheme.{u} := I_X.subscheme
  let ιX : X ⟶ projSpace k N := I_X.subschemeι
  let fX : X ⟶ Spec ↧k := ιX ≫ projSpaceToSpec k N
  let orb' : Spec ↧A ⟶ X := lift_to_vanishingIdeal_subscheme Z_cl orb subset_closure
  have horb'_comp : orb' ≫ ιX = orb := IsClosedImmersion.lift_fac _ _ _
  have _ : IsReduced X := isReduced_vanishingIdeal_subscheme Z_cl
  have _ : IsProper fX := isProper_subschemeι_comp (projSpaceToSpec k N) I_X
  have _ : TopologicalSpace.NoetherianSpace X := noetherianSpace_of_locallyOfFiniteType_over_field fX
  have hrange_ιX : Set.range ιX.base = (Z_cl : Set (projSpace k N)) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hd_orb' : DenseRange orb'.base := by
    rw [denseRange_iff_closure_range]
    ext x
    simp only [Set.mem_univ, iff_true]
    have hx_Z : ιX.base x ∈ closure (Set.range orb.base) := by
      have : ιX.base x ∈ Set.range ιX.base := ⟨x, rfl⟩
      rwa [hrange_ιX] at this
    rw [mem_closure_iff]
    intro U hU hxU
    have hcl := ιX.isClosedEmbedding.isInducing.isOpen_iff.mp hU
    obtain ⟨V, hV, rfl⟩ := hcl
    obtain ⟨_, hpV, ⟨p, rfl⟩⟩ := (mem_closure_iff.mp hx_Z) V hV hxU
    refine ⟨orb'.base p, ?_, ⟨p, rfl⟩⟩
    change ιX.base (orb'.base p) ∈ V
    have : ιX.base (orb'.base p) = orb.base p := by
      change (orb' ≫ ιX).base p = _; rw [horb'_comp]
    rwa [this]
  have _ : IrreducibleSpace X := by
    have hirr : IsIrreducible (Set.range orb'.base) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (X := Spec ↧A)).image orb'.base
        orb'.continuous.continuousOn
    have huniv : IsIrreducible (Set.univ : Set X) := by
      rw [← hd_orb'.closure_eq]; exact hirr.closure
    exact { isPreirreducible_univ := huniv.isPreirreducible, toNonempty := ⟨huniv.nonempty.some⟩ }
  have _ : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  -- Step 5: Show that the open sets `U i := ιX⁻¹(D₊(X (eIdx (i, 0))))` cover `X`!
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  let V : Fin mF → (projSpace k N).Opens := fun i =>
    Proj.basicOpen 𝒜 (MvPolynomial.X (eIdx (i, 0)))
  let U : Fin mF → X.Opens := fun i => ιX ⁻¹ᵁ V i
  have hcover : (⊤ : X.Opens) ≤ ⨆ i : Fin mF, U i := by
    by_contra hnot
    let C : Set X := ((⨆ i : Fin mF, U i : X.Opens) : Set X)ᶜ
    have hC_cl : IsClosed C := (⨆ i : Fin mF, U i).isOpen.isClosed_compl
    have hC_ne : C.Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp => by
      apply hnot; intro x _; by_contra hx
      have : x ∈ C := hx; rw [hemp] at this; exact this
    obtain ⟨x₀, hx₀_C, hx₀_cl⟩ : ∃ x₀ ∈ C, IsClosed ({x₀} : Set X) := by
      have hmin := (wellFounded_lt (α := TopologicalSpace.Closeds X)).has_min
        { S : TopologicalSpace.Closeds X | (S : Set X) ⊆ C ∧ (S : Set X).Nonempty }
        ⟨⟨C, hC_cl⟩, Set.Subset.rfl, hC_ne⟩
      obtain ⟨S, ⟨hSC, ⟨x₀, hx₀S⟩⟩, hS_min⟩ := hmin
      refine ⟨x₀, hSC hx₀S, ?_⟩
      have hcl_eq : ∀ y ∈ (S : Set X), closure ({y} : Set X) = (S : Set X) := fun y hy => by
        let Cy : TopologicalSpace.Closeds X := ⟨closure ({y} : Set X), isClosed_closure⟩
        have hCy_le : Cy ≤ S := S.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)
        have hCy_eq : Cy = S := by
          by_contra hne
          exact hS_min Cy ⟨(SetLike.coe_subset_coe.mpr hCy_le).trans hSC, ⟨y, subset_closure rfl⟩⟩
            (lt_of_le_of_ne hCy_le hne)
        exact congrArg SetLike.coe hCy_eq
      have hsing : closure ({x₀} : Set X) = {x₀} := by
        ext y; constructor
        · intro hy
          by_contra hy_ne
          have hyS : y ∈ (S : Set X) := hcl_eq x₀ hx₀S ▸ hy
          have hx_in_y : x₀ ∈ closure ({y} : Set X) := (hcl_eq y hyS).symm ▸ hx₀S
          have hspec1 : y ⤳ x₀ := specializes_iff_mem_closure.mpr hx_in_y
          have hspec2 : x₀ ⤳ y := specializes_iff_mem_closure.mpr hy
          exact hy_ne (Set.mem_singleton_iff.mpr (hspec1.antisymm hspec2).eq)
        · intro hy; exact subset_closure hy
      rw [← hsing]; exact isClosed_closure
    have hy₀_cl : IsClosed ({ιX.base x₀} : Set (projSpace k N)) := by
      rw [← Set.image_singleton]
      exact ιX.isClosedEmbedding.isClosedMap _ hx₀_cl
    obtain ⟨v, hv_ne, hv_eq⟩ := projSpace_closedPoint_eq_projPoint (ιX.base x₀) hy₀_cl
    have hv_cl : (projPoint k N v hv_ne).base (IsLocalRing.closedPoint k) ∈
        closure (Set.range orb.base) := by
      rw [← hv_eq]
      have : ιX.base x₀ ∈ Set.range ιX.base := ⟨x₀, rfl⟩
      rwa [hrange_ιX] at this
    have hv_O : v ∈ O_X := mem_of_projPoint_mem_closure_projSpaceOrbit ρ_X u₀ hu₀_ne hOX_cl
      (fun g => ⟨1, g, one_ne_zero, by simp⟩) hv_ne hv_cl
    obtain ⟨c, g, hc, rfl⟩ := hv_O
    have hFg_ne : ρF.toAutHom g v₀ ≠ 0 :=
      fun h => hv₀_ne ((ρF.toAutHom g).injective (h.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ : ∃ i : Fin mF, (ρF.toAutHom g v₀) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hFg_ne (funext hall)
    have hcoord_ne : (c • ρ_X.toAutHom g u₀) (eIdx (i, 0)) ≠ 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, hact_X]
      have hidx : finCongr hN1 (eIdx (i, 0)) = finProdFinEquiv (i, 0) := by simp [eIdx]
      rw [hidx, tensorComoduleFin_toAutHom, tensorVecFin, Equiv.symm_apply_apply, hact_ext g,
        Fin.cons_zero, mul_one]
      exact mul_ne_zero hc hi
    have hx₀_Ui : x₀ ∈ U i := by
      change (MvPolynomial.X (eIdx (i, 0)) : MvPolynomial (Fin (N + 1)) k) ∉
        (ιX.base x₀).asHomogeneousIdeal.toIdeal
      rw [hv_eq]
      intro hmem
      have hdeg1 : (MvPolynomial.X (eIdx (i, 0)) : MvPolynomial (Fin (N + 1)) k).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X k _
      change projVecGradedHom (k := k) (c • ρ_X.toAutHom g u₀) (MvPolynomial.X (eIdx (i, 0))) ∈
        (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal at hmem
      rw [projVecGradedHom_of_isHomogeneous _ hdeg1, MvPolynomial.aeval_X, pow_one] at hmem
      have h1_mem : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ∈
          (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal := by
        have hEq : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) =
            MvPolynomial.C ((c • ρ_X.toAutHom g u₀) (eIdx (i, 0)))⁻¹ *
              (MvPolynomial.C ((c • ρ_X.toAutHom g u₀) (eIdx (i, 0))) * MvPolynomial.X 0) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcoord_ne, map_one, one_mul]
        rw [hEq]; exact Ideal.mul_mem_left _ _ hmem
      apply ((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).not_irrelevant_le
      change ((MvPolynomial.homogeneousSubmodule (Fin 1) k)₊).toIdeal ≤ _
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro e he g_p hg_p
      have hg_eq : g_p = MvPolynomial.C (g_p.coeff (Finsupp.single 0 e)) * (MvPolynomial.X 0) ^ e := by
        ext mon
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hmon : mon = Finsupp.single 0 (mon 0) := Finsupp.ext fun l => by fin_cases l; simp
        by_cases hme : mon 0 = e
        · have h1 : Finsupp.single (0 : Fin 1) e = mon := by rw [← hme, ← hmon]
          simp [h1]
        · have h1 : Finsupp.single (0 : Fin 1) e ≠ mon := fun h => hme (by simpa using congrArg (fun m => m 0) h.symm)
          simp only [Ne.symm h1, ↓reduceIte]
          by_contra hnz
          have hd0 : ∑ l : Fin 1, mon l = e := by
            rw [mul_zero] at hnz
            rw [← weight_one_eq_sum]; exact hg_p hnz
          rw [Fin.sum_univ_one] at hd0
          exact hme hd0
      rw [hg_eq, show e = (e - 1) + 1 by omega, pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ h1_mem)
    exact hx₀_C (TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hx₀_Ui⟩)
  -- Step 6: For every `j : Fin (N₁ + 1)`, glue `X(i, j.succ) / X(i, 0)` on `X` to a global section!
  let wX : Fin (N + 1) → A := fun p =>
    ∑ q : Fin (N + 1), ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) p q * algebraMap k A (u₀ q)
  have hwX_factor : ∀ (i : Fin mF) (j : Fin (N₁ + 1)),
      wX (eIdx (i, j.succ)) = wX (eIdx (i, 0)) * orbitCoord ρ₁ w₀ j := fun i j => by
    have hnil : IsNilpotent (wX (eIdx (i, j.succ)) - wX (eIdx (i, 0)) * orbitCoord ρ₁ w₀ j) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv φ
      have h1 : ∀ p, φ (wX p) = (ρ_X.toAutHom g u₀) p := fun p => by
        simpa [wX, orbitCoord, g] using eval_orbitCoord ρ_X u₀ g p
      rw [map_sub, map_mul, h1, h1, eval_orbitCoord ρ₁ w₀ g j, hact_X, hact_X]
      have hidx1 : finCongr hN1 (eIdx (i, j.succ)) = finProdFinEquiv (i, j.succ) := by simp [eIdx]
      have hidx0 : finCongr hN1 (eIdx (i, 0)) = finProdFinEquiv (i, 0) := by simp [eIdx]
      rw [hidx1, hidx0, tensorComoduleFin_toAutHom, tensorVecFin, tensorVecFin,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, hact_ext g, Fin.cons_zero, Fin.cons_succ]
      ring
    exact sub_eq_zero.mp hnil.eq_zero
  have horb_const : ∀ j : Fin (N₁ + 1), ∃ c : k, orbitCoord ρ₁ w₀ j = algebraMap k A c := by
    intro j
    let a_j : A := orbitCoord ρ₁ w₀ j
    let ℬ := MvPolynomial.homogeneousSubmodule (Fin 1) A
    let secP : ∀ i : Fin mF, Γ(projSpace k N, V i) := fun i =>
      Proj.awayToSection 𝒜 (MvPolynomial.X (eIdx (i, 0)))
        (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X k (eIdx (i, 0))) 1
          (MvPolynomial.X (eIdx (i, j.succ)))
          (by rw [one_smul]; exact MvPolynomial.isHomogeneous_X k (eIdx (i, j.succ))))
    let t : ∀ i : Fin mF, Γ(X, U i) := fun i => (ιX.app (V i)) (secP i)
    have hpull : ∀ i : Fin mF,
        (orb'.app (U i)) (t i) =
          (Spec ↧A).presheaf.map (homOfLE le_top : orb' ⁻¹ᵁ U i ⟶ ⊤).op ((Scheme.ΓSpecIso ↧A).inv a_j) := by
      intro i
      have heq_pre : orb' ⁻¹ᵁ U i = orb ⁻¹ᵁ V i := by rw [← horb'_comp]; rfl
      have hcomp_app : (orb'.app (U i)) (t i) =
          (Spec ↧A).presheaf.map (eqToHom heq_pre).op ((orb.app (V i)) (secP i)) := by
        have hcongr : ∀ {f g : Spec ↧A ⟶ projSpace k N} (h : f = g),
            f.app (V i) = g.app (V i) ≫ (Spec ↧A).presheaf.map (eqToHom (by rw [h])).op := by
          rintro f _ rfl; simp
        have h2 := ConcreteCategory.congr_hom (hcongr horb'_comp) (secP i)
        simp only [Scheme.Hom.comp_app, ConcreteCategory.comp_apply] at h2
        exact h2
      rw [hcomp_app]
      let φw := projVecGradedHom (k := k) wX
      have hwX_span : Ideal.span (Set.range wX) = ⊤ := by
        by_contra hne
        obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal _ hne
        obtain ⟨φ, hφ_ker⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) M
        have hzero : ρ_X.toAutHom (WithConv.toConv φ) u₀ = 0 := funext fun p => by
          have hp : wX p ∈ M := hle (Ideal.subset_span ⟨p, rfl⟩)
          have h0 : φ (wX p) = 0 := by rw [← hφ_ker] at hp; exact hp
          simpa [wX, orbitCoord] using (eval_orbitCoord ρ_X u₀ (WithConv.toConv φ) p).symm.trans h0
        exact hu₀_ne ((ρ_X.toAutHom (WithConv.toConv φ)).injective (hzero.trans (map_zero _).symm))
      let hφw := projVecGradedHom_irrelevant_aux (k := k) wX hwX_span
      have horb_eq : orb = (projSpaceUnitIso A).inv ≫ Proj.map φw hφw := rfl
      let s_i : MvPolynomial (Fin 1) A := φw (MvPolynomial.X (eIdx (i, 0)))
      have hs_i : s_i ∈ ℬ 1 := φw.map_mem (MvPolynomial.isHomogeneous_X k (eIdx (i, 0)))
      have hAway_eq :
          HomogeneousLocalization.Away.map φw (MvPolynomial.X (eIdx (i, 0)))
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X k (eIdx (i, 0))) 1
              (MvPolynomial.X (eIdx (i, j.succ)))
              (by rw [one_smul]; exact MvPolynomial.isHomogeneous_X k (eIdx (i, j.succ)))) =
          HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s_i) (projZeroEquiv A (Fin 1) a_j) := by
        apply HomogeneousLocalization.val_injective
        have hL : (HomogeneousLocalization.Away.map φw (MvPolynomial.X (eIdx (i, 0)))
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X k (eIdx (i, 0))) 1
              (MvPolynomial.X (eIdx (i, j.succ)))
              (by rw [one_smul]; exact MvPolynomial.isHomogeneous_X k (eIdx (i, j.succ))))).val =
            Localization.mk (S := Submonoid.powers s_i) (φw (MvPolynomial.X (eIdx (i, j.succ))))
              ⟨φw ((MvPolynomial.X (eIdx (i, 0))) ^ 1), ⟨1, by rw [map_pow]⟩⟩ := rfl
        have hR : (HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s_i)
            (projZeroEquiv A (Fin 1) a_j)).val =
            Localization.mk (S := Submonoid.powers s_i) (MvPolynomial.C a_j) 1 := rfl
        rw [hL, hR, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, pow_one, s_i, φw,
          projVecGradedHom_apply, MvPolynomial.aeval_X, hwX_factor i j, map_mul]
        ring
      have hmap_sec :
          ((Proj.map φw hφw).appLE (V i) (Proj.basicOpen ℬ s_i) (by rfl)) (secP i) =
          ((projSpaceToSpec A 0).appLE ⊤ (Proj.basicOpen ℬ s_i) (by simp))
            ((Scheme.ΓSpecIso ↧A).inv a_j) := by
        have hcomp1 := ConcreteCategory.congr_hom
          (Proj.awayToSection_comp_appLE φw hφw (MvPolynomial.isHomogeneous_X k (eIdx (i, 0))))
          (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X k (eIdx (i, 0))) 1
            (MvPolynomial.X (eIdx (i, j.succ)))
            (by rw [one_smul]; exact MvPolynomial.isHomogeneous_X k (eIdx (i, j.succ))))
        simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hcomp1
        rw [hcomp1, hAway_eq, awayToSection_fromZeroRingHom_eq s_i hs_i a_j]
      have hinv_top :
          ((projSpaceUnitIso A).inv.app (Proj.basicOpen ℬ s_i))
            (((projSpaceToSpec A 0).appLE ⊤ (Proj.basicOpen ℬ s_i) (by simp))
              ((Scheme.ΓSpecIso ↧A).inv a_j)) =
          (Spec ↧A).presheaf.map (homOfLE le_top : (projSpaceUnitIso A).inv ⁻¹ᵁ Proj.basicOpen ℬ s_i ⟶ ⊤).op
            ((Scheme.ΓSpecIso ↧A).inv a_j) := by
        have hcomp_id : (projSpaceUnitIso A).inv ≫ projSpaceToSpec A 0 = 𝟙 (Spec ↧A) :=
          (projSpaceUnitIso A).inv_hom_id
        have h1 : (projSpaceToSpec A 0).appLE ⊤ (Proj.basicOpen ℬ s_i) (by simp) ≫
            (projSpaceUnitIso A).inv.app (Proj.basicOpen ℬ s_i) =
            ((projSpaceUnitIso A).inv ≫ projSpaceToSpec A 0).appLE ⊤
              ((projSpaceUnitIso A).inv ⁻¹ᵁ Proj.basicOpen ℬ s_i) (by simp) := by
          simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app, Category.assoc]
          rw [(projSpaceUnitIso A).inv.naturality (homOfLE (by simp : Proj.basicOpen ℬ s_i ≤ projSpaceToSpec A 0 ⁻¹ᵁ ⊤)).op]
          rfl
        rw [← ConcreteCategory.comp_apply, h1, hcomp_id]
        simp [Scheme.Hom.appLE]
      have horb_val : (orb.app (V i)) (secP i) =
          (Spec ↧A).presheaf.map (homOfLE le_top : orb ⁻¹ᵁ V i ⟶ ⊤).op ((Scheme.ΓSpecIso ↧A).inv a_j) := by
        have hcomp_orb : (orb.app (V i)) (secP i) =
            ((projSpaceUnitIso A).inv.app (Proj.basicOpen ℬ s_i)) (((Proj.map φw hφw).app (V i)) (secP i)) :=
          ConcreteCategory.congr_hom (Scheme.Hom.comp_app (projSpaceUnitIso A).inv (Proj.map φw hφw) (V i)) (secP i)
        have happ_eq : ((Proj.map φw hφw).app (V i)) (secP i) =
            ((Proj.map φw hφw).appLE (V i) (Proj.basicOpen ℬ s_i) (by rfl)) (secP i) := by
          simp only [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
          have hid : (Proj ℬ).presheaf.map (homOfLE (by rfl : Proj.basicOpen ℬ s_i ≤ Proj.map φw hφw ⁻¹ᵁ V i)).op =
              𝟙 _ := (Proj ℬ).presheaf.map_id (Opposite.op (Proj.basicOpen ℬ s_i))
          exact (ConcreteCategory.congr_hom hid _).symm
        rw [hcomp_orb, happ_eq, hmap_sec, hinv_top]
        rfl
      rw [horb_val, ← ConcreteCategory.comp_apply, ← (Spec ↧A).presheaf.map_comp]
      rfl
    have hcompat : TopCat.Presheaf.IsCompatible X.presheaf U t := by
      intro i₁ i₂
      apply app_injective_of_isReduced_of_denseRange orb' hd_orb' (U i₁ ⊓ U i₂)
      have hnat : ∀ (i : Fin mF) (hinc : U i₁ ⊓ U i₂ ⟶ U i),
          (orb'.app (U i₁ ⊓ U i₂)) (X.presheaf.map hinc.op (t i)) =
            (Spec ↧A).presheaf.map (homOfLE le_top : orb' ⁻¹ᵁ (U i₁ ⊓ U i₂) ⟶ ⊤).op
              ((Scheme.ΓSpecIso ↧A).inv a_j) := fun i hinc => by
        have hsq := orb'.naturality hinc.op
        have h1 := ConcreteCategory.congr_hom hsq (t i)
        simp only [ConcreteCategory.comp_apply] at h1
        change (orb'.app (U i₁ ⊓ U i₂)) (X.presheaf.map hinc.op (t i)) = _
        rw [h1, hpull i, ← ConcreteCategory.comp_apply, ← (Spec ↧A).presheaf.map_comp]
        rfl
      change (orb'.app (U i₁ ⊓ U i₂)) (X.presheaf.map (TopologicalSpace.Opens.infLELeft (U i₁) (U i₂)).op (t i₁)) =
        (orb'.app (U i₁ ⊓ U i₂)) (X.presheaf.map (TopologicalSpace.Opens.infLERight (U i₁) (U i₂)).op (t i₂))
      rw [hnat i₁ (TopologicalSpace.Opens.infLELeft (U i₁) (U i₂)),
        hnat i₂ (TopologicalSpace.Opens.infLERight (U i₁) (U i₂))]
    obtain ⟨s_j, hs_j, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top) hcover t hcompat
    have hcover_A : (⊤ : (Spec ↧A).Opens) ≤ ⨆ i : Fin mF, orb' ⁻¹ᵁ U i := fun p _ => by
      have hp : orb'.base p ∈ (⨆ i : Fin mF, U i : X.Opens) := hcover trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
    have htop_eq : (orb'.appTop) s_j = (Scheme.ΓSpecIso ↧A).inv a_j := by
      refine (Spec ↧A).sheaf.eq_of_locally_eq' (fun i => orb' ⁻¹ᵁ U i) ⊤
        (fun i => homOfLE le_top) hcover_A _ _ fun i => ?_
      have hsq := orb'.naturality (homOfLE le_top : U i ⟶ ⊤).op
      have h1 := ConcreteCategory.congr_hom hsq s_j
      simp only [ConcreteCategory.comp_apply] at h1
      change (orb'.app (U i)) (X.presheaf.map (homOfLE le_top : U i ⟶ ⊤).op s_j) =
        (Spec ↧A).presheaf.map (homOfLE le_top : orb' ⁻¹ᵁ U i ⟶ ⊤).op ((orb'.appTop) s_j) at h1
      change (Spec ↧A).presheaf.map (homOfLE le_top : orb' ⁻¹ᵁ U i ⟶ ⊤).op ((orb'.appTop) s_j) =
        (Spec ↧A).presheaf.map (homOfLE le_top : orb' ⁻¹ᵁ U i ⟶ ⊤).op ((Scheme.ΓSpecIso ↧A).inv a_j)
      have hs_i : (X.presheaf.map (homOfLE le_top : U i ⟶ ⊤).op) s_j = t i := hs_j i
      rw [← h1, hs_i, hpull i]
    obtain ⟨c, hc⟩ := (algebraMap_globalSections_bijective_of_universallyClosed fX).2 s_j
    refine ⟨c, ?_⟩
    have hcomp_k : orb' ≫ fX = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
      change orb' ≫ ιX ≫ projSpaceToSpec k N = _
      rw [← Category.assoc, horb'_comp]
      exact projSpaceMorOfVec_toSpec _ _
    have hA_eq : ((Scheme.ΓSpecIso ↧A).inv) (algebraMap k A c) = (orb'.appTop) s_j := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))
      have happ := congrArg Scheme.Hom.appTop hcomp_k
      rw [Scheme.Hom.comp_appTop] at happ
      have h1 : CommRingCat.ofHom (algebraMap k A) ≫ (Scheme.ΓSpecIso ↧A).inv =
          (Scheme.ΓSpecIso ↧k).inv ≫ fX.appTop ≫ orb'.appTop := by
        rw [hnat, ← happ]
      have h2 := ConcreteCategory.congr_hom h1 c
      simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at h2
      rw [h2]
      exact congrArg (orb'.appTop) hc
    rw [htop_eq] at hA_eq
    exact ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso ↧A).inv).1 hA_eq).symm
  -- Step 7: Therefore `ρ₁(g) w₀ = w₀` for EVERY `g ∈ G(k)`, so `I_B = ⊥`!
  have hall_kill : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g := fun g => by
    rw [hfix g]
    ext j
    obtain ⟨c, hc⟩ := horb_const j
    have hg := eval_orbitCoord ρ₁ w₀ g j
    have h1 := eval_orbitCoord ρ₁ w₀ 1 j
    rw [hc, AlgHom.commutes] at hg h1
    rw [map_one] at h1
    exact hg.symm.trans h1
  rw [eq_bot_iff]
  intro a ha
  have hnil : IsNilpotent a :=
    isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => hall_kill (WithConv.toConv φ) a ha
  exact hnil.eq_zero

/-- **Central Maximal Torus Criterion**: if a connected linear algebraic group `G = Spec A` has a
maximal torus `I_T` that is CENTRAL in `G` (`centralizerIdeal k A I_T = ⊥`), then `G` is
**solvable**! -/
theorem isSolvable_of_central_maximalTorus {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)))
    (hT_max : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
      IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I_T → J = I_T)
    (hT_cent : centralizerIdeal k A I_T = ⊥) :
    Group.IsSolvable (WithConv (A →ₐ[k] k)) := by
  classical
  have hT_comm : ∀ g t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t → g * t * g⁻¹ = t := by
    intro g t ht
    have hkill : KillsIdeal k A (centralizerIdeal k A I_T) g := by
      rw [hT_cent]; intro a ha; rw [Ideal.mem_bot.mp ha, map_zero]
    have h1 := (killsIdeal_centralizerIdeal_iff k A I_T g).mp hkill k (AlgHom.id k k) t ht
    simpa using h1
  -- Since `T` is central, `T` is normal in `G`! Form the quotient `Ḡ = G / T = Spec Abar`.
  obtain ⟨Abar, _, _, _, _, incl, hinj, hsurj, hker_pts, _⟩ :=
    exists_affine_quotient_of_normal (k := k) (A := A) I_T (fun g t ht => by
      rw [hT_comm g t ht]; exact ht)
  have _ : IsDomain Abar := Function.Injective.isDomain incl.toAlgHom.toRingHom hinj
  -- Let `I_Bbar` be a Borel of `Ḡ`. We show every `bbar ∈ Bbar(k)` is unipotent!
  obtain ⟨I_Bbar, hBbar, _⟩ := exists_borelIdeal_and_conjugate_le (k := k) (A := Abar)
  obtain ⟨hBb_hopf, hBb_dom, hBb_solv, hBb_min⟩ := hBbar
  have hBbar_unip : ∀ bbar : WithConv (Abar →ₐ[k] k),
      KillsIdeal k Abar I_Bbar bbar → IsUnipotentPoint bbar := by
    intro bbar hbbar
    let bbar_Q : WithConv ((Abar ⧸ I_Bbar) →ₐ[k] k) :=
      WithConv.toConv (Ideal.Quotient.liftₐ I_Bbar bbar.ofConv hbbar)
    let bs_Q := jordanSemisimple bbar_Q
    let bu_Q := jordanUnipotent bbar_Q
    let bs' := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Bbar) bs_Q
    let bu' := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Bbar) bu_Q
    have hmul_b : bbar = bs' * bu' := by
      dsimp only [bs', bu']; rw [← map_mul, ← jordan_mul bbar_Q]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    suffices hbs_Q_one : bs_Q = 1 by
      have hbs1 : bs' = 1 := by simp [bs', hbs_Q_one]
      rw [hmul_b, hbs1, one_mul]
      exact isUnipotentPoint_kPointsPullHom _ (isUnipotentPoint_jordanUnipotent bbar_Q)
    have _ : Algebra.FiniteType k (Abar ⧸ I_Bbar) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Bbar) Ideal.Quotient.mk_surjective
    obtain ⟨I_SbQ, hSbQ_hopf, hSbQ_dom, hSbQ_tor, hbs_kill, _⟩ :=
      exists_maximalTorus_mem_of_solvable_semisimple (k := k) (A := Abar ⧸ I_Bbar) hBb_solv bs_Q
        (isSemisimplePoint_jordanSemisimple bbar_Q)
    let φS : Abar →ₐc[k] ((Abar ⧸ I_Bbar) ⧸ I_SbQ) :=
      (Bialgebra.Quotient.mkBialgHom I_SbQ).comp (Bialgebra.Quotient.mkBialgHom I_Bbar)
    let I_Sbar : Ideal Abar := RingHom.ker φS.toAlgHom.toRingHom
    have hSbar_hopf : I_Sbar.IsHopfIdeal k := isHopfIdeal_ker_bialgHom φS
    let eSbar_alg : (Abar ⧸ I_Sbar) ≃ₐ[k] ((Abar ⧸ I_Bbar) ⧸ I_SbQ) :=
      Ideal.quotientKerAlgEquivOfSurjective (f := φS.toAlgHom)
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    have hSbar_dom : IsDomain (Abar ⧸ I_Sbar) :=
      Function.Injective.isDomain eSbar_alg.toRingHom eSbar_alg.injective
    let eSbar : (Abar ⧸ I_Sbar) ≃ₐc[k] ((Abar ⧸ I_Bbar) ⧸ I_SbQ) :=
      { __ := eSbar_alg
        map_smul' := map_smul eSbar_alg
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (φS a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Sbar a)
          rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φS.counit_comp a
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eSbar_alg.toLinearMap eSbar_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_Sbar a)) =
            Coalgebra.comul (R := k) (φS a)
          rw [Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eSbar_alg.toLinearMap eSbar_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_Sbar).toLinearMap (Ideal.Quotient.mkₐ k I_Sbar).toLinearMap =
              TensorProduct.map φS.toLinearMap φS.toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          change (TensorProduct.map eSbar_alg.toLinearMap eSbar_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_Sbar).toLinearMap (Ideal.Quotient.mkₐ k I_Sbar).toLinearMap)
              (Coalgebra.comul (R := k) a) = _
          rw [hc]
          exact LinearMap.congr_fun φS.map_comp_comul a }
    obtain ⟨rS, ⟨eDS⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k)
      ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hSbQ_tor)
    let I_H : Ideal A := (Ideal.map incl.toAlgHom.toRingHom I_Sbar).radical
    obtain ⟨hH_hopf, hH_dom, hH_pts, _⟩ :=
      pullback_connected_of_connected_kernel (k := k) incl hsurj I_T hker_pts I_Sbar
    have hH_le_T : I_H ≤ I_T := by
      intro a ha
      have hnil : IsNilpotent (Ideal.Quotient.mk I_T a) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
        let t := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) (WithConv.toConv φ)
        have ht : KillsIdeal k A I_T t := fun x hx => by
          change φ (Ideal.Quotient.mk I_T x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        have h1 : WithConv.toConv (t.ofConv.comp incl.toAlgHom) = 1 := (hker_pts t).mpr ht
        have hkill_H : KillsIdeal k A I_H t := (hH_pts t).mpr (by
          change KillsIdeal k Abar I_Sbar (WithConv.toConv (t.ofConv.comp incl.toAlgHom))
          rw [h1]; intro y hy
          change algebraMap k k (Coalgebra.counit (R := k) y) = 0
          rw [Submodule.IsCoideal.counit_eq_zero (I := I_Sbar.restrictScalars k) hy, map_zero])
        exact hkill_H a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    have hH_solv : Group.IsSolvable (WithConv ((A ⧸ I_H) →ₐ[k] k)) := by
      let πH : WithConv ((A ⧸ I_H) →ₐ[k] k) →* WithConv ((Abar ⧸ I_Sbar) →ₐ[k] k) :=
        { toFun := fun x =>
            let g := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) x
            have hg : KillsIdeal k A I_H g := fun a ha => by
              change x.ofConv (Ideal.Quotient.mk I_H a) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
            WithConv.toConv (Ideal.Quotient.liftₐ I_Sbar (g.ofConv.comp incl.toAlgHom) ((hH_pts g).mp hg))
          map_one' := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
            change (1 : WithConv (A →ₐ[k] k)).ofConv (incl b) = _
            change algebraMap k k (Coalgebra.counit (R := k) (incl b)) =
              algebraMap k k (Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Sbar b))
            rw [Bialgebra.Quotient.counit_mk]; exact congrArg (algebraMap k k) (LinearMap.congr_fun incl.counit_comp b)
          map_mul' := fun x₁ x₂ => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
            let g₁ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) x₁
            let g₂ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) x₂
            have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv
              (map_mul (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H)) x₁ x₂)) (incl b)
            change (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) (x₁ * x₂)).ofConv (incl b) = _
            rw [h1]
            have hmul_pull := AlgHom.congr_fun (congrArg WithConv.ofConv (map_mul (kPointsPullHom (k := k) incl) g₁ g₂)) b
            change (kPointsPullHom (k := k) incl (g₁ * g₂)).ofConv b = _
            rw [hmul_pull]
            let y₁ : WithConv ((Abar ⧸ I_Sbar) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_Sbar (g₁.ofConv.comp incl.toAlgHom) ((hH_pts g₁).mp (fun a ha => by
              change x₁.ofConv (Ideal.Quotient.mk I_H a) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])))
            let y₂ : WithConv ((Abar ⧸ I_Sbar) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_Sbar (g₂.ofConv.comp incl.toAlgHom) ((hH_pts g₂).mp (fun a ha => by
              change x₂.ofConv (Ideal.Quotient.mk I_H a) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])))
            have hpull_eq : kPointsPullHom (k := k) incl g₁ * kPointsPullHom (k := k) incl g₂ =
                kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Sbar) (y₁ * y₂) := by
              rw [map_mul]; rfl
            exact AlgHom.congr_fun (congrArg WithConv.ofConv hpull_eq) b }
      have hSbar_comm : ∀ u v : WithConv ((Abar ⧸ I_Sbar) →ₐ[k] k), u * v = v * u := by
        intro u v
        let f := kPointsPullHom (k := k) (eSbar.trans eDS).symm.toBialgHom
        have hfinj : Function.Injective f := fun a b hab => by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hab) ((eSbar.trans eDS) z)
          change a.ofConv ((eSbar.trans eDS).symm ((eSbar.trans eDS) z)) =
            b.ofConv ((eSbar.trans eDS).symm ((eSbar.trans eDS) z)) at h1
          rwa [(eSbar.trans eDS).symm_apply_apply] at h1
        have hdiag_comm : ∀ x y : WithConv (DiagHopf k (DiagM rS) →ₐ[k] k), x * y = y * x := by
          intro x y
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro p
          induction p using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
          | single m c =>
            have hc1 : AddMonoidAlgebra.single m c = c • AddMonoidAlgebra.single m (1 : k) := by
              rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [hc1, map_smul, map_smul]
            congr 1
            change (LinearMap.mul' k k) (TensorProduct.map x.ofConv.toLinearMap y.ofConv.toLinearMap
                (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k)))) =
              (LinearMap.mul' k k) (TensorProduct.map y.ofConv.toLinearMap x.ofConv.toLinearMap
                (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k))))
            rw [AddMonoidAlgebra.comul_single]
            change (LinearMap.mul' k k) (TensorProduct.map x.ofConv.toLinearMap y.ofConv.toLinearMap
                ((TensorProduct.map (AddMonoidAlgebra.lsingle m) (AddMonoidAlgebra.lsingle m)) ((1 : k) ⊗ₜ[k] (1 : k)))) =
              (LinearMap.mul' k k) (TensorProduct.map y.ofConv.toLinearMap x.ofConv.toLinearMap
                ((TensorProduct.map (AddMonoidAlgebra.lsingle m) (AddMonoidAlgebra.lsingle m)) ((1 : k) ⊗ₜ[k] (1 : k))))
            simp only [TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply, LinearMap.mul'_apply]
            ring
        apply hfinj; rw [map_mul, map_mul]; exact hdiag_comm (f u) (f v)
      have _ : Group.IsSolvable πH.ker := by
        refine Group.isSolvable_of_comm fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => Subtype.ext ?_
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        let g₁ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) x₁
        let g₂ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) x₂
        have hg₁_T : KillsIdeal k A I_T g₁ := (hker_pts g₁).mp (by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hx₁) (Ideal.Quotient.mk I_Sbar b)
          change g₁.ofConv (incl b) = algebraMap k k (Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Sbar b)) at h1
          rw [Bialgebra.Quotient.counit_mk] at h1
          exact h1)
        have hcomm : g₁ * g₂ = g₂ * g₁ := by
          have := hT_comm g₂ g₁ hg₁_T
          calc g₁ * g₂ = (g₂ * g₁ * g₂⁻¹) * g₂ := by rw [this]
            _ = g₂ * g₁ := by group
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hcomm) a
        change (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) (x₁ * x₂)).ofConv a =
          (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) (x₂ * x₁)).ofConv a
        rw [map_mul, map_mul]; exact h1
      have _ : Group.IsSolvable πH.range :=
        Group.isSolvable_of_comm fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (hSbar_comm a b)
      exact Group.isSolvable_of_ker_le_range πH.ker.subtype πH.rangeRestrict (by
        intro x hx; simp only [MonoidHom.mem_ker] at hx
        exact ⟨⟨x, by
          change πH x = 1
          exact congrArg Subtype.val hx⟩, rfl⟩)
    let J_T : Ideal (A ⧸ I_H) := Ideal.map (Ideal.Quotient.mk I_H) I_T
    let qT : (A ⧸ I_H) →ₐc[k] (A ⧸ I_T) :=
      { __ := Ideal.Quotient.factorₐ k hH_le_T
        map_smul' := map_smul (Ideal.Quotient.factorₐ k hH_le_T)
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk I_H a)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map (Ideal.Quotient.factorₐ k hH_le_T).toLinearMap
              (Ideal.Quotient.factorₐ k hH_le_T).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_H a)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map (Ideal.Quotient.factorₐ k hH_le_T).toLinearMap
              (Ideal.Quotient.factorₐ k hH_le_T).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
    have hker_JT : RingHom.ker qT.toAlgHom.toRingHom = J_T := by
      ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk I_T a = 0 ↔ Ideal.Quotient.mk I_H a ∈ J_T
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      constructor
      · intro ha; exact ⟨a, ha, rfl⟩
      · rintro ⟨b, hb, hba⟩
        have hdiff : b - a ∈ I_H := Ideal.Quotient.eq.mp hba
        have : a = b - (b - a) := by ring
        rw [this]; exact I_T.sub_mem hb (hH_le_T hdiff)
    have hJT_hopf : J_T.IsHopfIdeal k := hker_JT ▸ isHopfIdeal_ker_bialgHom qT
    let eJT_alg : ((A ⧸ I_H) ⧸ J_T) ≃ₐ[k] (A ⧸ I_T) :=
      Ideal.quotientEquivAlgOfEq k hker_JT.symm |>.trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := qT.toAlgHom) (Ideal.Quotient.factor_surjective hH_le_T))
    have hJT_dom : IsDomain ((A ⧸ I_H) ⧸ J_T) :=
      Function.Injective.isDomain eJT_alg.toRingHom eJT_alg.injective
    let eJT : ((A ⧸ I_H) ⧸ J_T) ≃ₐc[k] (A ⧸ I_T) :=
      { __ := eJT_alg
        map_smul' := map_smul eJT_alg
        counit_comp := by
          apply LinearMap.ext; intro z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a))
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a))) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
    obtain ⟨rT, ⟨eDT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT
    have hJT_tor : IsTorus k ((Spec ↧((A ⧸ I_H) ⧸ J_T)).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJT.trans eDT))
    have hJT_max : ∀ (K : Ideal (A ⧸ I_H)) [K.IsHopfIdeal k] [IsDomain ((A ⧸ I_H) ⧸ K)],
        IsTorus k ((Spec ↧((A ⧸ I_H) ⧸ K)).asOver (Spec ↧k)) → K ≤ J_T → K = J_T := by
      intro K _ _ hKT hK_le
      let K_A : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H) K
      let φK : A →ₐc[k] ((A ⧸ I_H) ⧸ K) :=
        (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I_H)
      have hkerKA : RingHom.ker φK.toAlgHom.toRingHom = K_A := by
        ext a; exact Ideal.Quotient.eq_zero_iff_mem
      have hKA_hopf : K_A.IsHopfIdeal k := hkerKA ▸ isHopfIdeal_ker_bialgHom φK
      let eKA_alg : (A ⧸ K_A) ≃ₐ[k] ((A ⧸ I_H) ⧸ K) :=
        Ideal.quotientEquivAlgOfEq k hkerKA.symm |>.trans
          (Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom)
            (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
      have hKA_dom : IsDomain (A ⧸ K_A) :=
        Function.Injective.isDomain eKA_alg.toRingHom eKA_alg.injective
      let eKA : (A ⧸ K_A) ≃ₐc[k] ((A ⧸ I_H) ⧸ K) :=
        { __ := eKA_alg
          map_smul' := map_smul eKA_alg
          counit_comp := by
            apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            change Coalgebra.counit (R := k) (φK a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk K_A a)
            rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φK.counit_comp a
          map_comp_comul := by
            apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            simp only [LinearMap.comp_apply]
            change TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk K_A a)) =
              Coalgebra.comul (R := k) (φK a)
            rw [Bialgebra.Quotient.comul_mk]
            have hc : TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k K_A).toLinearMap (Ideal.Quotient.mkₐ k K_A).toLinearMap =
                TensorProduct.map φK.toLinearMap φK.toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k K_A).toLinearMap (Ideal.Quotient.mkₐ k K_A).toLinearMap)
                (Coalgebra.comul (R := k) a) = _
            rw [hc]
            exact LinearMap.congr_fun φK.map_comp_comul a }
      obtain ⟨rK, ⟨eDK⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hKT
      have hKA_tor : IsTorus k ((Spec ↧(A ⧸ K_A)).asOver (Spec ↧k)) :=
        (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eKA.trans eDK))
      have hKA_le : K_A ≤ I_T := fun a ha => by
        have h1 : Ideal.Quotient.mk I_H a ∈ J_T := hK_le ha
        rw [← hker_JT] at h1; exact Ideal.Quotient.eq_zero_iff_mem.mp h1
      have hKA_eq : K_A = I_T := hT_max K_A hKA_tor hKA_le
      apply le_antisymm hK_le
      intro z hz; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← hker_JT] at hz
      have ha : a ∈ I_T := Ideal.Quotient.eq_zero_iff_mem.mp hz
      rw [← hKA_eq] at ha; exact ha
    obtain ⟨g, hg⟩ := hsurj bs'
    have hg_H : KillsIdeal k A I_H g := (hH_pts g).mpr (by
      change KillsIdeal k Abar I_Sbar (WithConv.toConv (g.ofConv.comp incl.toAlgHom))
      rw [hg]; intro b hb
      have h0 : φS b = 0 := hb
      exact hbs_kill (Ideal.Quotient.mk I_Bbar b) (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    let hH : WithConv ((A ⧸ I_H) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_H g.ofConv hg_H)
    let hs_H := jordanSemisimple hH
    let hu_H := jordanUnipotent hH
    have _ : Algebra.FiniteType k (A ⧸ I_H) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
    obtain ⟨J'₀, hJ'₀_hopf, hJ'₀_dom, hJ'₀_tor, hhs_J'₀, _⟩ :=
      exists_maximalTorus_mem_of_solvable_semisimple (k := k) (A := A ⧸ I_H) hH_solv hs_H
        (isSemisimplePoint_jordanSemisimple hH)
    obtain ⟨J', hJ'_hopf, hJ'_dom, hJ'_tor, hJ'_le, hJ'_max⟩ :=
      exists_maximalTorus_le (k := k) J'₀ ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ'₀_tor)
    have hhs_J' : KillsIdeal k (A ⧸ I_H) J' hs_H := fun z hz => hhs_J'₀ z (hJ'_le hz)
    obtain ⟨uH, _, huH⟩ :=
      maximalTori_conjugate_in_solvable_of_maximal hH_solv J' hJ'_tor hJ'_max J_T hJT_tor hJT_max
    have hhs_JT : KillsIdeal k (A ⧸ I_H) J_T hs_H := by
      have h1 : KillsIdeal k (A ⧸ I_H) J_T (uH⁻¹ * hs_H * uH) := by
        intro z hz
        have hcomp2 := AlgHom.congr_fun (comp_conjAlgEquiv_symm hs_H uH) z
        rw [← hcomp2]
        have hmem : (conjAlgEquiv uH).symm z ∈ J' := by
          rw [← huH]
          change conjAlgEquiv uH ((conjAlgEquiv uH).symm z) ∈ J_T
          rwa [AlgEquiv.apply_symm_apply]
        exact hhs_J' _ hmem
      let t0 := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) (uH⁻¹ * hs_H * uH)
      let g_u := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) uH
      have ht0_T : KillsIdeal k A I_T t0 := fun a ha =>
        h1 (Ideal.Quotient.mk I_H a) (Ideal.mem_map_of_mem _ ha)
      have hcomm_u := hT_comm g_u t0 ht0_T
      have hhs_eq_t0 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H = t0 := by
        have h2 : g_u * t0 * g_u⁻¹ = kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H := by
          dsimp only [t0, g_u]; rw [← map_inv, ← map_mul, ← map_mul]; congr 1; group
        exact h2.symm.trans hcomm_u
      intro z hz
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      change (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H).ofConv a = 0
      rw [hhs_eq_t0]; exact ht0_T a ha
    have hhs_incl : WithConv.toConv ((kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H).ofConv.comp incl.toAlgHom) = 1 :=
      (hker_pts _).mpr (fun a ha => hhs_JT (Ideal.Quotient.mk I_H a) (Ideal.mem_map_of_mem _ ha))
    have hbs'_unip : IsUnipotentPoint bs' := by
      have hg_eq : g = kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H *
          kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hu_H := by
        rw [← map_mul, ← jordan_mul hH]
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      have hbs'_eq : bs' = kPointsPullHom (k := k) incl
          (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hu_H) := by
        rw [← hg]
        change kPointsPullHom (k := k) incl g = _
        rw [hg_eq, map_mul]
        have h1 : kPointsPullHom (k := k) incl (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H) = 1 :=
          hhs_incl
        rw [h1, one_mul]
      rw [hbs'_eq]
      exact isUnipotentPoint_kPointsPullHom _
        (isUnipotentPoint_kPointsPullHom _ (isUnipotentPoint_jordanUnipotent hH))
    have hbs'_one : bs' = 1 :=
      eq_one_of_isSemisimplePoint_of_isUnipotentPoint
        (isSemisimplePoint_kPointsPullHom _ (isSemisimplePoint_jordanSemisimple bbar_Q)) hbs'_unip
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hbs'_one) b
    change bs_Q.ofConv (Ideal.Quotient.mk I_Bbar b) = algebraMap k k (Coalgebra.counit (R := k) b) at h1
    change bs_Q.ofConv (Ideal.Quotient.mk I_Bbar b) =
      algebraMap k k (Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Bbar b))
    rw [Bialgebra.Quotient.counit_mk]; exact h1
  have hIBbar_bot : I_Bbar = ⊥ :=
    isUnipotent_of_trivial_maximalTorus I_Bbar ⟨hBb_hopf, hBb_dom, hBb_solv, hBb_min⟩ hBbar_unip
  have _ : Group.IsSolvable (WithConv (Abar →ₐ[k] k)) := by
    let eBotAlg : (Abar ⧸ (⊥ : Ideal Abar)) ≃ₐ[k] Abar :=
      AlgEquiv.ofCommutes (RingEquiv.quotientBot Abar) (fun _ => rfl)
    let eB_alg : Abar ≃ₐ[k] (Abar ⧸ I_Bbar) :=
      eBotAlg.symm.trans (Ideal.quotientEquivAlgOfEq k hIBbar_bot.symm)
    let eB : Abar ≃ₐc[k] (Abar ⧸ I_Bbar) :=
      { __ := eB_alg
        map_smul' := map_smul eB_alg
        counit_comp := by
          apply LinearMap.ext; intro a
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Bbar a) = Coalgebra.counit (R := k) a
          rw [Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro a
          simp only [LinearMap.comp_apply]
          change TensorProduct.map (Ideal.Quotient.mkₐ k I_Bbar).toLinearMap
              (Ideal.Quotient.mkₐ k I_Bbar).toLinearMap (Coalgebra.comul (R := k) a) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I_Bbar a)
          rw [Bialgebra.Quotient.comul_mk] }
    exact Group.isSolvable_of_surjective (f := kPointsPullHom (k := k) eB.toBialgHom) fun y =>
      ⟨kPointsPullHom (k := k) eB.symm.toBialgHom y, by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        change y.ofConv (eB.symm (eB z)) = y.ofConv z; rw [eB.symm_apply_apply]⟩
  let π := kPointsPullHom (k := k) incl
  have _ : Group.IsSolvable π.ker :=
    Group.isSolvable_of_comm fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => Subtype.ext (by
      have ht₁ : KillsIdeal k A I_T g₁ := (hker_pts g₁).mp hg₁
      have := hT_comm g₂ g₁ ht₁
      calc g₁ * g₂ = (g₂ * g₁ * g₂⁻¹) * g₂ := by rw [this]
        _ = g₂ * g₁ := by group)
  exact Group.isSolvable_of_ker_le_range π.ker.subtype π (by intro x hx; exact ⟨⟨x, hx⟩, rfl⟩)

/-- **Centralizer of a Maximal Torus is Connected Solvable**: for any connected linear algebraic
group `G = Spec A` and any maximal torus `I_T` of `G`, the centralizer `C_G(T) = Spec (A ⧸ C)`
is connected (`IsDomain (A ⧸ centralizerIdeal k A I_T)`) and **solvable**! -/
theorem centralizer_maximalTorus_solvable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)))
    (hT_max : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
      IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I_T → J = I_T) :
    let I_C := centralizerIdeal k A I_T
    IsDomain (A ⧸ I_C) ∧ Group.IsSolvable (WithConv ((A ⧸ I_C) →ₐ[k] k)) := by
  classical
  let I_C := centralizerIdeal k A I_T
  have hC_dom : IsDomain (A ⧸ I_C) := isDomain_centralizer_of_isTorus I_T hT
  have _ : Algebra.FiniteType k (A ⧸ I_C) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C) Ideal.Quotient.mk_surjective
  -- `T` is commutative, so `I_C ≤ I_T`!
  have hC_le_T : I_C ≤ I_T := by
    intro a ha
    have hnil : IsNilpotent (Ideal.Quotient.mk I_T a) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let t := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) (WithConv.toConv φ)
      have hcomm : KillsIdeal k A I_C t :=
        (killsIdeal_centralizerIdeal_iff k A I_T t).mpr fun T' _ _ ψ h hh => by
          obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT
          let φT : A →ₐc[k] DiagHopf k (DiagM r) :=
            eD.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
          let tT : WithConv (DiagHopf k (DiagM r) →ₐ[k] T') :=
            WithConv.toConv (ψ.comp (φ.comp eD.symm.toBialgHom.toAlgHom))
          let hT' : WithConv (DiagHopf k (DiagM r) →ₐ[k] T') :=
            WithConv.toConv ((Ideal.Quotient.liftₐ I_T h.ofConv hh).comp eD.symm.toBialgHom.toAlgHom)
          have hdiag_comm : ∀ u v : WithConv (DiagHopf k (DiagM r) →ₐ[k] T'), u * v = v * u := by
            intro u v; apply WithConv.ofConv_injective; apply AlgHom.ext; intro p
            induction p using AddMonoidAlgebra.induction_linear with
            | zero => simp
            | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
            | single m c =>
              have hc1 : AddMonoidAlgebra.single m c = c • AddMonoidAlgebra.single m (1 : k) := by
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
              rw [hc1, map_smul, map_smul]
              congr 1
              change (LinearMap.mul' k T') (TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap
                  (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k)))) =
                (LinearMap.mul' k T') (TensorProduct.map v.ofConv.toLinearMap u.ofConv.toLinearMap
                  (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k))))
              rw [AddMonoidAlgebra.comul_single]
              change (LinearMap.mul' k T') (TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap
                  ((TensorProduct.map (AddMonoidAlgebra.lsingle m) (AddMonoidAlgebra.lsingle m)) ((1 : k) ⊗ₜ[k] (1 : k)))) =
                (LinearMap.mul' k T') (TensorProduct.map v.ofConv.toLinearMap u.ofConv.toLinearMap
                  ((TensorProduct.map (AddMonoidAlgebra.lsingle m) (AddMonoidAlgebra.lsingle m)) ((1 : k) ⊗ₜ[k] (1 : k))))
              simp only [TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply, LinearMap.mul'_apply]
              exact mul_comm _ _
          have hpull_mul : ∀ u v : WithConv (DiagHopf k (DiagM r) →ₐ[k] T'),
              WithConv.toConv (u.ofConv.comp φT.toAlgHom) * WithConv.toConv (v.ofConv.comp φT.toAlgHom) =
                WithConv.toConv ((u * v).ofConv.comp φT.toAlgHom) := fun u v => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
            have hcomul := LinearMap.congr_fun φT.map_comp_comul x
            simp only [LinearMap.comp_apply] at hcomul
            change (LinearMap.mul' k T') (TensorProduct.map (u.ofConv.comp φT.toAlgHom).toLinearMap
                (v.ofConv.comp φT.toAlgHom).toLinearMap (Coalgebra.comul (R := k) x)) =
              (LinearMap.mul' k T') (TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap
                (Coalgebra.comul (R := k) (φT x)))
            have htm : TensorProduct.map (u.ofConv.comp φT.toAlgHom).toLinearMap
                (v.ofConv.comp φT.toAlgHom).toLinearMap =
                TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap ∘ₗ
                TensorProduct.map φT.toLinearMap φT.toLinearMap := by
              apply TensorProduct.ext'; intro a₁ a₂; rfl
            rw [htm, LinearMap.comp_apply, hcomul]; rfl
          have hpull_inv : ∀ u : WithConv (DiagHopf k (DiagM r) →ₐ[k] T'),
              (WithConv.toConv (u.ofConv.comp φT.toAlgHom))⁻¹ =
                WithConv.toConv (u⁻¹.ofConv.comp φT.toAlgHom) := fun u => by
            apply mul_left_cancel (a := WithConv.toConv (u.ofConv.comp φT.toAlgHom))
            rw [mul_inv_cancel, hpull_mul, mul_inv_cancel]
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
            change algebraMap k T' (Coalgebra.counit (R := k) x) =
              algebraMap k T' (Coalgebra.counit (R := k) (φT x))
            exact congrArg (algebraMap k T') (LinearMap.congr_fun φT.counit_comp x).symm
          have h1 : WithConv.toConv (ψ.comp t.ofConv) = WithConv.toConv (tT.ofConv.comp φT.toAlgHom) := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
            change ψ (φ (Ideal.Quotient.mk I_T x)) = ψ (φ (eD.symm (eD (Ideal.Quotient.mk I_T x))))
            rw [eD.symm_apply_apply]
          have h2 : h = WithConv.toConv (hT'.ofConv.comp φT.toAlgHom) := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
            change h.ofConv x = (Ideal.Quotient.liftₐ I_T h.ofConv hh) (eD.symm (eD (Ideal.Quotient.mk I_T x)))
            rw [eD.symm_apply_apply]; rfl
          rw [h1, h2, hpull_inv, hpull_mul, hpull_mul, hdiag_comm tT hT', mul_inv_cancel_right hT' tT]
      exact hcomm a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  let J_T : Ideal (A ⧸ I_C) := Ideal.map (Ideal.Quotient.mk I_C) I_T
  let qT : (A ⧸ I_C) →ₐc[k] (A ⧸ I_T) :=
    { __ := Ideal.Quotient.factorₐ k hC_le_T
      map_smul' := map_smul (Ideal.Quotient.factorₐ k hC_le_T)
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk I_C a)
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map (Ideal.Quotient.factorₐ k hC_le_T).toLinearMap
            (Ideal.Quotient.factorₐ k hC_le_T).toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_C a)) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map (Ideal.Quotient.factorₐ k hC_le_T).toLinearMap
            (Ideal.Quotient.factorₐ k hC_le_T).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  have hker_JT : RingHom.ker qT.toAlgHom.toRingHom = J_T := by
    ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk I_T a = 0 ↔ Ideal.Quotient.mk I_C a ∈ J_T
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · intro ha; exact ⟨a, ha, rfl⟩
    · rintro ⟨b, hb, hba⟩
      have hdiff : b - a ∈ I_C := Ideal.Quotient.eq.mp hba
      have : a = b - (b - a) := by ring
      rw [this]; exact I_T.sub_mem hb (hC_le_T hdiff)
  have hJT_hopf : J_T.IsHopfIdeal k := hker_JT ▸ isHopfIdeal_ker_bialgHom qT
  let eJT_alg : ((A ⧸ I_C) ⧸ J_T) ≃ₐ[k] (A ⧸ I_T) :=
    Ideal.quotientEquivAlgOfEq k hker_JT.symm |>.trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := qT.toAlgHom) (Ideal.Quotient.factor_surjective hC_le_T))
  have hJT_dom : IsDomain ((A ⧸ I_C) ⧸ J_T) :=
    Function.Injective.isDomain eJT_alg.toRingHom eJT_alg.injective
  let eJT : ((A ⧸ I_C) ⧸ J_T) ≃ₐc[k] (A ⧸ I_T) :=
    { __ := eJT_alg
      map_smul' := map_smul eJT_alg
      counit_comp := by
        apply LinearMap.ext; intro z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_C a))
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [LinearMap.comp_apply]
        change TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_C a))) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  obtain ⟨rT, ⟨eDT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT
  have hJT_tor : IsTorus k ((Spec ↧((A ⧸ I_C) ⧸ J_T)).asOver (Spec ↧k)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJT.trans eDT))
  have hJT_max : ∀ (K : Ideal (A ⧸ I_C)) [K.IsHopfIdeal k] [IsDomain ((A ⧸ I_C) ⧸ K)],
      IsTorus k ((Spec ↧((A ⧸ I_C) ⧸ K)).asOver (Spec ↧k)) → K ≤ J_T → K = J_T := by
    intro K _ _ hKT hK_le
    let K_A : Ideal A := Ideal.comap (Ideal.Quotient.mk I_C) K
    let φK : A →ₐc[k] ((A ⧸ I_C) ⧸ K) :=
      (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I_C)
    have hkerKA : RingHom.ker φK.toAlgHom.toRingHom = K_A := by
      ext a; exact Ideal.Quotient.eq_zero_iff_mem
    have hKA_hopf : K_A.IsHopfIdeal k := hkerKA ▸ isHopfIdeal_ker_bialgHom φK
    let eKA_alg : (A ⧸ K_A) ≃ₐ[k] ((A ⧸ I_C) ⧸ K) :=
      Ideal.quotientEquivAlgOfEq k hkerKA.symm |>.trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom)
          (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
    have hKA_dom : IsDomain (A ⧸ K_A) :=
      Function.Injective.isDomain eKA_alg.toRingHom eKA_alg.injective
    let eKA : (A ⧸ K_A) ≃ₐc[k] ((A ⧸ I_C) ⧸ K) :=
      { __ := eKA_alg
        map_smul' := map_smul eKA_alg
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (φK a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk K_A a)
          rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φK.counit_comp a
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk K_A a)) =
            Coalgebra.comul (R := k) (φK a)
          rw [Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k K_A).toLinearMap (Ideal.Quotient.mkₐ k K_A).toLinearMap =
              TensorProduct.map φK.toLinearMap φK.toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          change (TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k K_A).toLinearMap (Ideal.Quotient.mkₐ k K_A).toLinearMap)
              (Coalgebra.comul (R := k) a) = _
          rw [hc]
          exact LinearMap.congr_fun φK.map_comp_comul a }
    obtain ⟨rK, ⟨eDK⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hKT
    have hKA_tor : IsTorus k ((Spec ↧(A ⧸ K_A)).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eKA.trans eDK))
    have hKA_le : K_A ≤ I_T := fun a ha => by
      have h1 : Ideal.Quotient.mk I_C a ∈ J_T := hK_le ha
      rw [← hker_JT] at h1; exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hKA_eq : K_A = I_T := hT_max K_A hKA_tor hKA_le
    apply le_antisymm hK_le
    intro z hz; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← hker_JT] at hz
    have ha : a ∈ I_T := Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [← hKA_eq] at ha; exact ha
  have hJT_cent : centralizerIdeal k (A ⧸ I_C) J_T = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    have hnil : IsNilpotent z := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let gC : WithConv ((A ⧸ I_C) →ₐ[k] k) := WithConv.toConv φ
      have hkill : KillsIdeal k (A ⧸ I_C) (centralizerIdeal k (A ⧸ I_C) J_T) gC := by
        rw [killsIdeal_centralizerIdeal_iff]
        intro T' _ _ ψ h hh
        let gA : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_C) gC
        have hgA : KillsIdeal k A I_C gA := fun a ha => by
          change φ (Ideal.Quotient.mk I_C a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        let hA : WithConv (A →ₐ[k] T') := WithConv.toConv (h.ofConv.comp (Ideal.Quotient.mkₐ k I_C))
        have hhA : KillsIdeal k A I_T hA := fun a ha =>
          hh (Ideal.Quotient.mk I_C a) (Ideal.mem_map_of_mem _ ha)
        have hcommA := (killsIdeal_centralizerIdeal_iff k A I_T gA).mp hgA T' ψ hA hhA
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro w
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hcommA) a
        have hpull_mul : ∀ u v : WithConv ((A ⧸ I_C) →ₐ[k] T'),
            WithConv.toConv (u.ofConv.comp (Ideal.Quotient.mkₐ k I_C)) *
              WithConv.toConv (v.ofConv.comp (Ideal.Quotient.mkₐ k I_C)) =
              WithConv.toConv ((u * v).ofConv.comp (Ideal.Quotient.mkₐ k I_C)) := fun u v => by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
          simp only [AlgHom.convMul_def, AlgHom.comp_apply]
          have htm : TensorProduct.map (u.ofConv.comp (Ideal.Quotient.mkₐ k I_C)).toLinearMap
              (v.ofConv.comp (Ideal.Quotient.mkₐ k I_C)).toLinearMap =
              TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          change (LinearMap.mul' k T') (TensorProduct.map (u.ofConv.comp (Ideal.Quotient.mkₐ k I_C)).toLinearMap
              (v.ofConv.comp (Ideal.Quotient.mkₐ k I_C)).toLinearMap (Coalgebra.comul (R := k) x)) =
            (LinearMap.mul' k T') ((TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap)
                (Coalgebra.comul (R := k) x))
          rw [htm]
        have hpull_inv : ∀ u : WithConv ((A ⧸ I_C) →ₐ[k] T'),
            (WithConv.toConv (u.ofConv.comp (Ideal.Quotient.mkₐ k I_C)))⁻¹ =
              WithConv.toConv (u⁻¹.ofConv.comp (Ideal.Quotient.mkₐ k I_C)) := fun u => by
          apply mul_left_cancel (a := WithConv.toConv (u.ofConv.comp (Ideal.Quotient.mkₐ k I_C)))
          rw [mul_inv_cancel, hpull_mul, mul_inv_cancel]
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
          change algebraMap k T' (Coalgebra.counit (R := k) x) =
            algebraMap k T' (Coalgebra.counit (R := k) (Ideal.Quotient.mk I_C x))
          rw [Bialgebra.Quotient.counit_mk]
        have hp_eq : WithConv.toConv (ψ.comp gA.ofConv) =
            WithConv.toConv ((WithConv.toConv (ψ.comp gC.ofConv)).ofConv.comp (Ideal.Quotient.mkₐ k I_C)) := rfl
        rw [hp_eq, hpull_inv, hpull_mul, hpull_mul] at h1
        exact h1
      exact hkill z hz
    exact hnil.eq_zero
  exact ⟨hC_dom, isSolvable_of_central_maximalTorus J_T hJT_tor hJT_max hJT_cent⟩

/-! ### Piece 3D: Closedness of `⋃_{h ∈ G(k)} h B(k) h⁻¹` via `ℙ^N_A ⟶ Spec A` -/

omit [IsAlgClosed k] in
private lemma projMap_congr_aux {R S σ τ : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    [CommRing S] [SetLike τ S] [AddSubgroupClass τ S]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    {f g : 𝒜 →+*ᵍ ℬ} (h : f = g) (hf : ℬ₊ ≤ 𝒜₊.map f) (hg : ℬ₊ ≤ 𝒜₊.map g) :
    Proj.map f hf = Proj.map g hg := by
  subst h; rfl

omit [IsAlgClosed k] in
/-- Any nonempty closed subset of a Noetherian `T₀` topological space (e.g. a Noetherian scheme)
contains a closed point. -/
private lemma exists_closedPoint_mem_of_isClosed_nonempty {X : Type u} [TopologicalSpace X]
    [T0Space X] [TopologicalSpace.NoetherianSpace X]
    {C : Set X} (hC_cl : IsClosed C) (hC_ne : C.Nonempty) :
    ∃ x₀ ∈ C, IsClosed ({x₀} : Set X) := by
  have hmin := (wellFounded_lt (α := TopologicalSpace.Closeds X)).has_min
    { S : TopologicalSpace.Closeds X | (S : Set X) ⊆ C ∧ (S : Set X).Nonempty }
    ⟨⟨C, hC_cl⟩, Set.Subset.rfl, hC_ne⟩
  obtain ⟨S, ⟨hSC, ⟨x₀, hx₀S⟩⟩, hS_min⟩ := hmin
  refine ⟨x₀, hSC hx₀S, ?_⟩
  have hcl_eq : ∀ y ∈ (S : Set X), closure ({y} : Set X) = (S : Set X) := fun y hy => by
    let Cy : TopologicalSpace.Closeds X := ⟨closure ({y} : Set X), isClosed_closure⟩
    have hCy_le : Cy ≤ S := S.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)
    have hCy_eq : Cy = S := by
      by_contra hne
      exact hS_min Cy ⟨(SetLike.coe_subset_coe.mpr hCy_le).trans hSC, ⟨y, subset_closure rfl⟩⟩
        (lt_of_le_of_ne hCy_le hne)
    exact congrArg SetLike.coe hCy_eq
  have hsing : closure ({x₀} : Set X) = {x₀} := by
    ext y; constructor
    · intro hy
      by_contra hy_ne
      have hyS : y ∈ (S : Set X) := hcl_eq x₀ hx₀S ▸ hy
      have hx_in_y : x₀ ∈ closure ({y} : Set X) := (hcl_eq y hyS).symm ▸ hx₀S
      have hspec1 : y ⤳ x₀ := specializes_iff_mem_closure.mpr hx_in_y
      have hspec2 : x₀ ⤳ y := specializes_iff_mem_closure.mpr hy
      exact hy_ne (Set.mem_singleton_iff.mpr (hspec1.antisymm hspec2).eq)
    · intro hy; exact subset_closure hy
  rw [← hsing]; exact isClosed_closure

omit [IsAlgClosed k] in
/-- Scaling a nonzero vector `v` by a nonzero scalar `c ∈ kˣ` leaves the scheme morphism
`projPoint k N v hv : Spec ↧k ⟶ projSpace k N` unchanged. -/
lemma projPoint_smul {N : ℕ} (c : k) (hc : c ≠ 0) (v : Fin (N + 1) → k) (hv : v ≠ 0)
    (hcv : c • v ≠ 0 := smul_ne_zero hc hv) :
    projPoint k N (c • v) hcv = projPoint k N v hv := by
  let Mc : Matrix.GeneralLinearGroup (Fin 1) k :=
    ⟨Matrix.of fun _ _ => c, Matrix.of fun _ _ => c⁻¹,
      by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hc],
      by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, inv_mul_cancel₀ hc]⟩
  have hsc_id : projSpaceAct (k := k) Mc = 𝟙 (projSpace k 0) := by
    have hspec : projSpaceAct (k := k) Mc ≫ projSpaceToSpec k 0 = 𝟙 (projSpace k 0) ≫ projSpaceToSpec k 0 := by
      rw [projSpaceAct_toSpec, Category.id_comp]
    exact (cancel_mono (projSpaceToSpec k 0)).mp hspec
  have hvec_comp : (projActGradedHom Mc).comp (projVecGradedHom (k := k) v) =
      projVecGradedHom (k := k) (c • v) := by
    apply GradedRingHom.ext; intro p
    rw [GradedRingHom.comp_apply, projActGradedHom_apply, projVecGradedHom_apply, projVecGradedHom_apply]
    induction p using MvPolynomial.induction_on with
    | C r => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      congr 1
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
        Pi.smul_apply, smul_eq_mul, Mc, Matrix.of_apply]
      rw [Fin.sum_univ_one]
      ring
  have hv_span : Ideal.span (Set.range v) = ⊤ := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    rw [Ideal.eq_top_iff_one, show (1 : k) = (v i)⁻¹ * v i from (inv_mul_cancel₀ hi).symm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hcv_span : Ideal.span (Set.range (c • v)) = ⊤ := by
    obtain ⟨i, hi⟩ : ∃ i, (c • v) i ≠ 0 := by by_contra h; push Not at h; exact hcv (funext h)
    rw [Ideal.eq_top_iff_one, show (1 : k) = ((c • v) i)⁻¹ * (c • v) i from (inv_mul_cancel₀ hi).symm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [projPoint, projPoint, projSpaceMorOfVec, projSpaceMorOfVec]
  congr 1
  have h1 : projSpaceAct (k := k) Mc ≫
      Proj.map (projVecGradedHom (k := k) v) (projVecGradedHom_irrelevant_aux (k := k) v hv_span) =
      Proj.map (projVecGradedHom (k := k) (c • v)) (projVecGradedHom_irrelevant_aux (k := k) (c • v) hcv_span) := by
    rw [projSpaceAct, ← Proj.map_comp]
    exact projMap_congr_aux hvec_comp _ _
  rw [hsc_id, Category.id_comp] at h1
  exact h1.symm

omit [IsAlgClosed k] in
/-- For any commutative ring `R`, point `z ∈ ℙ^N_R`, and element `a ∈ R` lying in the image prime
`(projSpaceToSpec R N z).asIdeal`, the constant polynomial `C a` lies in `z.asHomogeneousIdeal`. -/
private lemma mem_homogIdeal_C_of_mem_projSpaceToSpec {R : Type u} [CommRing R] {N : ℕ}
    (z : projSpace R N) {a : R} (ha : a ∈ ((projSpaceToSpec R N).base z).asIdeal) :
    (MvPolynomial.C a : MvPolynomial (Fin (N + 1)) R) ∈ z.asHomogeneousIdeal.toIdeal := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∉ z.asHomogeneousIdeal.toIdeal := by
    by_contra hall; push Not at hall
    apply z.not_irrelevant_le
    change ((MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)₊).toIdeal ≤ _
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro d hd p hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun mon hmon => ?_
    have hdeg : ∑ j : Fin (N + 1), mon j = d := by
      rw [← weight_one_eq_sum]; exact hp (MvPolynomial.mem_support_iff.mp hmon)
    obtain ⟨j, hj⟩ : ∃ j : Fin (N + 1), 0 < mon j := by
      by_contra h0; push Not at h0
      have := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) => Nat.eq_zero_of_le_zero (h0 j)
      omega
    have hmon_eq : mon = (mon - Finsupp.single j 1) + Finsupp.single j 1 := by
      ext l; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hlj
      · subst hlj; omega
      · simp
    have hfact : MvPolynomial.monomial mon (p.coeff mon) =
        MvPolynomial.monomial (mon - Finsupp.single j 1) (p.coeff mon) * MvPolynomial.X j := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hmon_eq]
    rw [hfact]
    exact Ideal.mul_mem_left _ _ (hall j)
  have hXi : (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 1 := MvPolynomial.isHomogeneous_X R i
  have hz_mem : z ∈ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) :
      Set (projSpace R N)) := hi
  have hrange := Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X i) hXi zero_lt_one
  let awayInc := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) hXi zero_lt_one
  have hz_range : z ∈ Set.range awayInc.base := by
    change z ∈ (awayInc.opensRange : Set (projSpace R N))
    rw [hrange]; exact hz_mem
  obtain ⟨w, hw⟩ := hz_range
  have hcomp_π : awayInc ≫ projSpaceToSpec R N =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
          (Submonoid.powers (MvPolynomial.X i))).comp (projZeroEquiv R (Fin (N + 1))).toRingHom)) := by
    dsimp only [awayInc]
    rw [projSpaceToSpec, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]; rfl
  have hfrom0_mem : HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (Submonoid.powers (MvPolynomial.X i)) (projZeroEquiv R (Fin (N + 1)) a) ∈ w.asIdeal := by
    rw [← hw] at ha
    have hpt := congrArg (fun φ : _ ⟶ Spec ↧R => φ.base w) hcomp_π
    change (projSpaceToSpec R N).base (awayInc.base w) = _ at hpt
    rw [hpt] at ha
    exact ha
  have hCaX : (MvPolynomial.C a * MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 1 := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) a).mul (MvPolynomial.isHomogeneous_X R i)
  have hiso_eq : HomogeneousLocalization.Away.isLocalizationElem hXi hCaX =
      HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (Submonoid.powers (MvPolynomial.X i)) (projZeroEquiv R (Fin (N + 1)) a) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
    have hR : (HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (Submonoid.powers (MvPolynomial.X i)) (projZeroEquiv R (Fin (N + 1)) a)).val =
        Localization.mk (S := Submonoid.powers (MvPolynomial.X i)) (MvPolynomial.C a) 1 := rfl
    rw [hR, pow_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp [mul_comm]
  have hpre : awayInc ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.C a * MvPolynomial.X i) =
      PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hXi hCaX) :=
    Proj.awayι_preimage_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      hXi zero_lt_one hCaX zero_lt_one
  have hCaX_mem : (MvPolynomial.C a * MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∈ z.asHomogeneousIdeal.toIdeal := by
    by_contra hnot_CX
    have hw_CX : w ∈ awayInc ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.C a * MvPolynomial.X i) := by
      change awayInc.base w ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.C a * MvPolynomial.X i)
      rw [hw]; exact hnot_CX
    rw [hpre, hiso_eq] at hw_CX
    exact hw_CX hfrom0_mem
  exact (z.isPrime.mem_or_mem hCaX_mem).resolve_right hi

omit [IsAlgClosed k] in
/-- Graded ring homomorphism `R[X₀,...,X_N] →+*ᵍ S[X₀,...,X_N]` induced by a ring homomorphism `ψ : R →+* S`. -/
private noncomputable def mvPolyMapGradedHom {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) :
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S where
  toRingHom := MvPolynomial.map ψ
  map_mem := fun {d} p hp => by
    change (MvPolynomial.map ψ p).IsHomogeneous d
    intro mon hmon
    rw [MvPolynomial.coeff_map] at hmon
    exact hp fun h0 => hmon (by rw [h0, map_zero])

omit [IsAlgClosed k] in
private lemma mvPolyMapGradedHom_irrelevant {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) :
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)₊ ≤
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)₊.map (mvPolyMapGradedHom N ψ) := by
  change ((MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)₊).toIdeal ≤ _
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd p hp
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun mon hmon => ?_
  have hdeg : ∑ i : Fin (N + 1), mon i = d := by
    rw [← weight_one_eq_sum]; exact hp (MvPolynomial.mem_support_iff.mp hmon)
  have hex : ∃ i : Fin (N + 1), 0 < mon i := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin (N + 1), mon i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨i, hi⟩ := hex
  have hmon_eq : mon = (mon - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · omega
  have hfact : MvPolynomial.monomial mon (p.coeff mon) =
      MvPolynomial.monomial (mon - Finsupp.single i 1) (p.coeff mon) * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hmon_eq]
  rw [hfact]
  refine Ideal.mul_mem_left _ _ ?_
  have hX : (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) S) =
      mvPolyMapGradedHom N ψ (MvPolynomial.X i) := (MvPolynomial.map_X ψ i).symm
  rw [hX]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ zero_lt_one
    (MvPolynomial.isHomogeneous_X R i))

omit [IsAlgClosed k] in
/-- Base-change morphism `ℙ^N_S ⟶ ℙ^N_R` induced by a ring homomorphism `ψ : R →+* S`. -/
private noncomputable def projSpaceBaseChange {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) :
    projSpace S N ⟶ projSpace R N :=
  Proj.map (mvPolyMapGradedHom N ψ) (mvPolyMapGradedHom_irrelevant N ψ)

omit [IsAlgClosed k] in
private lemma projSpaceBaseChange_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (N : ℕ) (ψ₁ : R →+* S) (ψ₂ : S →+* T) :
    projSpaceBaseChange N (ψ₂.comp ψ₁) = projSpaceBaseChange N ψ₂ ≫ projSpaceBaseChange N ψ₁ := by
  rw [projSpaceBaseChange, projSpaceBaseChange, projSpaceBaseChange, ← Proj.map_comp]
  refine projMap_congr_aux ?_ _ _
  apply GradedRingHom.ext; intro p
  exact (MvPolynomial.map_map ψ₁ ψ₂ p).symm

omit [IsAlgClosed k] in
private lemma projSpaceBaseChange_id {R : Type u} [CommRing R] (N : ℕ) :
    projSpaceBaseChange N (RingHom.id R) = 𝟙 (projSpace R N) := by
  rw [projSpaceBaseChange]
  have h1 : mvPolyMapGradedHom N (RingHom.id R) = GradedRingHom.id _ := by
    apply GradedRingHom.ext; intro p; exact MvPolynomial.map_id p
  rw [projMap_congr_aux h1 _ (by simp), Proj.map_id]

omit [IsAlgClosed k] in
private lemma projSpaceBaseChange_toSpec {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) :
    projSpaceBaseChange N ψ ≫ projSpaceToSpec R N =
      projSpaceToSpec S N ≫ Spec.map (CommRingCat.ofHom ψ) := by
  rw [projSpaceBaseChange, projSpaceToSpec, projSpaceToSpec, projMap_comp_toSpecZero_assoc,
    Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext; intro r; apply Subtype.ext
  change MvPolynomial.map ψ (MvPolynomial.C r) = MvPolynomial.C (ψ r)
  exact MvPolynomial.map_C ψ r

omit [IsAlgClosed k] in
private lemma projSpaceBaseChange_projSpaceAct {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) (M : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    projSpaceBaseChange N ψ ≫ projSpaceAct M =
      projSpaceAct (Matrix.GeneralLinearGroup.map ψ M) ≫ projSpaceBaseChange N ψ := by
  rw [projSpaceBaseChange, projSpaceAct, projSpaceAct, ← Proj.map_comp, ← Proj.map_comp]
  refine projMap_congr_aux ?_ _ _
  apply GradedRingHom.ext; intro p
  change MvPolynomial.map ψ (projActGradedHom M p) =
    projActGradedHom (Matrix.GeneralLinearGroup.map ψ M) (MvPolynomial.map ψ p)
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [projActGradedHom_apply, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X p j hp =>
    simp only [map_mul, hp, MvPolynomial.map_X]
    congr 1
    simp only [projActGradedHom_apply, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.map_C, MvPolynomial.map_X]
    rfl

/-- **Closedness of the Union of Conjugates of a Borel Subgroup**: if `I_B` is a Borel subgroup of
a connected linear algebraic group `G = Spec A` over `k = k̄`, and `⋃_{h ∈ G(k)} h B(k) h⁻¹`
contains every `k`-point of some nonempty basic open `D(f_nz)` (`f_nz ≠ 0`), then EVERY
`g ∈ G(k)` is conjugate into `B(k)`! -/
lemma forall_exists_conj_mem_borel_of_basicOpen {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I_B : Ideal A) (hB : IsBorelIdeal k A I_B)
    {f_nz : A} (hf_nz : f_nz ≠ 0)
    (hopen : ∀ g : WithConv (A →ₐ[k] k), g.ofConv f_nz ≠ 0 →
      ∃ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_B (h⁻¹ * g * h)) :
    ∀ g : WithConv (A →ₐ[k] k), ∃ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_B (h⁻¹ * g * h) := by
  classical
  have _ : I_B.IsHopfIdeal k := hB.1
  -- Step 1: Build `(N, ρ_X, u₀)` with `B = Stab_G([u₀])` and closed projective orbit `O_X ⊆ ℙ^N_k`.
  obtain ⟨N₁, ρ₁, _, hchevk⟩ := chevalley_semi_invariant (k := k) (A := A) I_B
  let w₀ : Fin (N₁ + 1) → k := Pi.single (0 : Fin (N₁ + 1)) (1 : k)
  have hw₀_ne : w₀ ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [w₀] using congrFun h 0)
  have hstab₁ : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ₁ w₀ := fun g => by
    rw [hchevk g]
    change _ ↔ ∃ c : k, c ≠ 0 ∧ ρ₁.toAutHom g w₀ = c • w₀
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_, hc⟩
      intro hc0; rw [hc0, zero_smul] at hc
      exact hw₀_ne ((ρ₁.toAutHom g).injective (hc.trans (map_zero _).symm))
    · rintro ⟨c, _, hc⟩; exact ⟨c, hc⟩
  obtain ⟨mF, hmF, ρF, v₀, hv₀_ne, hstab_raw, hO_raw_cl⟩ :=
    exists_closed_orbit_tensor_with_borel I_B hB ρ₁ w₀ hw₀_ne hstab₁
  let M_dim : ℕ := mF * (N₁ + 1)
  have hM_pos : 0 < M_dim := Nat.mul_pos hmF (Nat.succ_pos _)
  let N : ℕ := M_dim - 1
  have hN1 : N + 1 = M_dim := Nat.sub_add_cancel hM_pos
  let ρ_raw := tensorComoduleFin ρF ρ₁
  let u_raw := tensorVecFin v₀ w₀
  let ρ_X : Comodule k A (Fin (N + 1) → k) :=
    comoduleOfMatrix
      (Matrix.of fun p q => ρ_raw.matrixCoeff (Pi.basisFun k (Fin M_dim)) (finCongr hN1 p) (finCongr hN1 q))
      (fun p q => by dsimp only [Matrix.of_apply]; rw [ρ_raw.counit_matrixCoeff]; simp [Matrix.one_apply])
      (fun p q => by
        dsimp only [Matrix.of_apply]; rw [ρ_raw.comul_matrixCoeff]
        exact (Equiv.sum_comp (finCongr hN1) _).symm)
  let u₀ : Fin (N + 1) → k := fun p => u_raw (finCongr hN1 p)
  have hu₀_ne : u₀ ≠ 0 := fun h => tensorVecFin_ne_zero hv₀_ne hw₀_ne
    (funext fun q => by simpa [u₀] using congrFun h (finCongr hN1.symm q))
  have hact_X : ∀ (g : WithConv (A →ₐ[k] k)) (p : Fin (N + 1)),
      (ρ_X.toAutHom g u₀) p = (ρ_raw.toAutHom g u_raw) (finCongr hN1 p) := fun g p => by
    rw [comoduleOfMatrix_toAutHom_apply]
    simp only [Matrix.of_apply, u₀]
    rw [Equiv.sum_comp (finCongr hN1)
      (fun l => g.ofConv (ρ_raw.matrixCoeff (Pi.basisFun k (Fin M_dim)) (finCongr hN1 p) l) * u_raw l)]
    have := eval_orbitCoord ρ_raw u_raw g (finCongr hN1 p)
    simpa [orbitCoord, map_sum, map_mul, AlgHom.commutes] using this
  have hstab_X : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ_X u₀ := fun g => by
    rw [hstab_raw g]
    change (∃ c : k, c ≠ 0 ∧ ρ_raw.toAutHom g u_raw = c • u_raw) ↔
      (∃ c : k, c ≠ 0 ∧ ρ_X.toAutHom g u₀ = c • u₀)
    constructor
    · rintro ⟨c, hc, hEq⟩
      refine ⟨c, hc, funext fun p => ?_⟩
      rw [hact_X g p, hEq]; rfl
    · rintro ⟨c, hc, hEq⟩
      refine ⟨c, hc, funext fun q => ?_⟩
      have := congrFun hEq (finCongr hN1.symm q)
      rw [hact_X] at this
      have hq : finCongr hN1 (finCongr hN1.symm q) = q := Fin.ext rfl
      simpa [u₀, hq] using this
  let O_X : Set (Fin (N + 1) → k) :=
    { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ_X.toAutHom g u₀ }
  have hOX_cl : IsProjectiveClosed O_X := by
    obtain ⟨F, hF⟩ := hO_raw_cl.exists_polys
    let ren : MvPolynomial (Fin M_dim) k →ₐ[k] MvPolynomial (Fin (N + 1)) k :=
      MvPolynomial.rename (finCongr hN1.symm)
    refine ⟨⟨u₀, 1, 1, one_ne_zero, by simp⟩, ?_, ?_, ⟨ren '' F, ?_⟩⟩
    · rintro _ ⟨c, g, hc, rfl⟩ h0
      exact hu₀_ne ((ρ_X.toAutHom g).injective ((smul_eq_zero.mp h0).resolve_left hc |>.trans (map_zero _).symm))
    · rintro d hd _ ⟨c, g, hc, rfl⟩
      exact ⟨d * c, g, mul_ne_zero hd hc, by rw [smul_smul]⟩
    · intro u hu_ne
      let u' : Fin M_dim → k := fun q => u (finCongr hN1.symm q)
      have hu'_ne : u' ≠ 0 := fun h => hu_ne (funext fun p => by simpa [u'] using congrFun h (finCongr hN1 p))
      have hmem_iff : u ∈ O_X ↔ ∃ (c : k) (g : WithConv (A →ₐ[k] k)),
          c ≠ 0 ∧ u' = c • ρ_raw.toAutHom g u_raw := by
        constructor
        · rintro ⟨c, g, hc, rfl⟩
          refine ⟨c, g, hc, funext fun q => ?_⟩
          simp only [u', Pi.smul_apply, smul_eq_mul, hact_X]
          have hq : finCongr hN1 (finCongr hN1.symm q) = q := Fin.ext rfl
          rw [hq]
        · rintro ⟨c, g, hc, hEq⟩
          refine ⟨c, g, hc, funext fun p => ?_⟩
          have := congrFun hEq (finCongr hN1 p)
          simpa [u', hact_X] using this
      rw [hmem_iff]
      refine (hF u' hu'_ne).trans ?_
      constructor
      · rintro hall _ ⟨f, hf, rfl⟩
        rw [MvPolynomial.eval_rename]; exact hall f hf
      · intro hall f hf
        have h1 := hall (ren f) ⟨f, hf, rfl⟩
        rwa [MvPolynomial.eval_rename] at h1
  -- Step 2: Universal matrix `M_ρ ∈ GL_{N+1}(A)` and the closed fixed-point locus `E ⊆ ℙ^N_A`.
  let mat : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
    Matrix.of fun i j => ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j
  let mat_inv : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
    Matrix.of fun i j => HopfAlgebra.antipode k (mat i j)
  have hmul_inv : mat * mat_inv = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have h1 := LinearMap.congr_fun
      (congrArg WithConv.ofConv (LinearMap.id_mul_antipode (R := k) (C := A))) (mat i j)
    have hL : (WithConv.toConv (LinearMap.id (R := k) (M := A)) *
        WithConv.toConv (HopfAlgebra.antipode k (A := A))).ofConv (mat i j) =
        ∑ l : Fin (N + 1), mat i l * mat_inv l j := by
      rw [LinearMap.convMul_def]
      change (LinearMap.mul' k A)
        ((TensorProduct.map LinearMap.id (HopfAlgebra.antipode k))
          (Coalgebra.comul (R := k) (ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j))) = _
      rw [ρ_X.comul_matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, mat, mat_inv, Matrix.of_apply]
    have hR : (1 : WithConv (A →ₗ[k] A)).ofConv (mat i j) = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) A) i j := by
      change algebraMap k A (Coalgebra.counit (R := k) (ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j)) = _
      rw [ρ_X.counit_matrixCoeff]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    exact hL.symm.trans (h1.trans hR)
  have hinv_mul : mat_inv * mat = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have h1 := LinearMap.congr_fun
      (congrArg WithConv.ofConv (LinearMap.antipode_mul_id (R := k) (C := A))) (mat i j)
    have hL : (WithConv.toConv (HopfAlgebra.antipode k (A := A)) *
        WithConv.toConv (LinearMap.id (R := k) (M := A))).ofConv (mat i j) =
        ∑ l : Fin (N + 1), mat_inv i l * mat l j := by
      rw [LinearMap.convMul_def]
      change (LinearMap.mul' k A)
        ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id)
          (Coalgebra.comul (R := k) (ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j))) = _
      rw [ρ_X.comul_matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, mat, mat_inv, Matrix.of_apply]
    have hR : (1 : WithConv (A →ₗ[k] A)).ofConv (mat i j) = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) A) i j := by
      change algebraMap k A (Coalgebra.counit (R := k) (ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j)) = _
      rw [ρ_X.counit_matrixCoeff]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    exact hL.symm.trans (h1.trans hR)
  let M_ρ : Matrix.GeneralLinearGroup (Fin (N + 1)) A := ⟨mat, mat_inv, hmul_inv, hinv_mul⟩
  let P_A : Scheme.{u} := projSpace A N
  let π_A : P_A ⟶ Spec ↧A := projSpaceToSpec A N
  have _ : IsProper π_A := inferInstance
  have _ : IsSeparated π_A := inferInstance
  have _ : UniversallyClosed π_A := inferInstance
  let f₁ : P_A ⟶ P_A := projSpaceAct (k := A) M_ρ
  have hf₁_spec : f₁ ≫ π_A = π_A := projSpaceAct_toSpec M_ρ
  let pairMor : P_A ⟶ pullback π_A π_A := pullback.lift f₁ (𝟙 P_A) (by rw [hf₁_spec, Category.id_comp])
  let diagMor : P_A ⟶ pullback π_A π_A := pullback.diagonal π_A
  have _ : IsClosedImmersion diagMor := inferInstance
  let eqMor : pullback pairMor diagMor ⟶ P_A := pullback.fst pairMor diagMor
  have _ : IsClosedImmersion eqMor := inferInstance
  have hE_cl : IsClosed (Set.range eqMor.base) := eqMor.isClosedEmbedding.isClosed_range
  have heq_comp : eqMor ≫ f₁ = eqMor := by
    have h1 : eqMor ≫ pairMor = pullback.snd pairMor diagMor ≫ diagMor := pullback.condition
    have hf : eqMor ≫ f₁ = pullback.snd pairMor diagMor := by
      have := congrArg (· ≫ pullback.fst π_A π_A) h1
      simp only [Category.assoc, pairMor, diagMor, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id] at this
      exact this
    have hs : eqMor = pullback.snd pairMor diagMor := by
      have := congrArg (· ≫ pullback.snd π_A π_A) h1
      simp only [Category.assoc, pairMor, diagMor, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id] at this
      exact this
    exact hf.trans hs.symm
  have hmem_E_of_eq : ∀ {Y : Scheme.{u}} (α : Y ⟶ P_A), α ≫ f₁ = α →
      ∀ y : Y, α.base y ∈ Set.range eqMor.base := fun {Y} α hα y => by
    have hpd : α ≫ pairMor = α ≫ diagMor := by
      apply pullback.hom_ext
      · simp [pairMor, diagMor, hα]
      · simp [pairMor, diagMor]
    let l : Y ⟶ pullback pairMor diagMor := pullback.lift α α hpd
    refine ⟨l.base y, ?_⟩
    change (l ≫ eqMor).base y = α.base y
    simp [l, eqMor]
  -- Step 3: Base change `P_A ⟶ ℙ^N_k` and fiber embeddings `φ_g : ℙ^N_k ⟶ P_A`.
  let baseChange : P_A ⟶ projSpace k N := projSpaceBaseChange N (algebraMap k A)
  let φ_of : WithConv (A →ₐ[k] k) → (projSpace k N ⟶ P_A) := fun g =>
    projSpaceBaseChange N g.ofConv.toRingHom
  have hφ_bc : ∀ g : WithConv (A →ₐ[k] k), φ_of g ≫ baseChange = 𝟙 (projSpace k N) := fun g => by
    rw [← projSpaceBaseChange_comp]
    have hcomp : g.ofConv.toRingHom.comp (algebraMap k A) = RingHom.id k := by
      ext c; exact g.ofConv.commutes c
    rw [hcomp, projSpaceBaseChange_id]
  have hφ_spec : ∀ g : WithConv (A →ₐ[k] k),
      φ_of g ≫ π_A = projSpaceToSpec k N ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) :=
    fun g => projSpaceBaseChange_toSpec N g.ofConv.toRingHom
  have hφ_f₁ : ∀ g : WithConv (A →ₐ[k] k),
      φ_of g ≫ f₁ = projSpaceAct (Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M_ρ) ≫ φ_of g :=
    fun g => projSpaceBaseChange_projSpaceAct N g.ofConv.toRingHom M_ρ
  have hfiber_id : ∀ (g : WithConv (A →ₐ[k] k)) (z : P_A),
      π_A.base z = (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)).base (IsLocalRing.closedPoint k) →
      z = (φ_of g).base (baseChange.base z) := by
    intro g z hz
    have hC_mem : ∀ a : A, g.ofConv a = 0 →
        MvPolynomial.C a ∈ z.asHomogeneousIdeal.toIdeal := by
      intro a ha
      have ha_ker : a ∈ (π_A.base z).asIdeal := by
        rw [hz]
        change g.ofConv a ∈ (IsLocalRing.closedPoint k).asIdeal
        rw [ha]; exact Ideal.zero_mem _
      exact mem_homogIdeal_C_of_mem_projSpaceToSpec z ha_ker
    have hdiff_mem : ∀ p : MvPolynomial (Fin (N + 1)) A,
        p - MvPolynomial.map (algebraMap k A) (MvPolynomial.map g.ofConv.toRingHom p) ∈
          z.asHomogeneousIdeal.toIdeal := by
      intro p
      have heq : p - MvPolynomial.map (algebraMap k A) (MvPolynomial.map g.ofConv.toRingHom p) =
          ∑ mon ∈ p.support,
            MvPolynomial.C (p.coeff mon - algebraMap k A (g.ofConv (p.coeff mon))) *
              MvPolynomial.monomial mon 1 := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun mon _ => ?_
        rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial,
          mul_one, ← map_sub (MvPolynomial.monomial mon)]
        rfl
      rw [heq]
      refine Ideal.sum_mem _ fun mon _ => Ideal.mul_mem_right _ _ (hC_mem _ ?_)
      simp [map_sub, AlgHom.commutes]
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext
    ext p
    have hsub := hdiff_mem p
    change p ∈ z.asHomogeneousIdeal.toIdeal ↔
      MvPolynomial.map (algebraMap k A) (MvPolynomial.map g.ofConv.toRingHom p) ∈
        z.asHomogeneousIdeal.toIdeal
    constructor
    · intro hp
      have := Ideal.sub_mem _ hp hsub
      simpa using this
    · intro hp
      have := Ideal.add_mem _ hsub hp
      simpa using this
  -- Step 4: Project `E ∩ baseChange⁻¹(Z_cl)` down to `Spec ↧A`, yielding a CLOSED subset `S`.
  let orb : Spec ↧A ⟶ projSpace k N := projSpaceOrbit ρ_X u₀ hu₀_ne
  let Z_cl : Set (projSpace k N) := closure (Set.range orb.base)
  let S : Set (Spec ↧A) := π_A.base '' (Set.range eqMor.base ∩ baseChange.base ⁻¹' Z_cl)
  have hS_cl : IsClosed S :=
    π_A.isClosedMap _ (hE_cl.inter (isClosed_closure.preimage baseChange.continuous))
  -- Step 5: Direction 1 — every `g` conjugate into `B(k)` lies in `S`.
  have hdir1 : ∀ g : WithConv (A →ₐ[k] k),
      (∃ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_B (h⁻¹ * g * h)) →
      (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)).base (IsLocalRing.closedPoint k) ∈ S := by
    rintro g ⟨h, hB_mem⟩
    obtain ⟨c, hc, hc_eq⟩ := (hstab_X (h⁻¹ * g * h)).mp hB_mem
    let v : Fin (N + 1) → k := ρ_X.toAutHom h u₀
    have hv_ne : v ≠ 0 :=
      fun h0 => hu₀_ne ((ρ_X.toAutHom h).injective (h0.trans (map_zero _).symm))
    let M_g : Matrix.GeneralLinearGroup (Fin (N + 1)) k :=
      Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M_ρ
    have hMv_eq : M_g.1.mulVec v = c • v := by
      have hact_eq : ρ_X.toAutHom g v = c • v := by
        have h1 : ρ_X.toAutHom (h * (h⁻¹ * g * h)) u₀ = ρ_X.toAutHom h (c • u₀) := by
          rw [map_mul]
          exact congrArg (ρ_X.toAutHom h) hc_eq
        have h2 : h * (h⁻¹ * g * h) = g * h := by group
        rw [h2, map_mul, map_smul] at h1
        exact h1
      ext i
      rw [← hact_eq]
      have := eval_orbitCoord ρ_X v g i
      simpa [Matrix.mulVec, dotProduct, M_g, M_ρ, mat, orbitCoord, map_sum, map_mul, AlgHom.commutes] using this
    have hpt_fix : projPoint k N v hv_ne ≫ projSpaceAct M_g = projPoint k N v hv_ne := by
      rw [projPoint_comp_projSpaceAct (hMv := by rw [hMv_eq]; exact smul_ne_zero hc hv_ne)]
      have hcongr : ∀ {w₁ w₂ : Fin (N + 1) → k} (hEq : w₁ = w₂) (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0),
          projPoint k N w₁ h1 = projPoint k N w₂ h2 := by rintro w _ rfl _ _; rfl
      rw [hcongr hMv_eq _ (smul_ne_zero hc hv_ne), projPoint_smul c hc v hv_ne]
    let α : Spec ↧k ⟶ P_A := projPoint k N v hv_ne ≫ φ_of g
    have hα_fix : α ≫ f₁ = α := by
      dsimp only [α]
      rw [Category.assoc, hφ_f₁ g, ← Category.assoc, hpt_fix]
    refine ⟨α.base (IsLocalRing.closedPoint k), ⟨hmem_E_of_eq α hα_fix _, ?_⟩, ?_⟩
    · change baseChange.base (α.base (IsLocalRing.closedPoint k)) ∈ Z_cl
      have hbc_α : α ≫ baseChange = projPoint k N v hv_ne := by
        dsimp only [α]; rw [Category.assoc, hφ_bc g, Category.comp_id]
      have hpt_eq : baseChange.base (α.base (IsLocalRing.closedPoint k)) =
          (projPoint k N v hv_ne).base (IsLocalRing.closedPoint k) := by
        change (α ≫ baseChange).base _ = _; rw [hbc_α]
      rw [hpt_eq]
      have horb_h := projSpaceOrbit_kPoint ρ_X u₀ hu₀_ne h hv_ne
      have hpt_orb : (projPoint k N v hv_ne).base (IsLocalRing.closedPoint k) =
          orb.base ((Spec.map (CommRingCat.ofHom h.ofConv.toRingHom)).base (IsLocalRing.closedPoint k)) := by
        change _ = (Spec.map (CommRingCat.ofHom h.ofConv.toRingHom) ≫ orb).base _
        rw [horb_h]
      rw [hpt_orb]
      exact subset_closure ⟨_, rfl⟩
    · change (α ≫ π_A).base (IsLocalRing.closedPoint k) = _
      have hπ_α : α ≫ π_A = Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) := by
        dsimp only [α]
        rw [Category.assoc, hφ_spec g, ← Category.assoc, projPoint, projSpaceMorOfVec_toSpec]
        have hid : algebraMap k k = RingHom.id k := rfl
        rw [hid, show CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) from rfl,
          Spec.map_id, Category.id_comp]
      rw [hπ_α]
  -- Step 6: Since `S` is closed and contains all `k`-points of `D(f_nz)`, EVERY `k`-point lies in `S`.
  have hall_S : ∀ g : WithConv (A →ₐ[k] k),
      (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)).base (IsLocalRing.closedPoint k) ∈ S := by
    intro g₀
    by_contra hnot
    have hopen_compl : IsOpen Sᶜ := hS_cl.isOpen_compl
    obtain ⟨_, ⟨a, rfl⟩, ha_g₀, ha_sub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hnot hopen_compl
    have ha_ne : a ≠ 0 := by
      intro h0
      apply ha_g₀
      rw [h0]
      exact Ideal.zero_mem _
    have haf_ne : a * f_nz ≠ 0 := mul_ne_zero ha_ne hf_nz
    obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[k] k, φ (a * f_nz) ≠ 0 := by
      by_contra hall; push Not at hall
      exact haf_ne (isNilpotent_of_forall_algHom_eq_zero (k := k) hall).eq_zero
    rw [map_mul] at hφ
    let g₁ : WithConv (A →ₐ[k] k) := WithConv.toConv φ
    have h1 : (Spec.map (CommRingCat.ofHom g₁.ofConv.toRingHom)).base (IsLocalRing.closedPoint k) ∈ S :=
      hdir1 g₁ (hopen g₁ (right_ne_zero_of_mul hφ))
    have h2 : (Spec.map (CommRingCat.ofHom g₁.ofConv.toRingHom)).base (IsLocalRing.closedPoint k) ∈
        (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
      change g₁.ofConv a ∉ (IsLocalRing.closedPoint k).asIdeal
      intro hmem
      have h0 : g₁.ofConv a = 0 := by
        have hbot : (IsLocalRing.closedPoint k).asIdeal = ⊥ :=
          (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint k).isPrime.ne_top
        rw [hbot] at hmem
        exact Ideal.mem_bot.mp hmem
      exact left_ne_zero_of_mul hφ h0
    exact ha_sub h2 h1
  -- Step 7: Direction 2 — for any `g ∈ G(k)`, lift `p_g ∈ S` to a closed point `y₀ ∈ Z_cl` fixed by `M_g`.
  intro g
  obtain ⟨z, ⟨hz_E, hz_Z⟩, hz_π⟩ := hall_S g
  have hz_eq : z = (φ_of g).base (baseChange.base z) := hfiber_id g z hz_π
  let y : projSpace k N := baseChange.base z
  have _ : TopologicalSpace.NoetherianSpace (projSpace k N) :=
    noetherianSpace_of_locallyOfFiniteType_over_field (projSpaceToSpec k N)
  obtain ⟨y₀, hy₀_mem, hy₀_cl⟩ :=
    exists_closedPoint_mem_of_isClosed_nonempty isClosed_closure ⟨y, subset_closure (Set.mem_singleton y)⟩
  have hy₀_Z : y₀ ∈ Z_cl :=
    (isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hz_Z)) hy₀_mem
  have hφy₀_E : (φ_of g).base y₀ ∈ Set.range eqMor.base := by
    have hsub : closure {(φ_of g).base y} ⊆ Set.range eqMor.base :=
      hE_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr (hz_eq ▸ hz_E))
    have hsub2 := image_closure_subset_closure_image (φ_of g).continuous ⟨y₀, hy₀_mem, rfl⟩
    rw [Set.image_singleton] at hsub2
    exact hsub hsub2
  have hf₁_fix : f₁.base ((φ_of g).base y₀) = (φ_of g).base y₀ := by
    obtain ⟨w, hw⟩ := hφy₀_E
    rw [← hw]
    change (eqMor ≫ f₁).base w = eqMor.base w
    rw [heq_comp]
  let M_g : Matrix.GeneralLinearGroup (Fin (N + 1)) k :=
    Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M_ρ
  have hMg_fix : (projSpaceAct M_g).base y₀ = y₀ := by
    have h1 := congrArg baseChange.base hf₁_fix
    have hL : baseChange.base (f₁.base ((φ_of g).base y₀)) = (projSpaceAct M_g).base y₀ := by
      change (φ_of g ≫ f₁ ≫ baseChange).base y₀ = _
      rw [← Category.assoc, hφ_f₁ g, Category.assoc, hφ_bc g, Category.comp_id]
    have hR : baseChange.base ((φ_of g).base y₀) = y₀ := by
      change (φ_of g ≫ baseChange).base y₀ = _
      rw [hφ_bc g]; rfl
    exact hL.symm.trans (h1.trans hR)
  obtain ⟨v, hv_ne, hv_eq⟩ := projSpace_closedPoint_eq_projPoint y₀ hy₀_cl
  have hv_cl : (projPoint k N v hv_ne).base (IsLocalRing.closedPoint k) ∈ Z_cl := hv_eq ▸ hy₀_Z
  have hv_O : v ∈ O_X := mem_of_projPoint_mem_closure_projSpaceOrbit ρ_X u₀ hu₀_ne hOX_cl
    (fun h => ⟨1, h, one_ne_zero, by simp⟩) hv_ne hv_cl
  obtain ⟨c, h, hc, rfl⟩ := hv_O
  have hMv_ne : M_g.1.mulVec (c • ρ_X.toAutHom h u₀) ≠ 0 := by
    intro h0
    have := congrArg (M_g⁻¹.1.mulVec) h0
    rw [Matrix.mulVec_mulVec] at this
    have hinv : M_g⁻¹.1 * M_g.1 = 1 := by
      change (M_g⁻¹ * M_g).1 = 1; rw [inv_mul_cancel]; rfl
    rw [hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hv_ne this
  have hpt_eq : (projPoint k N (M_g.1.mulVec (c • ρ_X.toAutHom h u₀)) hMv_ne).base (IsLocalRing.closedPoint k) =
      (projPoint k N (c • ρ_X.toAutHom h u₀) hv_ne).base (IsLocalRing.closedPoint k) := by
    rw [← hv_eq]
    have h1 := projPoint_comp_projSpaceAct (k := k) M_g (c • ρ_X.toAutHom h u₀) hv_ne hMv_ne
    have h2 : (projPoint k N (M_g.1.mulVec (c • ρ_X.toAutHom h u₀)) hMv_ne).base (IsLocalRing.closedPoint k) =
        (projSpaceAct M_g).base ((projPoint k N (c • ρ_X.toAutHom h u₀) hv_ne).base (IsLocalRing.closedPoint k)) := by
      rw [← h1]; rfl
    rw [h2, ← hv_eq, hMg_fix]
  obtain ⟨d, hd_eq⟩ := (projPoint_base_eq_iff _ _ _ _).mp hpt_eq
  refine ⟨h, (hstab_X (h⁻¹ * g * h)).mpr ⟨(d : k), d.ne_zero, ?_⟩⟩
  have hMg_act : M_g.1.mulVec (c • ρ_X.toAutHom h u₀) = c • ρ_X.toAutHom (g * h) u₀ := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    have h1 := eval_orbitCoord ρ_X (ρ_X.toAutHom h u₀) g i
    have h2 : M_g.1.mulVec (c • ρ_X.toAutHom h u₀) i =
        c * M_g.1.mulVec (ρ_X.toAutHom h u₀) i := by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]
    congr 1
    simpa [Matrix.mulVec, dotProduct, M_g, M_ρ, mat, orbitCoord, map_sum, map_mul, AlgHom.commutes] using h1
  have hd_eq' : M_g.1.mulVec (c • ρ_X.toAutHom h u₀) = (d : k) • (c • ρ_X.toAutHom h u₀) :=
    hd_eq
  rw [hMg_act, smul_comm (d : k) c] at hd_eq'
  have hgh_eq : ρ_X.toAutHom (g * h) u₀ = (d : k) • ρ_X.toAutHom h u₀ := by
    have := congrArg (c⁻¹ • ·) hd_eq'
    simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hc] using this
  have hconj_eq : ρ_X.toAutHom (h⁻¹ * g * h) u₀ = (d : k) • u₀ := by
    have h1 : h⁻¹ * g * h = h⁻¹ * (g * h) := by group
    rw [h1, map_mul]
    change ρ_X.toAutHom h⁻¹ (ρ_X.toAutHom (g * h) u₀) = (d : k) • u₀
    rw [hgh_eq, map_smul]
    have h2 : ρ_X.toAutHom h⁻¹ (ρ_X.toAutHom h u₀) = u₀ := by
      have := LinearEquiv.congr_fun (map_mul ρ_X.toAutHom h⁻¹ h) u₀
      rw [inv_mul_cancel, map_one] at this
      exact this.symm
    rw [h2]
  exact hconj_eq

/-! ### Piece 3E: The Covering Theorem, Theorem (2), and Theorem (1) (`ClosedSubgroupScheme`) -/

/-- For any torus `I_T` of a connected linear algebraic group `G = Spec A` and any element
`t₀ ∈ G(k)`, the intersection of `T(k)` with the `G(k)`-conjugacy class of `t₀` is **finite**. -/
lemma finite_torus_inter_conjugacyClass {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)))
    (t₀ : WithConv (A →ₐ[k] k)) :
    { t : WithConv (A →ₐ[k] k) | KillsIdeal k A I_T t ∧
      ∃ g : WithConv (A →ₐ[k] k), g⁻¹ * t₀ * g = t }.Finite := by
  classical
  -- Faithful finite-dimensional comodule `W` containing a generating set of `A`.
  obtain ⟨Sgen, hSgen⟩ := (inferInstance : Algebra.FiniteType k A).out
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing Sgen
  have _ : FiniteDimensional k W.toSubmodule := hWfin
  have hfaith : Function.Injective W.toComodule.toAutHom := by
    intro g₁ g₂ h12
    have h1 : W.toComodule.toAutHom (g₁⁻¹ * g₂) = 1 := by
      rw [map_mul, map_inv, h12, inv_mul_cancel]
    exact eq_of_inv_mul_eq_one (eq_one_of_toAutHom_eq_one_on_generating hSgen W hSW h1)
  obtain ⟨r, ⟨eT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT
  have hT_comm : ∀ t₁ t₂ : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_T t₁ → KillsIdeal k A I_T t₂ → t₁ * t₂ = t₂ * t₁ := by
    intro t₁ t₂ ht₁ ht₂
    let f₁ : WithConv (DiagHopf k (DiagM r) →ₐ[k] k) :=
      WithConv.toConv ((Ideal.Quotient.liftₐ I_T t₁.ofConv (fun a ha => ht₁ a ha)).comp eT.symm.toAlgEquiv.toAlgHom)
    let f₂ : WithConv (DiagHopf k (DiagM r) →ₐ[k] k) :=
      WithConv.toConv ((Ideal.Quotient.liftₐ I_T t₂.ofConv (fun a ha => ht₂ a ha)).comp eT.symm.toAlgEquiv.toAlgHom)
    have h1eq : kPointsPullHom (k := k) (eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)) f₁ = t₁ := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change (Ideal.Quotient.liftₐ I_T t₁.ofConv (fun x hx => ht₁ x hx)) (eT.symm (eT (Ideal.Quotient.mk I_T a))) = t₁.ofConv a
      rw [eT.symm_apply_apply]; rfl
    have h2eq : kPointsPullHom (k := k) (eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)) f₂ = t₂ := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change (Ideal.Quotient.liftₐ I_T t₂.ofConv (fun x hx => ht₂ x hx)) (eT.symm (eT (Ideal.Quotient.mk I_T a))) = t₂.ofConv a
      rw [eT.symm_apply_apply]; rfl
    rw [← h1eq, ← h2eq, ← map_mul, ← map_mul, mul_comm f₁ f₂]
  have hT_ss : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t → IsSemisimplePoint t := by
    intro t ht
    let f : WithConv (DiagHopf k (DiagM r) →ₐ[k] k) :=
      WithConv.toConv ((Ideal.Quotient.liftₐ I_T t.ofConv (fun a ha => ht a ha)).comp eT.symm.toAlgEquiv.toAlgHom)
    have hfeq : kPointsPullHom (k := k) (eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)) f = t := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change (Ideal.Quotient.liftₐ I_T t.ofConv (fun x hx => ht x hx)) (eT.symm (eT (Ideal.Quotient.mk I_T a))) = t.ofConv a
      rw [eT.symm_apply_apply]; rfl
    rw [← hfeq]
    exact isSemisimplePoint_kPointsPullHom _ (isSemisimplePoint_diagHopf f)
  -- Simultaneous eigenbasis `b` of `W` for all `t ∈ T(k)`.
  let SEnd : Set (Module.End k W.toSubmodule) :=
    { f | ∃ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t ∧ f = (W.toComodule.toAutHom t).toLinearMap }
  have hSEnd_ss : ∀ f ∈ SEnd, f.IsSemisimple := by
    rintro _ ⟨t, ht, rfl⟩
    exact (isSemisimplePoint_iff_of_faithful W.toComodule hfaith t).mp (hT_ss t ht)
  have hSEnd_comm : ∀ f₁ ∈ SEnd, ∀ f₂ ∈ SEnd, Commute f₁ f₂ := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    apply LinearMap.ext; intro v
    change W.toComodule.toAutHom t₁ (W.toComodule.toAutHom t₂ v) =
      W.toComodule.toAutHom t₂ (W.toComodule.toAutHom t₁ v)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hT_comm t₁ t₂ ht₁ ht₂]
  obtain ⟨b, hb⟩ := exists_simultaneous_eigenbasis_of_commute SEnd hSEnd_ss hSEnd_comm
  let n := Module.finrank k W.toSubmodule
  -- Characteristic polynomial `P₀` of `W.toComodule.toAutHom t₀`.
  let P₀ : Polynomial k := (W.toComodule.toAutHom t₀).toLinearMap.charpoly
  have hP₀_ne : P₀ ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  let R : Finset k := P₀.roots.toFinset
  let eigFun : WithConv (A →ₐ[k] k) → (Fin n → k) := fun t i =>
    b.repr (W.toComodule.toAutHom t (b i)) i
  let Target : Set (Fin n → k) := { v | ∀ i : Fin n, v i ∈ R }
  have hTarget_fin : Target.Finite := by
    have : Target = Set.pi Set.univ (fun _ : Fin n => (R : Set k)) := by
      ext v; simp [Target]
    rw [this]
    exact Set.Finite.pi fun _ => R.finite_toSet
  have hmaps : Set.MapsTo eigFun
      { t | KillsIdeal k A I_T t ∧ ∃ g : WithConv (A →ₐ[k] k), g⁻¹ * t₀ * g = t } Target := by
    rintro t ⟨ht, g, rfl⟩ i
    obtain ⟨c, hc⟩ := hb _ ⟨g⁻¹ * t₀ * g, ht, rfl⟩ i
    have heig : eigFun (g⁻¹ * t₀ * g) i = c := by
      dsimp only [eigFun]
      change b.repr ((W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap (b i)) i = c
      rw [hc, map_smul, smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one]
    rw [heig]
    change c ∈ P₀.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP₀_ne, Polynomial.IsRoot.def]
    -- Show `charpoly (W(g⁻¹ t₀ g)) = charpoly (W(t₀)) = P₀` and `c` is a root of `charpoly (W(g⁻¹ t₀ g))`!
    have hconj_cp : (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap.charpoly = P₀ := by
      have hconj : (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap =
          (W.toComodule.toAutHom g).symm.conj (W.toComodule.toAutHom t₀).toLinearMap := by
        apply LinearMap.ext; intro v
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_symm]
        have hmul := map_mul W.toComodule.toAutHom (g⁻¹ * t₀) g
        have hmul2 := map_mul W.toComodule.toAutHom g⁻¹ t₀
        have hinv := map_inv W.toComodule.toAutHom g
        rw [hmul, hmul2, hinv]
        rfl
      rw [hconj, LinearEquiv.charpoly_conj]
    rw [← hconj_cp]
    -- `c` is an eigenvalue of `W(g⁻¹ t₀ g)` with nonzero eigenvector `b i`, so `aeval c (charpoly) = 0`!
    have haeval : Polynomial.aeval (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap
        (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap.charpoly = 0 :=
      LinearMap.aeval_self_charpoly _
    have hpoly_eig : ∀ (Q : Polynomial k),
        Polynomial.aeval (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap Q (b i) =
          Polynomial.eval c Q • b i := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
      | monomial m a =>
        have hpow : ∀ m : ℕ, ((W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap ^ m) (b i) = c ^ m • b i := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, hc, smul_smul, pow_succ', mul_comm]
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow m, smul_smul]
    have h0 : Polynomial.eval c (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap.charpoly • b i = 0 := by
      rw [← hpoly_eig, haeval]; rfl
    exact (smul_eq_zero.mp h0).resolve_right (b.ne_zero i)
  have hinjOn : Set.InjOn eigFun
      { t | KillsIdeal k A I_T t ∧ ∃ g : WithConv (A →ₐ[k] k), g⁻¹ * t₀ * g = t } := by
    rintro t₁ ⟨ht₁, _⟩ t₂ ⟨ht₂, _⟩ heq
    apply hfaith
    apply LinearEquiv.toLinearMap_injective
    apply b.ext; intro i
    obtain ⟨c₁, hc₁⟩ := hb _ ⟨t₁, ht₁, rfl⟩ i
    obtain ⟨c₂, hc₂⟩ := hb _ ⟨t₂, ht₂, rfl⟩ i
    have h1 : eigFun t₁ i = c₁ := by
      dsimp only [eigFun]
      change b.repr ((W.toComodule.toAutHom t₁).toLinearMap (b i)) i = c₁
      rw [hc₁, map_smul, smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one]
    have h2 : eigFun t₂ i = c₂ := by
      dsimp only [eigFun]
      change b.repr ((W.toComodule.toAutHom t₂).toLinearMap (b i)) i = c₂
      rw [hc₂, map_smul, smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one]
    have hc12 : c₁ = c₂ := h1.symm.trans ((congrFun heq i).trans h2)
    change (W.toComodule.toAutHom t₁).toLinearMap (b i) = (W.toComodule.toAutHom t₂).toLinearMap (b i)
    rw [hc₁, hc₂, hc12]
  exact Set.Finite.of_finite_image (hTarget_fin.subset (Set.mapsTo_iff_image_subset.mp hmaps)) hinjOn

omit [IsAlgClosed k] in
private lemma killsIdeal_inv_of_isHopfIdeal {A T : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing T] [Algebra k T] (I : Ideal A) [I.IsHopfIdeal k]
    {g : WithConv (A →ₐ[k] T)} (hg : KillsIdeal k A I g) :
    KillsIdeal k A I g⁻¹ := by
  intro a ha
  change g.ofConv (HopfAlgebra.antipode k a) = 0
  exact hg _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)

/-- For any Hopf ideal `I` of `A` (with `A` finitely generated over `k = k̄`), letting `I₀` be the
pullback of `identityComponentIdeal k (A ⧸ I.radical)` to `A`, there is a finite set `F` of
`k`-points of `H = Spec (A ⧸ I)` such that every `k`-point `x` of `H` lies in `h * H°(k)` for
some `h ∈ F`. -/
lemma exists_finset_cosets_identityComponent {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I : Ideal A) [I.IsHopfIdeal k] :
    let I_rad := I.radical
    letI : I_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I
    let I₀ : Ideal A := (identityComponentIdeal k (A ⧸ I_rad)).comap (Ideal.Quotient.mk I_rad)
    ∃ F : Finset (WithConv (A →ₐ[k] k)),
      (∀ h ∈ F, KillsIdeal k A I h) ∧
      ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I x →
        ∃ h ∈ F, KillsIdeal k A I₀ (h⁻¹ * x) := by
  classical
  let I_rad := I.radical
  have _ : I_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I
  let R := A ⧸ I_rad
  have _ : Algebra.FiniteType k R :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_rad) Ideal.Quotient.mk_surjective
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have _ : _root_.IsReduced R := by
    rw [isReduced_iff]; intro x ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical I ⟨r, hr⟩)
  let I₀ : Ideal A := (identityComponentIdeal k R).comap (Ideal.Quotient.mk I_rad)
  have hkill_rad : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I x → KillsIdeal k A I_rad x := by
    intro x hx a ⟨r, hr⟩
    exact eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hx _ hr)
  let liftR : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I x → WithConv (R →ₐ[k] k) := fun x hx =>
    WithConv.toConv (Ideal.Quotient.liftₐ I_rad x.ofConv fun a ha => hkill_rad x hx a ha)
  have hlift_mul : ∀ (x y : WithConv (A →ₐ[k] k)) (hx : KillsIdeal k A I x) (hy : KillsIdeal k A I y),
      liftR (x * y) (killsIdeal_mul_of_isHopfIdeal I hx hy) = liftR x hx * liftR y hy := by
    intro x y hx hy
    have heq := map_mul (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_rad)) (liftR x hx) (liftR y hy)
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.congr_fun (congrArg WithConv.ofConv heq) a).symm
  have hlift_inv : ∀ (x : WithConv (A →ₐ[k] k)) (hx : KillsIdeal k A I x),
      liftR x⁻¹ (killsIdeal_inv_of_isHopfIdeal I hx) = (liftR x hx)⁻¹ := by
    intro x hx
    have heq := map_inv (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_rad)) (liftR x hx)
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.congr_fun (congrArg WithConv.ofConv heq) a).symm
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  let Pset : Finset (Ideal R) := hfin.toFinset
  let hasPt : Ideal R → Prop := fun p =>
    ∃ h : WithConv (A →ₐ[k] k), ∃ hh : KillsIdeal k A I h,
      p ≤ RingHom.ker (liftR h hh).ofConv.toRingHom
  let pickPt : ∀ p ∈ Pset.filter hasPt, WithConv (A →ₐ[k] k) := fun p hp =>
    (Finset.mem_filter.mp hp).2.choose
  let F : Finset (WithConv (A →ₐ[k] k)) := (Pset.filter hasPt).attach.image fun p => pickPt p.1 p.2
  refine ⟨F, ?_, ?_⟩
  · intro h hh
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hh
    exact (Finset.mem_filter.mp hp).2.choose_spec.choose
  · intro x hx
    let xR := liftR x hx
    have hsurj_xR : Function.Surjective xR.ofConv.toRingHom :=
      fun c => ⟨algebraMap k R c, xR.ofConv.commutes c⟩
    have hker_prime : (RingHom.ker xR.ofConv.toRingHom).IsPrime := by
      rw [← Ideal.Quotient.isDomain_iff_prime]
      exact Function.Injective.isDomain
        (RingHom.quotientKerEquivOfSurjective hsurj_xR).toRingHom
        (RingHom.quotientKerEquivOfSurjective hsurj_xR).injective
    obtain ⟨p, hp_min, hp_le_x⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := RingHom.ker xR.ofConv.toRingHom) bot_le
    have hp_mem : p ∈ Pset.filter hasPt :=
      Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hp_min, ⟨x, hx, hp_le_x⟩⟩
    let h := pickPt p hp_mem
    have hh_spec := (Finset.mem_filter.mp hp_mem).2.choose_spec
    have hh_kill : KillsIdeal k A I h := hh_spec.choose
    have hp_le_h : p ≤ RingHom.ker (liftR h hh_kill).ofConv.toRingHom := hh_spec.choose_spec
    refine ⟨h, Finset.mem_image.mpr ⟨⟨p, hp_mem⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    -- Translate `p` by `leftTransAlgEquiv (liftR h hh_kill)⁻¹`!
    let hR := liftR h hh_kill
    let p' : Ideal R := Ideal.comap (leftTransAlgEquiv hR⁻¹).toRingHom p
    have hp'_min : p' ∈ minimalPrimes R :=
      (comap_mem_minimalPrimes_iff (leftTransAlgEquiv hR⁻¹).toRingEquiv p).mpr hp_min
    have hp'_counit : p' ≤ RingHom.ker (Bialgebra.counitAlgHom k R).toRingHom := by
      intro r hr
      have h1 : hR.ofConv (leftTransAlgHom hR⁻¹ r) = 0 := hp_le_h hr
      have h2 := AlgHom.congr_fun (comp_leftTransAlgHom hR hR⁻¹) r
      rw [inv_mul_cancel] at h2
      exact h2.symm.trans h1
    have hp'_eq : p' = identityComponentIdeal k R :=
      eq_identityComponentIdeal_of_mem_minimalPrimes k R hp'_min hp'_counit
    intro a ha
    have hmem_p' : Ideal.Quotient.mk I_rad a ∈ p' := hp'_eq ▸ ha
    have h1 : xR.ofConv (leftTransAlgHom hR⁻¹ (Ideal.Quotient.mk I_rad a)) = 0 := hp_le_x hmem_p'
    have h2 := AlgHom.congr_fun (comp_leftTransAlgHom xR hR⁻¹) (Ideal.Quotient.mk I_rad a)
    have h3 : (hR⁻¹ * xR).ofConv (Ideal.Quotient.mk I_rad a) = 0 := h2.symm.trans h1
    have hprod : liftR (h⁻¹ * x) (killsIdeal_mul_of_isHopfIdeal I (killsIdeal_inv_of_isHopfIdeal I hh_kill) hx) =
        hR⁻¹ * xR := by
      rw [hlift_mul h⁻¹ x (killsIdeal_inv_of_isHopfIdeal I hh_kill) hx, hlift_inv h hh_kill]
    have h4 := AlgHom.congr_fun (congrArg WithConv.ofConv hprod) (Ideal.Quotient.mk I_rad a)
    exact h4.trans h3

/-- For a diagonalisable subgroup `I_T` with equivalence `eT : (A ⧸ I_T) ≃ₐc[k] DiagHopf k M`,
let `φT := eT ∘ mk I_T` and let `S_wt` be a finite set of `T`-weights outside which all weight
projections `pdDiagWeightProj φT m` vanish on `PointDerivation k A`. If `t ∈ T(k)` satisfies
`χ_t(m) ≠ 1` for every nonzero `m ∈ S_wt` and `C_G(T)` is connected (`IsDomain (A ⧸ I_C)`), then
the identity component of `C_G(t)` equals `C_G(T)`. -/
lemma centralizerSet_identityComponent_eq_of_regular_torus {A M : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [AddCommGroup M]
    (I_T : Ideal A) [I_T.IsHopfIdeal k]
    (eT : (A ⧸ I_T) ≃ₐc[k] DiagHopf k M)
    [IsDomain (A ⧸ centralizerIdeal k A I_T)]
    (S_wt : Finset M)
    (hS_wt : ∀ (D : PointDerivation k A) (m : M), m ∉ S_wt →
      pdDiagWeightProj (eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)) m D = 0)
    (t : WithConv (A →ₐ[k] k)) (ht : KillsIdeal k A I_T t)
    (ht_reg : ∀ m ∈ S_wt, m ≠ 0 →
      (Ideal.Quotient.liftₐ I_T t.ofConv (fun a ha => ht a ha))
        (eT.symm (AddMonoidAlgebra.single m (1 : k))) ≠ 1) :
    let I_Ct := centralizerSetIdeal k A {t}
    let I_Ct_rad := I_Ct.radical
    letI : I_Ct_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct
    (identityComponentIdeal k (A ⧸ I_Ct_rad)).comap (Ideal.Quotient.mk I_Ct_rad) =
      centralizerIdeal k A I_T := by
  classical
  let φT : A →ₐc[k] AddMonoidAlgebra k M := eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
  let I_C : Ideal A := centralizerIdeal k A I_T
  let I_Ct : Ideal A := centralizerSetIdeal k A {t}
  let I_Ct_rad : Ideal A := I_Ct.radical
  have _ : I_Ct_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct
  have _ : _root_.IsReduced (A ⧸ I_Ct_rad) := by
    rw [isReduced_iff]; intro x ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical I_Ct ⟨r, hr⟩)
  have _ : Algebra.FiniteType k (A ⧸ I_Ct_rad) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Ct_rad) Ideal.Quotient.mk_surjective
  have ⟨hIC0_hopf, hIC0_dom, hrad_le_C0, _, hC0_le_of_prime⟩ :=
    identityComponentPull_properties (k := k) I_Ct_rad
  let I_C0 : Ideal A := (identityComponentIdeal k (A ⧸ I_Ct_rad)).comap (Ideal.Quotient.mk I_Ct_rad)
  have _ : Algebra.FiniteType k (A ⧸ I_C0) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C0) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_C) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C) Ideal.Quotient.mk_surjective
  -- Step 1: `I_C0 ≤ I_C` (since `C_G(T) ⊆ C_G(t)` and `C_G(T)` is connected).
  have hCt_le_C : I_Ct ≤ I_C := by
    intro a ha
    have hnil : IsNilpotent (Ideal.Quotient.mk I_C a) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k I_C))
      have hg_C : KillsIdeal k A I_C g := fun x hx => by
        change ψ (Ideal.Quotient.mk I_C x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      have hg_Ct : KillsIdeal k A I_Ct g := by
        rw [killsIdeal_centralizerSetIdeal_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        have h1 := (killsIdeal_centralizerIdeal_iff k A I_T g).mp hg_C k (AlgHom.id k k) t ht
        simpa using h1
      exact hg_Ct a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  have hIC0_le_IC : I_C0 ≤ I_C := by
    refine hC0_le_of_prime I_C ?_ ((Ideal.Quotient.isDomain_iff_prime I_C).mp inferInstance)
      (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I_C.restrictScalars k) ha)
    exact ((Ideal.Quotient.isDomain_iff_prime I_C).mp inferInstance).radical_le_iff.mpr hCt_le_C
  -- Step 2: `pointDerivationKill I_C0 ≤ pointDerivationKill I_C`!
  let tM : WithConv (AddMonoidAlgebra k M →ₐ[k] k) :=
    WithConv.toConv ((Ideal.Quotient.liftₐ I_T t.ofConv (fun a ha => ht a ha)).comp eT.symm.toAlgEquiv.toAlgHom)
  have htM_pull : kPointsPullHom (k := k) φT tM = t := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change (Ideal.Quotient.liftₐ I_T t.ofConv (fun a ha => ht a ha)) (eT.symm (eT (Ideal.Quotient.mk I_T a))) = t.ofConv a
    rw [eT.symm_apply_apply]; rfl
  let χ : M → k := fun m => tM.ofConv (AddMonoidAlgebra.single m 1)
  have hχ_mul : ∀ m₁ m₂ : M, χ (m₁ + m₂) = χ m₁ * χ m₂ := fun m₁ m₂ => by
    dsimp only [χ]
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  have hχ_zero : χ 0 = 1 := by
    dsimp only [χ]; exact map_one tM.ofConv
  let χHom : Multiplicative M →* DualNumbers k :=
    { toFun := fun m => algebraMap k (DualNumbers k) (χ (Multiplicative.toAdd m))
      map_one' := by simp [hχ_zero]
      map_mul' := fun x y => by simp [hχ_mul, map_mul] }
  let evχ : AddMonoidAlgebra (DualNumbers k) M →ₐ[k] DualNumbers k :=
    AddMonoidAlgebra.liftNCAlgHom (AlgHom.id k (DualNumbers k)) χHom (fun _ _ => Commute.all _ _)
  have hevχ_single : ∀ (m : M) (c : DualNumbers k),
      evχ (AddMonoidAlgebra.single m c) = algebraMap k (DualNumbers k) (χ m) * c := fun m c => by
    change AddMonoidAlgebra.liftNC (AlgHom.id k (DualNumbers k)).toLinearMap.toAddMonoidHom χHom
      (AddMonoidAlgebra.single m c) = _
    rw [AddMonoidAlgebra.liftNC_single]
    simp [χHom, mul_comm]
  have hkill_le : pointDerivationKill (k := k) I_C0 ≤ pointDerivationKill (k := k) I_C := by
    intro D hD
    have hvanish : ∀ m : M, m ≠ 0 → pdDiagWeightProj φT m D = 0 := by
      intro m hm0
      by_cases hmS : m ∈ S_wt
      · let gD : WithConv (A →ₐ[k] DualNumbers k) := WithConv.toConv D.toDualAlgHom
        have hgD_kill : KillsIdeal k A I_Ct gD := fun a ha => by
          apply TrivSqZeroExt.ext
          · rw [D.toDualAlgHom_fst]
            exact Submodule.IsCoideal.counit_eq_zero (I := I_Ct.restrictScalars k) ha
          · rw [D.toDualAlgHom_snd]
            exact hD a (hrad_le_C0 (Ideal.le_radical ha))
        have hcomm_D := (killsIdeal_centralizerSetIdeal_iff k A {t} gD).mp hgD_kill t rfl
        let tD : WithConv (A →ₐ[k] DualNumbers k) := convPost k A (Algebra.ofId k (DualNumbers k)) t
        have htD_eq : WithConv.toConv ((Algebra.ofId k (DualNumbers k)).comp t.ofConv) = tD := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rw [convPost_ofConv_apply]; rfl
        rw [htD_eq] at hcomm_D
        have hconj_eq : tD * gD * tD⁻¹ = gD :=
          (fun {G : Type u} [Group G] (a b : G) (h : a * b * a⁻¹ = b) =>
            show b * a * b⁻¹ = a by rw [← eq_mul_of_mul_inv_eq h, mul_inv_cancel_right])
            gD tD hcomm_D
        -- Identify `convPost k A evχ (diagOrbitHom (DualNumbers k) φT gD) = tD * gD * tD⁻¹`!
        have hev_orb : convPost k A evχ (diagOrbitHom (DualNumbers k) φT gD) = tD * gD * tD⁻¹ := by
          dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [map_mul, map_mul, map_inv]
          have h1 : convPost k A evχ (diagCharT (DualNumbers k) φT) = tD := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
            rw [convPost_ofConv_apply, convPost_ofConv_apply, ← htM_pull]
            change evχ (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k (DualNumbers k)) (φT a)) =
              algebraMap k (DualNumbers k) (tM.ofConv (φT a))
            generalize φT a = f
            induction f using AddMonoidAlgebra.induction_linear with
            | zero => simp
            | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
            | single n r =>
              rw [AddMonoidAlgebra.mapAlgHom_single, hevχ_single]
              have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
              rw [hsr, map_smul, smul_eq_mul, map_mul]
              simp only [Algebra.ofId_apply, mul_comm, χ]
          rw [h1]
          refine congrArg (fun u => tD * u * tD⁻¹) ?_
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply, convPost_ofConv_apply]
          change evχ (AddMonoidAlgebra.single (0 : M) (gD.ofConv a)) = gD.ofConv a
          rw [hevχ_single, hχ_zero, map_one, one_mul]
        ext a
        have horb_single : (diagOrbitHom (DualNumbers k) φT gD).ofConv (diagConjCoeff φT m a) =
            AddMonoidAlgebra.single m (gD.ofConv (diagConjCoeff φT m a)) := by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
          change ((diagOrbitHom (DualNumbers k) φT gD).ofConv (diagConjCoeff φT m a)).coeff n =
            (AddMonoidAlgebra.single m (gD.ofConv (diagConjCoeff φT m a))).coeff n
          rw [diagOrbitHom_coeff, diagConjCoeff_comp, AddMonoidAlgebra.coeff_single]
          split_ifs with hmn
          · subst hmn; exact (Finsupp.single_eq_same).symm
          · rw [map_zero]; simp [Ne.symm hmn]
        have hval := congrArg (fun f : A →ₐ[k] DualNumbers k =>
            TrivSqZeroExt.snd (f (diagConjCoeff φT m a)))
          (congrArg WithConv.ofConv (hev_orb.trans hconj_eq))
        rw [convPost_ofConv_apply, horb_single, hevχ_single] at hval
        change TrivSqZeroExt.snd (TrivSqZeroExt.inl (χ m) * gD.ofConv (diagConjCoeff φT m a)) =
          TrivSqZeroExt.snd (gD.ofConv (diagConjCoeff φT m a)) at hval
        simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          smul_eq_mul, smul_zero, add_zero, gD, PointDerivation.toDualAlgHom_snd] at hval
        have hsub : (χ m - 1) * pdDiagWeightProj φT m D a = 0 := by
          rw [pdDiagWeightProj_apply]; linear_combination hval
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (ht_reg m hmS hm0))
      · exact hS_wt D m hmS
    have hD_eq : D = pdDiagWeightProj φT 0 D := by
      have hsum := pdDiagWeightProj_sum φT hS_wt D
      conv_lhs => rw [← hsum]
      by_cases h0 : (0 : M) ∈ S_wt
      · rw [Finset.sum_eq_single 0]
        · intro m _ hm0; exact hvanish m hm0
        · intro h; exact absurd h0 h
      · have h0' : pdDiagWeightProj φT 0 D = 0 := hS_wt D 0 h0
        rw [h0']
        exact Finset.sum_eq_zero fun m hm => hvanish m (fun h => h0 (h ▸ hm))
    rw [hD_eq]
    have hmem := pdDiagWeightProj_zero_mem_kill φT D
    have hI_eq : I_C = diagCentralizerIdeal k A φT := centralizerIdeal_eq_diagCentralizerIdeal I_T eT
    rwa [hI_eq]
  -- Step 3: Compare dimensions via `algDim_eq_finrank_pointDerivation` and conclude `I_C0 = I_C`!
  have hdimC0 := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_C0)
  have hfinC : Module.Finite k (PointDerivation k (A ⧸ I_C)) := inferInstance
  have hdimC := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_C)
  let eC0 := pointDerivationQuotEquiv (k := k) I_C0
  let eC := pointDerivationQuotEquiv (k := k) I_C
  have _ : Module.Finite k (pointDerivationKill (k := k) I_C) := Module.Finite.equiv eC
  have hdim_le : algDim (A ⧸ I_C0) ≤ algDim (A ⧸ I_C) := by
    rw [← hdimC0, ← hdimC, eC0.finrank_eq, eC.finrank_eq]
    exact Submodule.finrank_mono hkill_le
  by_contra hne
  have hlt : algDim (A ⧸ I_C) < algDim (A ⧸ I_C0) := by
    let Jbar : Ideal (A ⧸ I_C0) := Ideal.map (Ideal.Quotient.mk I_C0) I_C
    have hJbar_ne_bot : Jbar ≠ ⊥ := by
      intro hbot; apply hne; apply le_antisymm hIC0_le_IC
      intro a ha
      have h0 : Ideal.Quotient.mk I_C0 a = 0 := by
        have hm : Ideal.Quotient.mk I_C0 a ∈ Jbar := Ideal.mem_map_of_mem _ ha
        rw [hbot] at hm; exact Ideal.mem_bot.mp hm
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hJbar_ne_top : Jbar ≠ ⊤ := by
      intro htop
      have h1 : (1 : A ⧸ I_C0) ∈ Jbar := htop ▸ Submodule.mem_top
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      obtain ⟨a, ha, ha1⟩ := h1
      have hsub : a - 1 ∈ I_C0 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, ha1, sub_self])
      have h1C : (1 : A) ∈ I_C := by
        have := Ideal.sub_mem I_C ha (hIC0_le_IC hsub)
        simpa using this
      exact (Ideal.Quotient.nontrivial_iff.mp inferInstance) (Ideal.eq_top_of_isUnit_mem I_C h1C isUnit_one)
    have hdim_lt := algDim_quotient_lt_of_ne_bot (k := k) (A := A ⧸ I_C0) hJbar_ne_bot hJbar_ne_top
    have heq_alg : ((A ⧸ I_C0) ⧸ Jbar) ≃+* (A ⧸ I_C) :=
      DoubleQuot.quotQuotEquivQuotOfLE hIC0_le_IC
    rwa [algDim_eq_of_ringEquiv heq_alg] at hdim_lt
  omega

omit [IsAlgClosed k] in
/-- If a proper ideal `J` of a finitely generated `k`-algebra `A` contains a finite intersection
`⨅ w ∈ W, I w`, and every `A ⧸ I w` has dimension `≤ d`, then `algDim (A ⧸ J) ≤ d`. -/
private lemma algDim_quotient_le_of_finset_inf_le {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {α : Type*} (W : Finset α) (I : α → Ideal A) {J : Ideal A}
    (hJ_top : J ≠ ⊤) (hle : (⨅ w ∈ W, I w) ≤ J) (d : ℕ)
    (hdim : ∀ w ∈ W, algDim (A ⧸ I w) ≤ d) :
    algDim (A ⧸ J) ≤ d := by
  classical
  have _ : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_top
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hkrull : ringKrullDim (A ⧸ J) ≤ (d : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.krullDim]
    refine iSup_le fun s => ?_
    have hp0 : (⨅ w ∈ W, I w) ≤ (s 0).1.asIdeal := hle.trans (s 0).2
    have hex : ∃ w ∈ W, I w ≤ (s 0).1.asIdeal := by
      have hprod : (∏ w ∈ W, I w) ≤ (s 0).1.asIdeal :=
        (Ideal.prod_le_inf).trans (by
          rw [Finset.inf_eq_iInf]; exact hp0)
      exact (s 0).1.isPrime.prod_le.mp hprod
    obtain ⟨w, hwW, hw_le⟩ := hex
    have hIw_top : I w ≠ ⊤ := fun htop => (s 0).1.isPrime.ne_top (top_le_iff.mp (htop ▸ hw_le))
    have _ : Nontrivial (A ⧸ I w) := Ideal.Quotient.nontrivial_iff.mpr hIw_top
    have _ : Algebra.FiniteType k (A ⧸ I w) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k (I w)) Ideal.Quotient.mk_surjective
    let s' : LTSeries (PrimeSpectrum.zeroLocus (I w : Set A)) :=
      { length := s.length
        toFun := fun j => ⟨(s j).1, hw_le.trans (s.monotone (Fin.zero_le j))⟩
        step := fun j => s.step j }
    have h1 : (s.length : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ I w) := by
      rw [ringKrullDim_quotient, Order.krullDim]
      exact le_iSup (fun p : LTSeries (PrimeSpectrum.zeroLocus (I w : Set A)) => (p.length : WithBot ℕ∞)) s'
    rw [ringKrullDim_eq_algDim (k := k) (A := A ⧸ I w)] at h1
    exact h1.trans (by exact_mod_cast hdim w hwW)
  rw [ringKrullDim_eq_algDim (k := k) (A := A ⧸ J)] at hkrull
  exact_mod_cast hkrull

/-- Helper for `exists_conj_mem_borel`: if `t₀, t' ∈ T(k)` satisfy `z'⁻¹ * t₀ * z' = t'` and
`C_G(t₀)° = C_G(T)` (with `C_G(T)` connected), then conjugating any `v ∈ C_G(t₀)°(k)` by `z'⁻¹`
lands in `C_G(T)(k)`. -/
private lemma conj_centralizerSet_identityComponent_mem_centralizer {A : Type u} [CommRing A]
    [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ centralizerIdeal k A I_T)]
    (t₀ t' z' v : WithConv (A →ₐ[k] k)) (ht'_T : KillsIdeal k A I_T t')
    (hz' : z'⁻¹ * t₀ * z' = t')
    (ht₀_cent :
      let I_Ct₀ := centralizerSetIdeal k A {t₀}
      let I_Ct₀_rad := I_Ct₀.radical
      letI : I_Ct₀_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct₀
      (identityComponentIdeal k (A ⧸ I_Ct₀_rad)).comap (Ideal.Quotient.mk I_Ct₀_rad) =
        centralizerIdeal k A I_T)
    (hv :
      let I_Ct₀ := centralizerSetIdeal k A {t₀}
      let I_Ct₀_rad := I_Ct₀.radical
      letI : I_Ct₀_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct₀
      KillsIdeal k A
        ((identityComponentIdeal k (A ⧸ I_Ct₀_rad)).comap (Ideal.Quotient.mk I_Ct₀_rad)) v) :
    KillsIdeal k A (centralizerIdeal k A I_T) (z'⁻¹ * v * z') := by
  classical
  let I_C : Ideal A := centralizerIdeal k A I_T
  let I_Ct₀ := centralizerSetIdeal k A {t₀}
  let I_Ct₀_rad := I_Ct₀.radical
  have _ : I_Ct₀_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct₀
  have _ : _root_.IsReduced (A ⧸ I_Ct₀_rad) := by
    rw [isReduced_iff]; intro q ⟨m, hm⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical I_Ct₀ ⟨m, hm⟩)
  have _ : Algebra.FiniteType k (A ⧸ I_Ct₀_rad) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Ct₀_rad) Ideal.Quotient.mk_surjective
  let I_Ct' := centralizerSetIdeal k A {t'}
  let I_Ct'_rad := I_Ct'.radical
  have _ : I_Ct'_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct'
  have _ : _root_.IsReduced (A ⧸ I_Ct'_rad) := by
    rw [isReduced_iff]; intro q ⟨m, hm⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical I_Ct' ⟨m, hm⟩)
  have _ : Algebra.FiniteType k (A ⧸ I_Ct'_rad) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Ct'_rad) Ideal.Quotient.mk_surjective
  have ⟨_, hICt'0_dom, _, _, hCt'0_le_of_prime⟩ :=
    identityComponentPull_properties (k := k) I_Ct'_rad
  let I_Ct₀_0 : Ideal A := (identityComponentIdeal k (A ⧸ I_Ct₀_rad)).comap (Ideal.Quotient.mk I_Ct₀_rad)
  let I_Ct'0 : Ideal A := (identityComponentIdeal k (A ⧸ I_Ct'_rad)).comap (Ideal.Quotient.mk I_Ct'_rad)
  have hconj_rad : Ideal.comap (conjAlgEquiv z'⁻¹).toRingHom I_Ct₀_rad = I_Ct'_rad := by
    have hiff : ∀ y : WithConv (A →ₐ[k] k),
        KillsIdeal k A I_Ct' y ↔ KillsIdeal k A I_Ct₀ (z' * y * z'⁻¹) := fun y => by
      rw [killsIdeal_centralizerSetIdeal_iff, killsIdeal_centralizerSetIdeal_iff]
      constructor
      · intro h w hw; rw [Set.mem_singleton_iff.mp hw]
        have ht'y : y * t' * y⁻¹ = t' := by simpa using h t' rfl
        rw [← hz'] at ht'y
        calc (z' * y * z'⁻¹) * WithConv.toConv ((Algebra.ofId k k).comp t₀.ofConv) * (z' * y * z'⁻¹)⁻¹
            = (z' * y * z'⁻¹) * t₀ * (z' * y * z'⁻¹)⁻¹ := by
                have hid : WithConv.toConv ((Algebra.ofId k k).comp t₀.ofConv) = t₀ := by
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
                rw [hid]
          _ = z' * (y * (z'⁻¹ * t₀ * z') * y⁻¹) * z'⁻¹ := by group
          _ = z' * (z'⁻¹ * t₀ * z') * z'⁻¹ := by rw [ht'y]
          _ = t₀ := by group
          _ = WithConv.toConv ((Algebra.ofId k k).comp t₀.ofConv) := by
                apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      · intro h w hw; rw [Set.mem_singleton_iff.mp hw]
        have ht₀y : (z' * y * z'⁻¹) * t₀ * (z' * y * z'⁻¹)⁻¹ = t₀ := by
          have h1 := h t₀ rfl
          have hid : WithConv.toConv ((Algebra.ofId k k).comp t₀.ofConv) = t₀ := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          simpa [hid] using h1
        have hid' : WithConv.toConv ((Algebra.ofId k k).comp t'.ofConv) = t' := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
        rw [hid', ← hz']
        calc y * (z'⁻¹ * t₀ * z') * y⁻¹
            = z'⁻¹ * ((z' * y * z'⁻¹) * t₀ * (z' * y * z'⁻¹)⁻¹) * z' := by group
          _ = z'⁻¹ * t₀ * z' := by rw [ht₀y]
    have hrad_iff : ∀ (I : Ideal A) (a : A), a ∈ I.radical ↔
        ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → g.ofConv a = 0 := fun I a => by
      constructor
      · rintro ⟨m, hm⟩ g hg
        exact eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hg _ hm)
      · intro hall
        have _ : Algebra.FiniteType k (A ⧸ I) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk I a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k I))
          exact hall g fun w hw => by
            change φ (Ideal.Quotient.mk I w) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hw, map_zero]
        obtain ⟨m, hm⟩ := hnil
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
        exact ⟨m, hm⟩
    ext a
    change conjAlgEquiv z'⁻¹ a ∈ I_Ct₀_rad ↔ a ∈ I_Ct'_rad
    rw [hrad_iff I_Ct₀, hrad_iff I_Ct']
    constructor
    · intro hall y hy
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (z' * y * z'⁻¹) z'⁻¹) a
      change (z' * y * z'⁻¹).ofConv (conjAlgEquiv z'⁻¹ a) = (z'⁻¹ * (z' * y * z'⁻¹) * z'⁻¹⁻¹).ofConv a at h1
      rw [show z'⁻¹ * (z' * y * z'⁻¹) * z'⁻¹⁻¹ = y by group] at h1
      exact h1.symm.trans (hall (z' * y * z'⁻¹) ((hiff y).mp hy))
    · intro hall w hw
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv w z'⁻¹) a
      change w.ofConv (conjAlgEquiv z'⁻¹ a) = (z'⁻¹ * w * z'⁻¹⁻¹).ofConv a at h1
      rw [inv_inv] at h1
      have hy : KillsIdeal k A I_Ct' (z'⁻¹ * w * z') :=
        (hiff (z'⁻¹ * w * z')).mpr (by simpa [mul_assoc] using hw)
      exact h1.trans (hall (z'⁻¹ * w * z') hy)
  let e_rad : (A ⧸ I_Ct'_rad) ≃+* (A ⧸ I_Ct₀_rad) :=
    Ideal.quotientEquiv I_Ct'_rad I_Ct₀_rad (conjAlgEquiv z'⁻¹).toRingEquiv
      (by rw [← hconj_rad]; exact (Ideal.map_comap_of_surjective _ (conjAlgEquiv z'⁻¹).surjective I_Ct₀_rad).symm)
  have hconj_0 : Ideal.comap (conjAlgEquiv z'⁻¹).toRingHom I_Ct₀_0 = I_Ct'0 := by
    let p' : Ideal (A ⧸ I_Ct'_rad) := Ideal.comap e_rad.toRingHom (identityComponentIdeal k (A ⧸ I_Ct₀_rad))
    have hp'_min : p' ∈ minimalPrimes (A ⧸ I_Ct'_rad) := by
      have h0_min := identityComponentIdeal_mem_minimalPrimes k (A ⧸ I_Ct₀_rad)
      have _ : (identityComponentIdeal k (A ⧸ I_Ct₀_rad)).IsPrime := h0_min.1.1
      refine ⟨⟨Ideal.comap_isPrime _ e_rad.toRingHom, bot_le⟩, fun r hr hrle => ?_⟩
      have _ : r.IsPrime := hr.1
      let r' : Ideal (A ⧸ I_Ct₀_rad) := Ideal.comap e_rad.symm.toRingHom r
      have hr'_le : r' ≤ identityComponentIdeal k (A ⧸ I_Ct₀_rad) := fun x hx => by
        have h1 : e_rad (e_rad.symm x) ∈ identityComponentIdeal k (A ⧸ I_Ct₀_rad) := hrle hx
        rwa [e_rad.apply_symm_apply] at h1
      have h0_le : identityComponentIdeal k (A ⧸ I_Ct₀_rad) ≤ r' :=
        h0_min.2 ⟨Ideal.comap_isPrime r e_rad.symm.toRingHom, bot_le⟩ hr'_le
      intro x hx
      have h1 : e_rad.symm (e_rad x) ∈ r := h0_le hx
      rwa [e_rad.symm_apply_apply] at h1
    have hp'_counit : p' ≤ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_Ct'_rad)).toRingHom := by
      intro q hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have h1 : Coalgebra.counit (R := k) (e_rad (Ideal.Quotient.mk I_Ct'_rad a)) = 0 :=
        Submodule.IsCoideal.counit_eq_zero
          (I := (identityComponentIdeal k (A ⧸ I_Ct₀_rad)).restrictScalars k) hq
      change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Ct₀_rad (conjAlgEquiv z'⁻¹ a)) = 0 at h1
      rw [Bialgebra.Quotient.counit_mk] at h1
      have hc := LinearMap.congr_fun (conjBialgEquiv z'⁻¹).toBialgHom.counit_comp a
      change Coalgebra.counit (R := k) (conjAlgEquiv z'⁻¹ a) = Coalgebra.counit (R := k) a at hc
      change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Ct'_rad a) = 0
      rw [Bialgebra.Quotient.counit_mk, ← hc, h1]
    have hp'_eq : p' = identityComponentIdeal k (A ⧸ I_Ct'_rad) :=
      eq_identityComponentIdeal_of_mem_minimalPrimes k (A ⧸ I_Ct'_rad) hp'_min hp'_counit
    ext a
    change Ideal.Quotient.mk I_Ct₀_rad (conjAlgEquiv z'⁻¹ a) ∈ identityComponentIdeal k (A ⧸ I_Ct₀_rad) ↔
      Ideal.Quotient.mk I_Ct'_rad a ∈ identityComponentIdeal k (A ⧸ I_Ct'_rad)
    rw [← hp'_eq]; rfl
  have hICt'0_le_IC : I_Ct'0 ≤ I_C := by
    have hCt'_le_C : I_Ct' ≤ I_C := by
      intro a ha
      have _ : Algebra.FiniteType k (A ⧸ I_C) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C) Ideal.Quotient.mk_surjective
      have hnil : IsNilpotent (Ideal.Quotient.mk I_C a) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
        let w : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k I_C))
        have hw_C : KillsIdeal k A I_C w := fun u hu => by
          change ψ (Ideal.Quotient.mk I_C u) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]
        have hw_Ct' : KillsIdeal k A I_Ct' w := by
          rw [killsIdeal_centralizerSetIdeal_iff]
          intro y hy; rw [Set.mem_singleton_iff.mp hy]
          have hid' : WithConv.toConv ((Algebra.ofId k k).comp t'.ofConv) = t' := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro u; rfl
          rw [hid']
          simpa using (killsIdeal_centralizerIdeal_iff k A I_T w).mp hw_C k (AlgHom.id k k) t' ht'_T
        exact hw_Ct' a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    exact hCt'0_le_of_prime I_C
      (((Ideal.Quotient.isDomain_iff_prime I_C).mp inferInstance).radical_le_iff.mpr hCt'_le_C)
      ((Ideal.Quotient.isDomain_iff_prime I_C).mp inferInstance)
      (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I_C.restrictScalars k) ha)
  have hICt'0_eq_IC : I_Ct'0 = I_C := by
    have hdim_eq : algDim (A ⧸ I_Ct'0) = algDim (A ⧸ I_C) := by
      have heq_ring : (A ⧸ I_Ct'0) ≃+* (A ⧸ I_Ct₀_0) :=
        Ideal.quotientEquiv I_Ct'0 I_Ct₀_0 (conjAlgEquiv z'⁻¹).toRingEquiv
          (by rw [← hconj_0]; exact (Ideal.map_comap_of_surjective _ (conjAlgEquiv z'⁻¹).surjective I_Ct₀_0).symm)
      rw [algDim_eq_of_ringEquiv heq_ring, show I_Ct₀_0 = I_C from ht₀_cent]
    by_contra hne
    have _ : Algebra.FiniteType k (A ⧸ I_Ct'0) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Ct'0) Ideal.Quotient.mk_surjective
    let Jbar : Ideal (A ⧸ I_Ct'0) := Ideal.map (Ideal.Quotient.mk I_Ct'0) I_C
    have hJb_ne_bot : Jbar ≠ ⊥ := by
      intro hbot; apply hne; apply le_antisymm hICt'0_le_IC
      intro a ha
      have hm : Ideal.Quotient.mk I_Ct'0 a ∈ Jbar := Ideal.mem_map_of_mem _ ha
      rw [hbot] at hm; exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm)
    have hJb_ne_top : Jbar ≠ ⊤ := by
      intro htop
      have h1 : (1 : A ⧸ I_Ct'0) ∈ Jbar := htop ▸ Submodule.mem_top
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      obtain ⟨a, ha, ha1⟩ := h1
      have hsub : a - 1 ∈ I_Ct'0 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, ha1, sub_self])
      exact (Ideal.Quotient.nontrivial_iff.mp inferInstance)
        (Ideal.eq_top_of_isUnit_mem I_C (by simpa using Ideal.sub_mem I_C ha (hICt'0_le_IC hsub)) isUnit_one)
    have hlt := algDim_quotient_lt_of_ne_bot (k := k) (A := A ⧸ I_Ct'0) hJb_ne_bot hJb_ne_top
    rw [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hICt'0_le_IC)] at hlt
    omega
  change KillsIdeal k A I_C (z'⁻¹ * v * z')
  rw [← hICt'0_eq_IC, ← hconj_0]
  intro a ha
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv v z'⁻¹) a
  change v.ofConv (conjAlgEquiv z'⁻¹ a) = (z'⁻¹ * v * z'⁻¹⁻¹).ofConv a at h1
  rw [inv_inv] at h1
  exact h1.symm.trans (hv (conjAlgEquiv z'⁻¹ a) ha)

/-- **Borel Covering Theorem**: for every Borel subgroup `I_B` of a connected linear algebraic
group `G = Spec A` over an algebraically closed field `k`, every `k`-point `g ∈ G(k)` is
`G(k)`-conjugate into `B(k)`. -/
theorem exists_conj_mem_borel {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) (hB : IsBorelIdeal k A I_B)
    (g : WithConv (A →ₐ[k] k)) :
    ∃ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_B (h⁻¹ * g * h) := by
  classical
  -- Step 1: Pick a maximal torus `I_T`, then a Borel `I_B₀` containing `C_G(T)` (which is connected solvable!).
  let I_triv : Ideal A := RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom
  have htriv_hopf : I_triv.IsHopfIdeal k := isHopfIdeal_ker_bialgHom (Bialgebra.counitBialgHom k A)
  have hcounit_surj : Function.Surjective (Bialgebra.counitAlgHom k A) :=
    fun c => ⟨algebraMap k A c, (Bialgebra.counitAlgHom k A).commutes c⟩
  have htriv_dom : IsDomain (A ⧸ I_triv) :=
    Function.Injective.isDomain
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) hcounit_surj).toRingHom
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) hcounit_surj).injective
  have htriv_tor : IsTorus k ((Spec ↧(A ⧸ I_triv)).asOver (Spec ↧k)) := by
    rw [isTorus_iff_isSplitTorus_of_isAlgClosed]
    let e0_alg : (A ⧸ I_triv) ≃ₐ[k] DiagHopf k (DiagM 0) :=
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) hcounit_surj).trans
        { toFun := fun c => AddMonoidAlgebra.single 0 c
          invFun := fun f => f.coeff 0
          left_inv := fun c => by simp
          right_inv := fun f => by
            apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
            have hm0 : m = 0 := ULift.ext (funext fun i => i.elim0)
            subst hm0
            change (AddMonoidAlgebra.single (0 : DiagM 0) (f.coeff 0)).coeff 0 = f.coeff 0
            simp [AddMonoidAlgebra.coeff_single]
          map_mul' := fun x y => by rw [AddMonoidAlgebra.single_mul_single, add_zero]
          map_add' := fun x y => by rw [AddMonoidAlgebra.single_add]
          map_smul' := fun c x => by simp }
    let e0 : (A ⧸ I_triv) ≃ₐc[k] DiagHopf k (DiagM 0) :=
      { __ := e0_alg
        map_smul' := map_smul e0_alg
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (AddMonoidAlgebra.single (0 : DiagM 0) (Coalgebra.counit (R := k) a)) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk I_triv a)
          rw [AddMonoidAlgebra.counit_single, Bialgebra.Quotient.counit_mk]; rfl
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          have ha_eq : Ideal.Quotient.mk I_triv a = algebraMap k (A ⧸ I_triv) (Coalgebra.counit (R := k) a) := by
            apply e0_alg.injective
            rw [AlgEquiv.commutes]
            rfl
          rw [ha_eq, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul,
            Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
          change Coalgebra.counit (R := k) a • (e0_alg 1 ⊗ₜ[k] e0_alg 1) =
            Coalgebra.comul (R := k) (Coalgebra.counit (R := k) a • e0_alg 1)
          rw [map_smul, map_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def] }
    exact isSplitTorus_of_bialgEquiv_diagM e0
  obtain ⟨I_T, hT_hopf, hT_dom, hT_tor, _, hT_max⟩ := exists_maximalTorus_le I_triv htriv_tor
  let I_C : Ideal A := centralizerIdeal k A I_T
  have ⟨hC_dom, hC_solv⟩ := centralizer_maximalTorus_solvable I_T hT_tor hT_max
  obtain ⟨I_B₀, hB₀, hB₀_le_C⟩ := exists_borelIdeal_le_of_solvable I_C hC_solv
  -- By `borelIdeals_conjugate`, it suffices to prove every `g` is conjugate into `I_B₀`!
  suffices hsuff : ∀ g' : WithConv (A →ₐ[k] k),
      ∃ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_B₀ (h⁻¹ * g' * h) by
    obtain ⟨x, hx_eq⟩ := borelIdeals_conjugate hB₀ hB
    obtain ⟨h, hh⟩ := hsuff g
    refine ⟨h * x⁻¹, ?_⟩
    have hconj : (h * x⁻¹)⁻¹ * g * (h * x⁻¹) = x * (h⁻¹ * g * h) * x⁻¹ := by group
    rw [hconj, ← hx_eq]
    intro a ha
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (h⁻¹ * g * h) x) a
    change (h⁻¹ * g * h).ofConv (conjAlgEquiv x a) = (x * (h⁻¹ * g * h) * x⁻¹).ofConv a at h1
    rw [← h1]
    exact hh (conjAlgEquiv x a) ha
  -- Step 2: Set up `B := A ⧸ I_B₀`, its maximal torus `J_T`, and its torus quotient `Q_B = B / B_u`.
  have hB₀_hopf : I_B₀.IsHopfIdeal k := hB₀.1
  have hB₀_dom : IsDomain (A ⧸ I_B₀) := hB₀.2.1
  have hB₀_solv : Group.IsSolvable (WithConv ((A ⧸ I_B₀) →ₐ[k] k)) := hB₀.2.2.1
  let B := A ⧸ I_B₀
  have _ : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B₀) Ideal.Quotient.mk_surjective
  obtain ⟨r, ⟨eT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT_tor
  have hC_le_T : I_C ≤ I_T := by
    intro a ha
    have hnil : IsNilpotent (Ideal.Quotient.mk I_T a) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
      let t : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k I_T))
      have ht : KillsIdeal k A I_T t := fun x hx => by
        change ψ (Ideal.Quotient.mk I_T x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      have ht_C : KillsIdeal k A I_C t := by
        rw [killsIdeal_centralizerIdeal_iff]
        intro T' _ _ α h hh
        -- Both `α ∘ t` and `h` kill `I_T`, and `A ⧸ I_T ≃ DiagHopf k (DiagM r)` is cocommutative!
        let ft : WithConv (DiagHopf k (DiagM r) →ₐ[k] T') :=
          WithConv.toConv ((α.comp (Ideal.Quotient.liftₐ I_T t.ofConv (fun x hx => ht x hx))).comp eT.symm.toAlgEquiv.toAlgHom)
        let fh : WithConv (DiagHopf k (DiagM r) →ₐ[k] T') :=
          WithConv.toConv ((Ideal.Quotient.liftₐ I_T h.ofConv (fun x hx => hh x hx)).comp eT.symm.toAlgEquiv.toAlgHom)
        let φ_T : A →ₐc[k] DiagHopf k (DiagM r) := eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
        have hpull : ∀ u v : WithConv (DiagHopf k (DiagM r) →ₐ[k] T'),
            WithConv.toConv (u.ofConv.comp φ_T.toAlgHom) * WithConv.toConv (v.ofConv.comp φ_T.toAlgHom) =
              WithConv.toConv ((u * v).ofConv.comp φ_T.toAlgHom) := fun u v => by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
          have h1 := LinearMap.congr_fun φ_T.map_comp_comul b
          simp only [LinearMap.comp_apply] at h1
          change TensorProduct.map φ_T.toLinearMap φ_T.toLinearMap (Coalgebra.comul (R := k) b) =
            Coalgebra.comul (R := k) (φ_T b) at h1
          change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (u.ofConv.comp φ_T.toAlgHom)
            (v.ofConv.comp φ_T.toAlgHom)) (Coalgebra.comul (R := k) b)) =
            (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map u.ofConv v.ofConv)
              (Coalgebra.comul (R := k) (φ_T b)))
          rw [← h1]
          have hcomp : (Algebra.TensorProduct.map u.ofConv v.ofConv).toLinearMap ∘ₗ
              TensorProduct.map φ_T.toLinearMap φ_T.toLinearMap =
              (Algebra.TensorProduct.map (u.ofConv.comp φ_T.toAlgHom) (v.ofConv.comp φ_T.toAlgHom)).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact congrArg (Algebra.TensorProduct.lmul' k) (LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) b)).symm
        have ht_eq : WithConv.toConv (α.comp t.ofConv) =
            WithConv.toConv (ft.ofConv.comp φ_T.toAlgHom) := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
          change α (t.ofConv x) = α ((Ideal.Quotient.liftₐ I_T t.ofConv (fun y hy => ht y hy))
            (eT.symm (eT (Ideal.Quotient.mk I_T x))))
          rw [eT.symm_apply_apply]; rfl
        have hh_eq : h = WithConv.toConv (fh.ofConv.comp φ_T.toAlgHom) := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
          change h.ofConv x = (Ideal.Quotient.liftₐ I_T h.ofConv (fun y hy => hh y hy))
            (eT.symm (eT (Ideal.Quotient.mk I_T x)))
          rw [eT.symm_apply_apply]; rfl
        have hcomm : WithConv.toConv (α.comp t.ofConv) * h = h * WithConv.toConv (α.comp t.ofConv) := by
          rw [ht_eq, hh_eq, hpull, hpull, mul_comm ft fh]
        rw [hcomm, mul_inv_cancel_right]
      exact ht_C a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  have hB₀_le_T : I_B₀ ≤ I_T := hB₀_le_C.trans hC_le_T
  let J_T : Ideal B := Ideal.map (Ideal.Quotient.mk I_B₀) I_T
  let π_BT_alg : B →ₐ[k] (A ⧸ I_T) :=
    Ideal.Quotient.liftₐ I_B₀ (Ideal.Quotient.mkₐ k I_T) fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hB₀_le_T ha)
  let π_BT : B →ₐc[k] (A ⧸ I_T) :=
    { __ := π_BT_alg
      map_smul' := map_smul π_BT_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk I_B₀ a)
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map π_BT_alg.toLinearMap π_BT_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_B₀ a)) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map π_BT_alg.toLinearMap π_BT_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_B₀).toLinearMap (Ideal.Quotient.mkₐ k I_B₀).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  have hker_πBT : RingHom.ker π_BT.toAlgHom.toRingHom = J_T := by
    ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk I_T a = 0 ↔ Ideal.Quotient.mk I_B₀ a ∈ J_T
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro ha; exact Ideal.mem_map_of_mem _ ha
    · rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      rintro ⟨a', ha', haeq⟩
      have hsub : a - a' ∈ I_B₀ := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, haeq, sub_self])
      simpa using Ideal.add_mem I_T (hB₀_le_T hsub) ha'
  have hJT_hopf : J_T.IsHopfIdeal k := hker_πBT ▸ isHopfIdeal_ker_bialgHom π_BT
  have hπBT_surj : Function.Surjective π_BT := fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I_B₀ a, rfl⟩
  let eJT_alg : (B ⧸ J_T) ≃ₐ[k] (A ⧸ I_T) :=
    (Ideal.quotientEquivAlgOfEq k hker_πBT.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := π_BT.toAlgHom) hπBT_surj)
  have hJT_dom : IsDomain (B ⧸ J_T) :=
    Function.Injective.isDomain eJT_alg.toRingHom eJT_alg.injective
  let eJT : (B ⧸ J_T) ≃ₐc[k] (A ⧸ I_T) :=
    { __ := eJT_alg
      map_smul' := map_smul eJT_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (π_BT b) = Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T b)
        rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun π_BT.counit_comp b
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T b)) =
          Coalgebra.comul (R := k) (π_BT b)
        rw [Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap =
            TensorProduct.map π_BT.toLinearMap π_BT.toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact (LinearMap.congr_fun hc (Coalgebra.comul (R := k) b)).trans
          (LinearMap.congr_fun π_BT.map_comp_comul b) }
  have hJT_tor : IsTorus k ((Spec ↧(B ⧸ J_T)).asOver (Spec ↧k)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJT.trans eT))
  have hJT_max : ∀ (K : Ideal B) [K.IsHopfIdeal k] [IsDomain (B ⧸ K)],
      IsTorus k ((Spec ↧(B ⧸ K)).asOver (Spec ↧k)) → K ≤ J_T → K = J_T := by
    intro K _ _ hKT hK_le
    let KA : Ideal A := Ideal.comap (Ideal.Quotient.mk I_B₀) K
    let φK : A →ₐc[k] (B ⧸ K) := (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I_B₀)
    have hkerKA : RingHom.ker φK.toAlgHom.toRingHom = KA := by ext a; exact Ideal.Quotient.eq_zero_iff_mem
    have hKA_hopf : KA.IsHopfIdeal k := hkerKA ▸ isHopfIdeal_ker_bialgHom φK
    let eKA_alg : (A ⧸ KA) ≃ₐ[k] (B ⧸ K) :=
      (Ideal.quotientEquivAlgOfEq k hkerKA.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom)
          (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
    have hKA_dom : IsDomain (A ⧸ KA) := Function.Injective.isDomain eKA_alg.toRingHom eKA_alg.injective
    let eKA : (A ⧸ KA) ≃ₐc[k] (B ⧸ K) :=
      { __ := eKA_alg
        map_smul' := map_smul eKA_alg
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (φK a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk KA a)
          rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φK.counit_comp a
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk KA a)) = Coalgebra.comul (R := k) (φK a)
          rw [Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k KA).toLinearMap (Ideal.Quotient.mkₐ k KA).toLinearMap =
              TensorProduct.map φK.toLinearMap φK.toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact (LinearMap.congr_fun hc (Coalgebra.comul (R := k) a)).trans
            (LinearMap.congr_fun φK.map_comp_comul a) }
    obtain ⟨rK, ⟨eDK⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hKT
    have hKA_tor : IsTorus k ((Spec ↧(A ⧸ KA)).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eKA.trans eDK))
    have hKA_le : KA ≤ I_T := fun a ha => by
      have h1 : Ideal.Quotient.mk I_B₀ a ∈ J_T := hK_le ha
      rw [← hker_πBT] at h1; exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hKA_eq : KA = I_T := hT_max KA hKA_tor hKA_le
    apply le_antisymm hK_le
    intro z hz; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← hker_πBT] at hz
    have ha : a ∈ I_T := Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [← hKA_eq] at ha; exact ha
  -- Step 3: Build the regular-torus function `f_B ∈ Q_B` (`inclQ f_B ≠ 0` in `B`)!
  obtain ⟨_, Q_B, _, _, _, _, inclQ, hinclQ_inj, hQ_split, _, _, hQ_ker, hQ_dim_sum⟩ :=
    isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (A := B) hB₀_solv
  have hQ_tor : IsTorus k ((Spec ↧Q_B).asOver (Spec ↧k)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hQ_split
  obtain ⟨rQ, ⟨eQ⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hQ_tor
  have hJT_dim_eq_Q : algDim (B ⧸ J_T) = algDim Q_B := by
    obtain ⟨J₁, _, _, hJ₁_split, _, hJ₁_dim⟩ :=
      exists_maximalTorus_mem_of_solvable_semisimple (A := B) hB₀_solv 1 isSemisimplePoint_one
    have hJ₁_tor : IsTorus k ((Spec ↧(B ⧸ J₁)).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ₁_split
    have hJ₁_max : ∀ (K : Ideal B) [K.IsHopfIdeal k] [IsDomain (B ⧸ K)],
        IsTorus k ((Spec ↧(B ⧸ K)).asOver (Spec ↧k)) → K ≤ J₁ → K = J₁ := by
      intro K _ _ hKT hKle
      have hK_le_Q := (torus_rank_bound_and_bijection_of_solvable inclQ
        (fun b => hQ_ker b) K hKT).1
      have hJ₁_eq_Q : algDim (B ⧸ J₁) = algDim Q_B := by omega
      by_contra hne
      have hlt : algDim (B ⧸ J₁) < algDim (B ⧸ K) := by
        let Jbar : Ideal (B ⧸ K) := Ideal.map (Ideal.Quotient.mk K) J₁
        have hJb_ne_bot : Jbar ≠ ⊥ := by
          intro hbot; apply hne; apply le_antisymm hKle
          intro b hb
          have hm : Ideal.Quotient.mk K b ∈ Jbar := Ideal.mem_map_of_mem _ hb
          rw [hbot] at hm; exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm)
        have hJb_ne_top : Jbar ≠ ⊤ := by
          intro htop
          have h1 : (1 : B ⧸ K) ∈ Jbar := htop ▸ Submodule.mem_top
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
          obtain ⟨b, hb, hb1⟩ := h1
          have hsub : b - 1 ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hb1, sub_self])
          exact (Ideal.Quotient.nontrivial_iff.mp inferInstance)
            (Ideal.eq_top_of_isUnit_mem J₁ (by simpa using Ideal.sub_mem J₁ hb (hKle hsub)) isUnit_one)
        have _ : Algebra.FiniteType k (B ⧸ K) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
        have hdim_lt := algDim_quotient_lt_of_ne_bot (k := k) (A := B ⧸ K) hJb_ne_bot hJb_ne_top
        rwa [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hKle)] at hdim_lt
      omega
    obtain ⟨c, hc_eq⟩ := maximalTori_conjugate J₁ hJ₁_tor hJ₁_max J_T hJT_tor hJT_max
    have heq_ring : (B ⧸ J₁) ≃+* (B ⧸ J_T) := by
      rw [← hc_eq]
      exact Ideal.quotientEquiv (Ideal.comap (conjAlgEquiv c).toRingHom J_T) J_T
        (conjAlgEquiv c).toRingEquiv
        (Ideal.map_comap_of_surjective _ (conjAlgEquiv c).surjective J_T).symm
    rw [← algDim_eq_of_ringEquiv heq_ring, hJ₁_dim]; omega
  -- Induce the `ℤ`-linear map `L : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)` from `Q_B ⟶ A ⧸ I_T`!
  have hrQ_eq : rQ = r := by
    have h1 : algDim (DiagHopf k (DiagM rQ)) = rQ := algDim_diagHopf_diagM rQ
    have h2 : algDim (DiagHopf k (DiagM r)) = r := algDim_diagHopf_diagM r
    rw [← h1, ← h2, ← algDim_eq_of_ringEquiv eQ.toAlgEquiv.toRingEquiv,
      ← algDim_eq_of_ringEquiv eT.toAlgEquiv.toRingEquiv,
      ← algDim_eq_of_ringEquiv eJT.toAlgEquiv.toRingEquiv, hJT_dim_eq_Q]
  subst rQ
  let ψ_QT : DiagHopf k (DiagM r) →ₐc[k] DiagHopf k (DiagM r) :=
    (eT.toBialgHom.comp π_BT).comp (inclQ.comp eQ.symm.toBialgHom)
  have hψ_gl : ∀ m : DiagM r, ∃ m' : DiagM r,
      ψ_QT (AddMonoidAlgebra.single m (1 : k)) = AddMonoidAlgebra.single m' (1 : k) := fun m => by
    have hgl : IsGroupLikeElem k (ψ_QT (AddMonoidAlgebra.single m (1 : k))) :=
      { counit_eq_one :=
          (LinearMap.congr_fun ψ_QT.counit_comp (AddMonoidAlgebra.single m (1 : k))).trans
            (AddMonoidAlgebra.counit_single m (1 : k))
        comul_eq_tmul_self :=
          (LinearMap.congr_fun ψ_QT.map_comp_comul (AddMonoidAlgebra.single m (1 : k))).symm.trans (by
            change TensorProduct.map ψ_QT.toLinearMap ψ_QT.toLinearMap
              (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k))) = _
            rw [AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
              TensorProduct.map_tmul, TensorProduct.map_tmul]; rfl) }
    exact eq_single_one_of_isGroupLikeElem k _ hgl
  let L_fun : DiagM r → DiagM r := fun m => (hψ_gl m).choose
  have hL_spec : ∀ m : DiagM r,
      ψ_QT (AddMonoidAlgebra.single m (1 : k)) = AddMonoidAlgebra.single (L_fun m) (1 : k) :=
    fun m => (hψ_gl m).choose_spec
  have hL_add : ∀ m₁ m₂ : DiagM r, L_fun (m₁ + m₂) = L_fun m₁ + L_fun m₂ := fun m₁ m₂ => by
    have hprod : AddMonoidAlgebra.single m₁ (1 : k) * AddMonoidAlgebra.single m₂ (1 : k) =
        AddMonoidAlgebra.single (m₁ + m₂) (1 : k) := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have h1 : AddMonoidAlgebra.single (L_fun (m₁ + m₂)) (1 : k) =
        AddMonoidAlgebra.single (L_fun m₁ + L_fun m₂) (1 : k) := by
      rw [← hL_spec (m₁ + m₂), ← hprod, map_mul, hL_spec m₁, hL_spec m₂,
        AddMonoidAlgebra.single_mul_single, one_mul]
    have h2 := congrArg (fun f : DiagHopf k (DiagM r) => f.coeff (L_fun (m₁ + m₂))) h1
    by_contra hne
    simp [AddMonoidAlgebra.coeff_single, Ne.symm hne] at h2
  have hL_inj : Function.Injective L_fun := by
    have hbij := (torus_rank_bound_and_bijection_of_solvable inclQ (fun b => hQ_ker b) J_T hJT_tor).2 hJT_dim_eq_Q |>.1
    intro m₁ m₂ hm
    have hψ_eq : ψ_QT (AddMonoidAlgebra.single m₁ (1 : k) - AddMonoidAlgebra.single m₂ (1 : k)) = 0 := by
      rw [map_sub, hL_spec m₁, hL_spec m₂, hm, sub_self]
    have hnil : IsNilpotent (AddMonoidAlgebra.single m₁ (1 : k) - AddMonoidAlgebra.single m₂ (1 : k)) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun α => ?_
      let yQ : WithConv (Q_B →ₐ[k] k) := WithConv.toConv (α.comp eQ.toAlgEquiv.toAlgHom)
      obtain ⟨tB, ⟨htB_JT, htB_Q⟩, _⟩ := hbij yQ
      let tT : WithConv (DiagHopf k (DiagM r) →ₐ[k] k) :=
        WithConv.toConv ((Ideal.Quotient.liftₐ J_T tB.ofConv (fun b hb => htB_JT b hb)).comp
          (eJT.trans eT).symm.toAlgEquiv.toAlgHom)
      have hpull_eq : tT.ofConv.comp ψ_QT.toAlgHom = α := by
        apply AlgHom.ext; intro x
        have hq := AlgHom.congr_fun (congrArg WithConv.ofConv htB_Q) (eQ.symm x)
        change tB.ofConv (inclQ (eQ.symm x)) = α (eQ (eQ.symm x)) at hq
        rw [eQ.apply_symm_apply] at hq
        rw [← hq]
        change (Ideal.Quotient.liftₐ J_T tB.ofConv (fun b hb => htB_JT b hb))
          ((eJT.trans eT).symm (eT (π_BT (inclQ (eQ.symm x))))) = _
        have heq_e : (eJT.trans eT).symm (eT (π_BT (inclQ (eQ.symm x)))) =
            Ideal.Quotient.mk J_T (inclQ (eQ.symm x)) := by
          apply (eJT.trans eT).toAlgEquiv.injective
          change (eJT.trans eT) ((eJT.trans eT).symm (eT (π_BT (inclQ (eQ.symm x))))) = _
          rw [(eJT.trans eT).apply_symm_apply]; rfl
        rw [heq_e]; rfl
      have h0 : α (AddMonoidAlgebra.single m₁ (1 : k) - AddMonoidAlgebra.single m₂ (1 : k)) =
          tT.ofConv (ψ_QT (AddMonoidAlgebra.single m₁ (1 : k) - AddMonoidAlgebra.single m₂ (1 : k))) := by
        rw [← hpull_eq]; rfl
      rw [h0, hψ_eq, map_zero]
    have h0 := sub_eq_zero.mp hnil.eq_zero
    have h2 := congrArg (fun f : DiagHopf k (DiagM r) => f.coeff m₁) h0
    by_contra hne
    simp [AddMonoidAlgebra.coeff_single, Ne.symm hne] at h2
  -- Represent `L_fun` as an `r × r` integer matrix `matL` with `det matL ≠ 0`, and use `matL.adjugate`!
  let L_Z : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun v => (L_fun (ULift.up v)).down
        map_zero' := by
          have h0 := hL_add 0 0; rw [add_zero] at h0
          have h0' : L_fun 0 = 0 := add_eq_left.mp h0.symm
          exact congrArg ULift.down h0'
        map_add' := fun u v => congrArg ULift.down (hL_add (ULift.up u) (ULift.up v)) }
  have hLZ_inj : Function.Injective L_Z := fun u v huv => by
    have h1 : L_fun (ULift.up u) = L_fun (ULift.up v) := ULift.ext huv
    exact congrArg ULift.down (hL_inj h1)
  let matL : Matrix (Fin r) (Fin r) ℤ := LinearMap.toMatrix' L_Z
  have hdet_ne : matL.det ≠ 0 := by
    intro hdet0
    let matQ : Matrix (Fin r) (Fin r) ℚ := matL.map (Int.castRingHom ℚ)
    have hdetQ : matQ.det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix matL).det = 0
      rw [← RingHom.map_det, hdet0, map_zero]
    have hnot_inj : ¬ Function.Injective matQ.mulVec := by
      intro hinj
      let eQ_lin : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ) :=
        LinearEquiv.ofBijective (Matrix.mulVecLin matQ) ⟨hinj, LinearMap.surjective_of_injective hinj⟩
      let matInv : Matrix (Fin r) (Fin r) ℚ := LinearMap.toMatrix' eQ_lin.symm.toLinearMap
      have hmul1 : matInv * matQ = 1 := by
        have hmatQ : LinearMap.toMatrix' (Matrix.mulVecLin matQ) = matQ := Matrix.toMatrix'_mulVecLin matQ
        dsimp only [matInv]
        rw [← hmatQ, ← LinearMap.toMatrix'_comp]
        have hcomp : eQ_lin.symm.toLinearMap.comp (Matrix.mulVecLin matQ) = LinearMap.id := by
          apply LinearMap.ext; intro v; exact eQ_lin.symm_apply_apply v
        rw [hcomp, LinearMap.toMatrix'_id]
      have h1 := congrArg Matrix.det hmul1
      rw [Matrix.det_mul, Matrix.det_one, hdetQ, mul_zero] at h1
      exact zero_ne_one h1
    have hex_q : ∃ v : Fin r → ℚ, v ≠ 0 ∧ matQ.mulVec v = 0 := by
      by_contra hall; push Not at hall
      apply hnot_inj
      intro u w huw
      by_contra hne
      exact hall (u - w) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, huw, sub_self])
    obtain ⟨v, hv_ne, hv_0⟩ := hex_q
    let D_den : ℕ := ∏ i : Fin r, (v i).den
    have hD_pos : 0 < D_den := Finset.prod_pos fun i _ => (v i).pos
    let vZ : Fin r → ℤ := fun i => (v i).num * ((D_den / (v i).den : ℕ) : ℤ)
    have hvZ_cast : ∀ i : Fin r, ((vZ i : ℤ) : ℚ) = (D_den : ℚ) * v i := fun i => by
      have hdvd : (v i).den ∣ D_den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
      dsimp only [vZ]
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
      conv_rhs => rw [← Rat.num_div_den (v i)]
      field_simp [hden_ne]
    have hvZ_ne : vZ ≠ 0 := by
      intro h0; apply hv_ne; ext i
      have h1 := hvZ_cast i
      rw [congrFun h0 i, Pi.zero_apply, Int.cast_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
    have hvZ_ker : L_Z vZ = 0 := by
      ext i
      have hcast : ((L_Z vZ i : ℤ) : ℚ) = 0 := by
        have h1 : L_Z vZ = matL.mulVec vZ := by
          simp [matL, LinearMap.toMatrix'_mulVec]
        rw [h1]
        simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hvZ_cast]
        have h2 : ∑ j : Fin r, (matL i j : ℚ) * ((D_den : ℚ) * v j) =
            (D_den : ℚ) * (matQ.mulVec v i) := by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          simp [matQ]; ring
        rw [h2, congrFun hv_0 i, Pi.zero_apply, mul_zero]
      exact Int.cast_eq_zero.mp hcast
    exact hvZ_ne (hLZ_inj (hvZ_ker.trans (map_zero L_Z).symm))
  let d_det : ℤ := matL.det
  let L_adj : DiagM r → DiagM r := fun m => ULift.up (matL.adjugate.mulVec m.down)
  have hL_adj_eq : ∀ m : DiagM r, L_fun (L_adj m) = d_det • m := fun m => by
    apply ULift.ext
    change L_Z (matL.adjugate.mulVec m.down) = d_det • m.down
    have h1 : L_Z (matL.adjugate.mulVec m.down) = (matL * matL.adjugate).mulVec m.down := by
      rw [← Matrix.mulVec_mulVec]
      exact (LinearMap.toMatrix'_mulVec L_Z (matL.adjugate.mulVec m.down)).symm
    rw [h1, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  -- Pick the finite weight set `S_wt` of `T` on `PointDerivation k A` and define `f_B ∈ Q_B`!
  let φT : A →ₐc[k] AddMonoidAlgebra k (DiagM r) := eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
  obtain ⟨S_wt, hS_wt⟩ := exists_finset_pdDiagWeightProj_eq_zero φT
  let f_Q : Q_B := ∏ m ∈ S_wt.erase 0, (eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k)) - 1)
  have hf_Q_ne : f_Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m hm h0
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hLadj_ne : L_adj m ≠ 0 := by
      intro hzero
      have h1 := hL_adj_eq m
      rw [hzero] at h1
      have hL0 : L_fun 0 = 0 := by
        have h := hL_add 0 0; rw [add_zero] at h; exact add_eq_left.mp h.symm
      rw [hL0] at h1
      exact hm0 ((smul_eq_zero.mp h1.symm).resolve_left hdet_ne)
    have h1 : eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k)) = eQ.symm 1 := by
      rw [map_one]; exact sub_eq_zero.mp h0
    have h2 := eQ.symm.injective h1
    have h3 := congrArg (fun f : DiagHopf k (DiagM r) => f.coeff (L_adj m)) h2
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      AddMonoidAlgebra.one_def, Finsupp.single_eq_of_ne hLadj_ne] at h3
    exact one_ne_zero h3
  let f_B : B := inclQ f_Q
  have hf_B_ne : f_B ≠ 0 := fun h => hf_Q_ne (hinclQ_inj (h.trans (map_zero inclQ).symm))
  -- Key regularity property: for any `b ∈ B(k)` with `b(f_B) ≠ 0`, `b_s` is `B`-conjugate to `t₀ ∈ T(k)`
  -- satisfying `centralizerSet_identityComponent_eq_of_regular_torus`!
  have hreg_of_fB : ∀ (bB : WithConv (B →ₐ[k] k)), bB.ofConv f_B ≠ 0 →
      ∃ (cB : WithConv (B →ₐ[k] k)) (t₀ : WithConv (A →ₐ[k] k)),
        KillsIdeal k A I_T t₀ ∧
        kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) (cB⁻¹ * jordanSemisimple bB * cB) = t₀ ∧
        (let I_Ct := centralizerSetIdeal k A {t₀}
         let I_Ct_rad := I_Ct.radical
         letI : I_Ct_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct
         (identityComponentIdeal k (A ⧸ I_Ct_rad)).comap (Ideal.Quotient.mk I_Ct_rad) = I_C) := by
    intro bB hbB
    let bsB := jordanSemisimple bB
    let buB := jordanUnipotent bB
    have hbu_Q : kPointsPullHom (k := k) inclQ buB = 1 :=
      (hQ_ker buB).mpr (isUnipotentPoint_jordanUnipotent bB)
    have hbs_Q : kPointsPullHom (k := k) inclQ bsB = kPointsPullHom (k := k) inclQ bB := by
      have hmul : bB = bsB * buB := jordan_mul bB
      conv_rhs => rw [hmul, map_mul, hbu_Q, mul_one]
    obtain ⟨J', _, _, hJ'_split, hbs_J', hJ'_dim⟩ :=
      exists_maximalTorus_mem_of_solvable_semisimple (A := B) hB₀_solv bsB (isSemisimplePoint_jordanSemisimple bB)
    have hJ'_tor : IsTorus k ((Spec ↧(B ⧸ J')).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ'_split
    have hJ'_max : ∀ (K : Ideal B) [K.IsHopfIdeal k] [IsDomain (B ⧸ K)],
        IsTorus k ((Spec ↧(B ⧸ K)).asOver (Spec ↧k)) → K ≤ J' → K = J' := by
      intro K _ _ hKT hKle
      have hK_le_Q := (torus_rank_bound_and_bijection_of_solvable inclQ (fun b => hQ_ker b) K hKT).1
      have hJ'_eq_Q : algDim (B ⧸ J') = algDim Q_B := by omega
      by_contra hne
      have hlt : algDim (B ⧸ J') < algDim (B ⧸ K) := by
        let Jbar : Ideal (B ⧸ K) := Ideal.map (Ideal.Quotient.mk K) J'
        have hJb_ne_bot : Jbar ≠ ⊥ := by
          intro hbot; apply hne; apply le_antisymm hKle
          intro b hb
          have hm : Ideal.Quotient.mk K b ∈ Jbar := Ideal.mem_map_of_mem _ hb
          rw [hbot] at hm; exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm)
        have hJb_ne_top : Jbar ≠ ⊤ := by
          intro htop
          have h1 : (1 : B ⧸ K) ∈ Jbar := htop ▸ Submodule.mem_top
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
          obtain ⟨b, hb, hb1⟩ := h1
          have hsub : b - 1 ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hb1, sub_self])
          exact (Ideal.Quotient.nontrivial_iff.mp inferInstance)
            (Ideal.eq_top_of_isUnit_mem J' (by simpa using Ideal.sub_mem J' hb (hKle hsub)) isUnit_one)
        have _ : Algebra.FiniteType k (B ⧸ K) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
        have hdim_lt := algDim_quotient_lt_of_ne_bot (k := k) (A := B ⧸ K) hJb_ne_bot hJb_ne_top
        rwa [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hKle)] at hdim_lt
      omega
    obtain ⟨cB, hcB_eq⟩ := maximalTori_conjugate J' hJ'_tor hJ'_max J_T hJT_tor hJT_max
    let t₀B : WithConv (B →ₐ[k] k) := cB⁻¹ * bsB * cB
    have ht₀B_JT : KillsIdeal k B J_T t₀B :=
      ((conj_hopfIdeal_properties cB J_T).2.2.2.1 bsB).mp (hcB_eq ▸ hbs_J')
    let t₀ : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) t₀B
    have ht₀_T : KillsIdeal k A I_T t₀ := fun a ha =>
      ht₀B_JT (Ideal.Quotient.mk I_B₀ a) (Ideal.mem_map_of_mem _ ha)
    -- `t₀B` has the same image in the abelian group `Q_B(k)` as `bB`, so `t₀B(f_B) = bB(f_B) ≠ 0`!
    have ht₀B_Q : kPointsPullHom (k := k) inclQ t₀B = kPointsPullHom (k := k) inclQ bB := by
      dsimp only [t₀B]
      rw [map_mul, map_mul, map_inv, ← hbs_Q]
      -- `Q_B(k) ≃ DiagHopf k (DiagM r)(k)` is abelian!
      have hQ_comm : ∀ u v : WithConv (Q_B →ₐ[k] k), u * v = v * u := fun u v => by
        let pu := kPointsPullHom (k := k) eQ.symm.toBialgHom u
        let pv := kPointsPullHom (k := k) eQ.symm.toBialgHom v
        have h1 := map_mul (kPointsPullHom (k := k) eQ.toBialgHom) pu pv
        have h2 := map_mul (kPointsPullHom (k := k) eQ.toBialgHom) pv pu
        have hu : kPointsPullHom (k := k) eQ.toBialgHom pu = u := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
          change u.ofConv (eQ.symm (eQ q)) = u.ofConv q; rw [eQ.symm_apply_apply]
        have hv : kPointsPullHom (k := k) eQ.toBialgHom pv = v := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
          change v.ofConv (eQ.symm (eQ q)) = v.ofConv q; rw [eQ.symm_apply_apply]
        rw [← hu, ← hv, ← h1, ← h2, mul_comm pu pv]
      rw [hQ_comm _ (kPointsPullHom (k := k) inclQ bsB), mul_assoc, inv_mul_cancel, mul_one]
    have ht₀B_fB : t₀B.ofConv f_B ≠ 0 := by
      have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv ht₀B_Q) f_Q
      exact h1.symm ▸ hbB
    refine ⟨cB, t₀, ht₀_T, rfl, ?_⟩
    refine centralizerSet_identityComponent_eq_of_regular_torus I_T eT S_wt hS_wt t₀ ht₀_T ?_
    intro m hmS hm0 hχ1
    apply ht₀B_fB
    change t₀B.ofConv (inclQ (∏ m' ∈ S_wt.erase 0, (eQ.symm (AddMonoidAlgebra.single (L_adj m') (1 : k)) - 1))) = 0
    rw [map_prod, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm0, hmS⟩) ?_
    rw [map_sub, map_sub, map_one, map_one, sub_eq_zero]
    -- Compute `t₀B (inclQ (eQ.symm (single (L_adj m) 1))) = (χ_t₀ m)^d_det = 1^d_det = 1`!
    have hval_T : t₀B.ofConv (inclQ (eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k)))) =
        (Ideal.Quotient.liftₐ I_T t₀.ofConv (fun a ha => ht₀_T a ha))
          (eT.symm (AddMonoidAlgebra.single (d_det • m) (1 : k))) := by
      rw [← hL_adj_eq m, ← hL_spec (L_adj m)]
      change t₀B.ofConv (inclQ (eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k)))) =
        (Ideal.Quotient.liftₐ I_T t₀.ofConv _) (eT.symm (eT (π_BT (inclQ (eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k)))))))
      rw [eT.symm_apply_apply]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (inclQ (eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k))))
      rw [← ha]; rfl
    rw [hval_T]
    let tT_hom : DiagHopf k (DiagM r) →ₐ[k] k :=
      (Ideal.Quotient.liftₐ I_T t₀.ofConv (fun a ha => ht₀_T a ha)).comp eT.symm.toAlgEquiv.toAlgHom
    have hpow : ∀ n : ℤ, tT_hom (AddMonoidAlgebra.single (n • m) (1 : k)) = 1 := fun n => by
      have hsingle_1 : tT_hom (AddMonoidAlgebra.single m (1 : k)) = 1 := hχ1
      have hsingle_neg : tT_hom (AddMonoidAlgebra.single (-m) (1 : k)) = 1 := by
        have hprod : AddMonoidAlgebra.single m (1 : k) * AddMonoidAlgebra.single (-m) (1 : k) = 1 := by
          rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl
        have := congrArg tT_hom hprod
        rw [map_mul, map_one, hsingle_1, one_mul] at this
        exact this
      induction n using Int.induction_on with
      | zero => simp [zero_smul]; exact map_one tT_hom
      | succ j ih =>
        have hadd : ((j : ℤ) + 1) • m = (j : ℤ) • m + m := by rw [add_smul, one_smul]
        rw [hadd, ← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single, map_mul, ih, hsingle_1, mul_one]
      | pred j ih =>
        have hsub : (-(j : ℤ) - 1) • m = -(j : ℤ) • m + (-m) := by rw [sub_smul, one_smul, sub_eq_add_neg]
        rw [hsub, ← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single, map_mul, ih, hsingle_neg, mul_one]
    exact hpow d_det
  -- Step 4: Conjugation morphism `conjMap : A →ₐ[k] A ⊗[k] B`, apply `fiber_dimension_generic`, and prove `conjMap` is injective!
  let conjMap : A →ₐ[k] A ⊗[k] B :=
    (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)).comp (conjCoact k A)
  have _ : IsDomain (A ⊗[k] B) := isDomain_tensorProduct_of_isAlgClosed (k := k) (A := A) (B := B)
  have _ : Algebra.FiniteType k (A ⊗[k] B) := algebraFiniteType_tensorProduct (k := k) (A := A) (B := B)
  let R_im : Subalgebra k (A ⊗[k] B) := conjMap.range
  have _ : IsDomain R_im := inferInstance
  have _ : Algebra.FiniteType k R_im :=
    Algebra.FiniteType.of_surjective conjMap.rangeRestrict conjMap.rangeRestrict_surjective
  obtain ⟨sR, hsR_ne, hfib⟩ := fiber_dimension_generic (k := k) (A := A ⊗[k] B) (B := R_im) R_im.val Subtype.val_injective
  have hsR_val_ne : sR.1 ≠ 0 := fun h => hsR_ne (Subtype.ext h)
  have htmul_ne : (1 : A) ⊗ₜ[k] f_B ≠ 0 := by
    intro h0
    have h1 := congrArg (Algebra.TensorProduct.lift ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k A)) (AlgHom.id k B)
      (fun _ _ => Commute.all _ _)) h0
    simp only [Algebra.TensorProduct.lift_tmul, map_one, AlgHom.id_apply, one_mul, map_zero] at h1
    exact hf_B_ne h1
  have hprod_ne : sR.1 * ((1 : A) ⊗ₜ[k] f_B) ≠ 0 := mul_ne_zero hsR_val_ne htmul_ne
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : A ⊗[k] B →ₐ[k] k, ψ₀ (sR.1 * ((1 : A) ⊗ₜ[k] f_B)) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprod_ne (isNilpotent_of_forall_algHom_eq_zero (k := k) hall).eq_zero
  rw [map_mul] at hψ₀
  let g₀ : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ₀.comp Algebra.TensorProduct.includeLeft)
  let b₀B : WithConv (B →ₐ[k] k) := WithConv.toConv (ψ₀.comp Algebra.TensorProduct.includeRight)
  have hb₀_fB : b₀B.ofConv f_B ≠ 0 := right_ne_zero_of_mul hψ₀
  have hyR_sR : (ψ₀.comp R_im.val) sR ≠ 0 := left_ne_zero_of_mul hψ₀
  have ⟨hIy_ne_top, hdim_fib⟩ := hfib (ψ₀.comp R_im.val) hyR_sR
  let Iy : Ideal (A ⊗[k] B) := Ideal.map R_im.val.toRingHom (RingHom.ker (ψ₀.comp R_im.val).toRingHom)
  let b₀A : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) b₀B
  let y₀ : WithConv (A →ₐ[k] k) := g₀ * b₀A * g₀⁻¹
  have hψ₀_μ : ψ₀.comp conjMap = y₀.ofConv := by
    apply AlgHom.ext; intro a
    have hlift : ψ₀ = Algebra.TensorProduct.lift g₀.ofConv b₀B.ofConv (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'
      intro x y
      rw [Algebra.TensorProduct.lift_tmul]
      change ψ₀ (x ⊗ₜ[k] y) = ψ₀ (x ⊗ₜ[k] 1) * ψ₀ (1 ⊗ₜ[k] y)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [AlgHom.comp_apply]
    change ψ₀ ((Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) (conjCoact k A a)) = y₀.ofConv a
    rw [hlift]
    have hcomp_lift : (Algebra.TensorProduct.lift g₀.ofConv b₀B.ofConv (fun _ _ => Commute.all _ _)).comp
        (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) =
        Algebra.TensorProduct.lift g₀.ofConv b₀A.ofConv (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'; intro x y; rfl
    rw [← AlgHom.comp_apply, hcomp_lift, lift_conjCoact]
  -- Step 5: Project the reduced fiber `(A ⊗[k] B) ⧸ Iy.radical` onto `A ⧸ J_F` and show `algDim (A ⧸ J_F) ≤ algDim B`!
  let π₁ : A →ₐ[k] (A ⊗[k] B) ⧸ Iy.radical :=
    (Ideal.Quotient.mkₐ k Iy.radical).comp Algebra.TensorProduct.includeLeft
  have hπ₁_surj : Function.Surjective π₁ := by
    let conjY₀ : A →ₐ[k] A :=
      (Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp y₀.ofConv)
        (fun _ _ => Commute.all _ _)).comp (invConjCoact k A)
    have hconjY₀_eval : ∀ (x : WithConv (A →ₐ[k] k)) (a : A),
        x.ofConv (conjY₀ a) = (x⁻¹ * y₀ * x).ofConv a := fun x a => by
      have hc : x.ofConv.comp conjY₀ =
          (Algebra.TensorProduct.lift x.ofConv y₀.ofConv (fun _ _ => Commute.all _ _)).comp (invConjCoact k A) := by
        apply AlgHom.ext; intro u
        have hcomp : x.ofConv.comp (Algebra.TensorProduct.lift (AlgHom.id k A)
            ((Algebra.ofId k A).comp y₀.ofConv) (fun _ _ => Commute.all _ _)) =
            Algebra.TensorProduct.lift x.ofConv y₀.ofConv (fun _ _ => Commute.all _ _) := by
          apply Algebra.TensorProduct.ext'; intro v w
          simp [Algebra.ofId_apply, AlgHom.commutes]
        exact AlgHom.congr_fun hcomp (invConjCoact k A u)
      rw [← AlgHom.comp_apply, hc, AlgHom.comp_apply, lift_invConjCoact]
    have hmem_rad : ∀ a : A, (1 : A) ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a - (conjY₀ a) ⊗ₜ[k] (1 : B) ∈ Iy.radical := by
      intro a
      -- By Nullstellensatz on `(A ⊗[k] B) ⧸ Iy.radical` (reduced!), check every `k`-point killing `Iy`!
      have _ : Algebra.FiniteType k ((A ⊗[k] B) ⧸ Iy) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iy) Ideal.Quotient.mk_surjective
      have hnil : IsNilpotent (Ideal.Quotient.mk Iy ((1 : A) ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a - (conjY₀ a) ⊗ₜ[k] (1 : B))) :=
        isNilpotent_of_forall_algHom_eq_zero (k := k) (A := (A ⊗[k] B) ⧸ Iy) fun φ => by
        let ψ : A ⊗[k] B →ₐ[k] k := φ.comp (Ideal.Quotient.mkₐ k Iy)
        have hψ_Iy : ∀ z ∈ Iy, ψ z = 0 := fun z hz => by
          change φ (Ideal.Quotient.mk Iy z) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
        let x : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp Algebra.TensorProduct.includeLeft)
        let b'B : WithConv (B →ₐ[k] k) := WithConv.toConv (ψ.comp Algebra.TensorProduct.includeRight)
        let b'A : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) b'B
        have hψ_μ : ψ.comp conjMap = y₀.ofConv := by
          apply AlgHom.ext; intro u
          have hmem : conjMap u - algebraMap k (A ⊗[k] B) (y₀.ofConv u) ∈ Iy := by
            have h1 : (⟨conjMap u, ⟨u, rfl⟩⟩ : R_im) - algebraMap k R_im (y₀.ofConv u) ∈
                RingHom.ker (ψ₀.comp R_im.val).toRingHom := by
              rw [RingHom.mem_ker]
              change ψ₀ (conjMap u - algebraMap k (A ⊗[k] B) (y₀.ofConv u)) = 0
              rw [map_sub, AlgHom.commutes]
              change ψ₀ (conjMap u) - y₀.ofConv u = 0
              rw [← AlgHom.comp_apply, hψ₀_μ, sub_self]
            exact Ideal.mem_map_of_mem _ h1
          have h0 := hψ_Iy _ hmem
          rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
          exact h0
        have hconj_eq : x * b'A * x⁻¹ = y₀ := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro u
          have hlift : ψ = Algebra.TensorProduct.lift x.ofConv b'B.ofConv (fun _ _ => Commute.all _ _) := by
            apply Algebra.TensorProduct.ext'; intro v w
            rw [Algebra.TensorProduct.lift_tmul]
            change ψ (v ⊗ₜ[k] w) = ψ (v ⊗ₜ[k] 1) * ψ (1 ⊗ₜ[k] w)
            rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h1 := AlgHom.congr_fun hψ_μ u
          rw [AlgHom.comp_apply] at h1
          rw [← h1]
          change (x * b'A * x⁻¹).ofConv u = ψ ((Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) (conjCoact k A u))
          rw [hlift]
          have hcomp_lift : (Algebra.TensorProduct.lift x.ofConv b'B.ofConv (fun _ _ => Commute.all _ _)).comp
              (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) =
              Algebra.TensorProduct.lift x.ofConv b'A.ofConv (fun _ _ => Commute.all _ _) := by
            apply Algebra.TensorProduct.ext'; intro v w; rfl
          rw [← AlgHom.comp_apply, hcomp_lift, lift_conjCoact]
        have hb'_eq : b'A = x⁻¹ * y₀ * x := by rw [← hconj_eq]; group
        change ψ ((1 : A) ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a - (conjY₀ a) ⊗ₜ[k] (1 : B)) = 0
        rw [map_sub, sub_eq_zero]
        have hL : ψ ((1 : A) ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a) = b'A.ofConv a := rfl
        have hR : ψ ((conjY₀ a) ⊗ₜ[k] (1 : B)) = x.ofConv (conjY₀ a) := rfl
        rw [hL, hR, hconjY₀_eval, hb'_eq]
      obtain ⟨m, hm⟩ := hnil
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
      exact ⟨m, hm⟩
    intro z
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨a₁, ha₁⟩ := h₁; obtain ⟨a₂, ha₂⟩ := h₂
      exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, map_add]⟩
    | tmul a b =>
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨a * conjY₀ a', ?_⟩
      change Ideal.Quotient.mk Iy.radical ((a * conjY₀ a') ⊗ₜ[k] (1 : B)) =
        Ideal.Quotient.mk Iy.radical (a ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a')
      rw [Ideal.Quotient.eq]
      have hdiff : (a * conjY₀ a') ⊗ₜ[k] (1 : B) - a ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a' =
          (a ⊗ₜ[k] (1 : B)) * ((conjY₀ a') ⊗ₜ[k] (1 : B) - (1 : A) ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a') := by
        rw [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, mul_one, one_mul]
      rw [hdiff]
      exact Ideal.mul_mem_left _ _ (by simpa using Submodule.neg_mem _ (hmem_rad a'))
  let J_F : Ideal A := RingHom.ker π₁.toRingHom
  have hJF_eq : ((A ⧸ J_F) ≃+* ((A ⊗[k] B) ⧸ Iy.radical)) :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).toRingEquiv
  have hJF_ne_top : J_F ≠ ⊤ := by
    intro htop
    have : Subsingleton ((A ⊗[k] B) ⧸ Iy.radical) := by
      have h1 : Subsingleton (A ⧸ J_F) := by
        rw [htop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
      exact hJF_eq.symm.injective.subsingleton
    have hrad_top : Iy.radical = ⊤ := Ideal.Quotient.subsingleton_iff.mp this
    have h1 : (1 : A ⊗[k] B) ∈ Iy.radical := hrad_top ▸ Submodule.mem_top
    obtain ⟨m, hm⟩ := h1
    rw [one_pow] at hm
    exact hIy_ne_top (Ideal.eq_top_of_isUnit_mem Iy hm isUnit_one)
  -- Show that every `x ∈ G(k)` killing `J_F` lies in a FINITE union of left cosets `w * B₀(k)`!
  obtain ⟨cB₀, t₀, ht₀_T, ht₀_eq, ht₀_cent⟩ := hreg_of_fB b₀B hb₀_fB
  let c₀ : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) cB₀
  have hy₀s_eq : jordanSemisimple y₀ = (g₀ * c₀) * t₀ * (g₀ * c₀)⁻¹ := by
    have hb₀s : jordanSemisimple b₀A = c₀ * t₀ * c₀⁻¹ := by
      have hm := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom I_B₀) b₀B).1
      change jordanSemisimple b₀A = kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) (jordanSemisimple b₀B) at hm
      have ht := congrArg (fun u => c₀ * u * c₀⁻¹) ht₀_eq
      dsimp only [c₀] at ht ⊢
      rw [← map_inv, ← map_mul, ← map_mul] at ht
      have hsimp : cB₀ * (cB₀⁻¹ * jordanSemisimple b₀B * cB₀) * cB₀⁻¹ = jordanSemisimple b₀B := by group
      rw [hsimp] at ht
      exact hm.trans ht
    have hconj_ss : jordanSemisimple (g₀ * b₀A * g₀⁻¹) = g₀ * jordanSemisimple b₀A * g₀⁻¹ := by
      have hm := (jordan_map_bialgHom (conjBialgEquiv g₀).toBialgHom b₀A).1
      have hpull : ∀ x : WithConv (A →ₐ[k] k),
          WithConv.toConv (x.ofConv.comp (conjBialgEquiv g₀).toBialgHom.toAlgHom) = g₀ * x * g₀⁻¹ := fun x => by
        apply WithConv.ofConv_injective; exact comp_conjAlgEquiv x g₀
      rw [hpull, hpull] at hm
      exact hm
    rw [hconj_ss, hb₀s]; group
  -- Finite set of `T(k)` elements conjugate to `t₀` in `G(k)`!
  have hfin_T : { t' : WithConv (A →ₐ[k] k) | KillsIdeal k A I_T t' ∧
      ∃ z : WithConv (A →ₐ[k] k), z⁻¹ * t₀ * z = t' }.Finite :=
    finite_torus_inter_conjugacyClass I_T hT_tor t₀
  let T_conj : Finset (WithConv (A →ₐ[k] k)) := hfin_T.toFinset
  let zWit : ∀ t' ∈ T_conj, WithConv (A →ₐ[k] k) := fun t' ht' =>
    (hfin_T.mem_toFinset.mp ht').2.choose
  have hzWit_spec : ∀ (t' : WithConv (A →ₐ[k] k)) (ht' : t' ∈ T_conj),
      (zWit t' ht')⁻¹ * t₀ * (zWit t' ht') = t' := fun t' ht' =>
    (hfin_T.mem_toFinset.mp ht').2.choose_spec
  obtain ⟨F_Ct, hFCt_mem, hFCt_coset⟩ := exists_finset_cosets_identityComponent (k := k) (centralizerSetIdeal k A {t₀})
  let W : Finset (WithConv (A →ₐ[k] k)) :=
    F_Ct.biUnion fun f => T_conj.attach.image fun t' => g₀ * c₀ * f * zWit t'.1 t'.2
  have hJF_cover : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A J_F x →
      ∃ w ∈ W, KillsIdeal k A I_B₀ (w⁻¹ * x) := by
    intro x hx_JF
    let ψ_x : A ⊗[k] B →ₐ[k] k :=
      ((Ideal.Quotient.liftₐ J_F x.ofConv fun a ha => hx_JF a ha).comp
        (Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).symm.toAlgHom).comp
        (Ideal.Quotient.mkₐ k Iy.radical)
    have hψx_x : ψ_x.comp Algebra.TensorProduct.includeLeft = x.ofConv := by
      apply AlgHom.ext; intro a
      change (Ideal.Quotient.liftₐ J_F x.ofConv (fun u hu => hx_JF u hu))
        ((Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).symm (π₁ a)) = x.ofConv a
      have h1 : (Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).symm (π₁ a) =
          Ideal.Quotient.mk J_F a := by
        apply (Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).injective
        rw [AlgEquiv.apply_symm_apply]; rfl
      rw [h1]; rfl
    let b'B : WithConv (B →ₐ[k] k) := WithConv.toConv (ψ_x.comp Algebra.TensorProduct.includeRight)
    let b'A : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) b'B
    have hb'_eq : x⁻¹ * y₀ * x = b'A := by
      have hψx_Iy : ∀ z ∈ Iy, ψ_x z = 0 := fun z hz => by
        change (Ideal.Quotient.liftₐ J_F x.ofConv (fun u hu => hx_JF u hu))
          ((Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).symm (Ideal.Quotient.mk Iy.radical z)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hz), map_zero]
        exact map_zero _
      have hψx_μ : ψ_x.comp conjMap = y₀.ofConv := by
        apply AlgHom.ext; intro u
        have hmem : conjMap u - algebraMap k (A ⊗[k] B) (y₀.ofConv u) ∈ Iy := by
          have h1 : (⟨conjMap u, ⟨u, rfl⟩⟩ : R_im) - algebraMap k R_im (y₀.ofConv u) ∈
              RingHom.ker (ψ₀.comp R_im.val).toRingHom := by
            rw [RingHom.mem_ker]
            change ψ₀ (conjMap u - algebraMap k (A ⊗[k] B) (y₀.ofConv u)) = 0
            rw [map_sub, AlgHom.commutes]
            change ψ₀ (conjMap u) - y₀.ofConv u = 0
            rw [← AlgHom.comp_apply, hψ₀_μ, sub_self]
          exact Ideal.mem_map_of_mem _ h1
        have h0 := hψx_Iy _ hmem
        rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
        exact h0
      have hconj_eq : x * b'A * x⁻¹ = y₀ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro u
        have hlift : ψ_x = Algebra.TensorProduct.lift x.ofConv b'B.ofConv (fun _ _ => Commute.all _ _) := by
          apply Algebra.TensorProduct.ext'; intro v w
          rw [Algebra.TensorProduct.lift_tmul, ← AlgHom.congr_fun hψx_x v]
          change ψ_x (v ⊗ₜ[k] w) = ψ_x (v ⊗ₜ[k] 1) * ψ_x (1 ⊗ₜ[k] w)
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h1 := AlgHom.congr_fun hψx_μ u
        rw [AlgHom.comp_apply] at h1
        rw [← h1]
        change (x * b'A * x⁻¹).ofConv u = ψ_x ((Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) (conjCoact k A u))
        rw [hlift]
        have hcomp_lift : (Algebra.TensorProduct.lift x.ofConv b'B.ofConv (fun _ _ => Commute.all _ _)).comp
            (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) =
            Algebra.TensorProduct.lift x.ofConv b'A.ofConv (fun _ _ => Commute.all _ _) := by
          apply Algebra.TensorProduct.ext'; intro v w; rfl
        rw [← AlgHom.comp_apply, hcomp_lift, lift_conjCoact]
      rw [← hconj_eq]; group
    -- Conjugate `(b'B)_s` inside `B₀` into `T`!
    let b'sB := jordanSemisimple b'B
    obtain ⟨J'', _, _, hJ''_split, hb's_J'', hJ''_dim⟩ :=
      exists_maximalTorus_mem_of_solvable_semisimple (A := B) hB₀_solv b'sB (isSemisimplePoint_jordanSemisimple b'B)
    have hJ''_tor : IsTorus k ((Spec ↧(B ⧸ J'')).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ''_split
    have hJ''_max : ∀ (K : Ideal B) [K.IsHopfIdeal k] [IsDomain (B ⧸ K)],
        IsTorus k ((Spec ↧(B ⧸ K)).asOver (Spec ↧k)) → K ≤ J'' → K = J'' := by
      intro K _ _ hKT hKle
      have hK_le_Q := (torus_rank_bound_and_bijection_of_solvable inclQ (fun b => hQ_ker b) K hKT).1
      have hJ''_eq_Q : algDim (B ⧸ J'') = algDim Q_B := by omega
      by_contra hne
      have hlt : algDim (B ⧸ J'') < algDim (B ⧸ K) := by
        let Jbar : Ideal (B ⧸ K) := Ideal.map (Ideal.Quotient.mk K) J''
        have hJb_ne_bot : Jbar ≠ ⊥ := by
          intro hbot; apply hne; apply le_antisymm hKle
          intro b hb
          have hm : Ideal.Quotient.mk K b ∈ Jbar := Ideal.mem_map_of_mem _ hb
          rw [hbot] at hm; exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm)
        have hJb_ne_top : Jbar ≠ ⊤ := by
          intro htop
          have h1 : (1 : B ⧸ K) ∈ Jbar := htop ▸ Submodule.mem_top
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
          obtain ⟨b, hb, hb1⟩ := h1
          have hsub : b - 1 ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hb1, sub_self])
          exact (Ideal.Quotient.nontrivial_iff.mp inferInstance)
            (Ideal.eq_top_of_isUnit_mem J'' (by simpa using Ideal.sub_mem J'' hb (hKle hsub)) isUnit_one)
        have _ : Algebra.FiniteType k (B ⧸ K) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
        have hdim_lt := algDim_quotient_lt_of_ne_bot (k := k) (A := B ⧸ K) hJb_ne_bot hJb_ne_top
        rwa [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hKle)] at hdim_lt
      omega
    obtain ⟨dB, hdB_eq⟩ := maximalTori_conjugate J'' hJ''_tor hJ''_max J_T hJT_tor hJT_max
    let t'B : WithConv (B →ₐ[k] k) := dB⁻¹ * b'sB * dB
    have ht'B_JT : KillsIdeal k B J_T t'B :=
      ((conj_hopfIdeal_properties dB J_T).2.2.2.1 b'sB).mp (hdB_eq ▸ hb's_J'')
    let dA : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) dB
    let t' : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) t'B
    have ht'_T : KillsIdeal k A I_T t' := fun a ha => ht'B_JT (Ideal.Quotient.mk I_B₀ a) (Ideal.mem_map_of_mem _ ha)
    have hdA_B₀ : KillsIdeal k A I_B₀ dA := fun a ha => by
      change dB.ofConv (Ideal.Quotient.mk I_B₀ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    -- Show `t' = (g₀ * c₀)⁻¹ * x * dA` conjugates `t₀` to `t'`!
    have ht'_conj : ((g₀ * c₀)⁻¹ * x * dA)⁻¹ * t₀ * ((g₀ * c₀)⁻¹ * x * dA) = t' := by
      have hb's_eq : jordanSemisimple b'A = x⁻¹ * jordanSemisimple y₀ * x := by
        have hm := (jordan_map_bialgHom (conjBialgEquiv x⁻¹).toBialgHom y₀).1
        have hpull : ∀ w : WithConv (A →ₐ[k] k),
            WithConv.toConv (w.ofConv.comp (conjBialgEquiv x⁻¹).toBialgHom.toAlgHom) = x⁻¹ * w * x := fun w => by
          have h1 := comp_conjAlgEquiv w x⁻¹
          rw [inv_inv] at h1
          exact WithConv.ofConv_injective h1
        rw [hpull, hpull, hb'_eq] at hm
        exact hm
      have hm' := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom I_B₀) b'B).1
      change jordanSemisimple b'A = kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) b'sB at hm'
      have ht'eq : t' = dA⁻¹ * jordanSemisimple b'A * dA := by
        dsimp only [t', t'B, dA]
        rw [map_mul, map_mul, map_inv, ← hm']
      rw [ht'eq, hb's_eq, hy₀s_eq]; group
    have ht'_mem : t' ∈ T_conj := hfin_T.mem_toFinset.mpr ⟨ht'_T, ⟨(g₀ * c₀)⁻¹ * x * dA, ht'_conj⟩⟩
    -- Therefore `u := (g₀ * c₀)⁻¹ * x * dA * (zWit t' ht'_mem)⁻¹` lies in `C_G(t₀)(k)`!
    let z' := zWit t' ht'_mem
    let u : WithConv (A →ₐ[k] k) := (g₀ * c₀)⁻¹ * x * dA * z'⁻¹
    have hu_Ct : KillsIdeal k A (centralizerSetIdeal k A {t₀}) u := by
      rw [killsIdeal_centralizerSetIdeal_iff]
      intro y hy; rw [Set.mem_singleton_iff.mp hy]
      have hid : WithConv.toConv ((Algebra.ofId k k).comp t₀.ofConv) = t₀ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      rw [hid]
      have hz' := hzWit_spec t' ht'_mem
      calc u * t₀ * u⁻¹
          = (g₀ * c₀)⁻¹ * x * dA * (z'⁻¹ * t₀ * z') * ((g₀ * c₀)⁻¹ * x * dA)⁻¹ := by dsimp only [u]; group
        _ = (g₀ * c₀)⁻¹ * x * dA * t' * ((g₀ * c₀)⁻¹ * x * dA)⁻¹ := by rw [hz']
        _ = t₀ := by rw [← ht'_conj]; group
    obtain ⟨f, hf_F, hf_C0⟩ := hFCt_coset u hu_Ct
    -- Show `z'⁻¹ * (f⁻¹ * u) * z'` lies in `C_G(T)(k)` (because `z'` conjugates `C_G(t₀)°` to `C_G(t')° = C_G(T)`)!
    have hz'fu_C : KillsIdeal k A I_C (z'⁻¹ * (f⁻¹ * u) * z') :=
      conj_centralizerSet_identityComponent_mem_centralizer I_T t₀ t' z' (f⁻¹ * u)
        ht'_T (hzWit_spec t' ht'_mem) ht₀_cent hf_C0
    refine ⟨g₀ * c₀ * f * z',
      Finset.mem_biUnion.mpr ⟨f, hf_F, Finset.mem_image.mpr ⟨⟨t', ht'_mem⟩, Finset.mem_attach _ _, rfl⟩⟩, ?_⟩
    have hprod : (g₀ * c₀ * f * z')⁻¹ * x = (z'⁻¹ * (f⁻¹ * u) * z') * dA⁻¹ := by
      dsimp only [u]; group
    rw [hprod]
    exact killsIdeal_mul_of_isHopfIdeal I_B₀ (fun a ha => hz'fu_C a (hB₀_le_C ha))
      (killsIdeal_inv_of_isHopfIdeal I_B₀ hdA_B₀)
  -- Conclude `⨅ w ∈ W, I_w ≤ J_F`, hence `algDim (A ⧸ J_F) ≤ algDim B`!
  let I_w : WithConv (A →ₐ[k] k) → Ideal A := fun w => Ideal.comap (leftTransAlgEquiv w).toRingHom I_B₀
  have hinf_le : (⨅ w ∈ W, I_w w) ≤ J_F := by
    intro a ha
    have hnil : IsNilpotent (Ideal.Quotient.mk J_F a) := by
      have _ : Algebra.FiniteType k (A ⧸ J_F) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J_F) Ideal.Quotient.mk_surjective
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let x : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k J_F))
      have hx_JF : KillsIdeal k A J_F x := fun u hu => by
        change φ (Ideal.Quotient.mk J_F u) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]
      obtain ⟨w, hwW, hwx⟩ := hJF_cover x hx_JF
      have ha_w : a ∈ I_w w := (Ideal.mem_iInf.mp ha w |> fun h => Ideal.mem_iInf.mp h hwW)
      have h1 := AlgHom.congr_fun (comp_leftTransAlgHom (w⁻¹ * x) w) a
      rw [mul_inv_cancel_left] at h1
      exact h1.symm.trans (hwx (leftTransAlgHom w a) ha_w)
    have hJF_red : _root_.IsReduced (A ⧸ J_F) := by
      have hrad_red : _root_.IsReduced ((A ⊗[k] B) ⧸ Iy.radical) := by
        rw [isReduced_iff]; intro q ⟨m, hm⟩
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical Iy ⟨m, hm⟩)
      rw [isReduced_iff]; intro q hq
      exact hJF_eq.injective ((hq.map hJF_eq.toRingHom).eq_zero.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  have hJF_dim_le : algDim (A ⧸ J_F) ≤ algDim B := by
    refine algDim_quotient_le_of_finset_inf_le (k := k) W I_w hJF_ne_top hinf_le (algDim B) fun w _ => ?_
    have heq : (A ⧸ I_w w) ≃+* B :=
      Ideal.quotientEquiv (I_w w) I_B₀ (leftTransAlgEquiv w).toRingEquiv
        (Ideal.map_comap_of_surjective _ (leftTransAlgEquiv w).surjective I_B₀).symm
    exact le_of_eq (algDim_eq_of_ringEquiv heq)
  -- Step 6: Dimension comparison forces `ker conjMap = ⊥`, so `conjMap` is injective!
  have hμ_inj : Function.Injective conjMap := by
    have hdim_tens : algDim (A ⊗[k] B) = algDim A + algDim B :=
      algDim_tensorProduct (k := k) (A := A) (B := B)
    have hdim_Iy : algDim ((A ⊗[k] B) ⧸ Iy) = algDim (A ⧸ J_F) := by
      rw [← algDim_quotient_radical Iy, ← algDim_eq_of_ringEquiv hJF_eq]
    have hdim_fib' : algDim (A ⊗[k] B) = algDim R_im + algDim ((A ⊗[k] B) ⧸ Iy) := hdim_fib
    have hdim_R_ge : algDim A ≤ algDim R_im := by omega
    change Function.Injective conjMap.toRingHom
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hker_ne
    have hker_ne_top : RingHom.ker conjMap.toRingHom ≠ ⊤ := by
      intro htop
      have h1 : (1 : A) ∈ RingHom.ker conjMap.toRingHom := htop ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    have hlt := algDim_quotient_lt_of_ne_bot (k := k) (A := A) hker_ne hker_ne_top
    have hker_eq : RingHom.ker conjMap.toRingHom = RingHom.ker conjMap.rangeRestrict.toRingHom := by
      ext a; simp [RingHom.mem_ker, Subtype.ext_iff]
    have heq_R : (A ⧸ RingHom.ker conjMap.toRingHom) ≃+* R_im :=
      ((Ideal.quotientEquivAlgOfEq k hker_eq).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := conjMap.rangeRestrict) conjMap.rangeRestrict_surjective)).toRingEquiv
    have hdim_ker : algDim (A ⧸ RingHom.ker conjMap.toRingHom) = algDim R_im :=
      algDim_eq_of_ringEquiv (A := A ⧸ RingHom.ker conjMap.toRingHom) (B := R_im) heq_R
    change algDim (A ⧸ RingHom.ker conjMap.toRingHom) < algDim A at hlt
    rw [hdim_ker] at hlt
    omega
  -- Step 7: Apply `exists_basicOpen_subset_range_algHom` + `forall_exists_conj_mem_borel_of_basicOpen`!
  obtain ⟨f_nz, hf_nz, hlift_open⟩ := exists_basicOpen_subset_range_algHom conjMap hμ_inj
  exact forall_exists_conj_mem_borel_of_basicOpen I_B₀ hB₀ hf_nz fun g' hg' => by
    obtain ⟨ψ, hψ⟩ := hlift_open g'.ofConv hg'
    let h : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp Algebra.TensorProduct.includeLeft)
    let bB : WithConv (B →ₐ[k] k) := WithConv.toConv (ψ.comp Algebra.TensorProduct.includeRight)
    let bA : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) bB
    have hbA_B₀ : KillsIdeal k A I_B₀ bA := fun a ha => by
      change bB.ofConv (Ideal.Quotient.mk I_B₀ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hconj_g : h * bA * h⁻¹ = g' := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      have hlift : ψ = Algebra.TensorProduct.lift h.ofConv bB.ofConv (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'; intro v w
        rw [Algebra.TensorProduct.lift_tmul]
        change ψ (v ⊗ₜ[k] w) = ψ (v ⊗ₜ[k] 1) * ψ (1 ⊗ₜ[k] w)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have h1 := AlgHom.congr_fun hψ a
      rw [← h1, AlgHom.comp_apply]
      change (h * bA * h⁻¹).ofConv a = ψ ((Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) (conjCoact k A a))
      rw [hlift]
      have hcomp_lift : (Algebra.TensorProduct.lift h.ofConv bB.ofConv (fun _ _ => Commute.all _ _)).comp
          (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) =
          Algebra.TensorProduct.lift h.ofConv bA.ofConv (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'; intro v w; rfl
      rw [← AlgHom.comp_apply, hcomp_lift, lift_conjCoact]
    refine ⟨h, ?_⟩
    rw [← hconj_g, show h⁻¹ * (h * bA * h⁻¹) * h = bA by group]
    exact hbA_B₀

/-- **Theorem (2) — Every semisimple element of a connected linear algebraic group lies in a
maximal torus**: for any connected linear algebraic group `G = Spec A` over an algebraically closed
field `k` and any semisimple element `s ∈ G(k)`, there exists a maximal torus `I_T` of `G` with
`KillsIdeal k A I_T s`. -/
theorem exists_maximalTorus_mem_of_isSemisimple {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (s : WithConv (A →ₐ[k] k)) (hs : IsSemisimplePoint s) :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
      IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)) ∧
      KillsIdeal k A I_T s ∧
      ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I_T → J = I_T := by
  classical
  -- Pick a Borel `I_B` (containing `1`) and conjugate `s` into `B(k)` via `exists_conj_mem_borel`!
  let I_triv : Ideal A := RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom
  have htriv_hopf : I_triv.IsHopfIdeal k := isHopfIdeal_ker_bialgHom (Bialgebra.counitBialgHom k A)
  have hcounit_surj : Function.Surjective (Bialgebra.counitAlgHom k A) :=
    fun c => ⟨algebraMap k A c, (Bialgebra.counitAlgHom k A).commutes c⟩
  have htriv_dom : IsDomain (A ⧸ I_triv) :=
    Function.Injective.isDomain
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) hcounit_surj).toRingHom
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) hcounit_surj).injective
  have htriv_solv : Group.IsSolvable (WithConv ((A ⧸ I_triv) →ₐ[k] k)) := by
    have _ : Subsingleton (WithConv ((A ⧸ I_triv) →ₐ[k] k)) := ⟨fun f g => by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have ha : Ideal.Quotient.mk I_triv a = algebraMap k (A ⧸ I_triv) (Coalgebra.counit (R := k) a) := by
        change Ideal.Quotient.mk I_triv a = Ideal.Quotient.mk I_triv (algebraMap k A (Coalgebra.counit (R := k) a))
        rw [Ideal.Quotient.eq]
        change Coalgebra.counit (R := k) (a - algebraMap k A (Coalgebra.counit (R := k) a)) = 0
        rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
      rw [ha, AlgHom.commutes, AlgHom.commutes]⟩
    exact Group.isSolvable_of_comm (fun a b => Subsingleton.elim _ _)
  obtain ⟨I_B, hB, _⟩ := exists_borelIdeal_le_of_solvable I_triv htriv_solv
  have hB_hopf : I_B.IsHopfIdeal k := hB.1
  have hB_dom : IsDomain (A ⧸ I_B) := hB.2.1
  have hB_solv : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k)) := hB.2.2.1
  obtain ⟨h, hh⟩ := exists_conj_mem_borel I_B hB s
  let s' : WithConv (A →ₐ[k] k) := h⁻¹ * s * h
  have hs'_ss : IsSemisimplePoint s' := by
    have h1 := isSemisimplePoint_kPointsPullHom (conjBialgEquiv h⁻¹).toBialgHom hs
    have heq : kPointsPullHom (k := k) (conjBialgEquiv h⁻¹).toBialgHom s = s' := by
      have h2 := comp_conjAlgEquiv s h⁻¹
      rw [inv_inv] at h2
      exact WithConv.ofConv_injective h2
    rwa [heq] at h1
  let s'B : WithConv ((A ⧸ I_B) →ₐ[k] k) :=
    WithConv.toConv (Ideal.Quotient.liftₐ I_B s'.ofConv fun a ha => hh a ha)
  have _ : Algebra.FiniteType k (A ⧸ I_B) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  have hs'B_ss : IsSemisimplePoint s'B := by
    have hpull : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) s'B = s' := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    have hm := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom I_B) s'B).1
    have h1 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) (jordanSemisimple s'B) =
        kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) s'B := by
      change WithConv.toConv ((jordanSemisimple s'B).ofConv.comp (Bialgebra.Quotient.mkBialgHom I_B).toAlgHom) = _
      rw [← hm]
      change jordanSemisimple (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) s'B) = _
      rw [hpull]
      exact hs'_ss.symm
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (AlgHom.congr_fun (congrArg WithConv.ofConv h1) a).symm
  obtain ⟨J_T, _, _, hJT_split, hs'B_JT, _⟩ :=
    exists_maximalTorus_mem_of_solvable_semisimple (A := A ⧸ I_B) hB_solv s'B hs'B_ss
  -- Pull `J_T` back to a torus `I_S` of `A` containing `s'`, enlarge to a maximal torus `I_T₀`, and conjugate by `h`!
  let I_S : Ideal A := Ideal.comap (Ideal.Quotient.mk I_B) J_T
  let φS : A →ₐc[k] ((A ⧸ I_B) ⧸ J_T) :=
    (Bialgebra.Quotient.mkBialgHom J_T).comp (Bialgebra.Quotient.mkBialgHom I_B)
  have hkerS : RingHom.ker φS.toAlgHom.toRingHom = I_S := by ext a; exact Ideal.Quotient.eq_zero_iff_mem
  have hIS_hopf : I_S.IsHopfIdeal k := hkerS ▸ isHopfIdeal_ker_bialgHom φS
  let eS_alg : (A ⧸ I_S) ≃ₐ[k] ((A ⧸ I_B) ⧸ J_T) :=
    (Ideal.quotientEquivAlgOfEq k hkerS.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φS.toAlgHom)
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
  have hIS_dom : IsDomain (A ⧸ I_S) := Function.Injective.isDomain eS_alg.toRingHom eS_alg.injective
  let eS : (A ⧸ I_S) ≃ₐc[k] ((A ⧸ I_B) ⧸ J_T) :=
    { __ := eS_alg
      map_smul' := map_smul eS_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (φS a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I_S a)
        rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φS.counit_comp a
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map eS_alg.toLinearMap eS_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_S a)) = Coalgebra.comul (R := k) (φS a)
        rw [Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map eS_alg.toLinearMap eS_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_S).toLinearMap (Ideal.Quotient.mkₐ k I_S).toLinearMap =
            TensorProduct.map φS.toLinearMap φS.toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        change (TensorProduct.map eS_alg.toLinearMap eS_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_S).toLinearMap (Ideal.Quotient.mkₐ k I_S).toLinearMap)
              (Coalgebra.comul (R := k) a) = _
        rw [hc]
        exact LinearMap.congr_fun φS.map_comp_comul a }
  obtain ⟨rS, ⟨eDS⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k)
    ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJT_split)
  have hIS_tor : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eS.trans eDS))
  obtain ⟨I_T₀, hT₀_hopf, hT₀_dom, hT₀_tor, hT₀_le, hT₀_max⟩ := exists_maximalTorus_le I_S hIS_tor
  have hs'_T₀ : KillsIdeal k A I_T₀ s' := fun a ha => hs'B_JT (Ideal.Quotient.mk I_B a) (hT₀_le ha)
  -- Conjugate `I_T₀` by `h` (`I_T := comap (conjAlgEquiv h) I_T₀`): `KillsIdeal I_T s ↔ KillsIdeal I_T₀ (h⁻¹ * s * h)`!
  obtain ⟨hIT_hopf, hIT_dom, _, hIT_kills, _, hIT_tor_imp⟩ := conj_hopfIdeal_properties h I_T₀
  let I_T : Ideal A := Ideal.comap (conjAlgEquiv h).toRingHom I_T₀
  refine ⟨I_T, hIT_hopf, hIT_dom, hIT_tor_imp hT₀_tor, (hIT_kills s).mpr hs'_T₀, ?_⟩
  intro J _ _ hJ_tor hJ_le
  obtain ⟨hJ₀_hopf, hJ₀_dom, _, _, _, hJ₀_tor_imp⟩ := conj_hopfIdeal_properties h⁻¹ J
  let J₀ : Ideal A := Ideal.comap (conjAlgEquiv h⁻¹).toRingHom J
  have hJ₀_le : J₀ ≤ I_T₀ := fun a ha => by
    have h1 := hJ_le ha
    change conjAlgEquiv h (conjAlgEquiv h⁻¹ a) ∈ I_T₀ at h1
    rwa [conjAlgEquiv_apply_inv] at h1
  have hJ₀_eq : J₀ = I_T₀ := hT₀_max J₀ (hJ₀_tor_imp hJ_tor) hJ₀_le
  apply le_antisymm hJ_le
  intro a ha
  have h1 : conjAlgEquiv h a ∈ J₀ := hJ₀_eq.symm ▸ ha
  change conjAlgEquiv h⁻¹ (conjAlgEquiv h a) ∈ J at h1
  rwa [conjAlgEquiv_inv_apply] at h1

/-! ### Theorem (1) in `ClosedSubgroupScheme` Form -/

omit [IsAlgClosed k] in
/-- Helper: mutually contained closed subgroup schemes of `Spec A` over `k` have isomorphic
group-scheme carriers and identical `T`-point subgroups. -/
private lemma closedSubgroupScheme_iso_of_le_and_le {A : Type u} [CommRing A] [HopfAlgebra k A]
    {H₁ H₂ : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))}
    (h12 : H₁ ≤ H₂) (h21 : H₂ ≤ H₁) :
    ∃ (e : H₁.carrier ≅ H₂.carrier), IsMonHom e.hom ∧ IsMonHom e.inv ∧
      (∀ T, H₁.pointsSubgroup T = H₂.pointsSubgroup T) := by
  let e : H₁.carrier ≅ H₂.carrier :=
    { hom := ClosedSubgroupScheme.factor h12
      inv := ClosedSubgroupScheme.factor h21
      hom_inv_id := by
        have : Mono H₁.incl.left := inferInstance
        ext1; apply (cancel_mono H₁.incl.left).mp
        simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h21)
        have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h12)
        rw [Over.comp_left] at h1 h2
        rw [h1, h2]
      inv_hom_id := by
        have : Mono H₂.incl.left := inferInstance
        ext1; apply (cancel_mono H₂.incl.left).mp
        simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h12)
        have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h21)
        rw [Over.comp_left] at h1 h2
        rw [h1, h2] }
  refine ⟨e, inferInstance, inferInstance, fun T => ?_⟩
  ext p; constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q ≫ e.hom, ?_⟩
    change (q ≫ e.hom) ≫ H₂.incl = q ≫ H₁.incl
    rw [Category.assoc, ClosedSubgroupScheme.factor_comp_incl h12]
  · rintro ⟨q, rfl⟩
    refine ⟨q ≫ e.inv, ?_⟩
    change (q ≫ e.inv) ≫ H₁.incl = q ≫ H₂.incl
    rw [Category.assoc, ClosedSubgroupScheme.factor_comp_incl h21]

/-- **Theorem (1) (`ClosedSubgroupScheme` form)**: in any connected affine algebraic group
`G = Spec A` over an algebraically closed field `k`, any two maximal tori `T₁, T₂` (as
`ClosedSubgroupScheme`s) are conjugate by a `k`-point `g ∈ G(k)`, both on `k`-points and
scheme-theoretically (`T₂.incl` equals `T₁.incl ≫ conjBy g` up to isomorphism of carriers). -/
theorem maximalTori_conjugate_closedSubgroupScheme {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (T₁ T₂ : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)))
    (hT₁ : T₁.IsMaximalTorus k) (hT₂ : T₂.IsMaximalTorus k) :
    ∃ g : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k),
      (∀ x : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k),
        x ∈ T₂.pointsSubgroup (baseSpec k) ↔ g⁻¹ * x * g ∈ T₁.pointsSubgroup (baseSpec k)) ∧
      (∀ (T : Over (Spec ↧k)) (x : Points ((Spec ↧A).asOver (Spec ↧k)) T),
        x ∈ T₂.pointsSubgroup T ↔
          x ≫ conjBy (mapPoints ((Spec ↧A).asOver (Spec ↧k)) (baseSpecIsoUnit k).inv g⁻¹) ∈
            T₁.pointsSubgroup T) := by
  classical
  -- Extract Hopf ideals `I₁, I₂` with `T_i ≃ ofHopfIdeal k A I_i` and transfer maximal-torus property.
  have hto_ideal : ∀ (T : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))),
      T.IsMaximalTorus k →
      ∃ (I : Ideal A) (_ : I.IsHopfIdeal k) (_ : IsDomain (A ⧸ I)),
        IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) ∧
        (∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
          IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I → J = I) ∧
        (∀ S, T.pointsSubgroup S = (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup S) := by
    intro T ⟨hT_tor, hT_max⟩
    obtain ⟨I, hI_hopf, hTI, hIT⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv T
    obtain ⟨e, he_hom, he_inv, hpts⟩ := closedSubgroupScheme_iso_of_le_and_le hTI hIT
    have hI_split : IsSplitTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) := by
      obtain ⟨r, eT, heT⟩ := (isTorus_iff_isSplitTorus_of_isAlgClosed T.carrier).mp hT_tor
      have : IsMonHom eT.hom := heT
      refine ⟨r, e.symm ≪≫ eT, ?_⟩
      change IsMonHom (e.inv ≫ eT.hom); infer_instance
    have hI_tor : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hI_split
    obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hI_tor
    have hI_dom : IsDomain (A ⧸ I) :=
      Function.Injective.isDomain eD.toAlgEquiv.toRingEquiv.toRingHom eD.injective
    refine ⟨I, hI_hopf, hI_dom, hI_tor, ?_, hpts⟩
    intro J _ _ hJ_tor hJ_le
    have hT_le_J : T ≤ ClosedSubgroupScheme.ofHopfIdeal k A J :=
      hTI.trans ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I J).mpr hJ_le)
    have hJ_le_T : ClosedSubgroupScheme.ofHopfIdeal k A J ≤ T :=
      hT_max (ClosedSubgroupScheme.ofHopfIdeal k A J) hJ_tor hT_le_J
    have hI_le_J : I ≤ J :=
      (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff J I).mp (hJ_le_T.trans hTI)
    exact le_antisymm hJ_le hI_le_J
  obtain ⟨I₁, hI₁_hopf, hI₁_dom, hI₁_tor, hI₁_max, hpts₁⟩ := hto_ideal T₁ hT₁
  obtain ⟨I₂, hI₂_hopf, hI₂_dom, hI₂_tor, hI₂_max, hpts₂⟩ := hto_ideal T₂ hT₂
  obtain ⟨gA, hgA⟩ := maximalTori_conjugate I₂ hI₂_tor hI₂_max I₁ hI₁_tor hI₁_max
  let g : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k) :=
    affinePointsEquiv (R := k) (A := A) (T := k) gA
  let gInvU : kPoints ((Spec ↧A).asOver (Spec ↧k)) :=
    mapPoints ((Spec ↧A).asOver (Spec ↧k)) (baseSpecIsoUnit k).inv g⁻¹
  have htoUnit_gInv : CartesianMonoidalCategory.toUnit (baseSpec k) ≫ gInvU = g⁻¹ := by
    have h1 : CartesianMonoidalCategory.toUnit (baseSpec k) = (baseSpecIsoUnit k).hom :=
      Subsingleton.elim _ _
    dsimp only [gInvU, mapPoints, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [h1, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hconj_left : (conjBy gInvU).left = Spec.map (CommRingCat.ofHom (conjAlgEquiv gA⁻¹).toRingHom) := by
    rw [← specMap_comorph (conjBy gInvU)]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    have hnil : IsNilpotent (comorph (conjBy gInvU) a - conjAlgEquiv gA⁻¹ a) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let xA : WithConv (A →ₐ[k] k) := WithConv.toConv φ
      let x : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k) :=
        affinePointsEquiv (R := k) (A := A) (T := k) xA
      have h1 : x ≫ conjBy gInvU = affinePointsEquiv (R := k) (A := A) (T := k) (gA⁻¹ * xA * gA) := by
        rw [comp_conjBy, htoUnit_gInv, inv_inv]
        have hg_inv : g⁻¹ = affinePointsEquiv (R := k) (A := A) (T := k) gA⁻¹ :=
          (map_inv (affinePointsEquiv (R := k) (A := A) (T := k)) gA).symm
        rw [hg_inv, ← map_mul, ← map_mul]
      have h2 : (x ≫ conjBy gInvU).left =
          Spec.map (CommRingCat.ofHom (xA.ofConv.comp (comorph (conjBy gInvU)).toAlgHom).toRingHom) := by
        rw [Over.comp_left, ← specMap_comorph (conjBy gInvU)]
        change Spec.map (CommRingCat.ofHom xA.ofConv.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (comorph (conjBy gInvU)).toAlgHom.toRingHom) = _
        rw [← Spec.map_comp]; rfl
      have h3 : (affinePointsEquiv (R := k) (A := A) (T := k) (gA⁻¹ * xA * gA)).left =
          Spec.map (CommRingCat.ofHom (gA⁻¹ * xA * gA).ofConv.toRingHom) := rfl
      have h4 : Spec.map (CommRingCat.ofHom (xA.ofConv.comp (comorph (conjBy gInvU)).toAlgHom).toRingHom) =
          Spec.map (CommRingCat.ofHom (gA⁻¹ * xA * gA).ofConv.toRingHom) :=
        h2.symm.trans ((congrArg Over.Hom.left h1).trans h3)
      have h5 := congrArg (fun f => (Spec.preimage f).hom a) h4
      rw [Spec.preimage_map, Spec.preimage_map] at h5
      have h6 := AlgHom.congr_fun (comp_conjAlgEquiv xA gA⁻¹) a
      rw [inv_inv] at h6
      rw [map_sub, sub_eq_zero]
      exact h5.trans h6.symm
    exact sub_eq_zero.mp hnil.eq_zero
  have hcomp_conj : ∀ (T : Over (Spec ↧k)) (x : Points ((Spec ↧A).asOver (Spec ↧k)) T),
      x ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I₂).pointsSubgroup T ↔
        x ≫ conjBy gInvU ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I₁).pointsSubgroup T := by
    intro T x
    rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_iff,
      ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_iff, ← hgA]
    have hpull_conj : ∀ a : A,
        ClosedSubgroupScheme.sectionsPullback (ClosedSubgroupScheme.affineLeft (x ≫ conjBy gInvU)) a =
          ClosedSubgroupScheme.sectionsPullback (ClosedSubgroupScheme.affineLeft x) (conjAlgEquiv gA⁻¹ a) := fun a => by
      have hleft : ClosedSubgroupScheme.affineLeft (x ≫ conjBy gInvU) =
          ClosedSubgroupScheme.affineLeft x ≫ Spec.map (CommRingCat.ofHom (conjAlgEquiv gA⁻¹).toRingHom) := by
        change (x ≫ conjBy gInvU).left = x.left ≫ _
        rw [Over.comp_left, hconj_left]
      rw [hleft, ClosedSubgroupScheme.sectionsPullback_comp_map]
      rfl
    constructor
    · intro h a ha
      rw [hpull_conj a]
      refine h (conjAlgEquiv gA⁻¹ a) ?_
      change conjAlgEquiv gA (conjAlgEquiv gA⁻¹ a) ∈ I₁
      rwa [conjAlgEquiv_apply_inv]
    · intro h a ha
      have h1 := h (conjAlgEquiv gA a) ha
      rw [hpull_conj, conjAlgEquiv_inv_apply] at h1
      exact h1
  refine ⟨g, fun x => ?_, fun T x => ?_⟩
  · rw [hpts₂, hpts₁, hcomp_conj (baseSpec k) x]
    have hx_conj : x ≫ conjBy gInvU = g⁻¹ * x * g := by
      rw [comp_conjBy, htoUnit_gInv, inv_inv]
    rw [hx_conj]
  · rw [hpts₂, hpts₁, hcomp_conj T x]

/-- **Theorem (1) (`ClosedSubgroupScheme.IsMaximalSplitTorus` form)**: over `k = k̄`, any two
maximal split tori `T₁, T₂` of a connected affine algebraic group `G = Spec A` are conjugate. -/
theorem maximalSplitTori_conjugate_closedSubgroupScheme {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (T₁ T₂ : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)))
    (hT₁ : T₁.IsMaximalSplitTorus k) (hT₂ : T₂.IsMaximalSplitTorus k) :
    ∃ g : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k),
      (∀ x : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k),
        x ∈ T₂.pointsSubgroup (baseSpec k) ↔ g⁻¹ * x * g ∈ T₁.pointsSubgroup (baseSpec k)) ∧
      (∀ (T : Over (Spec ↧k)) (x : Points ((Spec ↧A).asOver (Spec ↧k)) T),
        x ∈ T₂.pointsSubgroup T ↔
          x ≫ conjBy (mapPoints ((Spec ↧A).asOver (Spec ↧k)) (baseSpecIsoUnit k).inv g⁻¹) ∈
            T₁.pointsSubgroup T) :=
  maximalTori_conjugate_closedSubgroupScheme T₁ T₂
    ((ClosedSubgroupScheme.isMaximalTorus_iff_isMaximalSplitTorus T₁).mpr hT₁)
    ((ClosedSubgroupScheme.isMaximalTorus_iff_isMaximalSplitTorus T₂).mpr hT₂)

end CoveringTheoremAndSemisimpleInTorus

end GroupScheme
end AlgebraicGeometry
