/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.HopfPoints
import AlgGroups.Structure.Dynamic.RParabolic

/-! # Diagonalisation of cocharacters of the general linear group -/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

open scoped TensorProduct DirectSum

variable (K : Type u) [Field K] {n : Type} [Fintype n] [DecidableEq n]

/-- Every cocharacter `c : 𝔾ₘ,K ⟶ GL_n,K` induces a right `GmHopf K`-comodule structure on
`n → K`, with coaction `v ↦ ∑ i j, (v j • e_i) ⊗ c_{i j}`. -/
noncomputable def GL.cocharComodule (c : Cocharacter K (GLScheme K n)) :
    Comodule K (GmHopf K) (n → K) :=
  let hc_bialg : GLHopf K n →ₐc[K] GmHopf K := by
    have := c.isMonHom
    exact (hopfSpecPreimage K c.hom).hom
  let mat : n → n → GmHopf K := fun i j => hc_bialg (glX K n i j)
  let coact : (n → K) →ₗ[K] (n → K) ⊗[K] GmHopf K :=
    { toFun := fun v => ∑ i : n, ∑ j : n, (v j • Pi.single i (1 : K)) ⊗ₜ[K] mat i j
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          TensorProduct.smul_tmul', Finset.smul_sum] }
  have hmat_counit : ∀ i j : n,
      Coalgebra.counit (R := K) (mat i j) = if i = j then 1 else 0 := fun i j => by
    change (Coalgebra.counit (R := K) ∘ₗ hc_bialg.toLinearMap) (glX K n i j) = _
    rw [hc_bialg.counit_comp]
    change glCounit K n (glX K n i j) = _
    exact glCounit_glX K n i j
  have hmat_comul : ∀ i j : n,
      Coalgebra.comul (R := K) (mat i j) = ∑ k : n, mat i k ⊗ₜ[K] mat k j := fun i j => by
    have h1 := (LinearMap.congr_fun hc_bialg.map_comp_comul (glX K n i j)).symm
    change Coalgebra.comul (R := K) (mat i j) =
      (TensorProduct.map hc_bialg.toLinearMap hc_bialg.toLinearMap) (glComul K n (glX K n i j))
      at h1
    rw [h1, glComul_glX, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rfl
  { coact := coact
    coassoc := by
      apply LinearMap.ext; intro v
      let term : n → n → n → (n → K) ⊗[K] (GmHopf K ⊗[K] GmHopf K) :=
        fun a i j => (v j • Pi.single a (1 : K)) ⊗ₜ[K] (mat a i ⊗ₜ[K] mat i j)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coact, LinearMap.coe_mk,
        AddHom.coe_mk, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      have hLHS :
          ∑ i : n, ∑ j : n,
            (TensorProduct.assoc K (n → K) (GmHopf K) (GmHopf K))
              ((∑ a : n, ∑ b : n, ((v j • Pi.single i (1 : K)) b • Pi.single a (1 : K)) ⊗ₜ[K]
                mat a b) ⊗ₜ[K] mat i j) =
          ∑ a : n, ∑ i : n, ∑ j : n, term a i j := by
        calc _ = ∑ i : n, ∑ j : n, ∑ a : n, ∑ b : n,
                ((v j • Pi.single i (1 : K)) b • Pi.single a (1 : K)) ⊗ₜ[K]
                  (mat a b ⊗ₜ[K] mat i j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul]
          _ = ∑ i : n, ∑ j : n, ∑ a : n, term a i j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single i]
              · simp [term, Pi.single_eq_same]
              · intro b _ hbi
                simp [Pi.single_eq_of_ne hbi]
              · intro h; exact absurd (Finset.mem_univ i) h
          _ = ∑ i : n, ∑ a : n, ∑ j : n, term a i j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : n, ∑ i : n, ∑ j : n, term a i j :=
              Finset.sum_comm
      have hRHS :
          ∑ a : n, ∑ j : n,
            (v j • Pi.single a (1 : K)) ⊗ₜ[K] Coalgebra.comul (R := K) (mat a j) =
          ∑ a : n, ∑ i : n, ∑ j : n, term a i j := by
        refine Finset.sum_congr rfl fun a _ => ?_
        calc ∑ j : n, (v j • Pi.single a (1 : K)) ⊗ₜ[K] Coalgebra.comul (R := K) (mat a j)
            = ∑ j : n, ∑ i : n, term a i j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hmat_comul, TensorProduct.tmul_sum]
          _ = ∑ i : n, ∑ j : n, term a i j :=
              Finset.sum_comm
      rw [hLHS, hRHS]
    counit := by
      apply LinearMap.ext; intro v
      funext a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, coact,
        LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        hmat_counit, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [Ne.symm hja]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [Pi.single_eq_of_ne (Ne.symm hia)]
      · intro h; exact absurd (Finset.mem_univ a) h }

/-- Matrix multiplication matches the right comodule weight-space condition: a vector `v ∈ n → K`
has weight `m` for `GL.cocharComodule K c` if and only if `c(t) · v = t^m · v` in `n → GmHopf K`. -/
lemma GL.mem_weightSpace_cocharComodule_iff (c : Cocharacter K (GLScheme K n))
    (m : ℤ) (v : n → K) :
    v ∈ weightSpace (GL.cocharComodule K c) m ↔
      ∀ i : n,
        ∑ j : n,
          ((GLHopf.pointsEquiv K (GmHopf K) n)
            ((Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm c.hom)).val i j *
            algebraMap K (GmHopf K) (v j) =
        AddMonoidAlgebra.single m (v i) := by
  have hc_eq : ∀ i j : n,
      ((GLHopf.pointsEquiv K (GmHopf K) n)
        ((Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm c.hom)).val i j =
      ((by have := c.isMonHom; exact (hopfSpecPreimage K c.hom).hom :
        GLHopf K n →ₐc[K] GmHopf K)) (glX K n i j) := by
    intro i j
    have := c.isMonHom
    have h1 : hopfSpecHom K (hopfSpecPreimage K c.hom) = c.hom := hopfSpec_map_preimage K c.hom
    have h2 : ((Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm c.hom).ofConv =
        (hopfSpecPreimage K c.hom).hom.toAlgHom := by
      apply WithConv.toConv_injective
      apply (Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).injective
      rw [MulEquiv.apply_symm_apply]
      exact h1.symm.trans (by ext1; rfl)
    change ((Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm c.hom).ofConv
      (glX K n i j) = _
    rw [h2]; rfl
  -- Evaluate the `i`-th coordinate projection `ev_i ⊗ id : (n → K) ⊗ GmHopf K → GmHopf K`
  let proj : n → ((n → K) ⊗[K] GmHopf K →ₗ[K] GmHopf K) := fun i =>
    (TensorProduct.lid K (GmHopf K)).toLinearMap ∘ₗ
      (LinearMap.proj i : (n → K) →ₗ[K] K).rTensor (GmHopf K)
  have hproj_coact : ∀ i : n,
      proj i ((GL.cocharComodule K c).coact v) =
        ∑ j : n,
          ((GLHopf.pointsEquiv K (GmHopf K) n)
            ((Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm c.hom)).val i j *
            algebraMap K (GmHopf K) (v j) := by
    intro i
    dsimp [proj, GL.cocharComodule]
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.proj_apply, Pi.smul_apply,
      smul_eq_mul, TensorProduct.lid_tmul]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.single_eq_same, mul_one, hc_eq i j]
      change v j • _ = _ * algebraMap K (GmHopf K) (v j)
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    · intro a _ hai
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Pi.single_eq_of_ne (Ne.symm hai), mul_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hproj_rhs : ∀ i : n,
      proj i (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K)) = AddMonoidAlgebra.single m (v i) := by
    intro i
    simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
      LinearMap.proj_apply, TensorProduct.lid_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul,
      mul_one]
  constructor
  · intro hv i
    have h := congrArg (proj i) ((mem_weightSpace_iff _ m v).mp hv)
    rwa [hproj_coact, hproj_rhs] at h
  · intro h
    rw [mem_weightSpace_iff]
    -- Reconstruct equality in `(n → K) ⊗ GmHopf K` from its `proj i` coordinates
    have hrecon : ∀ z : (n → K) ⊗[K] GmHopf K,
        z = ∑ i : n, Pi.single i (1 : K) ⊗ₜ[K] proj i z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul w f =>
        conv_lhs => rw [show w = ∑ i : n, w i • Pi.single i (1 : K) by
          funext a; simp [Finset.sum_apply, Pi.single_apply]]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [proj, TensorProduct.smul_tmul]
      | add x y hx hy =>
        conv_lhs => rw [hx, hy]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, TensorProduct.tmul_add]
    rw [hrecon ((GL.cocharComodule K c).coact v),
      hrecon (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hproj_coact i, hproj_rhs i, h i]

/-- Helper: build `GL(n, K)` from a linear equivalence `(n → K) ≃ₗ[K] (n → K)` and a matrix `M`
representing it. -/
noncomputable def GL.ofLinearEquivMatrix (M : Matrix n n K) (e : (n → K) ≃ₗ[K] (n → K))
    (hM : Matrix.toLin' M = e.toLinearMap) :
    {g : Matrix.GeneralLinearGroup n K // g.val = M} :=
  let Minv : Matrix n n K := LinearMap.toMatrix' e.symm.toLinearMap
  have h1 : M * Minv = 1 := by
    apply Matrix.toLin'.injective
    change Matrix.mulVecLin (M * Minv) = Matrix.mulVecLin 1
    rw [Matrix.mulVecLin_mul, show Matrix.mulVecLin M = e.toLinearMap from hM, LinearMap.mulVecLin_toMatrix', Matrix.mulVecLin_one]
    ext v; simp
  have h2 : Minv * M = 1 := by
    apply Matrix.toLin'.injective
    change Matrix.mulVecLin (Minv * M) = Matrix.mulVecLin 1
    rw [Matrix.mulVecLin_mul, show Matrix.mulVecLin M = e.toLinearMap from hM, LinearMap.mulVecLin_toMatrix', Matrix.mulVecLin_one]
    ext v; simp
  ⟨⟨M, Minv, h1, h2⟩, rfl⟩

/-- Over any field `K`, every cocharacter `c : 𝔾ₘ,K ⟶ GL_n,K` is `GL(n, K)`-conjugate to a
diagonal cocharacter `GL.cocharOfWeights K w`. -/
theorem GL.exists_conj_cocharOfWeights (c : Cocharacter K (GLScheme K n)) :
    ∃ (g : Matrix.GeneralLinearGroup n K) (w : n → ℤ),
      c = Cocharacter.conj K ((baseSpecIsoUnit K).inv ≫ GL.ofMatrix K g)
        (GL.cocharOfWeights K w) := by
  let ρ := GL.cocharComodule K c
  have hInt : DirectSum.IsInternal (weightSpace ρ) := weightSpace_isInternal ρ
  let eDS : (⨁ m : ℤ, weightSpace ρ m) ≃ₗ[K] (n → K) :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace ρ)) hInt
  let bm : ∀ m : ℤ,
      Module.Basis (Module.Basis.ofVectorSpaceIndex K (weightSpace ρ m)) K (weightSpace ρ m) :=
    fun m => Module.Basis.ofVectorSpace K (weightSpace ρ m)
  let Bsig : Module.Basis (Σ m : ℤ, Module.Basis.ofVectorSpaceIndex K (weightSpace ρ m)) K (n → K) :=
    (DFinsupp.basis bm).map eDS
  have : Finite (Σ m : ℤ, Module.Basis.ofVectorSpaceIndex K (weightSpace ρ m)) :=
    Module.Finite.finite_basis Bsig
  let : Fintype (Σ m : ℤ, Module.Basis.ofVectorSpaceIndex K (weightSpace ρ m)) :=
    Fintype.ofFinite _
  have hcard : Fintype.card n =
      Fintype.card (Σ m : ℤ, Module.Basis.ofVectorSpaceIndex K (weightSpace ρ m)) := by
    have h1 := Module.finrank_eq_card_basis (Pi.basisFun K n)
    have h2 := Module.finrank_eq_card_basis Bsig
    omega
  let eIdx : n ≃ Σ m : ℤ, Module.Basis.ofVectorSpaceIndex K (weightSpace ρ m) :=
    Fintype.equivOfCardEq hcard
  let B : Module.Basis n K (n → K) := Bsig.reindex eIdx.symm
  let w : n → ℤ := fun i => (eIdx i).1
  have hB_wt : ∀ i : n, B i ∈ weightSpace ρ (w i) := by
    intro i
    have hbasis_single : DFinsupp.basis bm (eIdx i) =
        DirectSum.of (fun m => weightSpace ρ m) (eIdx i).1 (bm (eIdx i).1 (eIdx i).2) := by
      apply (DFinsupp.basis bm).repr.injective
      rw [Module.Basis.repr_self]
      symm
      change (sigmaFinsuppLequivDFinsupp K).symm
        (DFinsupp.mapRange.linearEquiv (fun m => (bm m).repr)
          (DFinsupp.single (eIdx i).1 (bm (eIdx i).1 (eIdx i).2))) =
        Finsupp.single (eIdx i) 1
      rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single, Module.Basis.repr_self]
      exact (sigmaFinsuppLequivDFinsupp K).symm_apply_eq.mpr (by
        simp [sigmaFinsuppLequivDFinsupp])
    simp only [B, Bsig, Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply,
      hbasis_single, eDS]
    change DirectSum.coeLinearMap (weightSpace ρ)
      (DirectSum.of (fun m => weightSpace ρ m) (eIdx i).1 (bm (eIdx i).1 (eIdx i).2)) ∈
      weightSpace ρ (eIdx i).1
    rw [DirectSum.coeLinearMap_of]
    exact (bm (eIdx i).1 (eIdx i).2).2
  let gMat : Matrix n n K := Matrix.of fun i j => B j i
  have hg_lin : Matrix.toLin' gMat = B.equivFun.symm.toLinearMap := by
    apply (Pi.basisFun K n).ext; intro j
    funext i
    simp only [gMat, Pi.basisFun_apply,
      LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_symm_apply, Pi.single_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_apply]
    symm
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hcj; simp [hcj]
    · intro h; exact absurd (Finset.mem_univ j) h
  let gPair := GL.ofLinearEquivMatrix K gMat B.equivFun.symm hg_lin
  let g : Matrix.GeneralLinearGroup n K := gPair.1
  have hg_val : g.val = gMat := gPair.2
  refine ⟨g, w, ?_⟩
  -- Verify `c.hom = g * cocharOfWeights w * g⁻¹` by checking their `GL(n, GmHopf K)` matrices
  apply Cocharacter.ext
  have hc_conj : (Cocharacter.conj K ((baseSpecIsoUnit K).inv ≫ GL.ofMatrix K g)
      (GL.cocharOfWeights K w)).hom =
      gmProjPointsHom K (GLHopf K n) (GL.ofMatrix K g) * (GL.cocharOfWeights K w).hom *
        (gmProjPointsHom K (GLHopf K n) (GL.ofMatrix K g))⁻¹ := by
    change (GL.cocharOfWeights K w).hom ≫ conjBy ((baseSpecIsoUnit K).inv ≫ GL.ofMatrix K g) = _
    rw [comp_conjBy]
    have hproj : gmProjPointsHom K (GLHopf K n) (GL.ofMatrix K g) =
        CartesianMonoidalCategory.toUnit (Gm K) ≫ ((baseSpecIsoUnit K).inv ≫ GL.ofMatrix K g) := by
      ext1
      change (Gm K).hom ≫ (GL.ofMatrix K g).left =
        (Gm K).hom ≫ (𝟙 (Spec ↧K) ≫ (GL.ofMatrix K g).left)
      congr 1
    rw [← hproj]
  rw [hc_conj]
  apply (Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm.injective
  apply (GLHopf.pointsEquiv K (GmHopf K) n).injective
  -- Multiply on the right by `g`: check `c_mat * g = g * diag(T^{w_j})`
  let cMat := (GLHopf.pointsEquiv K (GmHopf K) n)
    ((Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm c.hom)
  let gL := (GLHopf.pointsEquiv K (GmHopf K) n)
    ((Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm
      (gmProjPointsHom K (GLHopf K n) (GL.ofMatrix K g)))
  let dL := (GLHopf.pointsEquiv K (GmHopf K) n)
    ((Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm
      (GL.cocharOfWeights K w).hom)
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  change cMat = gL * dL * gL⁻¹
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext; apply Matrix.ext; intro i j
  have hgL_val : gL.val = gMat.map (algebraMap K (GmHopf K)) := by
    apply Matrix.ext; intro a b
    have hspec : gmProjPointsHom K (GLHopf K n) (GL.ofMatrix K g) =
        Spec.mapMulEquiv (WithConv.toConv
          ((Algebra.ofId K (GmHopf K)).comp ((GLHopf.pointsEquiv K K n).symm g).ofConv)) :=
      gmProjPointsHom_specMap K (GLHopf K n) _
    dsimp only [gL]
    rw [hspec, MulEquiv.symm_apply_apply]
    change (algebraMap K (GmHopf K))
      (((GLHopf.pointsEquiv K K n).symm g).ofConv (glX K n a b)) =
      (algebraMap K (GmHopf K)) (gMat a b)
    congr 1
    exact congrArg (fun u => u.val a b) ((GLHopf.pointsEquiv K K n).apply_symm_apply g)
  have hdL_val : dL.val = Matrix.diagonal (fun k : n => (LaurentPolynomial.T (w k) : GmHopf K)) := by
    apply Matrix.ext; intro a b
    have hcochar : ((Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm
        (GL.cocharOfWeights K w).hom).ofConv = (GLHopf.cocharBialgHom K w).toAlgHom := by
      apply WithConv.toConv_injective
      apply (Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).injective
      rw [MulEquiv.apply_symm_apply]; ext1; rfl
    change ((Spec.mapMulEquiv (R := K) (S := GLHopf K n) (T := GmHopf K)).symm
      (GL.cocharOfWeights K w).hom).ofConv (glX K n a b) = _
    rw [hcochar]
    change GLHopf.cocharBialgHom K w (glX K n a b) =
      Matrix.diagonal (fun k => LaurentPolynomial.T (w k)) a b
    rw [GLHopf.cocharBialgHom_glX]
    by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.diagonal_apply_ne _ hab]; simp [hab]
  simp only [Units.val_mul, hgL_val, hdL_val]
  rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.map_apply]
  have hwt := (GL.mem_weightSpace_cocharComodule_iff K c (w j) (B j)).mp (hB_wt j) i
  change ∑ k : n, cMat.val i k * (algebraMap K (GmHopf K)) (gMat k j) =
    (algebraMap K (GmHopf K)) (gMat i j) * LaurentPolynomial.T (w j)
  dsimp only [gMat, Matrix.of_apply]
  rw [hwt, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  change AddMonoidAlgebra.single (w j) (B j i) = (B j i) • AddMonoidAlgebra.single (w j) (1 : K)
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

end AlgebraicGeometry.GroupScheme
