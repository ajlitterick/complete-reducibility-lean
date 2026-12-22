import AlgGroups.Structure.RootSubgroups.SL2Bialg
import AlgGroups.Structure.RootSubgroups.Commutator

/-!
# Restrictions and differential of `φ_α : SL₂ → G` (P7(b), P8)

Setting as in `SL2Bialg.lean`; `φ^* = sl2BialgHom : A →ₐc[k] S`, `S = SLHopf k (Fin 2)`, and
`dφ = PointDerivation.map φ^* : Lie SL₂ → Lie G`.

## Main results

* Restrictions as comorphism identities: `upperAlgHom_comp_sl2Comorph` (`φ ∘ x = x_α`),
  `lowerAlgHom_comp_sl2Comorph` (`φ ∘ y = x_{-α}(c ·)`), `diagAlgHom_comp_sl2Comorph`
  (`φ ∘ diag = α^∨`, i.e. `γ`).
* `map_sl2BialgHom_lieE, map_sl2BialgHom_lieF, map_sl2BialgHom_lieH`:
  `dφ(E) = D_α = rootDer α`, `dφ(F) = c • D_{-α}`, `dφ(H) = dγ(1) = cocharDer k γ`.
* `lie_rootDer_smul_rootDer_neg`: `⁅D_α, c • D_{-α}⁆ = dγ(1)`, a second proof from `⁅E, F⁆ = H`
  in `𝔰𝔩₂` and `map_lie`.
* `exists_sl2Hom` (**S4**): there are `c ≠ 0` and, for every `γ` realising `α^∨`, a bialgebra map
  `φ^* : A →ₐc[k] SLHopf k (Fin 2)` with `φ(x(a)) = x_α(a)`, `φ(y(b)) = x_{-α}(c b)`,
  `φ(diag(t, t⁻¹)) = α^∨(t)`, `dφ(E) = D_α`, `dφ(F) = c • D_{-α}`, `dφ(H) = dγ(1)`.

## Method

`x`, `y`, `diag` factor through the big-cell chart `cellMap : S → k[t, a, b][t⁻¹]` (at
`(t, a, b) = (1, X, 0)`, `(1, 0, X)`, `(T, 0, 0)`), on which `φ^*` is the generic point
`y(b) γ(t) x_α(a)` (`cellMap_comp_sl2Comorph`); evaluating that point gives the comorphism
identities, and the differentials follow by composing with `∂/∂X`, `T ∂/∂T`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace GroupScheme

namespace SL2

variable {k : Type u} [Field k]

/-- The `R`-point `(t, a, b)` of the big cell, as an algebra map `k[t, a, b][t⁻¹] → R`. -/
noncomputable def cellEvalGen {R : Type u} [CommRing R] [Algebra k R] (t : Rˣ) (a b : R) :
    CellRing k →ₐ[k] R :=
  IsLocalization.Away.liftAlgHom (MvPolynomial.X 0 : MvPolynomial (Fin 3) k)
    (f := MvPolynomial.aeval ![(t : R), a, b]) (by simp)

variable {R : Type u} [CommRing R] [Algebra k R]

@[simp] lemma cellEvalGen_cellT (t : Rˣ) (a b : R) : cellEvalGen t a b (cellT k) = t := by
  simp [cellEvalGen, cellT]
@[simp] lemma cellEvalGen_cellA (t : Rˣ) (a b : R) : cellEvalGen t a b (cellA k) = a := by
  simp [cellEvalGen, cellA]
@[simp] lemma cellEvalGen_cellB (t : Rˣ) (a b : R) : cellEvalGen t a b (cellB k) = b := by
  simp [cellEvalGen, cellB]
@[simp] lemma cellEvalGen_cellTInv (t : Rˣ) (a b : R) :
    cellEvalGen t a b (cellTInv k) = ((t⁻¹ : Rˣ) : R) := by
  have h : cellEvalGen t a b (cellT k) * cellEvalGen t a b (cellTInv k) = 1 := by
    rw [← map_mul, cellT_mul_cellTInv, map_one]
  rw [cellEvalGen_cellT] at h
  calc cellEvalGen t a b (cellTInv k) = ((t⁻¹ : Rˣ) : R) * (t * cellEvalGen t a b (cellTInv k)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [h, mul_one]

lemma units_map_cellEvalGen (t : Rˣ) (a b : R) :
    Units.map ((cellEvalGen t a b : CellRing k →ₐ[k] R) : CellRing k →* R) (isUnit_cellT k).unit =
      t :=
  Units.ext (by simp)

/-- `x = cellMap` at `(1, X, 0)`. -/
lemma upperAlgHom_eq :
    upperAlgHom k = (cellEvalGen (1 : (GaHopf k)ˣ) (GaHopf.X k) 0).comp (cellMap k) := by
  apply algHom_ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [upperAlgHom]

/-- `y = cellMap` at `(1, 0, X)`. -/
lemma lowerAlgHom_eq :
    lowerAlgHom k = (cellEvalGen (1 : (GaHopf k)ˣ) 0 (GaHopf.X k)).comp (cellMap k) := by
  apply algHom_ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [lowerAlgHom]

/-- `diag = cellMap` at `(T, 0, 0)`. -/
lemma diagAlgHom_eq :
    diagAlgHom k = (cellEvalGen (GmHopf.TUnit k) 0 0).comp (cellMap k) := by
  apply algHom_ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [diagAlgHom] <;> rfl

end SL2

section Generic

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

lemma cocharPtGen_one (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {R : Type u} [CommRing R] [Algebra k R] : cocharPtGen γ (1 : Rˣ) = 1 := by
  have h := convPost_cocharPtGen γ (Algebra.ofId k R) (1 : kˣ)
  rw [map_one, cocharPtGen_eq_cocharEval, cocharEval_one, map_one] at h
  exact h.symm

end Generic

section Diff

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
variable {c : k} (hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I)
  (hms : (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
    (rootDatum I hred hT (hasReflections I hred hT)).s α)
  {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ)
  (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α)

/-- `φ^*` followed by the big-cell point `(t, a, b)` is the point `y(b) γ(t) x_α(a)`. -/
lemma cellEvalGen_comp_sl2Comorph {R : Type u} [CommRing R] [Algebra k R] (t : Rˣ) (a b : R) :
    ((SL2.cellEvalGen t a b).comp (SL2.cellMap k)).comp (sl2Comorph I hred hT hα hm hms hγ hγα) =
      (cellPt I hred hT hα c γ t a b).ofConv := by
  rw [AlgHom.comp_assoc, cellMap_comp_sl2Comorph]
  have h := convPost_cellPt I hred hT hα c γ (SL2.cellEvalGen t a b) (SL2.isUnit_cellT k).unit
    (SL2.cellA k) (SL2.cellB k)
  rw [SL2.units_map_cellEvalGen, SL2.cellEvalGen_cellA, SL2.cellEvalGen_cellB] at h
  rw [← h, chartPt₁]
  rcases cellPt I hred hT hα c γ (SL2.isUnit_cellT k).unit (SL2.cellA k) (SL2.cellB k) with ⟨P⟩
  rw [convPost_apply]

/-- **`φ ∘ x = x_α`** as comorphisms `A → k[𝔾ₐ]`. -/
theorem upperAlgHom_comp_sl2Comorph :
    (SL2.upperAlgHom k).comp (sl2Comorph I hred hT hα hm hms hγ hγα) = rootComorph I hred hT hα := by
  rw [SL2.upperAlgHom_eq, cellEvalGen_comp_sl2Comorph, cellPt, smul_zero, rootPtGen_zero,
    one_mul, cocharPtGen_one, one_mul]
  change (GaHopf.aeval k (GaHopf.X k)).comp (rootComorph I hred hT hα) = _
  rw [show GaHopf.aeval k (GaHopf.X k) = AlgHom.id k (GaHopf k) from
    GaHopf.algHom_ext k (by simp), AlgHom.id_comp]

/-- **`φ ∘ y = x_{-α}(c ·)`** as comorphisms `A → k[𝔾ₐ]`. -/
theorem lowerAlgHom_comp_sl2Comorph :
    (SL2.lowerAlgHom k).comp (sl2Comorph I hred hT hα hm hms hγ hγα) =
      (GaHopf.aeval k (c • GaHopf.X k)).comp
        (rootComorph I hred hT (neg_mem_rootSet I hred hT hα)) := by
  rw [SL2.lowerAlgHom_eq, cellEvalGen_comp_sl2Comorph, cellPt, rootPtGen_zero, mul_one,
    cocharPtGen_one, mul_one]
  rfl

/-- **`φ ∘ diag = γ`** (realising `α^∨`) as comorphisms `A → k[𝔾ₘ]`. -/
theorem diagAlgHom_comp_sl2Comorph :
    (SL2.diagAlgHom k).comp (sl2Comorph I hred hT hα hm hms hγ hγα) = cocharAlg k γ := by
  rw [SL2.diagAlgHom_eq, cellEvalGen_comp_sl2Comorph, cellPt, smul_zero, rootPtGen_zero,
    rootPtGen_zero, one_mul, mul_one]
  change (GmHopf.evalUnit k (GmHopf.TUnit k)).comp (cocharAlg k γ) = _
  rw [show GmHopf.evalUnit k (GmHopf.TUnit k) = AlgHom.id k (GmHopf k) from
    GmHopf.algHom_ext k (by rw [GmHopf.evalUnit_T, zpow_one]; rfl), AlgHom.id_comp]

/-! ### The differential -/

omit [IsAlgClosed k] in
/-- `∂/∂X ∘ (X ↦ cX) = c ∂/∂X` on `k[𝔾ₐ]`. -/
lemma gaDer_aeval_smul_X (p : GaHopf k) :
    gaDer (GaHopf.aeval k (c • GaHopf.X k) p) = c * gaDer p := by
  have hε : ∀ q : GaHopf k, Coalgebra.counit (R := k) (GaHopf.aeval k (c • GaHopf.X k) q) =
      Coalgebra.counit (R := k) q := by
    have : (Bialgebra.counitAlgHom k (GaHopf k)).comp (GaHopf.aeval k (c • GaHopf.X k)) =
        Bialgebra.counitAlgHom k (GaHopf k) :=
      GaHopf.algHom_ext k (by simp)
    exact fun q => AlgHom.congr_fun this q
  have hD : (gaDer : PointDerivation k (GaHopf k)).comp (GaHopf.aeval k (c • GaHopf.X k)) hε =
      c • (gaDer : PointDerivation k (GaHopf k)) := by
    apply (PointDerivation.gaEquiv k).injective
    change gaDer (GaHopf.aeval k (c • GaHopf.X k) (GaHopf.X k)) = c * gaDer (GaHopf.X k)
    rw [GaHopf.aeval_X, map_smul, smul_eq_mul]
  exact congrArg (fun D : PointDerivation k (GaHopf k) => D p) hD

/-- **`dφ(E) = D_α`.** -/
theorem map_sl2BialgHom_lieE :
    PointDerivation.map (sl2BialgHom I hred hT hα hm hms hγ hγα) SL2.lieE =
      rootDer I hred hT hα := by
  rw [← SL2.map_upperComorph_gaGen]
  ext a
  rw [PointDerivation.map_apply, PointDerivation.map_apply, rootDer_apply]
  exact congrArg gaDer (AlgHom.congr_fun (upperAlgHom_comp_sl2Comorph I hred hT hα hm hms hγ hγα) a)

/-- **`dφ(F) = c • D_{-α}`.** -/
theorem map_sl2BialgHom_lieF :
    PointDerivation.map (sl2BialgHom I hred hT hα hm hms hγ hγα) SL2.lieF =
      c • rootDer I hred hT (neg_mem_rootSet I hred hT hα) := by
  rw [← SL2.map_lowerComorph_gaGen]
  ext a
  rw [PointDerivation.map_apply, PointDerivation.map_apply, PointDerivation.smul_apply,
    rootDer_apply, ← gaDer_aeval_smul_X]
  exact congrArg gaDer (AlgHom.congr_fun (lowerAlgHom_comp_sl2Comorph I hred hT hα hm hms hγ hγα) a)

/-- **`dφ(H) = dγ(1)`.** -/
theorem map_sl2BialgHom_lieH :
    PointDerivation.map (sl2BialgHom I hred hT hα hm hms hγ hγα) SL2.lieH = cocharDer k γ := by
  rw [← SL2.map_diagComorph_gmGen]
  ext a
  rw [PointDerivation.map_apply, PointDerivation.map_apply, cocharDer_apply]
  exact congrArg ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k))
    (AlgHom.congr_fun (diagAlgHom_comp_sl2Comorph I hred hT hα hm hms hγ hγα) a)

include hm hms hγα in
/-- **`⁅D_α, c • D_{-α}⁆ = dγ(1)`**, the image under `dφ` of `⁅E, F⁆ = H` in `𝔰𝔩₂`. -/
theorem lie_rootDer_smul_rootDer_neg :
    ⁅rootDer I hred hT hα, c • rootDer I hred hT (neg_mem_rootSet I hred hT hα)⁆ =
      cocharDer k γ := by
  rw [← map_sl2BialgHom_lieE I hred hT hα hm hms hγ hγα,
    ← map_sl2BialgHom_lieF I hred hT hα hm hms hγ hγα,
    ← map_sl2BialgHom_lieH I hred hT hα hm hms hγ hγα, ← PointDerivation.map_lie, SL2.lie_lieE_lieF]

end Diff

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)

/-- **S4: the homomorphism `φ_α : SL₂ → G`** (Jantzen RAGS II.1.3). There is `c ≠ 0` (a Steinberg
normalisation: `m = x_α(1) x_{-α}(-c) x_α(1) ∈ N_G(T)(k)` represents `s_α`) such that for every
cocharacter `γ` through `T` realising `α^∨` there is a bialgebra map
`φ^* : A →ₐc[k] SLHopf k (Fin 2)` with `φ(x(a)) = x_α(a)`, `φ(y(b)) = x_{-α}(c b)`,
`φ(diag(t, t⁻¹)) = γ(t)`, and differential `dφ(E) = D_α`, `dφ(F) = c • D_{-α}`, `dφ(H) = dγ(1)`. -/
theorem exists_sl2Hom :
    ∃ c : k, c ≠ 0 ∧ ∃ hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I,
      (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
        (rootDatum I hred hT (hasReflections I hred hT)).s α ∧
      ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ),
        cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α →
        ∃ φ : A →ₐc[k] SLHopf k (Fin 2),
          (∀ a : k, pointsComap φ (SL2.xPt a) = rootPt I hred hT hα a) ∧
          (∀ b : k, pointsComap φ (SL2.yPt b) =
            rootPt I hred hT (neg_mem_rootSet I hred hT hα) (c * b)) ∧
          (∀ t : kˣ, pointsComap φ (SL2.dPt t) = cocharEval (k := k) γ t) ∧
          PointDerivation.map φ SL2.lieE = rootDer I hred hT hα ∧
          PointDerivation.map φ SL2.lieF = c • rootDer I hred hT (neg_mem_rootSet I hred hT hα) ∧
          PointDerivation.map φ SL2.lieH = cocharDer k γ := by
  obtain ⟨c, hc, hm, -, hms⟩ := exists_steinM_mem_normalizerPoints I hred hT hα
  exact ⟨c, hc, hm, hms, fun γ hγ hγα => ⟨sl2BialgHom I hred hT hα hm hms hγ hγα,
    sl2Pt_xPt I hred hT hα hm hms hγ hγα, sl2Pt_yPt I hred hT hα hm hms hγ hγα,
    sl2Pt_dPt I hred hT hα hm hms hγ hγα, map_sl2BialgHom_lieE I hred hT hα hm hms hγ hγα,
    map_sl2BialgHom_lieF I hred hT hα hm hms hγ hγα,
    map_sl2BialgHom_lieH I hred hT hα hm hms hγ hγα⟩⟩

end Main

end GroupScheme

end AlgebraicGeometry
