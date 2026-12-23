import AlgGroups.Structure.RootSubgroups.SL2Chart
import AlgGroups.Structure.RootSubgroups.SL2Triple

/-!
# The homomorphism `φ_α : SL₂ → G` as a comorphism (P6)

Setting: `k = k̄`, `G = Spec A` connected reductive, `T = Spec (A ⧸ I)` a maximal torus, `α` a root,
`γ` a cocharacter through `T` realising the coroot `α^∨`, and `c` a Steinberg normalisation
(`exists_steinM_mem_normalizerPoints`): `y(b) = x_{-α}(c b)` (`steinY`), `m = x_α(1) y(-1) x_α(1)`
(`steinM c 1`) lies in `N_G(T)(k)` and represents `s_α`. Let `S = SLHopf k (Fin 2)`.

We construct the comorphism `φ^* : A →ₐ[k] S` of the morphism `φ_α : SL₂ → G` with
`φ_α(y(b) diag(t, t⁻¹) x(a)) = y(b) α^∨(t) x_α(a)` and `φ_α(w⁻¹ g) = m⁻¹ φ_α(g)`
(`w = [[0, 1], [-1, 0]]`).

## Main results

* `cellPt`: the `R`-point `y(b) γ(t) x_α(a) ∈ G(R)` for `t ∈ Rˣ`, `a, b ∈ R`; on `k`-points it is
  `steinY c b * cocharEval γ t * rootPt a` (`cellPt_eq`).
* `steinM_mul_cellPt`: the transition between the two charts on `k`-points:
  `m y(b) γ(t) x_α(a) = y(-1/b) γ(bt) x_α(a + 1/(bt²))` for `b ≠ 0`.
* `chartPt₁, chartPt₂`: the two generic points over `CellRing k = k[t, a, b][t⁻¹]`, and
  `chartPt_overlap`: they agree on the overlap (checked at `k`-points, the overlap being reduced
  and of finite type).
* `sl2Comorph` (**`φ^*`**), glued from the two charts by `SL2.glue`, with
  `cellMap_comp_sl2Comorph`, `cellMap_leftMulW_symm_comp_sl2Comorph` (its restrictions to the
  charts).
* `sl2Comorph_point_chart₁` (**`k`-points, chart 1**): for `g ∈ SL₂(k)` with `g₀₀ ≠ 0`, the `k`-point
  `g ∘ φ^*` of `G` is `y(g₁₀/g₀₀) α^∨(g₀₀) x_α(g₀₁/g₀₀)`; `sl2Comorph_point_cell`: the point
  `y(b) diag(t, t⁻¹) x(a)` of `SL₂` goes to `y(b) α^∨(t) x_α(a)`.
* `sl2Comorph_point_chart₂` (**`k`-points, chart 2**): for `g₁₀ ≠ 0`,
  `g ∘ φ^* = m⁻¹ y(-g₀₀/g₁₀) α^∨(g₁₀) x_α(g₁₁/g₁₀)`.
* `exists_sl2Comorph`: there are `c ≠ 0` (a Steinberg normalisation) and `φ^*` with these
  properties, for every `γ` realising `α^∨`.

## Method

`φ^*` on the first chart is the generic point `y(c b) γ(t) x_α(a)` with values in
`k[t, a, b][t⁻¹]`; on the second chart it is `m⁻¹` times that. On the overlap `D(tb)` the two agree,
which is an identity of `G`-valued points of the reduced finitely generated algebra
`k[t, a, b][(tb)⁻¹]`, so it suffices to check it at `k`-points, where it is the Steinberg calculus
(`steinM_mul_cellPt`). The gluing lemma `SL2.glue` (`S = S[1/x₀₀] ∩ S[1/x₁₀]`) then produces `φ^*`.
That `φ^*` is a bialgebra map is proved in `AlgGroups.Structure.RootSubgroups.SL2Bialg`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section Generic

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The point `γ(u) ∈ G(R)` of a cocharacter at a unit `u ∈ Rˣ`. -/
noncomputable def cocharPtGen (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {R : Type u} [CommRing R] [Algebra k R] (u : Rˣ) : WithConv (A →ₐ[k] R) :=
  WithConv.toConv ((GmHopf.evalUnit k u).comp (cocharAlg k γ))

lemma convPost_cocharPtGen (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    (u : Rˣ) :
    convPost k A ψ (cocharPtGen γ u) = cocharPtGen γ (Units.map (ψ : R →* R') u) := by
  rw [cocharPtGen, convPost_apply, cocharPtGen, ← AlgHom.comp_assoc]
  congr 2
  apply GmHopf.algHom_ext k
  simp

lemma cocharPtGen_eq_cocharEval (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (l : kˣ) :
    cocharPtGen γ l = cocharEval (k := k) γ l := by
  rw [cocharPtGen, cocharEval]
  congr 2
  apply GmHopf.algHom_ext k
  rw [GmHopf.evalUnit_T, laurentEvalT_T]
  simp

/-- Points with values in a reduced finitely generated `k`-algebra are determined by their
`k`-points. -/
lemma conv_eq_of_forall_convPost_eq [IsAlgClosed k] {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [_root_.IsReduced R] (P Q : WithConv (A →ₐ[k] R))
    (h : ∀ ε : R →ₐ[k] k, convPost k A ε P = convPost k A ε Q) : P = Q := by
  apply WithConv.ofConv_injective
  ext z
  by_contra hne
  obtain ⟨ε, hε⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (sub_ne_zero.mpr hne)
  have e := congrArg (fun v : WithConv (A →ₐ[k] k) => v.ofConv z) (h ε)
  rcases P with ⟨p⟩
  rcases Q with ⟨q⟩
  simp only [convPost_apply, AlgHom.comp_apply] at e
  exact hε (by rw [map_sub]; exact sub_eq_zero.mpr e)

end Generic

namespace SL2

instance (k : Type u) [Field k] : Algebra.FiniteType k (OvRing k) := inferInstance

instance (k : Type u) [Field k] : IsDomain (OvRing k) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 2)))

lemma units_map_cellEval {k : Type u} [Field k] (t : kˣ) (a b : k) :
    Units.map ((cellEval t a b : CellRing k →ₐ[k] k) : CellRing k →* k) (isUnit_cellT k).unit =
      t :=
  Units.ext (by simp)

end SL2

section Construction

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
variable (c : k) (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-- The `R`-point `y(b) γ(t) x_α(a) = x_{-α}(c b) γ(t) x_α(a) ∈ G(R)`. -/
noncomputable def cellPt {R : Type u} [CommRing R] [Algebra k R] (t : Rˣ) (a b : R) :
    WithConv (A →ₐ[k] R) :=
  rootPtGen I hred hT (neg_mem_rootSet I hred hT hα) (c • b) * cocharPtGen γ t *
    rootPtGen I hred hT hα a

lemma convPost_cellPt {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (ψ : R →ₐ[k] R') (t : Rˣ) (a b : R) :
    convPost k A ψ (cellPt I hred hT hα c γ t a b) =
      cellPt I hred hT hα c γ (Units.map (ψ : R →* R') t) (ψ a) (ψ b) := by
  rw [cellPt, map_mul, map_mul, convPost_rootPtGen, convPost_rootPtGen, convPost_cocharPtGen,
    map_smul, cellPt]

lemma cellPt_eq (t : kˣ) (a b : k) :
    cellPt I hred hT hα c γ t a b =
      steinY I hred hT hα c b * cocharEval (k := k) γ t * rootPt I hred hT hα a := by
  rw [cellPt, cocharPtGen_eq_cocharEval, rootPtGen_eq_rootPt, rootPtGen_eq_rootPt, steinY,
    smul_eq_mul]

section Transition

variable {c} (hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I)
  (hms : (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
    (rootDatum I hred hT (hasReflections I hred hT)).s α)
  {γ} (hγ : CocharFactorsThrough I γ)
  (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α)

include hms hγα in
/-- **Chart transition on `k`-points.** For `b ≠ 0`:
`m y(b) α^∨(t) x_α(a) = y(-1/b) α^∨(bt) x_α(a + 1/(bt²))`. -/
theorem steinM_mul_cellPt (t : kˣ) (a b : k) (hb : b ≠ 0) :
    steinM I hred hT hα c 1 *
        (steinY I hred hT hα c b * cocharEval (k := k) γ t * rootPt I hred hT hα a) =
      steinY I hred hT hα c (-b⁻¹) * cocharEval (k := k) γ (Units.mk0 b hb * t) *
        rootPt I hred hT hα (a + 1 / (b * (t : k) ^ 2)) := by
  have hs : -1 / b ≠ 0 := by simpa using hb
  have hY := steinY_eq_of_ne_zero I hred hT hα c hm hms hγ hγα hb
  have hconj := steinM_mul_rootPt_mul_inv I hred hT hα c hm hms hγ hγα (1 / b)
  have hW : steinM I hred hT hα c 1 * cocharEval (k := k) γ (Units.mk0 (-1 / b) hs) *
      (steinM I hred hT hα c 1)⁻¹ = (cocharEval (k := k) γ (Units.mk0 (-1 / b) hs))⁻¹ :=
    weyl_mul_coroot_mul_inv I hred hT hα ⟨_, hm⟩ hms hγ hγα (Units.mk0 (-1 / b) hs)
  have hsq : (steinM I hred hT hα c 1)⁻¹ * (steinM I hred hT hα c 1)⁻¹ =
      cocharEval (k := k) γ (-1) := by
    have h := steinM_eq_coroot_mul I hred hT hα c hm hms hγ hγα (-1)
    rw [show (((-1 : kˣ)) : k) = -1 by simp, ← steinM_one_inv] at h
    nth_rewrite 1 [h]; group
  set m := steinM I hred hT hα c 1 with hmdef
  have hc := rootPt_mul_coroot I hred hT hα hγ hγα t (1 / b)
  have hu : (Units.mk0 (-1 / b) hs)⁻¹ * (-1 : kˣ)⁻¹ * t = Units.mk0 b hb * t := by
    ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_neg,
      Units.val_one]; field_simp
  calc m * (steinY I hred hT hα c b * cocharEval (k := k) γ t * rootPt I hred hT hα a)
      = (m * rootPt I hred hT hα (1 / b) * m⁻¹) *
          (m * cocharEval (k := k) γ (Units.mk0 (-1 / b) hs) * m⁻¹) * (m⁻¹ * m⁻¹)⁻¹ *
          (rootPt I hred hT hα (1 / b) * cocharEval (k := k) γ t) * rootPt I hred hT hα a := by
        rw [hY]; group
    _ = steinY I hred hT hα c (-(1 / b)) *
          ((cocharEval (k := k) γ (Units.mk0 (-1 / b) hs))⁻¹ * (cocharEval (k := k) γ (-1))⁻¹ *
            cocharEval (k := k) γ t) *
          (rootPt I hred hT hα (1 / b / (t : k) ^ 2) * rootPt I hred hT hα a) := by
        rw [hconj, hW, hsq, hc]; group
    _ = _ := by
        rw [← cocharEval_inv, ← cocharEval_inv, ← cocharEval_mul, ← cocharEval_mul, hu,
          ← rootPt_add]
        congr 2
        · rw [one_div]
        · ring

end Transition

/-- The generic chart-1 point `y(b) γ(t) x_α(a)` over `k[t, a, b][t⁻¹]`. -/
noncomputable def chartPt₁ : WithConv (A →ₐ[k] SL2.CellRing k) :=
  cellPt I hred hT hα c γ (SL2.isUnit_cellT k).unit (SL2.cellA k) (SL2.cellB k)

/-- The generic chart-2 point `m⁻¹ y(b) γ(t) x_α(a)` over `k[t, a, b][t⁻¹]` (the image of
`w⁻¹ y(b) diag(t, t⁻¹) x(a)`). -/
noncomputable def chartPt₂ : WithConv (A →ₐ[k] SL2.CellRing k) :=
  convPost k A (Algebra.ofId k (SL2.CellRing k)) (steinM I hred hT hα c 1)⁻¹ *
    chartPt₁ I hred hT hα c γ

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma convPost_convPost_ofId {R : Type u} [CommRing R] [Algebra k R] (ψ : R →ₐ[k] k)
    (g : WithConv (A →ₐ[k] k)) : convPost k A ψ (convPost k A (Algebra.ofId k R) g) = g := by
  rw [convPost_comp, show ψ.comp (Algebra.ofId k R) = AlgHom.id k k from Subsingleton.elim _ _,
    convPost_id]

section Overlap

variable {c} (hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I)
  (hms : (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
    (rootDatum I hred hT (hasReflections I hred hT)).s α)
  {γ} (hγ : CocharFactorsThrough I γ)
  (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α)

include hms hγα in
/-- **Agreement on the overlap.** The two charts give the same point of `G` over
`k[t, a, b][(tb)⁻¹]`. -/
theorem chartPt_overlap :
    convPost k A (SL2.ovFst k) (chartPt₁ I hred hT hα c γ) =
      convPost k A (SL2.ovSnd k) (chartPt₂ I hred hT hα c γ) := by
  apply conv_eq_of_forall_convPost_eq
  intro ε
  have h1 := congrArg ε (SL2.ovT_mul_ovB_mul_ovInv k)
  rw [map_mul, map_mul, map_one] at h1
  have ht : ε (SL2.ovT k) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h1)
  have hb : ε (SL2.ovB k) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h1)
  rw [chartPt₂, map_mul, map_mul, convPost_comp, convPost_comp, convPost_convPost_ofId,
    convPost_comp, chartPt₁, convPost_cellPt, convPost_cellPt, cellPt_eq, cellPt_eq]
  have key := steinM_mul_cellPt I hred hT hα hm hms hγ hγα (Units.mk0 _ ht) (ε (SL2.ovA k))
    (ε (SL2.ovB k)) hb
  have e1 : Units.map ((ε.comp (SL2.ovFst k) : SL2.CellRing k →ₐ[k] k) : SL2.CellRing k →* k)
      (SL2.isUnit_cellT k).unit = Units.mk0 _ ht := by
    ext; simp
  have e2 : Units.map ((ε.comp (SL2.ovSnd k) : SL2.CellRing k →ₐ[k] k) : SL2.CellRing k →* k)
      (SL2.isUnit_cellT k).unit = Units.mk0 _ hb * Units.mk0 _ ht := by
    ext; simp
  rw [e1, e2]
  simp only [AlgHom.comp_apply, SL2.ovFst_cellA, SL2.ovFst_cellB, SL2.ovSnd_cellA,
    SL2.ovSnd_cellB, map_add, map_mul, map_neg, map_pow]
  have e3 : -(ε (SL2.ovT k) * ε (SL2.ovInv k)) = -(ε (SL2.ovB k))⁻¹ := by
    field_simp; linear_combination -h1
  have e4 : ε (SL2.ovA k) + ε (SL2.ovB k) * ε (SL2.ovInv k) ^ 2 =
      ε (SL2.ovA k) + 1 / (ε (SL2.ovB k) * ((Units.mk0 _ ht : kˣ) : k) ^ 2) := by
    rw [Units.val_mk0]
    field_simp
    linear_combination (1 + ε (SL2.ovT k) * ε (SL2.ovB k) * ε (SL2.ovInv k)) * h1
  rw [e3, e4, ← key, inv_mul_cancel_left]

/-- **The comorphism `φ^* : A →ₐ[k] SLHopf k (Fin 2)`** of `φ_α : SL₂ → G`, glued from the two
charts. -/
noncomputable def sl2Comorph : A →ₐ[k] SLHopf k (Fin 2) :=
  SL2.glue k (chartPt₁ I hred hT hα c γ).ofConv (chartPt₂ I hred hT hα c γ).ofConv (by
    have h := congrArg WithConv.ofConv (chartPt_overlap I hred hT hα hm hms hγ hγα)
    rcases h₁ : chartPt₁ I hred hT hα c γ with ⟨p⟩
    rcases h₂ : chartPt₂ I hred hT hα c γ with ⟨q⟩
    rw [h₁, h₂, convPost_apply, convPost_apply] at h
    exact h)

/-- `φ^*` restricted to the first chart is the generic point `y(b) γ(t) x_α(a)`. -/
theorem cellMap_comp_sl2Comorph :
    (SL2.cellMap k).comp (sl2Comorph I hred hT hα hm hms hγ hγα) =
      (chartPt₁ I hred hT hα c γ).ofConv :=
  SL2.cellMap_comp_glue k _ _ _

/-- `φ^*` restricted to the second chart is `m⁻¹ y(b) γ(t) x_α(a)`. -/
theorem cellMap_leftMulW_symm_comp_sl2Comorph :
    ((SL2.cellMap k).comp (SL2.leftMulW k).symm.toAlgHom).comp
        (sl2Comorph I hred hT hα hm hms hγ hγα) =
      (chartPt₂ I hred hT hα c γ).ofConv :=
  SL2.cellMap_leftMulW_symm_comp_glue k _ _ _

/-- **`k`-points, chart 1.** For `g ∈ SL₂(k)` with `g₀₀ ≠ 0`
(`g = y(g₁₀/g₀₀) diag(g₀₀, g₀₀⁻¹) x(g₀₁/g₀₀)`), `φ_α(g) = y(g₁₀/g₀₀) α^∨(g₀₀) x_α(g₀₁/g₀₀)`. -/
theorem sl2Comorph_point_chart₁ (g : SLHopf k (Fin 2) →ₐ[k] k)
    (hg : g (SL2.coord k 0 0) ≠ 0) :
    WithConv.toConv (g.comp (sl2Comorph I hred hT hα hm hms hγ hγα)) =
      steinY I hred hT hα c (g (SL2.coord k 1 0) / g (SL2.coord k 0 0)) *
        cocharEval (k := k) γ (Units.mk0 _ hg) *
        rootPt I hred hT hα (g (SL2.coord k 0 1) / g (SL2.coord k 0 0)) := by
  conv_lhs => rw [← SL2.cellEval_comp_cellMap g hg, AlgHom.comp_assoc,
    cellMap_comp_sl2Comorph, ← convPost_apply]
  rw [chartPt₁, convPost_cellPt, SL2.units_map_cellEval, SL2.cellEval_cellA, SL2.cellEval_cellB,
    cellPt_eq]

/-- **`k`-points on the big cell.** `φ_α(y(b) diag(t, t⁻¹) x(a)) = y(b) α^∨(t) x_α(a)`. -/
theorem sl2Comorph_point_cell (t : kˣ) (a b : k) :
    WithConv.toConv ((SL2.lift !![(t : k), t * a; b * t, b * t * a + (t : k)⁻¹] (by
        rw [Matrix.det_fin_two_of]; field_simp; ring)).comp
        (sl2Comorph I hred hT hα hm hms hγ hγα)) =
      steinY I hred hT hα c b * cocharEval (k := k) γ t * rootPt I hred hT hα a := by
  rw [sl2Comorph_point_chart₁ I hred hT hα hm hms hγ hγα _ (by simp [SL2.lift_coord])]
  simp only [SL2.lift_coord, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  have ht := t.ne_zero
  congr 3
  · field_simp
  · ext; simp
  · field_simp

/-- **`k`-points, chart 2.** For `g ∈ SL₂(k)` with `g₁₀ ≠ 0`
(`g = w⁻¹ y(-g₀₀/g₁₀) diag(g₁₀, g₁₀⁻¹) x(g₁₁/g₁₀)`),
`φ_α(g) = m⁻¹ y(-g₀₀/g₁₀) α^∨(g₁₀) x_α(g₁₁/g₁₀)`. -/
theorem sl2Comorph_point_chart₂ (g : SLHopf k (Fin 2) →ₐ[k] k)
    (hg : g (SL2.coord k 1 0) ≠ 0) :
    WithConv.toConv (g.comp (sl2Comorph I hred hT hα hm hms hγ hγα)) =
      (steinM I hred hT hα c 1)⁻¹ *
        (steinY I hred hT hα c (-(g (SL2.coord k 0 0) / g (SL2.coord k 1 0))) *
          cocharEval (k := k) γ (Units.mk0 _ hg) *
          rootPt I hred hT hα (g (SL2.coord k 1 1) / g (SL2.coord k 1 0))) := by
  have e := cellMap_leftMulW_symm_comp_sl2Comorph I hred hT hα hm hms hγ hγα
  conv_lhs => rw [← SL2.cellEval_comp_cellMap_leftMulW_symm g hg]
  simp only [AlgHom.comp_assoc] at e ⊢
  rw [e, ← convPost_apply]
  rw [chartPt₂, map_mul, convPost_convPost_ofId, chartPt₁, convPost_cellPt, SL2.units_map_cellEval,
    SL2.cellEval_cellA, SL2.cellEval_cellB, cellPt_eq]

end Overlap

end Construction

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)

/-- **P6: `φ_α : SL₂ → G` on coordinate rings.** There are a Steinberg normalisation `c ≠ 0`
(`y(b) = x_{-α}(c b)`, `m = x_α(1) y(-1) x_α(1) ∈ N_G(T)(k)` representing `s_α`) and, for every
cocharacter `γ` through `T` realising `α^∨`, an algebra map `φ^* : A →ₐ[k] SLHopf k (Fin 2)` with
`φ_α(g) = y(g₁₀/g₀₀) α^∨(g₀₀) x_α(g₀₁/g₀₀)` for `g₀₀ ≠ 0` and
`φ_α(g) = m⁻¹ y(-g₀₀/g₁₀) α^∨(g₁₀) x_α(g₁₁/g₁₀)` for `g₁₀ ≠ 0`. -/
theorem exists_sl2Comorph :
    ∃ c : k, c ≠ 0 ∧ ∃ hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I,
      (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
        (rootDatum I hred hT (hasReflections I hred hT)).s α ∧
      ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ),
        cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α →
        ∃ φ : A →ₐ[k] SLHopf k (Fin 2),
          (∀ (g : SLHopf k (Fin 2) →ₐ[k] k) (hg : g (SL2.coord k 0 0) ≠ 0),
            WithConv.toConv (g.comp φ) =
              steinY I hred hT hα c (g (SL2.coord k 1 0) / g (SL2.coord k 0 0)) *
                cocharEval (k := k) γ (Units.mk0 _ hg) *
                rootPt I hred hT hα (g (SL2.coord k 0 1) / g (SL2.coord k 0 0))) ∧
          (∀ (g : SLHopf k (Fin 2) →ₐ[k] k) (hg : g (SL2.coord k 1 0) ≠ 0),
            WithConv.toConv (g.comp φ) =
              (steinM I hred hT hα c 1)⁻¹ *
                (steinY I hred hT hα c (-(g (SL2.coord k 0 0) / g (SL2.coord k 1 0))) *
                  cocharEval (k := k) γ (Units.mk0 _ hg) *
                  rootPt I hred hT hα (g (SL2.coord k 1 1) / g (SL2.coord k 1 0)))) := by
  obtain ⟨c, hc, hm, -, hms⟩ := exists_steinM_mem_normalizerPoints I hred hT hα
  exact ⟨c, hc, hm, hms, fun γ hγ hγα => ⟨sl2Comorph I hred hT hα hm hms hγ hγα,
    sl2Comorph_point_chart₁ I hred hT hα hm hms hγ hγα,
    sl2Comorph_point_chart₂ I hred hT hα hm hms hγ hγα⟩⟩

end Main

end GroupScheme

end AlgebraicGeometry
