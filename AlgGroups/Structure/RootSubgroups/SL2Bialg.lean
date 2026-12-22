import AlgGroups.Structure.RootSubgroups.SL2Hom
import AlgGroups.Foundations.Lie.SL2
import AlgGroups.Foundations.Dimension
import AlgGroups.Foundations.IdentityComponent

/-!
# `φ_α : SL₂ → G` is a homomorphism (P7)

Setting as in `SL2Hom.lean`: `k = k̄`, `G = Spec A` connected reductive, `T` a maximal torus, `α`
a root, `c` a Steinberg normalisation (`y(b) = x_{-α}(c b)`, `m = x_α(1) y(-1) x_α(1)` represents
`s_α`), `γ` a cocharacter realising `α^∨`, and `φ^* = sl2Comorph : A →ₐ[k] S`, `S = SLHopf k (Fin 2)`.
Write `φ(g) = g ∘ φ^* ∈ G(k)` for `g ∈ SL₂(k)` (`sl2Pt`).

## Main results

* `SL2.convMul_coord`: the convolution product of `k`-points of `SL₂` is matrix multiplication;
  `SL2.xPt, SL2.yPt, SL2.dPt, SL2.wPt`: the points `x(a)`, `y(b)`, `diag(t, t⁻¹)`,
  `w = [[0, 1], [-1, 0]]`.
* `sl2Pt_yPt_mul, sl2Pt_dPt_mul, sl2Pt_wPt_mul, sl2Pt_xPt_mul`: `φ(y(b) g) = y(b) φ(g)`,
  `φ(diag(t, t⁻¹) g) = α^∨(t) φ(g)`, `φ(w g) = m φ(g)`, `φ(x(a) g) = x_α(a) φ(g)`.
* `sl2Pt_mul`, `sl2Pt_one`: `φ` is a group homomorphism `SL₂(k) → G(k)`.
* `sl2Pt_xPt, sl2Pt_yPt, sl2Pt_dPt`: `φ(x(a)) = x_α(a)`, `φ(y(b)) = x_{-α}(c b)`,
  `φ(diag(t, t⁻¹)) = α^∨(t)`.
* `sl2BialgHom` (**`φ^*` as a bialgebra map** `A →ₐc[k] S`): `φ^*` respects counit and
  comultiplication.

## Method

On `k`-points, `φ(y(b) g)`, `φ(diag(t,t⁻¹) g)` and `φ(w g)` are computed from the chart formulas
`sl2Comorph_point_chart₁/₂` and the Steinberg calculus, by cases `g₀₀ ≠ 0` / `g₀₀ = 0`; then
`x(a) = w⁻¹ y(-a) w` gives `φ(x(a) g)`, and `h = y(h₁₀/h₀₀) diag(h₀₀, h₀₀⁻¹) x(h₀₁/h₀₀)` (or `w h`
of that form) gives `φ(hg) = φ(h) φ(g)`. The two algebra maps `A → S ⊗ S` defining
comultiplicativity agree at every `k`-point `(g, h)` of `SL₂ × SL₂` by multiplicativity, and
`S ⊗ S` is reduced and of finite type, so they are equal (`conv_eq_of_forall_convPost_eq`).
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

namespace SL2

variable {k : Type u} [Field k]

/-- The `(i, j)` coordinate of a product of `k`-points of `SL₂` is that of the matrix product. -/
lemma convMul_coord (g h : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) (i j : Fin 2) :
    (g * h).ofConv (coord k i j) =
      g.ofConv (coord k i 0) * h.ofConv (coord k 0 j) +
        g.ofConv (coord k i 1) * h.ofConv (coord k 1 j) := by
  rw [AlgHom.convMul_def]
  simp [comul_coord, Fin.sum_univ_two]

lemma ofConv_det (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) :
    g.ofConv (coord k 0 0) * g.ofConv (coord k 1 1) -
      g.ofConv (coord k 0 1) * g.ofConv (coord k 1 0) = 1 := by
  have h := congrArg g.ofConv (coord_det k)
  simpa using h

/-- `x(a) = [[1, a], [0, 1]]`. -/
noncomputable def xPt (a : k) : WithConv (SLHopf k (Fin 2) →ₐ[k] k) :=
  WithConv.toConv (lift !![1, a; 0, 1] (by simp [Matrix.det_fin_two_of]))

/-- `y(b) = [[1, 0], [b, 1]]`. -/
noncomputable def yPt (b : k) : WithConv (SLHopf k (Fin 2) →ₐ[k] k) :=
  WithConv.toConv (lift !![1, 0; b, 1] (by simp [Matrix.det_fin_two_of]))

/-- `diag(t, t⁻¹)`. -/
noncomputable def dPt (t : kˣ) : WithConv (SLHopf k (Fin 2) →ₐ[k] k) :=
  WithConv.toConv (lift !![(t : k), 0; 0, (t : k)⁻¹] (by simp [Matrix.det_fin_two_of]))

/-- `w = [[0, 1], [-1, 0]]`. -/
noncomputable def wPt : WithConv (SLHopf k (Fin 2) →ₐ[k] k) :=
  WithConv.toConv (lift !![0, 1; -1, 0] (by simp [Matrix.det_fin_two_of]))

@[simp] lemma xPt_coord (a : k) (i j : Fin 2) :
    (xPt a).ofConv (coord k i j) = !![1, a; 0, 1] i j := by simp [xPt]
@[simp] lemma yPt_coord (b : k) (i j : Fin 2) :
    (yPt b).ofConv (coord k i j) = !![1, 0; b, 1] i j := by simp [yPt]
@[simp] lemma dPt_coord (t : kˣ) (i j : Fin 2) :
    (dPt t).ofConv (coord k i j) = !![(t : k), 0; 0, (t : k)⁻¹] i j := by simp [dPt]
@[simp] lemma wPt_coord (i j : Fin 2) :
    (wPt (k := k)).ofConv (coord k i j) = !![0, 1; -1, 0] i j := by simp [wPt]

lemma pt_ext {g h : WithConv (SLHopf k (Fin 2) →ₐ[k] k)}
    (H : ∀ i j : Fin 2, g.ofConv (coord k i j) = h.ofConv (coord k i j)) : g = h :=
  WithConv.ofConv_injective (algHom_ext H)

/-- `w x(a) = y(-a) w`. -/
lemma wPt_mul_xPt (a : k) : wPt * xPt a = yPt (-a) * wPt := by
  apply pt_ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [convMul_coord]

/-- The big-cell factorisation `h = y(h₁₀/h₀₀) diag(h₀₀, h₀₀⁻¹) x(h₀₁/h₀₀)`. -/
lemma eq_yPt_mul_dPt_mul_xPt (h : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) (t : kˣ)
    (ht : h.ofConv (coord k 0 0) = t) :
    h = yPt (h.ofConv (coord k 1 0) / t) * (dPt t * xPt (h.ofConv (coord k 0 1) / t)) := by
  have hdet := ofConv_det h
  have ht0 := t.ne_zero
  apply pt_ext; intro i j
  rw [ht] at hdet
  fin_cases i <;> fin_cases j <;> simp [convMul_coord, ht]
  all_goals field_simp
  linear_combination hdet

end SL2

section Points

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

/-! ### Steinberg identities in the form used below -/

include hγα in
/-- `α^∨(t) y(b) = y(b / t²) α^∨(t)`. -/
lemma coroot_mul_steinY (t : kˣ) (b : k) :
    cocharEval (k := k) γ t * steinY I hred hT hα c b =
      steinY I hred hT hα c (b / (t : k) ^ 2) * cocharEval (k := k) γ t := by
  have h := torusPt_mul_steinY_mul_inv I hred hT hα c _ (cocharEval_kills I γ hγ t) b
  rw [torusPtChar_coroot I hred hT hα hγ hγα] at h
  rw [show b / (t : k) ^ 2 = ((t : k) ^ 2)⁻¹ * b by ring, ← h]
  group

include hms hγα in
/-- `m⁻¹ = α^∨(-1) m`. -/
lemma steinM_one_inv_eq_coroot :
    (steinM I hred hT hα c 1)⁻¹ = cocharEval (k := k) γ (-1) * steinM I hred hT hα c 1 := by
  have h := steinM_eq_coroot_mul I hred hT hα c hm hms hγ hγα (-1)
  rw [show (((-1 : kˣ)) : k) = -1 by simp] at h
  rw [steinM_one_inv, h]

include hms hγα in
/-- `α^∨(t) m⁻¹ = m⁻¹ α^∨(t⁻¹)`. -/
lemma coroot_mul_steinM_inv (t : kˣ) :
    cocharEval (k := k) γ t * (steinM I hred hT hα c 1)⁻¹ =
      (steinM I hred hT hα c 1)⁻¹ * cocharEval (k := k) γ t⁻¹ := by
  have hW : steinM I hred hT hα c 1 * cocharEval (k := k) γ t * (steinM I hred hT hα c 1)⁻¹ =
      (cocharEval (k := k) γ t)⁻¹ :=
    weyl_mul_coroot_mul_inv I hred hT hα ⟨_, hm⟩ hms hγ hγα t
  rw [cocharEval_inv, ← hW]
  group

include hms hγα in
/-- `m⁻¹ α^∨(-1) = m`. -/
lemma steinM_inv_mul_coroot_neg_one :
    (steinM I hred hT hα c 1)⁻¹ * cocharEval (k := k) γ (-1) = steinM I hred hT hα c 1 := by
  have hi := steinM_one_inv_eq_coroot I hred hT hα hm hms hγ hγα
  generalize steinM I hred hT hα c 1 = m at hi ⊢
  have hsq : m⁻¹ * m⁻¹ = cocharEval (k := k) γ (-1) := by nth_rewrite 1 [hi]; group
  have h4 : cocharEval (k := k) γ (-1) * cocharEval (k := k) γ (-1) = 1 := by
    rw [← cocharEval_mul, show ((-1 : kˣ) * -1) = 1 by simp, cocharEval_one]
  calc m⁻¹ * cocharEval (k := k) γ (-1)
      = m * (cocharEval (k := k) γ (-1) * cocharEval (k := k) γ (-1)) := by rw [← hsq]; group
    _ = m := by rw [h4, mul_one]

/-! ### `φ` on `k`-points -/

/-- **`φ(g) = g ∘ φ^* ∈ G(k)`** for `g ∈ SL₂(k)`. -/
noncomputable def sl2Pt (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) : WithConv (A →ₐ[k] k) :=
  WithConv.toConv (g.ofConv.comp (sl2Comorph I hred hT hα hm hms hγ hγα))

/-- Chart 1 in the form `g₀₀ = t`. -/
lemma sl2Pt_eq₁ (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) (t : kˣ)
    (ht : g.ofConv (SL2.coord k 0 0) = t) :
    sl2Pt I hred hT hα hm hms hγ hγα g =
      steinY I hred hT hα c (g.ofConv (SL2.coord k 1 0) / t) * cocharEval (k := k) γ t *
        rootPt I hred hT hα (g.ofConv (SL2.coord k 0 1) / t) := by
  have h0 : g.ofConv (SL2.coord k 0 0) ≠ 0 := by rw [ht]; exact t.ne_zero
  rw [sl2Pt, sl2Comorph_point_chart₁ I hred hT hα hm hms hγ hγα g.ofConv h0]
  have e : Units.mk0 _ h0 = t := Units.ext (by simp [ht])
  rw [e, ht]

/-- Chart 2 in the form `g₁₀ = t`. -/
lemma sl2Pt_eq₂ (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) (t : kˣ)
    (ht : g.ofConv (SL2.coord k 1 0) = t) :
    sl2Pt I hred hT hα hm hms hγ hγα g =
      (steinM I hred hT hα c 1)⁻¹ *
        (steinY I hred hT hα c (-(g.ofConv (SL2.coord k 0 0) / t)) * cocharEval (k := k) γ t *
          rootPt I hred hT hα (g.ofConv (SL2.coord k 1 1) / t)) := by
  have h0 : g.ofConv (SL2.coord k 1 0) ≠ 0 := by rw [ht]; exact t.ne_zero
  rw [sl2Pt, sl2Comorph_point_chart₂ I hred hT hα hm hms hγ hγα g.ofConv h0]
  have e : Units.mk0 _ h0 = t := Units.ext (by simp [ht])
  rw [e, ht]

omit [IsAlgClosed k] in
lemma coord_one_zero_ne_zero_of_eq_zero (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k))
    (hp : g.ofConv (SL2.coord k 0 0) = 0) : g.ofConv (SL2.coord k 1 0) ≠ 0 := by
  intro hr
  have hdet := SL2.ofConv_det g
  rw [hp, hr] at hdet
  simp at hdet

omit [IsAlgClosed k] in
lemma coord_zero_zero_ne_zero_of_eq_zero (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k))
    (hr : g.ofConv (SL2.coord k 1 0) = 0) : g.ofConv (SL2.coord k 0 0) ≠ 0 := by
  intro hp
  have hdet := SL2.ofConv_det g
  rw [hp, hr] at hdet
  simp at hdet

/-- **`φ(y(b) g) = y(b) φ(g)`.** -/
theorem sl2Pt_yPt_mul (b : k) (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) :
    sl2Pt I hred hT hα hm hms hγ hγα (SL2.yPt b * g) =
      steinY I hred hT hα c b * sl2Pt I hred hT hα hm hms hγ hγα g := by
  have hdet := SL2.ofConv_det g
  have e00 : (SL2.yPt b * g).ofConv (SL2.coord k 0 0) = g.ofConv (SL2.coord k 0 0) := by
    simp [SL2.convMul_coord]
  have e01 : (SL2.yPt b * g).ofConv (SL2.coord k 0 1) = g.ofConv (SL2.coord k 0 1) := by
    simp [SL2.convMul_coord]
  have e10 : (SL2.yPt b * g).ofConv (SL2.coord k 1 0) =
      b * g.ofConv (SL2.coord k 0 0) + g.ofConv (SL2.coord k 1 0) := by
    simp [SL2.convMul_coord]
  have e11 : (SL2.yPt b * g).ofConv (SL2.coord k 1 1) =
      b * g.ofConv (SL2.coord k 0 1) + g.ofConv (SL2.coord k 1 1) := by
    simp [SL2.convMul_coord]
  by_cases hp : g.ofConv (SL2.coord k 0 0) = 0
  · have hr := coord_one_zero_ne_zero_of_eq_zero g hp
    rw [sl2Pt_eq₂ I hred hT hα hm hms hγ hγα _ (Units.mk0 _ hr) (by rw [e10, hp]; simp),
      sl2Pt_eq₂ I hred hT hα hm hms hγ hγα g (Units.mk0 _ hr) rfl, e00, e11, hp]
    simp only [Units.val_mk0, zero_div, neg_zero, steinY_zero, one_mul]
    rw [hp] at hdet
    have hY : steinY I hred hT hα c b = (steinM I hred hT hα c 1)⁻¹ *
        rootPt I hred hT hα (-b) * steinM I hred hT hα c 1 := by
      rw [← steinM_mul_steinY_mul_inv I hred hT hα c hm hms hγ hγα b]; group
    have hX : rootPt I hred hT hα (-b) * cocharEval (k := k) γ (Units.mk0 _ hr) =
        cocharEval (k := k) γ (Units.mk0 _ hr) *
          rootPt I hred hT hα (b * g.ofConv (SL2.coord k 0 1) / g.ofConv (SL2.coord k 1 0)) := by
      rw [rootPt_mul_coroot I hred hT hα hγ hγα, Units.val_mk0]
      congr 2
      field_simp
      linear_combination b * hdet
    have hadd : rootPt I hred hT hα
        ((b * g.ofConv (SL2.coord k 0 1) + g.ofConv (SL2.coord k 1 1)) /
          g.ofConv (SL2.coord k 1 0)) =
        rootPt I hred hT hα (b * g.ofConv (SL2.coord k 0 1) / g.ofConv (SL2.coord k 1 0)) *
          rootPt I hred hT hα (g.ofConv (SL2.coord k 1 1) / g.ofConv (SL2.coord k 1 0)) := by
      rw [← rootPt_add, add_div]
    rw [hadd, hY]
    generalize steinM I hred hT hα c 1 = m
    calc m⁻¹ * (cocharEval (k := k) γ (Units.mk0 _ hr) *
          (rootPt I hred hT hα (b * g.ofConv (SL2.coord k 0 1) / g.ofConv (SL2.coord k 1 0)) *
          rootPt I hred hT hα (g.ofConv (SL2.coord k 1 1) / g.ofConv (SL2.coord k 1 0))))
        = m⁻¹ * (cocharEval (k := k) γ (Units.mk0 _ hr) *
          rootPt I hred hT hα (b * g.ofConv (SL2.coord k 0 1) / g.ofConv (SL2.coord k 1 0))) *
          rootPt I hred hT hα (g.ofConv (SL2.coord k 1 1) / g.ofConv (SL2.coord k 1 0)) := by
          group
      _ = m⁻¹ * (rootPt I hred hT hα (-b) * cocharEval (k := k) γ (Units.mk0 _ hr)) *
          rootPt I hred hT hα (g.ofConv (SL2.coord k 1 1) / g.ofConv (SL2.coord k 1 0)) := by
          rw [hX]
      _ = _ := by group
  · rw [sl2Pt_eq₁ I hred hT hα hm hms hγ hγα _ (Units.mk0 _ hp) (by rw [e00]; simp),
      sl2Pt_eq₁ I hred hT hα hm hms hγ hγα g (Units.mk0 _ hp) rfl, e10, e01, Units.val_mk0]
    rw [show (b * g.ofConv (SL2.coord k 0 0) + g.ofConv (SL2.coord k 1 0)) /
        g.ofConv (SL2.coord k 0 0) = b + g.ofConv (SL2.coord k 1 0) / g.ofConv (SL2.coord k 0 0) by
      field_simp, steinY_add]
    group

/-- **`φ(diag(t, t⁻¹) g) = α^∨(t) φ(g)`.** -/
theorem sl2Pt_dPt_mul (t : kˣ) (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) :
    sl2Pt I hred hT hα hm hms hγ hγα (SL2.dPt t * g) =
      cocharEval (k := k) γ t * sl2Pt I hred hT hα hm hms hγ hγα g := by
  have ht0 := t.ne_zero
  have e00 : (SL2.dPt t * g).ofConv (SL2.coord k 0 0) = t * g.ofConv (SL2.coord k 0 0) := by
    simp [SL2.convMul_coord]
  have e01 : (SL2.dPt t * g).ofConv (SL2.coord k 0 1) = t * g.ofConv (SL2.coord k 0 1) := by
    simp [SL2.convMul_coord]
  have e10 : (SL2.dPt t * g).ofConv (SL2.coord k 1 0) =
      (t : k)⁻¹ * g.ofConv (SL2.coord k 1 0) := by
    simp [SL2.convMul_coord]
  have e11 : (SL2.dPt t * g).ofConv (SL2.coord k 1 1) =
      (t : k)⁻¹ * g.ofConv (SL2.coord k 1 1) := by
    simp [SL2.convMul_coord]
  by_cases hp : g.ofConv (SL2.coord k 0 0) = 0
  · have hr := coord_one_zero_ne_zero_of_eq_zero g hp
    rw [sl2Pt_eq₂ I hred hT hα hm hms hγ hγα _ (t⁻¹ * Units.mk0 _ hr) (by rw [e10]; simp),
      sl2Pt_eq₂ I hred hT hα hm hms hγ hγα g (Units.mk0 _ hr) rfl, e00, e11, hp]
    simp only [Units.val_mk0, mul_zero, zero_div, neg_zero, steinY_zero, one_mul]
    rw [cocharEval_mul, show (t : k)⁻¹ * g.ofConv (SL2.coord k 1 1) /
        ((t⁻¹ * Units.mk0 _ hr : kˣ) : k) = g.ofConv (SL2.coord k 1 1) / g.ofConv (SL2.coord k 1 0) by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]; field_simp]
    have h := coroot_mul_steinM_inv I hred hT hα hm hms hγ hγα t
    generalize steinM I hred hT hα c 1 = m at h ⊢
    calc m⁻¹ * (cocharEval (k := k) γ t⁻¹ * cocharEval (k := k) γ (Units.mk0 _ hr) *
          rootPt I hred hT hα (g.ofConv (SL2.coord k 1 1) / g.ofConv (SL2.coord k 1 0)))
        = (m⁻¹ * cocharEval (k := k) γ t⁻¹) * cocharEval (k := k) γ (Units.mk0 _ hr) *
          rootPt I hred hT hα (g.ofConv (SL2.coord k 1 1) / g.ofConv (SL2.coord k 1 0)) := by
          group
      _ = _ := by rw [← h]; group
  · rw [sl2Pt_eq₁ I hred hT hα hm hms hγ hγα _ (t * Units.mk0 _ hp) (by rw [e00]; simp),
      sl2Pt_eq₁ I hred hT hα hm hms hγ hγα g (Units.mk0 _ hp) rfl, e10, e01, cocharEval_mul]
    have h := coroot_mul_steinY I hred hT hα hγ hγα (c := c) t
      (g.ofConv (SL2.coord k 1 0) / g.ofConv (SL2.coord k 0 0))
    simp only [Units.val_mk0]
    rw [show (t : k)⁻¹ * g.ofConv (SL2.coord k 1 0) / ((t * Units.mk0 _ hp : kˣ) : k) =
        g.ofConv (SL2.coord k 1 0) / g.ofConv (SL2.coord k 0 0) / (t : k) ^ 2 by
      simp only [Units.val_mul, Units.val_mk0]; field_simp,
      show (t : k) * g.ofConv (SL2.coord k 0 1) / ((t * Units.mk0 _ hp : kˣ) : k) =
        g.ofConv (SL2.coord k 0 1) / g.ofConv (SL2.coord k 0 0) by
      simp only [Units.val_mul, Units.val_mk0]; field_simp]
    simp only [← mul_assoc, h]

/-- **`φ(w g) = m φ(g)`**, `w = [[0, 1], [-1, 0]]`. -/
theorem sl2Pt_wPt_mul (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) :
    sl2Pt I hred hT hα hm hms hγ hγα (SL2.wPt * g) =
      steinM I hred hT hα c 1 * sl2Pt I hred hT hα hm hms hγ hγα g := by
  have e00 : (SL2.wPt * g).ofConv (SL2.coord k 0 0) = g.ofConv (SL2.coord k 1 0) := by
    simp [SL2.convMul_coord]
  have e01 : (SL2.wPt * g).ofConv (SL2.coord k 0 1) = g.ofConv (SL2.coord k 1 1) := by
    simp [SL2.convMul_coord]
  have e10 : (SL2.wPt * g).ofConv (SL2.coord k 1 0) = -g.ofConv (SL2.coord k 0 0) := by
    simp [SL2.convMul_coord]
  have e11 : (SL2.wPt * g).ofConv (SL2.coord k 1 1) = -g.ofConv (SL2.coord k 0 1) := by
    simp [SL2.convMul_coord]
  by_cases hr : g.ofConv (SL2.coord k 1 0) = 0
  · have hp := coord_zero_zero_ne_zero_of_eq_zero g hr
    rw [sl2Pt_eq₂ I hred hT hα hm hms hγ hγα _ (-Units.mk0 _ hp) (by rw [e10]; simp),
      sl2Pt_eq₁ I hred hT hα hm hms hγ hγα g (Units.mk0 _ hp) rfl, e00, e11, hr]
    simp only [Units.val_neg, Units.val_mk0, zero_div, neg_zero, steinY_zero, one_mul, neg_div_neg_eq]
    rw [← neg_one_mul (Units.mk0 _ hp), cocharEval_mul]
    have h := steinM_inv_mul_coroot_neg_one I hred hT hα hm hms hγ hγα
    simp only [mul_assoc]
    rw [← mul_assoc _ (cocharEval (k := k) γ (-1)), h]
  · rw [sl2Pt_eq₁ I hred hT hα hm hms hγ hγα _ (Units.mk0 _ hr) (by rw [e00]; simp),
      sl2Pt_eq₂ I hred hT hα hm hms hγ hγα g (Units.mk0 _ hr) rfl, e10, e01, neg_div]
    group

/-- **`φ(x(a) g) = x_α(a) φ(g)`**, from `w x(a) = y(-a) w`. -/
theorem sl2Pt_xPt_mul (a : k) (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) :
    sl2Pt I hred hT hα hm hms hγ hγα (SL2.xPt a * g) =
      rootPt I hred hT hα a * sl2Pt I hred hT hα hm hms hγ hγα g := by
  have h1 := sl2Pt_wPt_mul I hred hT hα hm hms hγ hγα (SL2.xPt a * g)
  rw [← mul_assoc, SL2.wPt_mul_xPt, mul_assoc, sl2Pt_yPt_mul, sl2Pt_wPt_mul] at h1
  have hc := steinM_mul_rootPt_mul_inv I hred hT hα c hm hms hγ hγα a
  generalize steinM I hred hT hα c 1 = m at h1 hc
  rw [← hc] at h1
  have h2 := congrArg (fun z => m⁻¹ * z) h1
  simp only [inv_mul_cancel_left] at h2
  rw [← h2]
  group

/-- **`φ(h g) = φ(h) φ(g)`.** -/
theorem sl2Pt_mul (h g : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) :
    sl2Pt I hred hT hα hm hms hγ hγα (h * g) =
      sl2Pt I hred hT hα hm hms hγ hγα h * sl2Pt I hred hT hα hm hms hγ hγα g := by
  have cell : ∀ h' : WithConv (SLHopf k (Fin 2) →ₐ[k] k),
      h'.ofConv (SL2.coord k 0 0) ≠ 0 →
      sl2Pt I hred hT hα hm hms hγ hγα (h' * g) =
        sl2Pt I hred hT hα hm hms hγ hγα h' * sl2Pt I hred hT hα hm hms hγ hγα g := by
    intro h' hp
    have e := SL2.eq_yPt_mul_dPt_mul_xPt h' (Units.mk0 _ hp) rfl
    rw [sl2Pt_eq₁ I hred hT hα hm hms hγ hγα h' (Units.mk0 _ hp) rfl]
    conv_lhs => rw [e]
    rw [mul_assoc, mul_assoc, sl2Pt_yPt_mul, sl2Pt_dPt_mul, sl2Pt_xPt_mul]
    group
  by_cases hp : h.ofConv (SL2.coord k 0 0) = 0
  · have hr := coord_one_zero_ne_zero_of_eq_zero h hp
    have hw : (SL2.wPt * h).ofConv (SL2.coord k 0 0) ≠ 0 := by
      simpa [SL2.convMul_coord] using hr
    have e1 := sl2Pt_wPt_mul I hred hT hα hm hms hγ hγα (h * g)
    rw [← mul_assoc, cell _ hw, sl2Pt_wPt_mul, mul_assoc] at e1
    exact (mul_left_cancel e1).symm
  · exact cell h hp

/-- **`φ(1) = 1`.** -/
theorem sl2Pt_one : sl2Pt I hred hT hα hm hms hγ hγα 1 = 1 := by
  have h := sl2Pt_mul I hred hT hα hm hms hγ hγα 1 1
  rw [one_mul] at h
  exact (mul_eq_left.mp h.symm)

/-- **Restriction to `U⁺`:** `φ(x(a)) = x_α(a)`. -/
theorem sl2Pt_xPt (a : k) :
    sl2Pt I hred hT hα hm hms hγ hγα (SL2.xPt a) = rootPt I hred hT hα a := by
  rw [← mul_one (SL2.xPt a), sl2Pt_xPt_mul, sl2Pt_one, mul_one]

/-- **Restriction to `U⁻`:** `φ(y(b)) = y(b) = x_{-α}(c b)`. -/
theorem sl2Pt_yPt (b : k) :
    sl2Pt I hred hT hα hm hms hγ hγα (SL2.yPt b) = steinY I hred hT hα c b := by
  rw [← mul_one (SL2.yPt b), sl2Pt_yPt_mul, sl2Pt_one, mul_one]

/-- **Restriction to the diagonal torus:** `φ(diag(t, t⁻¹)) = α^∨(t)`. -/
theorem sl2Pt_dPt (t : kˣ) :
    sl2Pt I hred hT hα hm hms hγ hγα (SL2.dPt t) = cocharEval (k := k) γ t := by
  rw [← mul_one (SL2.dPt t), sl2Pt_dPt_mul, sl2Pt_one, mul_one]

/-! ### `φ^*` is a bialgebra map -/

/-- **Counit:** `ε_S ∘ φ^* = ε_A` (`φ(1) = 1`). -/
theorem counitAlgHom_comp_sl2Comorph :
    (Bialgebra.counitAlgHom k (SLHopf k (Fin 2))).comp (sl2Comorph I hred hT hα hm hms hγ hγα) =
      Bialgebra.counitAlgHom k A := by
  have h := congrArg WithConv.ofConv (sl2Pt_one I hred hT hα hm hms hγ hγα)
  simp only [sl2Pt, AlgHom.convOne_def, WithConv.ofConv_toConv,
    Subsingleton.elim (Algebra.ofId k k) (AlgHom.id k k), AlgHom.id_comp] at h
  exact h

/-- **Comultiplication:** `(φ^* ⊗ φ^*) ∘ Δ_A = Δ_S ∘ φ^*`, i.e. `φ(gh) = φ(g) φ(h)` for points with
values in `S ⊗ S`; it suffices to check `k`-points, `S ⊗ S` being reduced of finite type. -/
theorem map_comp_comul_sl2Comorph :
    (Algebra.TensorProduct.map (sl2Comorph I hred hT hα hm hms hγ hγα)
        (sl2Comorph I hred hT hα hm hms hγ hγα)).comp (Bialgebra.comulAlgHom k A) =
      (Bialgebra.comulAlgHom k (SLHopf k (Fin 2))).comp (sl2Comorph I hred hT hα hm hms hγ hγα) := by
  have : Algebra.FiniteType k (SLHopf k (Fin 2) ⊗[k] SLHopf k (Fin 2)) :=
    algebraFiniteType_tensorProduct
  have : _root_.IsReduced (SLHopf k (Fin 2) ⊗[k] SLHopf k (Fin 2)) :=
    isReduced_tensorProduct_of_isAlgClosed
  refine congrArg WithConv.ofConv (conv_eq_of_forall_convPost_eq (R := SLHopf k (Fin 2) ⊗[k] SLHopf k (Fin 2))
    (WithConv.toConv ((Algebra.TensorProduct.map (sl2Comorph I hred hT hα hm hms hγ hγα)
        (sl2Comorph I hred hT hα hm hms hγ hγα)).comp (Bialgebra.comulAlgHom k A)))
    (WithConv.toConv ((Bialgebra.comulAlgHom k (SLHopf k (Fin 2))).comp
      (sl2Comorph I hred hT hα hm hms hγ hγα))) fun ε => ?_)
  rw [convPost_apply, convPost_apply]
  have hε : ε = (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map
      (ε.comp Algebra.TensorProduct.includeLeft) (ε.comp Algebra.TensorProduct.includeRight)) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp [← map_mul]
  have hmul := sl2Pt_mul I hred hT hα hm hms hγ hγα
    (WithConv.toConv (ε.comp Algebra.TensorProduct.includeLeft))
    (WithConv.toConv (ε.comp Algebra.TensorProduct.includeRight))
  simp only [sl2Pt, AlgHom.convMul_def, WithConv.ofConv_toConv] at hmul
  rw [hε]
  simp only [AlgHom.comp_assoc] at hmul ⊢
  rw [hmul]
  congr 2
  rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp]
  rfl

/-- **P7: `φ^* : A →ₐc[k] SLHopf k (Fin 2)`**, the comorphism of `φ_α : SL₂ → G`, as a bialgebra
map. -/
noncomputable def sl2BialgHom : A →ₐc[k] SLHopf k (Fin 2) :=
  BialgHom.ofAlgHom (sl2Comorph I hred hT hα hm hms hγ hγα)
    (counitAlgHom_comp_sl2Comorph I hred hT hα hm hms hγ hγα)
    (map_comp_comul_sl2Comorph I hred hT hα hm hms hγ hγα)

@[simp]
lemma sl2BialgHom_apply (a : A) :
    sl2BialgHom I hred hT hα hm hms hγ hγα a = sl2Comorph I hred hT hα hm hms hγ hγα a := rfl

lemma sl2BialgHom_toAlgHom :
    (sl2BialgHom I hred hT hα hm hms hγ hγα : A →ₐ[k] SLHopf k (Fin 2)) =
      sl2Comorph I hred hT hα hm hms hγ hγα := rfl

end Points

end GroupScheme

end AlgebraicGeometry
