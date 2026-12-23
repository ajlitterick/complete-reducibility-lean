/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Weyl.WeylLength
import AlgGroups.RootData.InvariantForm

/-!
# The Weyl-invariant form on `Y(T) ⊗ ℚ`

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`. We realise
`Y(T) ⊗ ℚ` as `X(T) →+ ℚ` (`cocharToRat : Y(T) → (X(T) →+ ℚ)`) and polarise `weylNormSq`:

* `weylInvariantForm hT u v = 2 Σ_{w ∈ W} Σ_{x ∈ S} u(w • x) v(w • x)` (`S = charGens hT`),
  a symmetric (`weylInvariantForm_isSymm`) positive definite (`weylInvariantForm_self_pos`)
  `ℚ`-bilinear form with `weylInvariantForm (ι y) (ι y) = weylNormSq y`
  (`weylInvariantForm_cocharToRat_self`);
* `W`-invariance (`weylInvariantForm_comp_smul`) and invariance under the coreflections of the root
  datum (`weylInvariantForm_reflection`, `weylInvariantForm_coreflection` for `reductiveRootDatum`);
* `weylLength_eq_weylInvariantForm`: `‖γ‖ = √(B (ι y) (ι y))` for `γ` through `T` with class `y`;
* the bridge to `RootData/InvariantForm`: `weylInvariantForm_coroot_eq_zero` (orthogonality) and
  `weylInvariantForm_coroot_right` (`B(v, α^∨) = (B(α^∨,α^∨)/2) ⟨α, v⟩`).

For a family of roots `α_i` (`i : Fin n`) of `reductiveRootDatum I hred hT` with Cartan matrix
`K i j = ⟨α_i, α_j^∨⟩` (the convention of `RootData/InvariantForm`), write `c_i = ι α_i^∨`,
`B = weylInvariantForm hT` and `s_i = 2 / B(c_i, c_i)` (`weylSymmetriser`). Then

* `isCartanSymmetriser_weylSymmetriser`: `s` is a positive symmetriser of `K`;
* `weylInvariantForm_fundamentalCoweight_eq_coweightGram`: for `ω_i` in the `ℚ`-span of the `c_j`
  with `⟨α_j, ω_i⟩ = δ_ij`, `B(ω_i, ω_j) = coweightGram K s i j`;
* `weylInvariantForm_sum_smul_eq_gramNormSq`: for `τ = Σ Δ_i ω_i`,
  `B(τ, τ) = gramNormSq (coweightGram K s) Δ`;
* `eq_sum_evalRat_smul_fundamentalCoweight`: every `y` in the span of the `c_j` is
  `Σ_i ⟨α_i, y⟩ ω_i`;
* `exists_fundamentalCoweights`: such `ω` exist when `K` is invertible over `ℚ`.

The Gram-matrix statements go through the abstract version in `RootData/InvariantForm` for a
symmetric bilinear form `B`, functionals `f_i` and vectors `c_i` with `f_i c_i = 2` and
`B(v, c_i) = (B(c_i,c_i)/2) f_i v`.  The length is the one used in Kempf's theorem (Kempf,
Ann. of Math. 108 (1978)).
-/

open Matrix

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section WeylForm

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- The embedding `Y(T) → Y(T) ⊗ ℚ = Hom(X(T), ℚ)`. -/
def cocharToRat (y : CocharLattice k I) : CharLattice k I →+ ℚ :=
  (Int.castAddHom ℚ).comp y

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
@[simp] lemma cocharToRat_apply (y : CocharLattice k I) (x : CharLattice k I) :
    cocharToRat y x = (y x : ℚ) := rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
@[simp] lemma cocharToRat_sub (y z : CocharLattice k I) :
    cocharToRat (y - z) = cocharToRat y - cocharToRat z := by
  ext x; simp

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
@[simp] lemma cocharToRat_zsmul (n : ℤ) (y : CocharLattice k I) :
    cocharToRat (n • y) = (n : ℚ) • cocharToRat y := by
  ext x; simp

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
lemma cocharToRat_injective : Function.Injective (cocharToRat (k := k) (I := I)) := by
  intro y z h
  refine AddMonoidHom.ext fun x => ?_
  have := DFunLike.congr_fun h x
  simp only [cocharToRat_apply] at this
  exact_mod_cast this

/-- **The polarised Weyl-invariant form** on `Y(T) ⊗ ℚ = Hom(X(T), ℚ)`:
`B(u, v) = 2 Σ_{w ∈ W} Σ_{x ∈ S} u(w • x) v(w • x)`. -/
noncomputable def weylInvariantForm (hT : IsMaxTorusIdeal k A I) :
    LinearMap.BilinForm ℚ (CharLattice k I →+ ℚ) :=
  letI := finite_weylGroup I hT.isTorus
  letI := Fintype.ofFinite (WeylGroup k I)
  LinearMap.mk₂ ℚ
    (fun u v => 2 * ∑ w : WeylGroup k I, ∑ x ∈ charGens hT, u (w • x) * v (w • x))
    (fun u₁ u₂ v => by
      simp only [AddMonoidHom.add_apply, add_mul, Finset.sum_add_distrib, mul_add])
    (fun c u v => by
      simp only [AddMonoidHom.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun u v₁ v₂ => by
      simp only [AddMonoidHom.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v => by
      simp only [AddMonoidHom.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

lemma weylInvariantForm_apply (hT : IsMaxTorusIdeal k A I) (u v : CharLattice k I →+ ℚ) :
    letI := finite_weylGroup I hT.isTorus
    letI := Fintype.ofFinite (WeylGroup k I)
    weylInvariantForm hT u v = 2 * ∑ w : WeylGroup k I, ∑ x ∈ charGens hT, u (w • x) * v (w • x) := rfl

lemma weylInvariantForm_isSymm (hT : IsMaxTorusIdeal k A I) : (weylInvariantForm hT).IsSymm := by
  refine ⟨fun u v => ?_⟩
  simp only [weylInvariantForm_apply, mul_comm (u _)]

/-- `weylInvariantForm` restricts to `weylNormSq` on `Y(T)`. -/
lemma weylInvariantForm_cocharToRat_self (hT : IsMaxTorusIdeal k A I) (y : CocharLattice k I) :
    weylInvariantForm hT (cocharToRat y) (cocharToRat y) = (weylNormSq hT y : ℚ) := by
  let _ := finite_weylGroup I hT.isTorus
  let _ := Fintype.ofFinite (WeylGroup k I)
  rw [weylInvariantForm_apply]
  unfold weylNormSq sqForm
  push_cast
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (WeylGroup k I)) _ _ fun w => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [weylGroup_smul_cocharLattice_apply, sq]

lemma weylInvariantForm_self_pos (hT : IsMaxTorusIdeal k A I) {u : CharLattice k I →+ ℚ} (hu : u ≠ 0) :
    0 < weylInvariantForm hT u u := by
  let _ := finite_weylGroup I hT.isTorus
  let _ := Fintype.ofFinite (WeylGroup k I)
  have hx : ∃ x ∈ charGens hT, u x ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    have hl : u.toIntLinearMap = 0 :=
      LinearMap.ext_on (span_charGens hT) fun x hx => by simpa using h x hx
    exact AddMonoidHom.ext fun x => by simpa using LinearMap.congr_fun hl x
  obtain ⟨x₀, hx₀, hux₀⟩ := hx
  rw [weylInvariantForm_apply]
  have hnn : ∀ w : WeylGroup k I, 0 ≤ ∑ x ∈ charGens hT, u (w • x) * u (w • x) :=
    fun w => Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have h1 : 0 < ∑ x ∈ charGens hT, u ((1 : WeylGroup k I) • x) * u ((1 : WeylGroup k I) • x) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun x => u ((1 : WeylGroup k I) • x) * u ((1 : WeylGroup k I) • x))
      (fun x _ => mul_self_nonneg _) hx₀)
    simp only [one_smul]
    exact mul_self_pos.mpr hux₀
  have h2 := Finset.single_le_sum (f := fun w : WeylGroup k I =>
    ∑ x ∈ charGens hT, u (w • x) * u (w • x)) (fun w _ => hnn w) (Finset.mem_univ 1)
  have : 0 < ∑ w : WeylGroup k I, ∑ x ∈ charGens hT, u (w • x) * u (w • x) :=
    lt_of_lt_of_le h1 h2
  linarith

lemma weylInvariantForm_pos_of_ne_zero (hT : IsMaxTorusIdeal k A I) :
    ∀ u : CharLattice k I →+ ℚ, u ≠ 0 → 0 < weylInvariantForm hT u u :=
  fun _ hu => weylInvariantForm_self_pos hT hu

/-- **`W`-invariance** of `weylInvariantForm`: precomposing both arguments with `x ↦ g • x`. -/
lemma weylInvariantForm_comp_smul (hT : IsMaxTorusIdeal k A I) (g : WeylGroup k I)
    (u v : CharLattice k I →+ ℚ) :
    weylInvariantForm hT (u.comp (DistribSMul.toAddMonoidHom (CharLattice k I) g))
      (v.comp (DistribSMul.toAddMonoidHom (CharLattice k I) g)) = weylInvariantForm hT u v := by
  let _ := finite_weylGroup I hT.isTorus
  let _ := Fintype.ofFinite (WeylGroup k I)
  rw [weylInvariantForm_apply, weylInvariantForm_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun w => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_smul]

/-- The `W`-invariance in terms of the action on `Y(T)`. -/
lemma weylInvariantForm_cocharToRat_smul (hT : IsMaxTorusIdeal k A I) (g : WeylGroup k I)
    (y z : CocharLattice k I) :
    weylInvariantForm hT (cocharToRat (g • y)) (cocharToRat (g • z)) =
      weylInvariantForm hT (cocharToRat y) (cocharToRat z) := by
  have e : ∀ y : CocharLattice k I, cocharToRat (g • y) =
      (cocharToRat y).comp (DistribSMul.toAddMonoidHom (CharLattice k I) g⁻¹) := fun y =>
    AddMonoidHom.ext fun x => by simp [weylGroup_smul_cocharLattice_apply]
  rw [e, e, weylInvariantForm_comp_smul]

variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- The coreflection `s_α^∨ u = u - ⟨α, u⟩ α^∨` on `Y(T) ⊗ ℚ` is precomposition with the
Weyl group element `s_α`. -/
lemma coreflectionRat_eq_comp {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (u : CharLattice k I →+ ℚ) :
    u - u α • cocharToRat ((weylRootDatum I hred hT).coroot α) =
      u.comp (DistribSMul.toAddMonoidHom (CharLattice k I) ((weylRootDatum I hred hT).s α)) := by
  refine AddMonoidHom.ext fun x => ?_
  rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, cocharToRat_apply, smul_eq_mul,
    AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply,
    (weylRootDatum I hred hT).s_smul hα x, map_sub, map_zsmul, zsmul_eq_mul]
  ring

/-- **Invariance under the coreflections** `s_α^∨` (`α ∈ Φ`). -/
lemma weylInvariantForm_reflection {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (u v : CharLattice k I →+ ℚ) :
    weylInvariantForm hT (u - u α • cocharToRat ((weylRootDatum I hred hT).coroot α))
      (v - v α • cocharToRat ((weylRootDatum I hred hT).coroot α)) = weylInvariantForm hT u v := by
  rw [coreflectionRat_eq_comp hred hT hα, coreflectionRat_eq_comp hred hT hα, weylInvariantForm_comp_smul]

/-- The same for the Mathlib root datum `reductiveRootDatum`: its coreflections preserve `weylInvariantForm`. -/
lemma weylInvariantForm_coreflection (α : rootSet I hT.isTorus) (y z : CocharLattice k I) :
    weylInvariantForm hT (cocharToRat ((reductiveRootDatum I hred hT).coreflection α y))
      (cocharToRat ((reductiveRootDatum I hred hT).coreflection α z)) =
      weylInvariantForm hT (cocharToRat y) (cocharToRat z) := by
  have e : ∀ y : CocharLattice k I,
      cocharToRat ((reductiveRootDatum I hred hT).coreflection α y) =
        cocharToRat y - cocharToRat y α.1 • cocharToRat ((weylRootDatum I hred hT).coroot α.1) :=
    fun y => by
      refine AddMonoidHom.ext fun x => ?_
      simp only [RootPairing.coreflection_apply, cocharToRat_apply, AddMonoidHom.sub_apply,
        AddMonoidHom.smul_apply, smul_eq_mul]
      change (((y - y α.1 • (weylRootDatum I hred hT).coroot α.1) x : ℤ) : ℚ) = _
      rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul]
      push_cast
      ring
  rw [e, e, weylInvariantForm_reflection hred hT α.2]

/-- The evaluation functional `u ↦ ⟨α, u⟩` on `Y(T) ⊗ ℚ`. -/
def evalRat (α : CharLattice k I) : (CharLattice k I →+ ℚ) →ₗ[ℚ] ℚ where
  toFun u := u α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
@[simp] lemma evalRat_apply (α : CharLattice k I) (u : CharLattice k I →+ ℚ) : evalRat α u = u α :=
  rfl

/-- **Bridge to `bilinForm_eq_zero_of_reflection_invariant`**: `u` killed by the root `α` is `weylInvariantForm`-orthogonal to
the coroot `α^∨`. -/
lemma weylInvariantForm_coroot_eq_zero {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {u : CharLattice k I →+ ℚ} (hu : u α = 0) :
    weylInvariantForm hT u (cocharToRat ((weylRootDatum I hred hT).coroot α)) = 0 :=
  bilinForm_eq_zero_of_reflection_invariant (weylInvariantForm hT) (evalRat α)
    (cocharToRat ((weylRootDatum I hred hT).coroot α))
    (by simp [(weylRootDatum I hred hT).coroot_self hα])
    (fun x y => weylInvariantForm_reflection hred hT hα x y) hu

/-- **SC5**: `B(v, α^∨) = (B(α^∨, α^∨) / 2) ⟨α, v⟩`. -/
lemma weylInvariantForm_coroot_right {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (v : CharLattice k I →+ ℚ) :
    weylInvariantForm hT v (cocharToRat ((weylRootDatum I hred hT).coroot α)) =
      weylInvariantForm hT (cocharToRat ((weylRootDatum I hred hT).coroot α))
        (cocharToRat ((weylRootDatum I hred hT).coroot α)) / 2 * v α := by
  set c := cocharToRat ((weylRootDatum I hred hT).coroot α)
  have hc : c α = 2 := by simp [c, (weylRootDatum I hred hT).coroot_self hα]
  have hx : (v - (v α / 2) • c) α = 0 := by
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul, hc]; ring
  have h := weylInvariantForm_coroot_eq_zero hred hT hα hx
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
  linear_combination h

/-- **for `γ` through `T` with class `y ∈ Y(T)`, `‖γ‖ = √(weylInvariantForm (ι y) (ι y))`. -/
lemma weylLength_eq_weylInvariantForm (γ : Cocharacter k (Spec[k] A))
    (hγ : CocharFactorsThrough I γ) :
    weylLength hT γ =
      Real.sqrt ((weylInvariantForm hT (cocharToRat (cocharLatticeOf I γ hγ))
        (cocharToRat (cocharLatticeOf I γ hγ)) : ℚ) : ℝ) := by
  rw [weylLength_eq_of_cocharEval hT γ γ hγ 1 fun t => by group, weylInvariantForm_cocharToRat_self]
  push_cast
  rfl

lemma weylLength_sq_eq_weylInvariantForm (γ : Cocharacter k (Spec[k] A))
    (hγ : CocharFactorsThrough I γ) :
    weylLength hT γ ^ 2 =
      ((weylInvariantForm hT (cocharToRat (cocharLatticeOf I γ hγ))
        (cocharToRat (cocharLatticeOf I γ hγ)) : ℚ) : ℝ) := by
  rw [weylLength_sq, weylInvariantForm_cocharToRat_self]
  push_cast
  rfl

end WeylForm


section Group

open SimpleDynkinType

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
variable {n : ℕ} (α : Fin n → rootSet I hT.isTorus) (K : Matrix (Fin n) (Fin n) ℤ)

/-- `ι α_i^∨ ∈ Y(T) ⊗ ℚ`. -/
noncomputable abbrev corootToRat (i : Fin n) : CharLattice k I →+ ℚ :=
  cocharToRat ((reductiveRootDatum I hred hT).coroot (α i))

/-- The symmetriser `s_i = 2 / B(α_i^∨, α_i^∨)`. -/
noncomputable def weylSymmetriser (i : Fin n) : ℚ :=
  2 / weylInvariantForm hT (corootToRat hred hT α i) (corootToRat hred hT α i)

private lemma corootToRat_eq (i : Fin n) :
    corootToRat hred hT α i = cocharToRat ((weylRootDatum I hred hT).coroot (α i).1) := rfl

private lemma hasCoroot_apply_eq_two (i : Fin n) : evalRat (α i).1 (corootToRat hred hT α i) = 2 := by
  rw [corootToRat_eq]
  simp [(weylRootDatum I hred hT).coroot_self (α i).2]

private lemma hB (i : Fin n) (v : CharLattice k I →+ ℚ) :
    weylInvariantForm hT v (corootToRat hred hT α i) =
      weylInvariantForm hT (corootToRat hred hT α i) (corootToRat hred hT α i) / 2 * evalRat (α i).1 v := by
  rw [corootToRat_eq]
  exact weylInvariantForm_coroot_right hred hT (α i).2 v

private lemma hK (hK : ∀ i j, (reductiveRootDatum I hred hT).pairing (α i) (α j) = K i j)
    (i j : Fin n) : (K i j : ℚ) = evalRat (α i).1 (corootToRat hred hT α j) := by
  rw [← hK]
  rfl

private lemma hpos : ∀ v : CharLattice k I →+ ℚ, v ≠ 0 → 0 < weylInvariantForm hT v v :=
  weylInvariantForm_pos_of_ne_zero hT

/-- `s_i = 2 / B(α_i^∨, α_i^∨)` is a positive symmetriser of `K`. -/
theorem isCartanSymmetriser_weylSymmetriser
    (hK' : ∀ i j, (reductiveRootDatum I hred hT).pairing (α i) (α j) = K i j) :
    IsCartanSymmetriser K (weylSymmetriser hred hT α) :=
  isCartanSymmetriser_of_bilinForm (weylInvariantForm hT) (fun i => evalRat (α i).1) (corootToRat hred hT α)
    (fun u v => (weylInvariantForm_isSymm hT).eq u v) (hpos hT) (hasCoroot_apply_eq_two hred hT α) (hB hred hT α) K
    (hK hred hT α K hK')

/-- every `y` in the `ℚ`-span of the coroots is `Σ_i ⟨α_i, y⟩ ω_i`. -/
theorem eq_sum_evalRat_smul_fundamentalCoweight (ω : Fin n → CharLattice k I →+ ℚ)
    (hωs : ∀ i, ω i ∈ Submodule.span ℚ (Set.range (corootToRat hred hT α)))
    (hω : ∀ i j, ω i (α j).1 = if j = i then 1 else 0)
    {y : CharLattice k I →+ ℚ} (hy : y ∈ Submodule.span ℚ (Set.range (corootToRat hred hT α))) :
    y = ∑ i, y (α i).1 • ω i :=
  eq_sum_apply_smul_of_posDef (weylInvariantForm hT) (fun i => evalRat (α i).1) (corootToRat hred hT α)
    (hpos hT) (hB hred hT α) ω hωs hω hy

/-- `B(ω_i, ω_j) = coweightGram K s i j`. -/
theorem weylInvariantForm_fundamentalCoweight_eq_coweightGram
    (hK' : ∀ i j, (reductiveRootDatum I hred hT).pairing (α i) (α j) = K i j)
    (ω : Fin n → CharLattice k I →+ ℚ)
    (hωs : ∀ i, ω i ∈ Submodule.span ℚ (Set.range (corootToRat hred hT α)))
    (hω : ∀ i j, ω i (α j).1 = if j = i then 1 else 0) (i j : Fin n) :
    weylInvariantForm hT (ω i) (ω j) = coweightGram K (weylSymmetriser hred hT α) i j :=
  coweight_inner_eq_coweightGram (weylInvariantForm hT) (fun i => evalRat (α i).1) (corootToRat hred hT α)
    (hpos hT) (hasCoroot_apply_eq_two hred hT α) (hB hred hT α) K (hK hred hT α K hK') ω hωs hω i j

/-- for `τ = Σ Δ_i ω_i`, `B(τ, τ) = gramNormSq (coweightGram K s) Δ`. -/
theorem weylInvariantForm_sum_smul_eq_gramNormSq
    (hK' : ∀ i j, (reductiveRootDatum I hred hT).pairing (α i) (α j) = K i j)
    (ω : Fin n → CharLattice k I →+ ℚ)
    (hωs : ∀ i, ω i ∈ Submodule.span ℚ (Set.range (corootToRat hred hT α)))
    (hω : ∀ i j, ω i (α j).1 = if j = i then 1 else 0) (Δ : Fin n → ℚ) :
    weylInvariantForm hT (∑ i, Δ i • ω i) (∑ i, Δ i • ω i) =
      gramNormSq (coweightGram K (weylSymmetriser hred hT α)) Δ :=
  bilin_sum_smul_eq_gramNormSq (weylInvariantForm hT) (fun i => evalRat (α i).1) (corootToRat hred hT α)
    (hpos hT) (hasCoroot_apply_eq_two hred hT α) (hB hred hT α) K (hK hred hT α K hK') ω hωs hω Δ

/-- Existence of the fundamental coweights `ω_i` in the span of the coroots when `K` is
invertible over `ℚ`: `ω_i = Σ_j (K⁻¹)_{j i} α_j^∨`. -/
theorem exists_fundamentalCoweights
    (hK' : ∀ i j, (reductiveRootDatum I hred hT).pairing (α i) (α j) = K i j)
    (hdet : IsUnit (K.map (Int.cast : ℤ → ℚ)).det) :
    ∃ ω : Fin n → CharLattice k I →+ ℚ,
      (∀ i, ω i ∈ Submodule.span ℚ (Set.range (corootToRat hred hT α))) ∧
      ∀ i j, ω i (α j).1 = if j = i then 1 else 0 :=
  exists_fundamentalCoweights_of_det_ne_zero (fun i => evalRat (α i).1) (corootToRat hred hT α) K
    (hK hred hT α K hK') hdet

end Group

end GroupScheme
end AlgebraicGeometry
