/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DatumPrimes
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Flat.Localization

/-!
# Roots as vectors of coefficients

`P` a reduced root datum with character lattice `X`, cocharacter lattice `X →+ ℤ` and base `b`, whose simple roots are numbered by `e : Fin n ≃ b.support`,
`K i j = ⟨α_i, α_j^∨⟩` the Cartan matrix and `s` a symmetriser. A root `α` is identified with the vector `rootVec b e α` of its coefficients in `Fin n → ℚ`.

* `gramForm K s`: the invariant form, with matrix `K i j * s j`; `vecRefl`: the reflections.
* `coroot_mul_gramForm`: `⟨γ, α^∨⟩ (α, α) = 2 (γ, α)`, and `(α, α) > 0`.
* `rootVec_reflectionPerm`: the reflections of `P` are the reflections of the form.
* `rootVec_mem_of_closed`: a set of vectors which contains the unit vectors, is symmetric and closed under the simple reflections contains all roots.
* `exists_smul_mem_span_iff`, `finrank_span_root_eq`: spans of roots over `ℤ` in `X` and over `ℚ` in `Fin n → ℚ`.
* `mem_span_rootVec_of_coroot`: an element of the span of the coroots of `E`, as an element of the span of `E`.
-/

open RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

section Form

variable {n : ℕ} (K : Fin n → Fin n → ℤ) (s : Fin n → ℤ)

/-- The bilinear form with matrix `K i j * s j`. -/
def gramForm : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) →ₗ[ℚ] ℚ :=
  Matrix.toLinearMap₂' ℚ (Matrix.of fun i j => (K i j : ℚ) * s j)

lemma gramForm_apply (x y : Fin n → ℚ) : gramForm K s x y = ∑ i, ∑ j, x i * (K i j * s j) * y j := by
  rw [gramForm, Matrix.toLinearMap₂'_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply, smul_eq_mul]; ring

variable {K s}

lemma gramForm_comm (hs : ∀ i j, K i j * s j = K j i * s i) (x y : Fin n → ℚ) : gramForm K s x y = gramForm K s y x := by
  rw [gramForm_apply, gramForm_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : (K j i * s i : ℚ) = K i j * s j := by exact_mod_cast (hs i j).symm
  rw [this]; ring

lemma gramForm_single (x : Fin n → ℚ) (j : Fin n) : gramForm K s x (Pi.single j 1) = (∑ i, x i * K i j) * s j := by
  rw [gramForm_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp; ring

variable (K s)

/-- The reflection in the vector `γ`. -/
def vecRefl (γ : Fin n → ℚ) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  LinearMap.id - ((2 / gramForm K s γ γ) • (gramForm K s).flip γ).smulRight γ

variable {K s}

lemma vecRefl_apply (γ x : Fin n → ℚ) : vecRefl K s γ x = x - (2 * gramForm K s x γ / gramForm K s γ γ) • γ := by
  simp only [vecRefl, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
  congr 2; ring

lemma gramForm_vecRefl (hs : ∀ i j, K i j * s j = K j i * s i) {γ : Fin n → ℚ} (hγ : gramForm K s γ γ ≠ 0) (x y : Fin n → ℚ) :
    gramForm K s (vecRefl K s γ x) (vecRefl K s γ y) = gramForm K s x y := by
  simp only [vecRefl_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [gramForm_comm hs γ y]
  field_simp; ring

lemma vecRefl_vecRefl {γ : Fin n → ℚ} (hγ : gramForm K s γ γ ≠ 0) (x : Fin n → ℚ) : vecRefl K s γ (vecRefl K s γ x) = x := by
  have h : vecRefl K s γ γ = -γ := by
    rw [vecRefl_apply, mul_div_assoc, div_self hγ]; module
  rw [vecRefl_apply γ x, map_sub, map_smul, h, vecRefl_apply]
  module

lemma vecRefl_single (hd : ∀ i, K i i = 2) {j : Fin n} (hsj : s j ≠ 0) (x : Fin n → ℚ) :
    vecRefl K s (Pi.single j 1) x = x - (∑ i, x i * K i j) • Pi.single j 1 := by
  have h : gramForm K s (Pi.single j 1) (Pi.single j 1) = 2 * s j := by
    rw [gramForm_single, Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]; simp [hd]
  rw [vecRefl_apply, h, gramForm_single]
  have : (s j : ℚ) ≠ 0 := by exact_mod_cast hsj
  congr 2; field_simp

end Form

section Coordinates

set_option linter.unusedSectionVars false

variable {ι X : Type*} [AddCommGroup X] [Finite ι] {P : RootDatum ι X (X →+ ℤ)} (b : P.Base) {n : ℕ} (e : Fin n ≃ b.support)

/-- The vector of coefficients of a root. -/
noncomputable def rootVec (α : ι) : Fin n → ℚ := fun i => (rootCoeff b α (e i) : ℚ)

lemma root_eq_sum_fin (α : ι) : P.root α = ∑ i, rootCoeff b α (e i) • P.root (e i) := by
  rw [root_eq_sum_rootCoeff b α]
  exact (e.sum_comp fun j => rootCoeff b α j • P.root (j : ι)).symm

/-- The integral linear map which sends the unit vectors to the simple roots. -/
noncomputable def ofCoeff : (Fin n → ℤ) →ₗ[ℤ] X := Fintype.linearCombination ℤ fun i => P.root (e i)

lemma ofCoeff_apply (x : Fin n → ℤ) : ofCoeff b e x = ∑ i, x i • P.root (e i) := Fintype.linearCombination_apply _ _ _

lemma ofCoeff_injective : Function.Injective (ofCoeff b e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rw [ofCoeff_apply] at hx
  have h : LinearIndependent ℤ fun i => P.root (e i) := by
    have h1 : LinearIndependent ℤ fun j : b.support => P.root (j : ι) := b.linearIndepOn_root
    exact h1.comp e e.injective
  funext i
  exact Fintype.linearIndependent_iff.1 h x hx i

lemma ofCoeff_rootCoeff (α : ι) : ofCoeff b e (fun i => rootCoeff b α (e i)) = P.root α := by
  rw [ofCoeff_apply, ← root_eq_sum_fin]

lemma rootVec_injective : Function.Injective (rootVec b e) := by
  intro α γ h
  apply P.root.injective
  rw [root_eq_sum_fin b e α, root_eq_sum_fin b e γ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : rootCoeff b α (e i) = rootCoeff b γ (e i) := Int.cast_injective (α := ℚ) (congrFun h i)
  rw [this]

lemma rootVec_eq_of_root {α : ι} {x : Fin n → ℤ} (h : P.root α = ∑ i, x i • P.root (e i)) : rootVec b e α = fun i => (x i : ℚ) := by
  have : (fun i => rootCoeff b α (e i)) = x := ofCoeff_injective b e (by rw [ofCoeff_rootCoeff, h, ofCoeff_apply])
  funext i
  exact congrArg (Int.cast (R := ℚ)) (congrFun this i)

/-- An integral combination of roots is a root if and only if its vector is the vector of a root. -/
lemma ofCoeff_mem_range_iff (x : Fin n → ℤ) : ofCoeff b e x ∈ Set.range P.root ↔ (fun i => (x i : ℚ)) ∈ Set.range (rootVec b e) := by
  constructor
  · rintro ⟨α, h⟩
    exact ⟨α, rootVec_eq_of_root b e (h.trans (ofCoeff_apply b e x))⟩
  · rintro ⟨α, h⟩
    refine ⟨α, ?_⟩
    rw [← ofCoeff_rootCoeff b e α]
    congr 1; funext i
    exact Int.cast_injective (α := ℚ) (congrFun h i)

lemma rootVec_simple (i : Fin n) : rootVec b e (e i) = Pi.single i 1 := by
  classical
  rw [rootVec_eq_of_root b e (x := Pi.single i 1)]
  · funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  · rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp

variable (hP : ∀ (x : X) (y : X →+ ℤ), P.toLinearMap x y = y x) {K : Fin n → Fin n → ℤ} {s : Fin n → ℤ}
  (hK : ∀ i j, P.coroot (e j) (P.root (e i)) = K i j) (hspos : ∀ i, 0 < s i) (hs : ∀ i j, K i j * s j = K j i * s i)

include hP in
lemma pairing_eq_coroot_apply (α γ : ι) : P.pairing α γ = P.coroot γ (P.root α) := by
  rw [← P.root_coroot_eq_pairing]; exact hP _ _

include hP in
lemma root_reflectionPerm_eq (α γ : ι) : P.root (P.reflectionPerm γ α) = P.root α - P.coroot γ (P.root α) • P.root γ := by
  rw [P.root_reflectionPerm, P.reflection_apply, show P.coroot' γ (P.root α) = P.coroot γ (P.root α) from hP _ _]

include hP in
lemma rootVec_reflectionPerm_aux (α γ : ι) :
    rootVec b e (P.reflectionPerm γ α) = rootVec b e α - (P.coroot γ (P.root α) : ℚ) • rootVec b e γ := by
  rw [rootVec_eq_of_root b e (x := fun i => rootCoeff b α (e i) - P.coroot γ (P.root α) * rootCoeff b γ (e i))]
  · funext i; simp [rootVec]
  · rw [root_reflectionPerm_eq hP]
    conv_lhs => rw [root_eq_sum_fin b e α, root_eq_sum_fin b e γ, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← root_eq_sum_fin b e α, sub_smul, mul_smul]

include hK in
lemma cast_coroot_simple_apply (α : ι) (j : Fin n) : (P.coroot (e j) (P.root α) : ℚ) = ∑ i, rootVec b e α i * K i j := by
  conv_lhs => rw [root_eq_sum_fin b e α, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hK]; simp [rootVec]

include hP hK in
lemma cartan_diag (i : Fin n) : K i i = 2 := by
  rw [← hK, ← hP]
  exact P.root_coroot_two (e i)

include hP hK hspos in
lemma vecRefl_simple (α : ι) (j : Fin n) : vecRefl K s (Pi.single j 1) (rootVec b e α) = rootVec b e (P.reflectionPerm (e j) α) := by
  rw [vecRefl_single (cartan_diag b e hP hK) (hspos j).ne', rootVec_reflectionPerm_aux b e hP, cast_coroot_simple_apply b e hK, rootVec_simple]

include hP hK hspos hs in
/-- The coroots in terms of the invariant form. -/
theorem coroot_mul_gramForm [P.IsReduced] (α : ι) : 0 < gramForm K s (rootVec b e α) (rootVec b e α) ∧
    ∀ γ, (P.coroot α (P.root γ) : ℚ) * gramForm K s (rootVec b e α) (rootVec b e α) = 2 * gramForm K s (rootVec b e γ) (rootVec b e α) := by
  have hd := cartan_diag b e hP hK
  have hself : ∀ j : Fin n, gramForm K s (Pi.single j 1) (Pi.single j 1) = 2 * s j := fun j => by
    rw [gramForm_single, Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]; simp [hd]
  have hpos : ∀ j : Fin n, (0 : ℚ) < 2 * s j := fun j => by have := hspos j; positivity
  refine b.induction_reflect α (p := fun α => 0 < gramForm K s (rootVec b e α) (rootVec b e α) ∧
    ∀ γ, (P.coroot α (P.root γ) : ℚ) * gramForm K s (rootVec b e α) (rootVec b e α) = 2 * gramForm K s (rootVec b e γ) (rootVec b e α)) ?_ ?_ ?_
  · rintro α ⟨h1, h2⟩
    have hv : rootVec b e (P.reflectionPerm α α) = -rootVec b e α := by
      rw [rootVec_reflectionPerm_aux b e hP, ← hP, show P.toLinearMap (P.root α) (P.coroot α) = 2 from P.root_coroot_two α]
      push_cast; module
    have hc : P.coroot (P.reflectionPerm α α) = -P.coroot α := by rw [P.coroot_reflectionPerm, P.coreflection_apply_self]
    simp only [hv, hc, map_neg, LinearMap.neg_apply, neg_neg, AddMonoidHom.neg_apply]
    refine ⟨h1, fun γ => ?_⟩
    rw [Int.cast_neg, neg_mul, h2 γ]; ring
  · intro α hα
    obtain ⟨j, hj⟩ := e.surjective ⟨α, hα⟩
    have hj' : α = e j := by rw [hj]
    subst hj'
    rw [rootVec_simple, hself]
    refine ⟨hpos j, fun γ => ?_⟩
    rw [gramForm_single, cast_coroot_simple_apply b e hK]; ring
  · rintro α β ⟨h1, h2⟩ hβ
    obtain ⟨j, hj⟩ := e.surjective ⟨β, hβ⟩
    have hj' : β = e j := by rw [hj]
    subst hj'
    have hne : gramForm K s (Pi.single j 1) (Pi.single j 1) ≠ 0 := by rw [hself]; exact (hpos j).ne'
    have h3 : gramForm K s (rootVec b e (P.reflectionPerm (e j) α)) (rootVec b e (P.reflectionPerm (e j) α)) =
        gramForm K s (rootVec b e α) (rootVec b e α) := by
      rw [← vecRefl_simple b e hP hK hspos, gramForm_vecRefl hs hne]
    rw [h3]
    refine ⟨h1, fun γ => ?_⟩
    have h4 : P.coroot (P.reflectionPerm (e j) α) (P.root γ) = P.coroot α (P.root (P.reflectionPerm (e j) γ)) := by
      rw [← pairing_eq_coroot_apply hP, ← pairing_eq_coroot_apply hP, P.pairing_reflectionPerm]
    rw [h4, h2, ← vecRefl_simple b e hP hK hspos, ← vecRefl_simple b e hP hK hspos]
    conv_rhs => rw [← gramForm_vecRefl hs hne, vecRefl_vecRefl hne]

include hP hK hspos hs in
/-- The reflections of the root datum are the reflections of the form. -/
theorem rootVec_reflectionPerm [P.IsReduced] (α γ : ι) : rootVec b e (P.reflectionPerm γ α) = vecRefl K s (rootVec b e γ) (rootVec b e α) := by
  obtain ⟨h1, h2⟩ := coroot_mul_gramForm b e hP hK hspos hs γ
  rw [rootVec_reflectionPerm_aux b e hP, vecRefl_apply, ← h2, mul_div_cancel_right₀ _ h1.ne']

include hP hK hspos in
/-- A set of vectors which contains the unit vectors, is symmetric and closed under the simple reflections contains all roots. -/
theorem rootVec_mem_of_closed [P.IsReduced] (T : Set (Fin n → ℚ)) (h1 : ∀ j, Pi.single j 1 ∈ T) (h2 : ∀ x ∈ T, -x ∈ T)
    (h3 : ∀ x ∈ T, ∀ j, vecRefl K s (Pi.single j 1) x ∈ T) (α : ι) : rootVec b e α ∈ T := by
  refine b.induction_reflect α (p := fun α => rootVec b e α ∈ T) (fun α h => ?_) (fun α hα => ?_) fun α β h hβ => ?_
  · have hv : rootVec b e (P.reflectionPerm α α) = -rootVec b e α := by
      rw [rootVec_reflectionPerm_aux b e hP, ← hP, show P.toLinearMap (P.root α) (P.coroot α) = 2 from P.root_coroot_two α]
      push_cast; module
    rw [hv]; exact h2 _ h
  · obtain ⟨j, hj⟩ := e.surjective ⟨α, hα⟩
    have hj' : α = e j := by rw [hj]
    rw [hj', rootVec_simple]; exact h1 j
  · obtain ⟨j, hj⟩ := e.surjective ⟨β, hβ⟩
    have hj' : β = e j := by rw [hj]
    rw [hj', ← vecRefl_simple b e hP hK hspos]; exact h3 _ h j

/-! ### Spans -/

/-- The inclusion of `Fin n → ℤ` in `Fin n → ℚ`. -/
def castVec (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) := (Int.castAddHom ℚ).toIntLinearMap.compLeft (Fin n)

lemma castVec_apply (x : Fin n → ℤ) (i : Fin n) : castVec n x i = x i := rfl

lemma castVec_injective : Function.Injective (castVec n) := fun x y h => by
  funext i; exact Int.cast_injective (α := ℚ) (congrFun h i)

lemma span_root_eq_map (E : Set ι) : Submodule.span ℤ (P.root '' E) = (Submodule.span ℤ ((fun α i => rootCoeff b α (e i)) '' E)).map (ofCoeff b e) := by
  rw [Submodule.map_span, ← Set.image_comp]
  congr 1
  exact Set.image_congr fun α _ => (ofCoeff_rootCoeff b e α).symm

lemma span_rootVec_eq_map (E : Set ι) : Submodule.span ℤ (rootVec b e '' E) = (Submodule.span ℤ ((fun α i => rootCoeff b α (e i)) '' E)).map (castVec n) := by
  rw [Submodule.map_span, ← Set.image_comp]; rfl

/-- The rank of the span of a set of roots. -/
theorem finrank_span_root_eq (E : Set ι) :
    Module.finrank ℤ (Submodule.span ℤ (P.root '' E)) = Module.finrank ℚ (Submodule.span ℚ (rootVec b e '' E)) := by
  have : Module.Finite ℤ (Submodule.span ℤ (rootVec b e '' E)) := Module.Finite.span_of_finite ℤ (Set.toFinite _)
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  rw [Submodule.finrank_span_eq_finrank_span ℤ ℚ, span_root_eq_map b e, span_rootVec_eq_map b e,
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (ofCoeff_injective b e) _).symm,
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ castVec_injective _).symm]

lemma exists_smul_mem_span_int {T : Set (Fin n → ℚ)} {x : Fin n → ℚ} (hx : x ∈ Submodule.span ℚ T) : ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ T := by
  induction hx using Submodule.span_induction with
  | mem v hv => exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span hv⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨m, hm, h⟩ := hv
    obtain ⟨m', hm', h'⟩ := hw
    refine ⟨m * m', mul_ne_zero hm hm', ?_⟩
    rw [smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
    exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ h')
  | smul a v _ hv =>
    obtain ⟨m, hm, h⟩ := hv
    refine ⟨a.den * m, mul_ne_zero (by exact_mod_cast a.den_ne_zero) hm, ?_⟩
    have : ((a.den : ℤ) * m) • a • v = a.num • m • v := by
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
      congr 1
      push_cast
      rw [mul_right_comm, mul_comm (a.den : ℚ) a, Rat.mul_den_eq_num]
    rw [this]; exact Submodule.smul_mem _ _ h

/-- A root lies in the rational span of `E` if and only if its vector lies in the span of the vectors of `E`. -/
theorem exists_smul_mem_span_iff (E : Set ι) (α : ι) :
    (∃ m : ℤ, m ≠ 0 ∧ m • P.root α ∈ Submodule.span ℤ (P.root '' E)) ↔ rootVec b e α ∈ Submodule.span ℚ (rootVec b e '' E) := by
  have key : ∀ m : ℤ, m • P.root α ∈ Submodule.span ℤ (P.root '' E) ↔ m • rootVec b e α ∈ Submodule.span ℤ (rootVec b e '' E) := fun m => by
    have h1 : m • P.root α = ofCoeff b e (m • fun i => rootCoeff b α (e i)) := by rw [map_zsmul, ofCoeff_rootCoeff]
    have h2 : m • rootVec b e α = castVec n (m • fun i => rootCoeff b α (e i)) := by rw [map_zsmul]; rfl
    rw [h1, h2, span_root_eq_map b e, span_rootVec_eq_map b e, ← SetLike.mem_coe, Submodule.map_coe, (ofCoeff_injective b e).mem_set_image,
      ← SetLike.mem_coe (p := Submodule.map (castVec n) _), Submodule.map_coe, castVec_injective.mem_set_image]
  constructor
  · rintro ⟨m, hm, h⟩
    have h1 : m • rootVec b e α ∈ Submodule.span ℚ (rootVec b e '' E) := Submodule.span_subset_span ℤ ℚ _ ((key m).1 h)
    rw [← Int.cast_smul_eq_zsmul ℚ] at h1
    exact (Submodule.smul_mem_iff _ (by exact_mod_cast hm)).1 h1
  · intro h
    obtain ⟨m, hm, h1⟩ := exists_smul_mem_span_int h
    exact ⟨m, hm, (key m).2 h1⟩

include hP hK hspos hs in
/-- An element of the span of the coroots of `E` is given on roots by `(·, u)` for some `u` in the span of `E`. -/
theorem mem_span_rootVec_of_coroot [P.IsReduced] (E : Set ι) {y : X →+ ℤ} (hy : y ∈ Submodule.span ℤ (P.coroot '' E)) :
    ∃ u ∈ Submodule.span ℚ (rootVec b e '' E), ∀ γ, (y (P.root γ) : ℚ) = gramForm K s (rootVec b e γ) u := by
  induction hy using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨α, hα, rfl⟩ := hv
    obtain ⟨h1, h2⟩ := coroot_mul_gramForm b e hP hK hspos hs α
    refine ⟨(2 / gramForm K s (rootVec b e α) (rootVec b e α)) • rootVec b e α, Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hα, rfl⟩), fun γ => ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, ← h2, mul_div_cancel_right₀ _ h1.ne']
  | zero => exact ⟨0, zero_mem _, fun γ => by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨f, hf, hf'⟩ := hv
    obtain ⟨g, hg, hg'⟩ := hw
    exact ⟨f + g, add_mem hf hg, fun γ => by rw [AddMonoidHom.add_apply, Int.cast_add, hf', hg', map_add]⟩
  | smul a v _ hv =>
    obtain ⟨f, hf, hf'⟩ := hv
    exact ⟨(a : ℚ) • f, Submodule.smul_mem _ _ hf, fun γ => by rw [AddMonoidHom.smul_apply, smul_eq_mul, Int.cast_mul, hf', map_smul, smul_eq_mul]⟩

end Coordinates

end GroupScheme
end AlgebraicGeometry
