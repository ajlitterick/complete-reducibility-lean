/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.WeightFiltration
import AlgGroups.Structure.Dynamic.ScalarExtension
import AlgGroups.Structure.Transporter.LeadingTerm
import AlgGroups.Structure.Transporter.Cell
import AlgGroups.Structure.Isogeny.Cocharacters

/-!
# Descent of a cocharacter whose weight filtration is defined over a subfield

Let `k / F` be an extension of fields with `k` algebraically closed, `G = Spec A₀` an affine algebraic group over `F` with `G_k` reduced, and `c` a
cocharacter of `G_k`. The weight filtration `wtFil c` of `k[G] = k ⊗ A₀` depends only on `c` up to conjugation by `U_c(k)`.

* `exists_cocharExt_of_wtFil`: if every `wtFil c i` is spanned by elements of `A₀`, then there is a cocharacter `c₀` of `G` over `F` whose base change to `k`
  has the same weight filtration and the same parabolic subgroup as `c`.

The proof: let `ρ : k → F` be an `F`-linear retraction. If the splitting of the filtration given by `c` is defined over `F` up to terms of depth `n`, then the
difference of `ρ ∘ (weight projection)` and the weight projection is, to first order, a derivation of `k[G]` which commutes with left translations, that is, a
vector of weight `n` in `Lie U_c`. It is the leading term of a point of `U_c(k)`, and conjugating `c` by that point increases the depth. No separability of
`k / F` is assumed.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry.GroupScheme

namespace WeightFiltration

open CommutingCocharacters

section Generic

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] {c : Cocharacter k (Spec[k] A)}

/-- Linear maps that agree on the weight vectors are equal. -/
lemma linearMap_ext_wt {M : Type*} [AddCommGroup M] [Module k M] {f g : A →ₗ[k] M} (h : ∀ i x, IsWt c i x → f x = g x) : f = g := by
  ext x
  rw [← sum_wtProj c x subset_rfl, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _ (isWt_wtProj i x)

/-- A family of operators which on weight vectors satisfies the Leibniz rule comes from a point derivation. -/
lemma exists_pointDerivation_of_family (q : ℤ → (A →ₗ[k] k)) (n : ℤ)
    (h : ∀ i j x y, IsWt c i x → IsWt c j y → wtProj c (i + j + n) (rightConv (q (i + j)) (x * y)) =
      x * wtProj c (j + n) (rightConv (q j) y) + wtProj c (i + n) (rightConv (q i) x) * y) :
    ∃ D : PointDerivation k A, ∀ i x, IsWt c i x → rightConv D.toLinearMap x = wtProj c (i + n) (rightConv (q i) x) := by
  classical
  let g : ℤ → (A →ₗ[k] k) := fun i => Coalgebra.counit (R := k) ∘ₗ wtProj c (i + n) ∘ₗ rightConv (q i) ∘ₗ wtProj c i
  have hg : ∀ i x, rightConv (g i) x = wtProj c (i + n) (rightConv (q i) (wtProj c i x)) := by
    intro i x
    have h1 : g i = (toConv (toConv (wtFun c (i + n)) * toConv (q i)).ofConv * toConv (wtFun c i)).ofConv := by
      ext a
      rw [← counit_rightConv (toConv (toConv (wtFun c (i + n)) * toConv (q i)).ofConv * toConv (wtFun c i)).ofConv, ← rightConv_rightConv, ← rightConv_rightConv]
      rfl
    rw [h1, ← rightConv_rightConv, ← rightConv_rightConv]
    rfl
  let δ : A →ₗ[k] k :=
    { toFun := fun a => ∑ i ∈ wtSupp c a, g i a
      map_add' := fun a b => by
        have h0 : ∀ (a : A) (S : Finset ℤ), wtSupp c a ⊆ S → ∑ i ∈ wtSupp c a, g i a = ∑ i ∈ S, g i a := fun a S hS =>
          Finset.sum_subset hS fun i _ hi => by simp only [g, LinearMap.comp_apply, wtProj_eq_zero c hi, map_zero]
        rw [h0 (a + b) (wtSupp c a ∪ wtSupp c b ∪ wtSupp c (a + b)) Finset.subset_union_right,
          h0 a (wtSupp c a ∪ wtSupp c b ∪ wtSupp c (a + b)) (Finset.subset_union_left.trans Finset.subset_union_left),
          h0 b (wtSupp c a ∪ wtSupp c b ∪ wtSupp c (a + b)) (Finset.subset_union_right.trans Finset.subset_union_left), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => map_add _ _ _
      map_smul' := fun r a => by
        have h0 : wtSupp c (r • a) ⊆ wtSupp c a := by
          intro i hi
          by_contra h1
          refine absurd hi (Finsupp.notMem_support_iff.2 ?_)
          rw [wtHom_coeff, map_smul, wtProj_eq_zero c h1, smul_zero]
        rw [Finset.sum_subset h0 fun i _ hi => by simp only [g, LinearMap.comp_apply, wtProj_eq_zero c hi, map_zero], RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _ }
  have hδ : ∀ (a : A) (S : Finset ℤ), wtSupp c a ⊆ S → δ a = ∑ i ∈ S, g i a := fun a S hS =>
    Finset.sum_subset hS fun i _ hi => by simp only [g, LinearMap.comp_apply, wtProj_eq_zero c hi, map_zero]
  have hδx : ∀ i x, IsWt c i x → rightConv δ x = wtProj c (i + n) (rightConv (q i) x) := by
    intro i x hx
    let 𝓡 := Coalgebra.Repr.arbitrary k x
    let S : Finset ℤ := insert i (𝓡.index.biUnion fun j => wtSupp c (𝓡.right j))
    have h1 : rightConv δ x = ∑ m ∈ S, rightConv (g m) x := by
      simp only [rightConv_repr _ 𝓡]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.sum_smul, hδ _ S fun m hm => Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, hj, hm⟩)]
    rw [h1, Finset.sum_eq_single_of_mem i (Finset.mem_insert_self _ _) fun m _ hm => by rw [hg, hx.wtProj_of_ne hm, map_zero, map_zero], hg, hx]
  have hδc : ∀ i x, IsWt c i x → δ x = Coalgebra.counit (R := k) (wtProj c (i + n) (rightConv (q i) x)) := fun i x hx => by
    rw [← hδx i x hx, counit_rightConv]
  refine ⟨⟨δ, fun a b => ?_⟩, hδx⟩
  have key : ∀ i x, IsWt c i x → δ ∘ₗ LinearMap.mulLeft k x = Coalgebra.counit (R := k) x • δ + δ x • Coalgebra.counit (R := k) (A := A) := fun i x hx =>
    linearMap_ext_wt (c := c) fun j y hy => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hδc _ _ (hx.mul hy), h i j x y hx hy, map_add, Bialgebra.counit_mul, Bialgebra.counit_mul, ← hδc j y hy, ← hδc i x hx]
  have key2 : δ ∘ₗ LinearMap.mulRight k b = Coalgebra.counit (R := k) b • δ + δ b • Coalgebra.counit (R := k) (A := A) :=
    linearMap_ext_wt (c := c) fun i x hx => by
      have := LinearMap.congr_fun (key i x hx) b
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this ⊢
      rw [this]; ring
  have := LinearMap.congr_fun key2 a
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
  rw [this]; ring

variable [IsAlgClosed k] [_root_.IsReduced A] [Algebra.FiniteType k A]

/-- Translation by a point of `U_c` is unipotent for the weight filtration. -/
lemma rightTrans_sub_mem {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c) {i : ℤ} {y : A} (hy : y ∈ wtFil c i) :
    rightTransAlgHom u y - y ∈ wtFil c (i + 1) := by
  have hu' := (mem_uniSubgroup_iff k k c u).1 hu
  refine wtFil_induction (p := fun y => rightTransAlgHom u y - y ∈ wtFil c (i + 1)) (by simp)
    (fun a b ha hb => by rw [map_add, add_sub_add_comm]; exact add_mem ha hb) (fun j x hj hx => wtFil_anti (add_le_add_left hj 1) ?_) hy
  refine mem_wtFil.2 fun m hm => ?_
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by ring⟩
  have h0 : rightTransAlgHom u x = rightConv u.ofConv.toLinearMap x := (LinearMap.congr_fun (rightConv_point u) x).symm
  rw [map_sub, h0, wtProj_rightConv _ hx]
  rcases lt_or_eq_of_le (show d ≤ 0 by omega) with hd | rfl
  · have h1 : u.ofConv.toLinearMap ∘ₗ dynCoeffLin c d = 0 := LinearMap.ext fun a => hu'.1 a d hd
    rw [h1, hx.wtProj_of_ne (by omega)]
    simp [rightConv]
  · have h1 : u.ofConv.toLinearMap ∘ₗ dynCoeffLin c 0 = Coalgebra.counit (R := k) := LinearMap.ext fun a => hu'.2 a
    rw [h1, rightConv_counit, add_zero, hx, sub_self]

/-- **Leading terms.** A point derivation `D` raising the weights by `n > 0` is the leading term of a point of `U_c(k)`. -/
lemma exists_point_of_pointDerivation {n : ℕ} (hn : 0 < n) (D : PointDerivation k A) (hD : ∀ i x, IsWt c i x → IsWt c (i + n) (rightConv D.toLinearMap x)) :
    ∃ φ ∈ uniSubgroup k k c, ∀ i x, IsWt c i x → rightTransAlgHom φ x - x - rightConv D.toLinearMap x ∈ wtFil c (i + n + 1) := by
  have hD0 : ∀ m : ℤ, m ≠ n → ∀ a, D (dynCoeff k c m a) = 0 := by
    intro m hm a
    have h1 : D.toLinearMap ∘ₗ dynCoeffLin c m = 0 := linearMap_ext_wt (c := c) fun i x hx => by
      rw [← counit_rightConv, ← wtProj_rightConv _ hx, (hD i x hx).wtProj_of_ne (by omega), map_zero]; rfl
    exact LinearMap.congr_fun h1 a
  have hDI : ∀ a ∈ dynamicUnipotentIdeal k A c, D a = 0 ∧ Coalgebra.counit (R := k) a = 0 := by
    intro a ha
    refine Submodule.span_induction ?_ ⟨map_zero _, map_zero _⟩ (fun x y _ _ hx hy => ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩)
      (fun r x _ hx => ⟨?_, by rw [smul_eq_mul, Bialgebra.counit_mul, hx.2, mul_zero]⟩) ha
    · rintro x (⟨a, m, hm, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨hD0 m (by omega) a, by rw [counit_dynCoeff, ite_eq_right hm.ne]⟩
      · refine ⟨?_, by rw [map_sub, counit_dynCoeff, ite_eq_left rfl, Bialgebra.counit_algebraMap, sub_self]⟩
        have h1 : D (algebraMap k A (Coalgebra.counit (R := k) a)) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul]
          have := D.leibniz 1 1
          rw [mul_one, Bialgebra.counit_one, one_mul, mul_one, left_eq_add] at this
          rw [show D 1 = 0 from this, smul_zero]
        rw [map_sub, hD0 0 (by omega), h1, sub_zero]
    · have h1 := D.leibniz r x
      rw [hx.2, mul_zero, add_zero] at h1
      exact h1.trans (by rw [show D.toLinearMap x = 0 from hx.1, mul_zero])
  have hJ : (⊥ : Subgroup (WithConv (A →ₐ[k] k))) ≤ leviSubgroup k k c := bot_le
  have hbot : centraliserPtsIdeal (⊥ : Subgroup (WithConv (A →ₐ[k] k))) = ⊥ := by
    rw [centraliserPtsIdeal, Ideal.span_eq_bot]
    rintro x ⟨g, hg, a, rfl⟩
    rw [Subgroup.mem_bot.1 hg, conjAlgEquiv_one', sub_self]
  have hdim := (algDim_cellFixed_eq_iff_isReduced c ⊥ hJ).2 (by rw [hbot, sup_bot_eq]; exact isReduced_dynamicUnipotent c)
  obtain ⟨φ, hφ, -, hφ0, hφn⟩ := LeadingTerm.exists_leadingTerm hJ hdim hn (D := D)
    ⟨fun g hg => by rw [Subgroup.mem_bot.1 hg, map_one]; rfl, fun a ha => (hDI a ha).1⟩
  have hφ' := (mem_uniSubgroup_iff k k c φ).1 hφ
  have hgr : ∀ (m : ℕ) a, Ideal.Quotient.mk (dynamicUnipotentIdeal k A c) (dynCoeff k c m a) ∈ uniGradeSubmodule c m := fun m a => by
    rw [← uniGrade_mk]; exact LinearMap.mem_range_self _ _
  refine ⟨φ, hφ, fun i x hx => mem_wtFil.2 fun m hm => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by ring⟩
  have h0 : rightTransAlgHom φ x = rightConv φ.ofConv.toLinearMap x := (LinearMap.congr_fun (rightConv_point φ) x).symm
  rw [map_sub, map_sub, h0, wtProj_rightConv _ hx]
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · have h1 : φ.ofConv.toLinearMap ∘ₗ dynCoeffLin c d = 0 := LinearMap.ext fun a => hφ'.1 a d hd
    rw [h1, hx.wtProj_of_ne (by omega), (hD i x hx).wtProj_of_ne (by omega)]
    simp [rightConv]
  · have h1 : φ.ofConv.toLinearMap ∘ₗ dynCoeffLin c 0 = Coalgebra.counit (R := k) := LinearMap.ext fun a => hφ'.2 a
    rw [h1, rightConv_counit, add_zero, hx, sub_self, (hD i x hx).wtProj_of_ne (by omega), sub_zero]
  · obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
    rw [hx.wtProj_of_ne (by omega), sub_zero]
    rcases lt_or_eq_of_le (show e ≤ n by omega) with he | rfl
    · have h1 : φ.ofConv.toLinearMap ∘ₗ dynCoeffLin c e = 0 := LinearMap.ext fun a => hφ0 e (by omega) he _ (hgr e a)
      rw [h1, (hD i x hx).wtProj_of_ne (by omega)]
      simp [rightConv]
    · have h1 : φ.ofConv.toLinearMap ∘ₗ dynCoeffLin c e = D.toLinearMap ∘ₗ dynCoeffLin c e := LinearMap.ext fun a => hφn _ (hgr e a)
      rw [h1, ← wtProj_rightConv _ hx, sub_self]

omit [IsAlgClosed k] [_root_.IsReduced A] [Algebra.FiniteType k A] in
/-- `P_{g c} = P_c` for `g ∈ P_c(k)`. -/
lemma parSubgroup_cocharConj_of_mem {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k c) : parSubgroup k k (cocharConj g c) = parSubgroup k k c := by
  ext x
  rw [mem_parSubgroup_conj_iff]
  exact ⟨fun h => by simpa [mul_assoc] using mul_mem (mul_mem hg h) (inv_mem hg), fun h => mul_mem (mul_mem (inv_mem hg) h) hg⟩

end Generic

section Descent

variable {F k : Type u} [Field F] [Field k] [Algebra F k] {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

lemma rightConv_one_tmul (f : (k ⊗[F] A₀) →ₗ[k] k) {a : A₀} {κ : Type*} (𝓡 : Coalgebra.Repr F a κ) :
    rightConv f ((1 : k) ⊗ₜ[F] a) = ∑ i ∈ 𝓡.index, f (1 ⊗ₜ 𝓡.right i) ⊗ₜ[F] 𝓡.left i := by
  change (TensorProduct.rid k _) (f.lTensor _ (Coalgebra.comul (R := k) ((1 : k) ⊗ₜ[F] a))) = _
  rw [TensorProduct.comul_tmul, ← 𝓡.eq, CommSemiring.comul_apply, TensorProduct.tmul_sum]
  simp only [map_sum, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The map `r ⊗ a ↦ ρ(r) ⊗ a` on `k ⊗ A₀`. -/
noncomputable def retr (ρ : k →ₗ[F] F) : k ⊗[F] A₀ →ₗ[F] k ⊗[F] A₀ :=
  TensorProduct.map (Algebra.linearMap F k ∘ₗ ρ) LinearMap.id

variable {ρ : k →ₗ[F] F}

lemma retr_tmul (r : k) (a : A₀) : retr ρ (r ⊗ₜ[F] a) = 1 ⊗ₜ[F] (ρ r • a) := by
  change (algebraMap F k (ρ r)) ⊗ₜ[F] a = _
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

lemma exists_retr_eq (x : k ⊗[F] A₀) : ∃ a : A₀, retr ρ x = 1 ⊗ₜ[F] a := by
  induction x using TensorProduct.inductionOn with
  | tmul r a => exact ⟨_, retr_tmul r a⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, TensorProduct.tmul_add]⟩

variable (hρ : ρ 1 = 1)
include hρ

lemma retr_one_tmul (a : A₀) : retr ρ ((1 : k) ⊗ₜ[F] a) = 1 ⊗ₜ[F] a := by rw [retr_tmul, hρ, one_smul]

lemma retr_retr (x : k ⊗[F] A₀) : retr ρ (retr ρ x) = retr ρ x := by
  obtain ⟨a, ha⟩ := exists_retr_eq (ρ := ρ) x
  rw [ha, retr_one_tmul hρ]

omit hρ in
lemma retr_mul {y : k ⊗[F] A₀} (hy : retr ρ y = y) (x : k ⊗[F] A₀) : retr ρ (y * x) = y * retr ρ x := by
  obtain ⟨a, ha⟩ := exists_retr_eq (ρ := ρ) y
  rw [hy] at ha
  subst ha
  induction x using TensorProduct.inductionOn with
  | tmul r b => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, retr_tmul, retr_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_smul_comm]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

omit hρ in
/-- `retr` after `rightConv f` is `rightConv` of the functional `r ⊗ a ↦ r ρ(f(1 ⊗ a))`, on elements of `A₀`. -/
lemma exists_twist (ρ : k →ₗ[F] F) (f : (k ⊗[F] A₀) →ₗ[k] k) : ∃ q : (k ⊗[F] A₀) →ₗ[k] k, ∀ a : A₀, rightConv q (1 ⊗ₜ a) = retr ρ (rightConv f (1 ⊗ₜ a)) := by
  let q : (k ⊗[F] A₀) →ₗ[k] k := (Algebra.linearMap F k ∘ₗ ρ ∘ₗ (f.restrictScalars F) ∘ₗ
    (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀).toLinearMap).liftBaseChange k
  have hq : ∀ a, q (1 ⊗ₜ a) = algebraMap F k (ρ (f (1 ⊗ₜ a))) := fun a => by
    rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl
  refine ⟨q, fun a => ?_⟩
  let 𝓡 := Coalgebra.Repr.arbitrary F a
  rw [rightConv_one_tmul _ 𝓡, rightConv_one_tmul _ 𝓡, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hq]; rfl

variable [IsAlgClosed k] [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)]
  {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))}

/-- The filtration of `c` is spanned by elements of `A₀`. -/
def FilDefinedOver (F : Type u) {k : Type u} [Field F] [Field k] [Algebra F k] {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]
    (c : Cocharacter k (Spec[k] (k ⊗[F] A₀))) : Prop :=
  ∀ i, ∀ x ∈ wtFil c i, x ∈ Submodule.span k {y | y ∈ wtFil c i ∧ ∃ a : A₀, y = 1 ⊗ₜ[F] a}

omit hρ [IsAlgClosed k] [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)] in
lemma retr_mem_wtFil (hF : FilDefinedOver F c) {i : ℤ} {x : k ⊗[F] A₀} (hx : x ∈ wtFil c i) : retr ρ x ∈ wtFil c i := by
  refine Submodule.span_induction (p := fun x _ => ∀ r : k, retr ρ (r • x) ∈ wtFil c i) ?_ (by simp)
    (fun x y _ _ hx hy r => by rw [smul_add, map_add]; exact add_mem (hx r) (hy r)) (fun s x _ hx r => by rw [smul_smul]; exact hx _) (hF i x hx) 1
    |> fun h => by rwa [one_smul] at h
  rintro _ ⟨hy, a, rfl⟩ r
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, retr_tmul, TensorProduct.tmul_smul, ← algebraMap_smul k]
  exact Submodule.smul_mem _ _ hy

/-- The splitting of the filtration given by `c` is defined over `F` up to depth `n`. -/
private def Depth (ρ : k →ₗ[F] F) (c : Cocharacter k (Spec[k] (k ⊗[F] A₀))) (n : ℕ) : Prop :=
  ∀ i y, retr ρ y = y → y ∈ wtFil c i → retr ρ (wtProj c i y) - wtProj c i y ∈ wtFil c (i + n)

private lemma depth_step (hF : FilDefinedOver F c) {n : ℕ} (hn : 0 < n) (hP : Depth ρ c n) :
    ∃ φ ∈ uniSubgroup (A := k ⊗[F] A₀) k k c, Depth ρ (cocharConj φ c) (n + 1) := by
  choose q hq using fun i => exists_twist ρ (wtFun c i)
  have hq' : ∀ i y, retr ρ y = y → rightConv (q i) y = retr ρ (wtProj c i y) := fun i y hy => by
    obtain ⟨a, ha⟩ := exists_retr_eq (ρ := ρ) y
    rw [← hy, ha]; exact hq i a
  -- `rightConv (q i)` kills the part of weights `> i`
  have hq0 : ∀ i x, x ∈ wtFil c (i + 1) → rightConv (q i) x = 0 := by
    intro i x hx
    refine Submodule.span_induction (p := fun x _ => rightConv (q i) x = 0) ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero]) (fun s x _ hx => by rw [map_smul, hx, smul_zero]) (hF _ x hx)
    rintro _ ⟨hy, a, rfl⟩
    rw [hq' i _ (retr_one_tmul hρ a), mem_wtFil.1 hy i (by omega), map_zero]
  have hq1 : ∀ i x, x ∈ wtFil c i → rightConv (q i) (wtProj c i x) = rightConv (q i) x := fun i x hx => by
    have := hq0 i _ (sub_wtProj_mem hx)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  let T : ℤ → (k ⊗[F] A₀) →ₗ[k] (k ⊗[F] A₀) := fun i => wtProj c (i + n) ∘ₗ rightConv (q i)
  -- expansion of the rational approximation of a weight vector
  have hexp : ∀ i y, retr ρ y = y → y ∈ wtFil c i → retr ρ (wtProj c i y) - wtProj c i y - T i (wtProj c i y) ∈ wtFil c (i + n + 1) := by
    intro i y hy hyi
    have h1 : T i (wtProj c i y) = wtProj c (i + n) (retr ρ (wtProj c i y) - wtProj c i y) := by
      simp only [T, LinearMap.comp_apply]
      rw [hq1 i y hyi, hq' i y hy, map_sub, (isWt_wtProj i y).wtProj_of_ne (by omega), sub_zero]
    rw [h1]
    exact sub_wtProj_mem (hP i y hy hyi)
  -- weight vectors are combinations of the components of rational elements
  have hspan : ∀ i x, IsWt c i x → x ∈ Submodule.span k {z | ∃ y, retr ρ y = y ∧ y ∈ wtFil c i ∧ z = wtProj c i y} := by
    intro i x hx
    rw [← hx]
    refine Submodule.span_induction (p := fun x _ => wtProj c i x ∈ Submodule.span k {z | ∃ y, retr ρ y = y ∧ y ∈ wtFil c i ∧ z = wtProj c i y}) ?_
      (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy) (fun s x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx)
      (hF i x (hx.mem_wtFil le_rfl))
    rintro _ ⟨hy, a, rfl⟩
    exact Submodule.subset_span ⟨_, retr_one_tmul hρ a, hy, rfl⟩
  have hLeib : ∀ i j x y, IsWt c i x → IsWt c j y → wtProj c (i + j + n) (rightConv (q (i + j)) (x * y)) =
      x * wtProj c (j + n) (rightConv (q j) y) + wtProj c (i + n) (rightConv (q i) x) * y := by
    intro i j x y hx hy
    change T (i + j) (x * y) = x * T j y + T i x * y
    refine Submodule.span_induction (p := fun x _ => T (i + j) (x * y) = x * T j y + T i x * y) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [add_mul, map_add, ha, hb, map_add]; ring)
      (fun s a _ ha => by rw [smul_mul_assoc, map_smul, ha, map_smul]; simp only [smul_mul_assoc, smul_add]) (hspan i x hx)
    rintro _ ⟨a, ha, hai, rfl⟩
    refine Submodule.span_induction (p := fun y _ => T (i + j) (wtProj c i a * y) = wtProj c i a * T j y + T i (wtProj c i a) * y) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [mul_add, map_add, ha, hb, map_add]; ring)
      (fun s a _ ha => by rw [mul_smul_comm, map_smul, ha, map_smul]; simp only [mul_smul_comm, smul_add]) (hspan j y hy)
    rintro _ ⟨b, hb, hbj, rfl⟩
    set x := wtProj c i a
    set y := wtProj c j b
    have hxw : IsWt c i x := isWt_wtProj i a
    have hyw : IsWt c j y := isWt_wtProj j b
    set x₀ := retr ρ x
    set y₀ := retr ρ y
    have hx₀ : retr ρ x₀ = x₀ := retr_retr hρ x
    have hy₀ : retr ρ y₀ = y₀ := retr_retr hρ y
    have hfx : x₀ - x ∈ wtFil c (i + n) := hP i a ha hai
    have hfy : y₀ - y ∈ wtFil c (j + n) := hP j b hb hbj
    have hTx : IsWt c (i + n) (T i x) := isWt_wtProj _ _
    have hTy : IsWt c (j + n) (T j y) := isWt_wtProj _ _
    have hab : retr ρ (a * b) = a * b := by rw [retr_mul ha, hb]
    have habm : a * b ∈ wtFil c (i + j) := mul_mem_wtFil hai hbj
    have hxy : wtProj c (i + j) (a * b) = x * y := by
      have h1 : a * b - x * y ∈ wtFil c (i + j + 1) := by
        have : a * b - x * y = (a - x) * b + x * (b - y) := by ring
        rw [this]
        refine add_mem (wtFil_anti (by omega) (mul_mem_wtFil (sub_wtProj_mem hai) hbj)) (wtFil_anti (by omega) (mul_mem_wtFil (hxw.mem_wtFil le_rfl) (sub_wtProj_mem hbj)))
      have h2 := mem_wtFil.1 h1 (i + j) (by omega)
      rw [map_sub, sub_eq_zero] at h2
      exact h2.trans (hxw.mul hyw)
    have h3 : T (i + j) (x * y) = wtProj c (i + j + n) (retr ρ (x * y)) := by
      simp only [T, LinearMap.comp_apply]
      rw [← hxy, hq1 _ _ habm, hq' _ _ hab]
    have h4 : retr ρ (x * y) - x₀ * y₀ ∈ wtFil c (i + j + n + 1) := by
      have e1 : retr ρ (x * y) = x₀ * y₀ + retr ρ ((x₀ - x) * (y₀ - y)) := by
        have e2 : x * y = x₀ * y₀ - x₀ * (y₀ - y) - y₀ * (x₀ - x) + (x₀ - x) * (y₀ - y) := by ring
        conv_lhs => rw [e2]
        rw [map_add, map_sub, map_sub, retr_mul hx₀, retr_mul hx₀, retr_mul hy₀, map_sub, map_sub, hx₀, hy₀]
        change x₀ * y₀ - x₀ * (y₀ - y₀) - y₀ * (x₀ - x₀) + _ = _
        ring
      rw [e1, add_sub_cancel_left]
      exact retr_mem_wtFil hF (wtFil_anti (by omega) (mul_mem_wtFil hfx hfy))
    have h5 : x₀ * y₀ - (x * y + (x * T j y + T i x * y)) ∈ wtFil c (i + j + n + 1) := by
      have e1 : x₀ * y₀ - (x * y + (x * T j y + T i x * y)) = x * (y₀ - y - T j y) + (x₀ - x - T i x) * y + (x₀ - x) * (y₀ - y) := by ring
      rw [e1]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact wtFil_anti (by omega) (mul_mem_wtFil (hxw.mem_wtFil le_rfl) (hexp j b hb hbj))
      · exact wtFil_anti (by omega) (mul_mem_wtFil (hexp i a ha hai) (hyw.mem_wtFil le_rfl))
      · exact wtFil_anti (by omega) (mul_mem_wtFil hfx hfy)
    have h6 := mem_wtFil.1 (add_mem h4 h5) (i + j + n) (by omega)
    have h7 : IsWt c (i + j + n) (x * T j y + T i x * y) := by
      have e1 := hxw.mul hTy
      have e2 := hTx.mul hyw
      rw [show i + (j + n) = i + j + n by ring] at e1
      rw [show i + n + j = i + j + n by ring] at e2
      rw [IsWt, map_add, e1, e2]
    rw [sub_add_sub_cancel, map_sub, map_add, (hxw.mul hyw).wtProj_of_ne (by omega), zero_add, h7, sub_eq_zero] at h6
    rw [h3, h6]
  obtain ⟨D, hD⟩ := exists_pointDerivation_of_family q n hLeib
  obtain ⟨φ, hφ, hφx⟩ := exists_point_of_pointDerivation hn D fun i x hx => by rw [hD i x hx]; exact isWt_wtProj _ _
  have hφP : φ ∈ parSubgroup k k c := by
    obtain ⟨ψ, -, hψ⟩ := hφ
    exact ⟨ψ, hψ⟩
  refine ⟨φ, hφ, fun i y hy hyi => ?_⟩
  rw [wtFil_cocharConj hφP] at hyi ⊢
  rw [wtProj_cocharConj]
  have h1 : wtProj c i (rightTransAlgHom φ⁻¹ y) = wtProj c i y := by
    have := mem_wtFil.1 (rightTrans_sub_mem (inv_mem hφ) hyi) i (by omega)
    rwa [map_sub, sub_eq_zero] at this
  rw [h1]
  set x := wtProj c i y
  have h2 : rightTransAlgHom φ x - retr ρ x ∈ wtFil c (i + n + 1) := by
    have h3 := hφx i x (isWt_wtProj i y)
    rw [hD i x (isWt_wtProj i y)] at h3
    have h4 := sub_mem h3 (hexp i y hy hyi)
    have e : rightTransAlgHom φ x - x - wtProj c (i + n) (rightConv (q i) x) - (retr ρ x - x - T i x) = rightTransAlgHom φ x - retr ρ x := by
      simp only [T, LinearMap.comp_apply]; ring
    rwa [e] at h4
  have h5 := sub_mem (retr_mem_wtFil (ρ := ρ) hF h2) h2
  rw [map_sub, retr_retr hρ] at h5
  have e : retr ρ (rightTransAlgHom φ x) - retr ρ x - (rightTransAlgHom φ x - retr ρ x) = retr ρ (rightTransAlgHom φ x) - rightTransAlgHom φ x := by ring
  rw [e] at h5
  exact wtFil_anti (by push_cast; omega) h5

private lemma exists_depth (hF : FilDefinedOver F c) (n : ℕ) :
    ∃ c' : Cocharacter k (Spec[k] (k ⊗[F] A₀)), (∀ i, wtFil c' i = wtFil c i) ∧
      parSubgroup (A := k ⊗[F] A₀) k k c' = parSubgroup (A := k ⊗[F] A₀) k k c ∧ Depth ρ c' (n + 1) := by
  induction n with
  | zero =>
    refine ⟨c, fun _ => rfl, rfl, fun i y hy hyi => ?_⟩
    have h1 := sub_wtProj_mem hyi
    have h2 := sub_mem h1 (retr_mem_wtFil (ρ := ρ) hF h1)
    rw [map_sub, hy] at h2
    have e : y - wtProj c i y - (y - retr ρ (wtProj c i y)) = retr ρ (wtProj c i y) - wtProj c i y := by ring
    rw [e] at h2
    exact_mod_cast h2
  | succ n ih =>
    obtain ⟨c', h1, h2, h3⟩ := ih
    have hF' : FilDefinedOver F c' := fun i => by rw [h1]; exact hF i
    obtain ⟨φ, hφ, h4⟩ := depth_step hρ hF' n.succ_pos h3
    have hφP : φ ∈ parSubgroup (A := k ⊗[F] A₀) k k c' := by
      obtain ⟨ψ, -, hψ⟩ := hφ
      exact ⟨ψ, hψ⟩
    exact ⟨_, fun i => (wtFil_cocharConj hφP i).trans (h1 i), (parSubgroup_cocharConj_of_mem hφP).trans h2, h4⟩

omit hρ [HopfAlgebra F A₀] [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)] [IsAlgClosed k] [CommRing A₀] in
private lemma mem_range_laurentMap_iff {x : GmHopf k} :
    x ∈ (laurentMap F (Algebra.ofId F k)).range ↔ ∀ n, ∃ r : F, x.coeff n = algebraMap F k r := by
  constructor
  · rintro ⟨y, rfl⟩ n
    exact ⟨_, laurentMap_coeff F _ y n⟩
  · intro h
    choose r hr using h
    refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.onFinset x.coeff.support r fun n hn => ?_), ?_⟩
    · rw [Finsupp.mem_support_iff]
      intro h0
      apply hn
      apply (algebraMap F k).injective
      rw [← hr n, map_zero]; exact h0
    · ext n
      refine (laurentMap_coeff F _ _ n).trans ?_
      rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply, hr n]
      rfl

omit hρ [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)] [IsAlgClosed k] in
/-- A cocharacter whose coefficients on `A₀` lie in `F` is defined over `F`. -/
theorem exists_cocharExt_eq_of_coeff (h : ∀ (a : A₀) (n : ℤ), ∃ r : F, (cocharAlg (A := k ⊗[F] A₀) k c (1 ⊗ₜ a)).coeff n = algebraMap F k r) :
    ∃ c₀ : Cocharacter F (Spec[F] A₀), cocharExt k c₀ = c := by
  have hinj : Function.Injective (algebraMap F k) := (algebraMap F k).injective
  let L : GmHopf F →ₐ[F] GmHopf k := laurentMap F (Algebra.ofId F k)
  have hL : ∀ x n, (L x).coeff n = algebraMap F k (x.coeff n) := fun x n => laurentMap_coeff F _ x n
  have hLi : Function.Injective L := fun x y hxy => by
    ext n
    exact hinj (by rw [← hL, ← hL, hxy])
  let f' : A₀ →ₐ[F] GmHopf k := ((cocharAlg (A := k ⊗[F] A₀) k c).restrictScalars F).comp Algebra.TensorProduct.includeRight
  have hf' : ∀ a, f' a ∈ L.range := fun a => mem_range_laurentMap_iff.2 (h a)
  let f : A₀ →ₐ[F] GmHopf F := (AlgEquiv.ofInjective L hLi).symm.toAlgHom.comp (f'.codRestrict L.range hf')
  have hf : ∀ a, L (f a) = cocharAlg (A := k ⊗[F] A₀) k c (1 ⊗ₜ a) := fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjective L hLi).apply_symm_apply (f'.codRestrict L.range hf' a))
  have hfc : ∀ a n, algebraMap F k ((f a).coeff n) = wtFun c n (1 ⊗ₜ a) := fun a n => by rw [← hL, hf]; rfl
  have hε : ∀ x : GmHopf F, Coalgebra.counit (R := k) (L x) = algebraMap F k (Coalgebra.counit (R := F) x) := by
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | single n r =>
      change Coalgebra.counit (R := k) (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId F k) (AddMonoidAlgebra.single n r)) = _
      rw [AddMonoidAlgebra.mapAlgHom_single]
      simp [Algebra.ofId_apply]
  obtain ⟨c₀, hc₀⟩ := exists_cocharacter_of_coeff f
    (fun a => hinj (by
      rw [← hε, hf, counit_cocharAlg, TensorProduct.counit_tmul]
      simp [Algebra.smul_def]))
    (fun m n a => hinj (by
      let 𝓡 := Coalgebra.Repr.arbitrary F a
      have h1 := LinearMap.congr_fun (wtFun_mul c m n) (1 ⊗ₜ a)
      have h2 : (toConv (wtFun c m) * toConv (wtFun c n)).ofConv ((1 : k) ⊗ₜ[F] a) =
          ∑ i ∈ 𝓡.index, wtFun c m (1 ⊗ₜ 𝓡.left i) * wtFun c n (1 ⊗ₜ 𝓡.right i) := by
        change LinearMap.mul' k k (TensorProduct.map (wtFun c m) (wtFun c n) (Coalgebra.comul (R := k) ((1 : k) ⊗ₜ[F] a))) = _
        rw [TensorProduct.comul_tmul, ← 𝓡.eq, CommSemiring.comul_apply, TensorProduct.tmul_sum]
        simp only [map_sum, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
      rw [h2] at h1
      rw [← 𝓡.eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, map_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, lcoef_apply, hfc]
      rw [h1]
      split_ifs
      · exact (hfc a n).symm
      · simp))
  exact ⟨c₀, (cocharExt_unique k c₀ fun a => by rw [hc₀]; exact (hf a).symm).symm⟩

omit hρ [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)] [IsAlgClosed k] in
private lemma coeff_mem_of_adjoin {S : Finset A₀} (hS : Algebra.adjoin F (S : Set A₀) = ⊤)
    (hV : ∀ a ∈ S, ∀ n, ∃ r : F, (cocharAlg (A := k ⊗[F] A₀) k c (1 ⊗ₜ a)).coeff n = algebraMap F k r) :
    ∀ (a : A₀) (n : ℤ), ∃ r : F, (cocharAlg (A := k ⊗[F] A₀) k c (1 ⊗ₜ a)).coeff n = algebraMap F k r := by
  intro a
  have hle : Algebra.adjoin F (S : Set A₀) ≤ (laurentMap F (Algebra.ofId F k)).range.comap
      (((cocharAlg (A := k ⊗[F] A₀) k c).restrictScalars F).comp Algebra.TensorProduct.includeRight) :=
    Algebra.adjoin_le fun a ha => mem_range_laurentMap_iff.2 (hV a ha)
  rw [hS] at hle
  exact mem_range_laurentMap_iff.1 (hle (x := a) trivial)

omit hρ [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)] [IsAlgClosed k] in
/-- The operators `rightConv f` preserve the extension to `k` of a subcomodule of `A₀`. -/
lemma rightConv_mem_baseChange (V : (regularComodule F A₀).Subcomodule) (f : (k ⊗[F] A₀) →ₗ[k] k) {x : k ⊗[F] A₀}
    (hx : x ∈ Submodule.span k ((fun a : A₀ => (1 : k) ⊗ₜ[F] a) '' V.toSubmodule)) :
    rightConv f x ∈ Submodule.span k ((fun a : A₀ => (1 : k) ⊗ₜ[F] a) '' V.toSubmodule) := by
  set W : Submodule k (k ⊗[F] A₀) := Submodule.span k ((fun a : A₀ => (1 : k) ⊗ₜ[F] a) '' V.toSubmodule)
  refine Submodule.span_induction (p := fun x _ => rightConv f x ∈ W) ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun s x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hx
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨z, hz⟩ := V.coact_mem a ha
  let Ψ : A₀ ⊗[F] A₀ →ₗ[F] k ⊗[F] A₀ := TensorProduct.lift
    ((TensorProduct.mk F k A₀).flip.compl₂ (f.restrictScalars F ∘ₗ (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀).toLinearMap))
  have hΨ : ∀ a b, Ψ (a ⊗ₜ b) = f (1 ⊗ₜ b) ⊗ₜ a := fun _ _ => rfl
  have h1 : rightConv f (1 ⊗ₜ a) = Ψ (Coalgebra.comul (R := F) a) := by
    let 𝓡 := Coalgebra.Repr.arbitrary F a
    rw [rightConv_one_tmul f 𝓡, ← 𝓡.eq, map_sum]
    rfl
  change rightConv f ((1 : k) ⊗ₜ[F] a) ∈ W
  rw [h1]
  change Ψ ((regularComodule F A₀).coact a) ∈ W
  rw [← hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul v b =>
    rw [LinearMap.rTensor_tmul, hΨ]
    have : (f ((1 : k) ⊗ₜ[F] b)) ⊗ₜ[F] (v : A₀) = f (1 ⊗ₜ b) • ((1 : k) ⊗ₜ[F] (v : A₀)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, v.2, rfl⟩)
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

omit hρ [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)] [IsAlgClosed k] in
/-- The weights on the extension to `k` of a finite-dimensional subspace of `A₀` are bounded. -/
lemma exists_weight_bound (V : Submodule F A₀) (hV : Module.Finite F V) :
    ∃ M : ℕ, ∀ x ∈ Submodule.span k ((fun a : A₀ => (1 : k) ⊗ₜ[F] a) '' V), ∀ n : ℤ, (M : ℤ) < |n| → wtProj c n x = 0 := by
  classical
  obtain ⟨B, hB⟩ := Module.Finite.iff_fg.1 hV
  refine ⟨(B.biUnion fun b => wtSupp c ((1 : k) ⊗ₜ[F] b)).sup Int.natAbs, fun x hx n hn => ?_⟩
  have h1 : ∀ b ∈ B, wtProj c n ((1 : k) ⊗ₜ[F] b) = 0 := fun b hb => wtProj_eq_zero c fun h => by
    have := Finset.le_sup (f := Int.natAbs) (Finset.mem_biUnion (t := fun b => wtSupp c ((1 : k) ⊗ₜ[F] b)).2 ⟨b, hb, h⟩)
    rw [Int.abs_eq_natAbs] at hn
    omega
  have h2 : ∀ a ∈ V, wtProj c n ((1 : k) ⊗ₜ[F] a) = 0 := fun a ha => by
    rw [← hB] at ha
    refine Submodule.span_induction (p := fun a _ => wtProj c n ((1 : k) ⊗ₜ[F] a) = 0) h1 (by simp)
      (fun x y _ _ hx hy => by rw [TensorProduct.tmul_add, map_add, hx, hy, add_zero]) (fun s x _ hx => ?_) ha
    rw [TensorProduct.tmul_smul, ← algebraMap_smul k, map_smul, hx, smul_zero]
  refine Submodule.span_induction (p := fun x _ => wtProj c n x = 0) ?_ (map_zero _) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun s x _ hx => by rw [map_smul, hx, smul_zero]) hx
  rintro _ ⟨a, ha, rfl⟩
  exact h2 a ha

omit [IsAlgClosed k] [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)] in
private lemma rational_of_depth (V : (regularComodule F A₀).Subcomodule) {M : ℕ}
    (hM : ∀ x ∈ Submodule.span k ((fun a : A₀ => (1 : k) ⊗ₜ[F] a) '' V.toSubmodule), ∀ n : ℤ, (M : ℤ) < |n| → wtProj c n x = 0)
    {c' : Cocharacter k (Spec[k] (k ⊗[F] A₀))} (h1 : ∀ i, wtFil c' i = wtFil c i) (h3 : Depth ρ c' (2 * M + 1)) :
    ∀ a ∈ V.toSubmodule, ∀ n, ∃ r : F, (cocharAlg (A := k ⊗[F] A₀) k c' (1 ⊗ₜ a)).coeff n = algebraMap F k r := by
  set kV : Submodule k (k ⊗[F] A₀) := Submodule.span k ((fun a : A₀ => (1 : k) ⊗ₜ[F] a) '' V.toSubmodule)
  have hkVr : ∀ (f : (k ⊗[F] A₀) →ₗ[k] k), ∀ x ∈ kV, rightConv f x ∈ kV := fun f x hx => rightConv_mem_baseChange V f hx
  have hkVρ : ∀ x ∈ kV, retr ρ x ∈ kV := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∀ r : k, retr ρ (r • x) ∈ kV) ?_ (by simp)
      (fun x y _ _ hx hy r => by rw [smul_add, map_add]; exact add_mem (hx r) (hy r)) (fun s x _ hx r => by rw [smul_smul]; exact hx _) hx 1
      |> fun h => by rwa [one_smul] at h
    rintro _ ⟨a, ha, rfl⟩ r
    change retr ρ (r • ((1 : k) ⊗ₜ[F] a)) ∈ kV
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, retr_tmul]
    exact Submodule.subset_span ⟨_, V.toSubmodule.smul_mem _ ha, rfl⟩
  have hM1 : ∀ x ∈ kV, x ∈ wtFil c (M + 1) → x = 0 := fun x hx hxf => by
    rw [← sum_wtProj c x subset_rfl]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases h : n < M + 1
    · exact mem_wtFil.1 hxf n h
    · exact hM x hx n (lt_of_lt_of_le (by omega) (le_abs_self n))
  have key : ∀ m : ℕ, ∀ x ∈ kV, retr ρ x = x → x ∈ wtFil c' (M + 1 - m) → m ≤ 2 * M + 1 → ∀ j, retr ρ (wtProj c' j x) = wtProj c' j x := by
    intro m
    induction m with
    | zero =>
      intro x hx _ hxf _ j
      rw [h1, Nat.cast_zero, sub_zero] at hxf
      rw [hM1 x hx hxf, map_zero, map_zero]
    | succ m ih =>
      intro x hx hxr hxf hm j
      set i : ℤ := M + 1 - (m + 1 : ℕ) with hi
      have hy : wtProj c' i x ∈ kV := hkVr _ x hx
      have hyr : retr ρ (wtProj c' i x) = wtProj c' i x := by
        have h4 := h3 i x hxr hxf
        rw [h1] at h4
        exact sub_eq_zero.1 (hM1 _ (sub_mem (hkVρ _ hy) hy) (wtFil_anti (by push_cast at hi ⊢; omega) h4))
      have h5 := ih (x - wtProj c' i x) (sub_mem hx hy) (by rw [map_sub, hxr, hyr])
        (by have := sub_wtProj_mem hxf; rwa [show i + 1 = M + 1 - (m : ℤ) by push_cast at hi; omega] at this) (by omega) j
      rw [map_sub, map_sub, sub_eq_iff_eq_add] at h5
      rw [h5, wtProj_wtProj]
      split_ifs
      · rw [hyr, sub_add_cancel]
      · rw [map_zero, add_zero, sub_zero]
  intro a ha n
  have ha' : (1 : k) ⊗ₜ[F] a ∈ kV := Submodule.subset_span ⟨a, ha, rfl⟩
  have h4 := key (2 * M + 1) _ ha' (retr_one_tmul hρ a) (by
    rw [h1]
    refine mem_wtFil.2 fun j hj => hM _ ha' j ?_
    push_cast at hj
    rw [abs_of_neg (by omega)]
    omega) le_rfl n
  obtain ⟨b, hb⟩ := exists_retr_eq (ρ := ρ) (wtProj c' n ((1 : k) ⊗ₜ[F] a))
  refine ⟨Coalgebra.counit (R := F) b, ?_⟩
  rw [← counit_wtProj, ← h4, hb, TensorProduct.counit_tmul]
  simp [Algebra.smul_def]

omit hρ in
/-- **Descent of cocharacters.** If the weight filtration of `c` is defined over `F`, there is a cocharacter over `F` whose base change to `k` has the same
weight filtration and the same parabolic subgroup as `c`. -/
theorem exists_cocharExt_of_wtFil (hF : FilDefinedOver F c) :
    ∃ c₀ : Cocharacter F (Spec[F] A₀), (∀ i, wtFil (A := k ⊗[F] A₀) (cocharExt k c₀) i = wtFil c i) ∧
      parSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀) = parSubgroup (A := k ⊗[F] A₀) k k c := by
  obtain ⟨ρ, hρ'⟩ := (Algebra.linearMap F k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap F k).injective)
  have hρ : ρ 1 = 1 := by
    have := LinearMap.congr_fun hρ' 1
    rwa [LinearMap.comp_apply, Algebra.linearMap_apply, map_one] at this
  obtain ⟨S, hS⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra F A₀).FG)
  obtain ⟨V, hVfin, hSV⟩ := (regularComodule F A₀).exists_fg_subcomodule_containing S
  obtain ⟨M, hM⟩ := exists_weight_bound (c := c) V.toSubmodule hVfin
  obtain ⟨c', h1, h2, h3⟩ := exists_depth hρ hF (2 * M)
  have hV := rational_of_depth hρ V hM h1 h3
  have hall := coeff_mem_of_adjoin hS fun a ha => hV a (hSV a ha)
  obtain ⟨c₀, hc₀⟩ := exists_cocharExt_eq_of_coeff hall
  exact ⟨c₀, fun i => by rw [hc₀]; exact h1 i, by rw [hc₀]; exact h2⟩

end Descent

end WeightFiltration

end AlgebraicGeometry.GroupScheme
