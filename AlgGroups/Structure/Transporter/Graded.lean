/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootSubgroups.Cotangent
import AlgGroups.Foundations.Dimension
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Graded commutative algebra for conical varieties

Pure commutative algebra used to show that a graded morphism between conical affine varieties
is onto on points, without quotients.

## Main results

* `eval_sub_eval_of_isWeightedHomogeneous`: for `F` weighted-homogeneous of weight `m` (all
  variable weights positive), changing only variables of weight `≥ m` changes `F(x)` by the
  linear part `∑ₛ (∂F/∂Xₛ)(0) · (x'ₛ - xₛ)`.
* `exists_eval_eq_of_isWeightedHomogeneous` (**weighted surjectivity**): if
  `F = (Fᵢ) : kˢ → kⁱ` has weighted-homogeneous components of positive weights (positive variable
  weights) and surjective linear part at `0`, then `F` is surjective.
* `exists_sub_mem_of_cotangent_sup` (**graded Nakayama modulo a homogeneous ideal**): in an
  `ℕ`-graded `k`-algebra with `B₀ = k` and positive part `𝔪`, if homogeneous `yᵢ` span
  `𝔪 / (𝔪² + J)` for a homogeneous ideal `J`, then `B = k[yᵢ] + J`.
* `exists_sub_mem_of_pointDerivation`: the dual form for a graded Hopf algebra: if the only point
  derivation killing `J` and all `yᵢ` is `0`, then `B = k[yᵢ] + J`;
  `surjective_mk_comp_aeval_of_pointDerivation`: `k[X] → B ⧸ J`, `Xᵢ ↦ yᵢ`, is onto.
* `aeval_bijective_of_surjective_of_le_algDim` (**polynomial criterion**): a surjection
  `k[X₁,…,X_d] → B` with `d ≤ dim B` is an isomorphism.
-/

open MvPolynomial

namespace AlgebraicGeometry.GroupScheme

universe u

/-! ### Weighted surjectivity -/

section Weighted

variable {k σ : Type*} [CommRing k] [Fintype σ]

omit [Fintype σ] in
/-- A monomial of weight `m` that involves a variable `t` of weight `≥ m` (all weights positive)
is `X_t`. -/
lemma eq_single_of_weight_eq {w : σ → ℕ} (hw : ∀ s, 0 < w s) {d : σ →₀ ℕ} {m : ℕ}
    (hd : Finsupp.weight w d = m) {t : σ} (ht : d t ≠ 0) (hmt : m ≤ w t) :
    d = Finsupp.single t 1 := by
  have hle : Finsupp.single t 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ht)
  have hsplit : Finsupp.weight w d =
      Finsupp.weight w (d - Finsupp.single t 1) + w t := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [map_add, Finsupp.weight_single, one_smul]
  have h0 : Finsupp.weight w (d - Finsupp.single t 1) = 0 := by omega
  have hz : d - Finsupp.single t 1 = 0 := by
    by_contra hne
    obtain ⟨u, hu⟩ := Finsupp.ne_iff.1 hne
    have := Finsupp.le_weight_of_ne_zero' w (f := d - Finsupp.single t 1) (s := u) hu
    have := hw u
    omega
  exact le_antisymm (tsub_eq_zero_iff_le.1 hz) hle

/-- **Linear part.** Let `F` be weighted-homogeneous of weight `m` for positive weights `w`.
If `x'` agrees with `x` on all variables of weight `< m`, then
`F(x') - F(x) = ∑ₛ coeff Xₛ F · (x'ₛ - xₛ)`. -/
theorem eval_sub_eval_of_isWeightedHomogeneous {w : σ → ℕ} (hw : ∀ s, 0 < w s)
    {F : MvPolynomial σ k} {m : ℕ} (hF : F.IsWeightedHomogeneous w m) (x x' : σ → k)
    (hxx : ∀ s, w s < m → x' s = x s) :
    eval x' F - eval x F =
      ∑ s, F.coeff (Finsupp.single s 1) * (x' s - x s) := by
  classical
  have hmono : ∀ d ∈ F.support, (∏ i, x' i ^ d i) - ∏ i, x i ^ d i =
      ∑ s, if d = Finsupp.single s 1 then x' s - x s else 0 := by
    intro d hd
    have hwd : Finsupp.weight w d = m := hF (mem_support_iff.1 hd)
    by_cases hex : ∃ s, d = Finsupp.single s 1
    · obtain ⟨s, rfl⟩ := hex
      have hp : ∀ z : σ → k, (∏ i, z i ^ (Finsupp.single s 1 : σ →₀ ℕ) i) = z s := by
        intro z
        rw [Fintype.prod_eq_single s]
        · simp
        · intro i hi; simp [Ne.symm hi]
      rw [hp, hp, Fintype.sum_eq_single s]
      · simp
      · intro t ht
        rw [ite_eq_right]
        intro h
        exact ht ((Finsupp.single_left_inj one_ne_zero).1 h).symm
    · push Not at hex
      have hp : (∏ i, x' i ^ d i) = ∏ i, x i ^ d i := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hdi : d i = 0
        · simp [hdi]
        · rw [hxx i ?_]
          by_contra hlt
          exact hex i (eq_single_of_weight_eq hw hwd hdi (not_lt.1 hlt))
      rw [hp, sub_self]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      rw [ite_eq_right (hex s)]
  rw [eval_eq', eval_eq', ← Finset.sum_sub_distrib]
  calc ∑ d ∈ F.support, (F.coeff d * ∏ i, x' i ^ d i - F.coeff d * ∏ i, x i ^ d i)
      = ∑ d ∈ F.support, ∑ s,
          (if d = Finsupp.single s 1 then F.coeff d * (x' s - x s) else 0) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← mul_sub, hmono d hd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp
    _ = ∑ s, ∑ d ∈ F.support,
          (if d = Finsupp.single s 1 then F.coeff d * (x' s - x s) else 0) := Finset.sum_comm
    _ = ∑ s, F.coeff (Finsupp.single s 1) * (x' s - x s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_ite_eq']
        split_ifs with h
        · rfl
        · rw [notMem_support_iff.1 h, zero_mul]

variable {ι : Type*} [Fintype ι]

/-- **Weighted surjectivity.** Let `F = (Fᵢ)ᵢ : kˢ → kⁱ` be polynomial with each `Fᵢ`
weighted-homogeneous of positive weight `eᵢ`, for positive variable weights `w`.  If the linear
part `x ↦ (∑ₛ coeff Xₛ Fᵢ · xₛ)ᵢ` is surjective, then so is `F`: every `b` is `F(x)` for some
`x`. -/
theorem exists_eval_eq_of_isWeightedHomogeneous (w : σ → ℕ) (hw : ∀ s, 0 < w s) (e : ι → ℕ)
    (he : ∀ i, 0 < e i) (F : ι → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsWeightedHomogeneous w (e i))
    (hlin : Function.Surjective fun (x : σ → k) (i : ι) =>
      ∑ s, (F i).coeff (Finsupp.single s 1) * x s)
    (b : ι → k) : ∃ x : σ → k, ∀ i, eval x (F i) = b i := by
  classical
  have hcoef : ∀ i s, (F i).coeff (Finsupp.single s 1) ≠ 0 → w s = e i := by
    intro i s hc
    have := hF i hc
    rwa [Finsupp.weight_single, one_smul] at this
  have step : ∀ m : ℕ, ∃ x : σ → k, ∀ i, e i ≤ m → eval x (F i) = b i := by
    intro m
    induction m with
    | zero => exact ⟨0, fun i hi => absurd hi (by have := he i; omega)⟩
    | succ m ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨z, hz⟩ := hlin fun i => if e i = m + 1 then b i - eval x (F i) else 0
      set y : σ → k := fun s => if w s = m + 1 then z s else 0 with hy
      refine ⟨x + y, fun i hi => ?_⟩
      have hd := eval_sub_eval_of_isWeightedHomogeneous hw (hF i) x (x + y) fun s hs => by
        simp only [Pi.add_apply, hy]
        rw [ite_eq_right (by omega), add_zero]
      simp only [Pi.add_apply, add_sub_cancel_left] at hd
      rcases (show e i ≤ m ∨ e i = m + 1 by omega) with h | h
      · rw [← hx i h, ← sub_eq_zero, hd]
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hc : (F i).coeff (Finsupp.single s 1) = 0
        · rw [hc, zero_mul]
        · have := hcoef i s hc
          simp only [hy]
          rw [ite_eq_right (by omega), mul_zero]
      · have hz' := congrFun hz i
        simp only [h, ite_true] at hz'
        have hsum : ∑ s, (F i).coeff (Finsupp.single s 1) * y s = b i - eval x (F i) := by
          rw [← hz']
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hc : (F i).coeff (Finsupp.single s 1) = 0
          · rw [hc, zero_mul, zero_mul]
          · have := hcoef i s hc
            simp only [hy]
            rw [ite_eq_left (by omega)]
        linear_combination hd + hsum
  obtain ⟨x, hx⟩ := step (Finset.univ.sup e)
  exact ⟨x, fun i => hx i (Finset.le_sup (Finset.mem_univ i))⟩

end Weighted

/-! ### Graded Nakayama modulo a homogeneous ideal -/

section GradedNakayamaMod

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]
variable (𝒜 : ℕ → Submodule k B) [GradedAlgebra 𝒜]

/-- **Graded Nakayama modulo a homogeneous ideal.**  Let `B = ⨁ₙ 𝒜 n` with `𝒜 0 = k · 1`, let
`𝔪 = ⨁_{n>0} 𝒜 n` (given as an ideal with `𝔪 ∩ 𝒜 0 = 0` containing every `𝒜 n`, `n > 0`), and let
`J` be a homogeneous ideal.  If homogeneous `yᵢ` span `𝔪` modulo `𝔪² + J` over `k`, then
`B = k[yᵢ] + J`. -/
theorem exists_sub_mem_of_cotangent_sup {ι : Type*} (𝔪 J : Ideal B)
    (h𝒜0 : ∀ b ∈ 𝒜 0, ∃ r : k, algebraMap k B r = b)
    (hI0 : ∀ b ∈ 𝔪, (DirectSum.decompose 𝒜 b 0 : B) = 0)
    (hIpos : ∀ n, 0 < n → ∀ b ∈ 𝒜 n, b ∈ 𝔪) (hJ : J.IsHomogeneous 𝒜)
    (y : ι → B) (deg : ι → ℕ) (hy : ∀ i, y i ∈ 𝒜 (deg i))
    (hspan : ∀ b ∈ 𝔪, ∃ s ∈ Submodule.span k (Set.range y), b - s ∈ 𝔪 ^ 2 ⊔ J) (b : B) :
    ∃ a ∈ Algebra.adjoin k (Set.range y), b - a ∈ J := by
  classical
  set S := Algebra.adjoin k (Set.range y) with hS
  set T : Submodule k B := Subalgebra.toSubmodule S ⊔ J.restrictScalars k with hT
  have hST : ∀ a ∈ S, a ∈ T := fun a ha =>
    Submodule.mem_sup_left (show a ∈ Subalgebra.toSubmodule S from ha)
  have hJT : ∀ a ∈ J, a ∈ T := fun a ha =>
    Submodule.mem_sup_right (show a ∈ J.restrictScalars k from ha)
  have hTmul : ∀ a ∈ T, ∀ a' ∈ T, a * a' ∈ T := by
    intro a ha a' ha'
    obtain ⟨s₁, hs₁, j₁, hj₁, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨s₂, hs₂, j₂, hj₂, rfl⟩ := Submodule.mem_sup.1 ha'
    have hj₁' : j₁ ∈ J := hj₁
    have hj₂' : j₂ ∈ J := hj₂
    have : (s₁ + j₁) * (s₂ + j₂) = s₁ * s₂ + (s₁ * j₂ + j₁ * (s₂ + j₂)) := by ring
    rw [this]
    exact T.add_mem (hST _ (S.mul_mem hs₁ hs₂))
      (hJT _ (J.add_mem (J.mul_mem_left _ hj₂') (J.mul_mem_right _ hj₁')))
  have key : ∀ n, ∀ b ∈ 𝒜 n, b ∈ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro b hb
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨r, rfl⟩ := h𝒜0 b hb
      exact hST _ (S.algebraMap_mem r)
    obtain ⟨s, hs, hsJ⟩ := hspan b (hIpos n hn b hb)
    obtain ⟨q, hq, j, hj, hqj⟩ := Submodule.mem_sup.1 hsJ
    have hb' : b = GradedAlgebra.proj 𝒜 n s + GradedAlgebra.proj 𝒜 n q +
        GradedAlgebra.proj 𝒜 n j := by
      rw [← map_add, ← map_add, add_assoc, hqj, add_sub_cancel, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same 𝒜 hb]
    rw [hb']
    refine T.add_mem (T.add_mem ?_ ?_) ?_
    · clear hb' hq hqj hsJ
      refine hST _ ?_
      induction hs using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        rw [GradedAlgebra.proj_apply]
        by_cases h : deg i = n
        · rw [DirectSum.decompose_of_mem_same 𝒜 (h ▸ hy i)]
          exact Algebra.subset_adjoin ⟨i, rfl⟩
        · rw [DirectSum.decompose_of_mem_ne 𝒜 (hy i) h]
          exact S.zero_mem
      | zero => rw [map_zero]; exact S.zero_mem
      | add z z' _ _ hz hz' => rw [map_add]; exact S.add_mem hz hz'
      | smul r z _ hz => rw [map_smul]; exact S.smul_mem hz r
    · rw [pow_two] at hq
      refine Submodule.mul_induction_on hq ?_ ?_
      · intro a ha a' ha'
        rw [← DirectSum.sum_support_decompose 𝒜 a, ← DirectSum.sum_support_decompose 𝒜 a',
          Finset.sum_mul_sum, map_sum]
        refine T.sum_mem fun i _ => ?_
        rw [map_sum]
        refine T.sum_mem fun j _ => ?_
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [hI0 a ha, zero_mul, map_zero]; exact T.zero_mem
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [hI0 a' ha', mul_zero, map_zero]; exact T.zero_mem
        have hmem : (DirectSum.decompose 𝒜 a i : B) * (DirectSum.decompose 𝒜 a' j : B) ∈
            𝒜 (i + j) := SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _)
        rw [GradedAlgebra.proj_apply]
        by_cases h : i + j = n
        · rw [DirectSum.decompose_of_mem_same 𝒜 (h ▸ hmem)]
          exact hTmul _ (ih i (by omega) _ (SetLike.coe_mem _))
            _ (ih j (by omega) _ (SetLike.coe_mem _))
        · rw [DirectSum.decompose_of_mem_ne 𝒜 hmem h]
          exact T.zero_mem
      · intro z z' hz hz'
        rw [map_add]; exact T.add_mem hz hz'
    · rw [GradedAlgebra.proj_apply]
      exact hJT _ (hJ n hj)
  have hbT : b ∈ T := by
    rw [← DirectSum.sum_support_decompose 𝒜 b]
    exact T.sum_mem fun i _ => key i _ (SetLike.coe_mem _)
  obtain ⟨a, ha, j, hj, rfl⟩ := Submodule.mem_sup.1 hbT
  exact ⟨a, ha, by rw [add_sub_cancel_left]; exact hj⟩

/-- If `B = k[yᵢ] + J`, then `k[X] → B ⧸ J`, `Xᵢ ↦ yᵢ mod J`, is surjective. -/
lemma surjective_mk_comp_aeval_of_forall {ι : Type*} (J : Ideal B) (y : ι → B)
    (h : ∀ b, ∃ a ∈ Algebra.adjoin k (Set.range y), b - a ∈ J) :
    Function.Surjective ((Ideal.Quotient.mkₐ k J).comp (MvPolynomial.aeval (R := k) y)) := by
  intro q
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨a, ha, hba⟩ := h b
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨p, rfl⟩ := ha
  refine ⟨p, ?_⟩
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  have := J.neg_mem hba
  rw [neg_sub] at this
  exact Ideal.Quotient.eq.2 this

end GradedNakayamaMod

/-! ### The derivation form, for graded Hopf algebras -/

section PointDerivationForm

variable {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B]

/-- The map `b ↦ (b - ε b) mod 𝔪²`. -/
private noncomputable abbrev cotL : B →ₗ[k] (augIdeal k B).Cotangent :=
  (PointDerivation.cotR (R := k) (B := B)).comp PointDerivation.projAug

private lemma cotL_of_mem {x : B} (hx : x ∈ augIdeal k B) :
    cotL (k := k) x = (augIdeal k B).toCotangent ⟨x, hx⟩ := by
  simp only [cotL, LinearMap.comp_apply, PointDerivation.cotR_apply]
  congr 1
  ext
  simp [mem_augIdeal.1 hx]

/-- If the only point derivation at `1` killing the ideal `J ≤ 𝔪` and all `yᵢ ∈ 𝔪` is `0`, then the
`yᵢ` span `𝔪` modulo `𝔪² + J`. -/
theorem exists_sub_mem_sq_sup_of_pointDerivation {ι : Type*} (J : Ideal B)
    (hJm : J ≤ augIdeal k B) (y : ι → B) (hym : ∀ i, y i ∈ augIdeal k B)
    (hD : ∀ D : PointDerivation k B, (∀ j ∈ J, D j = 0) → (∀ i, D (y i) = 0) → D = 0)
    {b : B} (hb : b ∈ augIdeal k B) :
    ∃ s ∈ Submodule.span k (Set.range y), b - s ∈ augIdeal k B ^ 2 ⊔ J := by
  set 𝔪 := augIdeal k B
  set P : Submodule k B := Submodule.span k (Set.range y) ⊔ J.restrictScalars k
  have hP𝔪 : ∀ t ∈ P, t ∈ 𝔪 := by
    intro t ht
    refine (sup_le ?_ ?_ : P ≤ 𝔪.restrictScalars k) ht
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hym i
    · exact fun z hz => hJm hz
  set W := P.map (cotL (k := k) (B := B))
  have hW : W = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hWf⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    have hfP : ∀ t ∈ P, f (cotL (k := k) t) = 0 := fun t ht =>
      LinearMap.mem_ker.1 (hWf (Submodule.mem_map_of_mem ht))
    set D := PointDerivation.ofCotangentDual (R := k) (B := B) f
    have hDP : ∀ t ∈ P, D t = 0 := by
      intro t ht
      have h1 := PointDerivation.ofCotangentDual_apply (R := k) (B := B) f ⟨t, hP𝔪 t ht⟩
      change D t = _ at h1
      rw [h1, ← cotL_of_mem]
      exact hfP t ht
    have hD0 := hD D (fun j hj => hDP j (Submodule.mem_sup_right hj))
      (fun i => hDP _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)))
    apply hf0
    have : PointDerivation.cotangentDualEquiv (R := k) (B := B) D = f :=
      (PointDerivation.cotangentDualEquiv (R := k) (B := B)).apply_symm_apply f
    rw [← this, hD0, map_zero]
  obtain ⟨t, ht, hLt⟩ : cotL (k := k) b ∈ W := hW ▸ Submodule.mem_top
  obtain ⟨s, hs, j, hj, rfl⟩ := Submodule.mem_sup.1 ht
  have hj' : j ∈ J := hj
  refine ⟨s, hs, ?_⟩
  have hs𝔪 : s ∈ 𝔪 := hP𝔪 s (Submodule.mem_sup_left hs)
  have hj𝔪 : j ∈ 𝔪 := hJm hj'
  have hr : b - s - j ∈ 𝔪 := 𝔪.sub_mem (𝔪.sub_mem hb hs𝔪) hj𝔪
  have hr2 : b - s - j ∈ 𝔪 ^ 2 := by
    rw [← Ideal.toCotangent_eq_zero 𝔪 ⟨_, hr⟩, ← cotL_of_mem, show b - s - j = b - (s + j) by ring, map_sub, hLt, sub_self]
  have : b - s = (b - s - j) + j := by ring
  rw [this]
  exact Submodule.add_mem_sup hr2 hj'

/-- **Graded Nakayama modulo `J`, derivation form.**  Let the Hopf algebra `B = ⨁ₙ 𝒜 n` be
`ℕ`-graded with `𝒜 0 = k · 1` and augmentation ideal `𝔪 = ⨁_{n>0} 𝒜 n`, and let `J ≤ 𝔪` be a
homogeneous ideal.  If `yᵢ ∈ 𝔪` are homogeneous and the only point derivation `D` at `1` with
`D(J) = 0` and `D(yᵢ) = 0` for all `i` is `D = 0`, then `B = k[yᵢ] + J`. -/
theorem exists_sub_mem_of_pointDerivation {ι : Type*} (𝒜 : ℕ → Submodule k B)
    [GradedAlgebra 𝒜] (h𝒜0 : ∀ b ∈ 𝒜 0, ∃ r : k, algebraMap k B r = b)
    (hI0 : ∀ b ∈ augIdeal k B, (DirectSum.decompose 𝒜 b 0 : B) = 0)
    (hIpos : ∀ n, 0 < n → ∀ b ∈ 𝒜 n, b ∈ augIdeal k B)
    (J : Ideal B) (hJ : J.IsHomogeneous 𝒜) (hJm : J ≤ augIdeal k B)
    (y : ι → B) (deg : ι → ℕ) (hy : ∀ i, y i ∈ 𝒜 (deg i)) (hym : ∀ i, y i ∈ augIdeal k B)
    (hD : ∀ D : PointDerivation k B, (∀ j ∈ J, D j = 0) → (∀ i, D (y i) = 0) → D = 0)
    (b : B) : ∃ a ∈ Algebra.adjoin k (Set.range y), b - a ∈ J :=
  exists_sub_mem_of_cotangent_sup 𝒜 (augIdeal k B) J h𝒜0 hI0 hIpos hJ y deg hy
    (fun _ hb => exists_sub_mem_sq_sup_of_pointDerivation J hJm y hym hD hb) b

/-- Under the hypotheses of `exists_sub_mem_of_pointDerivation`, `k[X] → B ⧸ J`, `Xᵢ ↦ yᵢ mod J`,
is surjective. -/
theorem surjective_mk_comp_aeval_of_pointDerivation {ι : Type*} (𝒜 : ℕ → Submodule k B)
    [GradedAlgebra 𝒜] (h𝒜0 : ∀ b ∈ 𝒜 0, ∃ r : k, algebraMap k B r = b)
    (hI0 : ∀ b ∈ augIdeal k B, (DirectSum.decompose 𝒜 b 0 : B) = 0)
    (hIpos : ∀ n, 0 < n → ∀ b ∈ 𝒜 n, b ∈ augIdeal k B)
    (J : Ideal B) (hJ : J.IsHomogeneous 𝒜) (hJm : J ≤ augIdeal k B)
    (y : ι → B) (deg : ι → ℕ) (hy : ∀ i, y i ∈ 𝒜 (deg i)) (hym : ∀ i, y i ∈ augIdeal k B)
    (hD : ∀ D : PointDerivation k B, (∀ j ∈ J, D j = 0) → (∀ i, D (y i) = 0) → D = 0) :
    Function.Surjective ((Ideal.Quotient.mkₐ k J).comp (MvPolynomial.aeval (R := k) y)) :=
  surjective_mk_comp_aeval_of_forall J y
    (exists_sub_mem_of_pointDerivation 𝒜 h𝒜0 hI0 hIpos J hJ hJm y deg hy hym hD)

end PointDerivationForm

/-! ### Polynomial criterion -/

/-- **Polynomial criterion.**  A surjection `k[X₁, …, X_d] → B` onto a nontrivial `k`-algebra with
`d ≤ dim B` is bijective. -/
theorem aeval_bijective_of_surjective_of_le_algDim {k B : Type*} [Field k] [CommRing B]
    [Nontrivial B] [Algebra k B] {d : ℕ} (y : Fin d → B)
    (hs : Function.Surjective (MvPolynomial.aeval (R := k) y)) (hd : d ≤ algDim B) :
    Function.Bijective (MvPolynomial.aeval (R := k) y) := by
  set φ := MvPolynomial.aeval (R := k) y
  refine ⟨?_, hs⟩
  have hker_top : RingHom.ker (φ : MvPolynomial (Fin d) k →+* B) ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial (Fin d) k) ∈ RingHom.ker (φ : MvPolynomial (Fin d) k →+* B) := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have hB : algDim (MvPolynomial (Fin d) k ⧸ RingHom.ker (φ : MvPolynomial (Fin d) k →+* B)) = algDim B :=
    algDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective hs).toRingEquiv
  have hle := algDim_quotient_le (k := k) (RingHom.ker (φ : MvPolynomial (Fin d) k →+* B)) hker_top
  rw [algDim_mvPolynomial] at hle
  have hdim : algDim (MvPolynomial (Fin d) k ⧸ RingHom.ker (φ : MvPolynomial (Fin d) k →+* B)) =
      algDim (MvPolynomial (Fin d) k) := by
    rw [algDim_mvPolynomial]; omega
  have hbot := eq_bot_of_algDim_quotient_eq (k := k) hker_top hdim
  exact (injective_iff_map_eq_zero φ).2 fun p hp =>
    (Ideal.mem_bot.1 (hbot ▸ (RingHom.mem_ker.2 hp : p ∈ RingHom.ker (φ : MvPolynomial (Fin d) k →+* B))))

end AlgebraicGeometry.GroupScheme
