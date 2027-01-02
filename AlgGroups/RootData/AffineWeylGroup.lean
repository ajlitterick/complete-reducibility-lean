/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.HerpelLemma

/-!
# The affine Weyl group and its alcoves

The affine Weyl group `W_a = W ⋉ ℤΦ^∨` and the extended affine Weyl group `W ⋉ Y` of a root datum, acting on the rational dual of the root lattice, and
the closed and open fundamental alcoves. No nonzero element of the coroot lattice maps into the closed alcove.
-/

namespace AlgebraicGeometry
namespace GroupScheme

open scoped BigOperators Matrix

noncomputable section

section AffineWeylTheory

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootDatum ι X Y} [P.IsReduced]

-- Keep the original finiteness and reducedness arguments explicit where the proofs do not need them.
lemma root_indexNeg {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    (P : RootDatum ι X Y) (α : ι) :
    letI := P.indexNeg
    P.root (-α) = -P.root α := by
  let := P.indexNeg
  change P.root (P.reflectionPerm α α) = -P.root α
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

omit [Finite ι] in
private lemma coroot_indexNeg (P : RootDatum ι X Y) (α : ι) :
    letI := P.indexNeg
    P.coroot (-α) = -P.coroot α := by
  let := P.indexNeg
  change P.coroot (P.reflectionPerm α α) = -P.coroot α
  rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self]

omit [Finite ι] [RootPairing.IsReduced P] in
private lemma weylGroup_ext_weightMap {w₁ w₂ : P.weylGroup}
    (h : ∀ x : X, w₁.1.weightMap x = w₂.1.weightMap x) : w₁ = w₂ := by
  apply Subtype.ext
  apply RootPairing.Equiv.ext
  · exact LinearMap.ext h
  · apply LinearMap.ext; intro y
    apply P.flip.toPerfPair.injective
    apply LinearMap.ext; intro x
    have h1 := congrArg (fun φ => φ x)
      (RootPairing.Hom.weight_coweight_transpose_apply P P y w₁.1.toHom)
    have h2 := congrArg (fun φ => φ x)
      (RootPairing.Hom.weight_coweight_transpose_apply P P y w₂.1.toHom)
    rw [← h1, ← h2]
    change P.toLinearMap (w₁.1.weightMap x) y = P.toLinearMap (w₂.1.weightMap x) y
    rw [h x]
  · apply Equiv.ext; intro α
    apply P.root.injective
    rw [← RootPairing.Hom.root_weightMap_apply P P α w₁.1.toHom,
      ← RootPairing.Hom.root_weightMap_apply P P α w₂.1.toHom, h]

omit [Finite ι] in
private lemma weylGroup_closure_refl_eq_top (P : RootDatum ι X Y) :
    Subgroup.closure {v : P.weylGroup | ∃ α : ι, v = weylRefl P α} = ⊤ := by
  rw [eq_top_iff]; rintro ⟨w, hw⟩ _
  refine RootPairing.weylGroup.induction P
    (pred := fun g hg => (⟨g, hg⟩ : P.weylGroup) ∈
      Subgroup.closure {v : P.weylGroup | ∃ α : ι, v = weylRefl P α})
    (fun α => Subgroup.subset_closure ⟨α, rfl⟩)
    (one_mem _)
    (fun _ _ _ _ ha hb => mul_mem ha hb) hw

/-! ### Weyl group generation by simple reflections and chamber triviality -/

lemma weylRefl_mul_self {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    (P : RootDatum ι X Y) [P.IsReduced] (α : ι) :
    weylRefl P α * weylRefl P α = 1 := by
  have h := weylRefl_inv (P := P) α
  calc weylRefl P α * weylRefl P α
      = weylRefl P α * (weylRefl P α)⁻¹ := by rw [h]
    _ = 1 := mul_inv_cancel _

lemma weylRefl_conj {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (w : P.weylGroup) (α : ι) :
    w * weylRefl P α * w⁻¹ = weylRefl P (w.1.indexEquiv α) := by
  apply weylGroup_ext_weightMap; intro x
  change w.1.weightMap (P.reflection α (w⁻¹.1.weightMap x)) =
    P.reflection (w.1.indexEquiv α) x
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_zsmul]
  have hww : w.1.weightMap (w⁻¹.1.weightMap x) = x := by
    change (w * w⁻¹).1.weightMap x = x
    rw [mul_inv_cancel]; rfl
  have hwα : w.1.weightMap (P.root α) = P.root (w.1.indexEquiv α) :=
    RootPairing.Hom.root_weightMap_apply P P α w.1.toHom
  have hpair : P.coroot' α (w⁻¹.1.weightMap x) = P.coroot' (w.1.indexEquiv α) x := by
    have htr := RootPairing.Hom.weight_coweight_transpose_apply P P (P.coroot α) w⁻¹.1.toHom
    have h1 : P.toLinearMap (w⁻¹.1.weightMap x) (P.coroot α) =
        P.toLinearMap x (w⁻¹.1.coweightMap (P.coroot α)) :=
      congrArg (fun φ => φ x) htr
    have h2 : w⁻¹.1.coweightMap (P.coroot α) = P.coroot (w.1.indexEquiv α) := by
      rw [RootPairing.Hom.coroot_coweightMap_apply P P α w⁻¹.1.toHom]
      rfl
    change P.toLinearMap (w⁻¹.1.weightMap x) (P.coroot α) =
      P.toLinearMap x (P.coroot (w.1.indexEquiv α))
    rw [h1, h2]
  rw [hww, hwα, hpair]

lemma weylRefl_neg (P : RootDatum ι X Y) [P.IsReduced] (α : ι) :
    letI := P.indexNeg
    weylRefl P (-α) = weylRefl P α := by
  let := P.indexNeg
  apply weylGroup_ext_weightMap; intro x
  change P.reflection (-α) x = P.reflection α x
  have hcor : P.coroot' (-α) x = -P.coroot' α x := by
    change P.toLinearMap x (P.coroot (-α)) = -P.toLinearMap x (P.coroot α)
    rw [coroot_indexNeg P α, map_neg]
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply,
    root_indexNeg P α, hcor, neg_smul, smul_neg, neg_neg]

lemma weylRefl_mem_simple_closure (b : P.Base) (α : ι) :
    weylRefl P α ∈ Subgroup.closure {w : P.weylGroup | ∃ j ∈ b.support, w = weylRefl P j} := by
  let := P.indexNeg
  let S : Subgroup P.weylGroup :=
    Subgroup.closure {w : P.weylGroup | ∃ j ∈ b.support, w = weylRefl P j}
  have hpos : ∀ β : ι, b.IsPos β → weylRefl P β ∈ S := by
    intro β hβ
    refine hβ.induction_on_reflect (p := fun γ => weylRefl P γ ∈ S)
      (fun i hi => Subgroup.subset_closure ⟨i, hi, rfl⟩) ?_
    intro i j hi hj
    have hconj := weylRefl_conj (weylRefl P j) i
    have hidx : (weylRefl P j).1.indexEquiv i = P.reflectionPerm j i := rfl
    rw [hidx, weylRefl_inv] at hconj
    rw [← hconj]
    have hsj : weylRefl P j ∈ S := Subgroup.subset_closure ⟨j, hj, rfl⟩
    exact S.mul_mem (S.mul_mem hsj hi) hsj
  rcases RootPairing.Base.IsPos.or_neg b α with h | h
  · exact hpos α h
  · rw [← weylRefl_neg P α]
    exact hpos (-α) h

/-- Every element of `P.weylGroup` is a product of simple reflections from `b.support`. -/
lemma exists_list_simple_prod (b : P.Base) (w : P.weylGroup) :
    ∃ l : List b.support, (l.map fun j => weylRefl P j.1).prod = w := by
  let S : Subgroup P.weylGroup :=
    { carrier := {u | ∃ l : List b.support, (l.map fun j => weylRefl P j.1).prod = u}
      one_mem' := ⟨[], by simp⟩
      mul_mem' := by
        rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
        exact ⟨l₁ ++ l₂, by simp⟩
      inv_mem' := by
        rintro _ ⟨l, rfl⟩
        refine ⟨l.reverse, ?_⟩
        induction l with
        | nil => simp
        | cons j rest ih =>
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one, _root_.mul_inv_rev,
            weylRefl_inv]
          rw [ih] }
  have hwS : w ∈ S := by
    have hu : w ∈ Subgroup.closure {v : P.weylGroup | ∃ j ∈ b.support, v = weylRefl P j} := by
      have hsub : Subgroup.closure {v : P.weylGroup | ∃ α : ι, v = weylRefl P α} ≤
          Subgroup.closure {v : P.weylGroup | ∃ j ∈ b.support, v = weylRefl P j} := by
        rw [Subgroup.closure_le]
        rintro _ ⟨α, rfl⟩
        exact weylRefl_mem_simple_closure b α
      exact hsub (by rw [weylGroup_closure_refl_eq_top P]; trivial)
    refine Subgroup.closure_induction ?_ (one_mem S) (fun _ _ _ _ ha hb => S.mul_mem ha hb)
      (fun _ _ ha => S.inv_mem ha) hu
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨[⟨j, hj⟩], by simp⟩
  exact hwS

/-- **Exchange / chamber-triviality theorem**: if `w ∈ P.weylGroup` sends every positive root to a
positive root, then `w = 1`. -/
theorem weylGroup_eq_one_of_forall_isPos (b : P.Base) (w : P.weylGroup)
    (hpos : ∀ α : ι, b.IsPos α → b.IsPos (w.1.indexEquiv α)) : w = 1 := by
  classical
  let wordVal : List b.support → P.weylGroup := fun l => (l.map fun j => weylRefl P j.1).prod
  -- Exchange helper: if `wordVal l₀` sends a simple root `j` to a negative root, we can split `l₀`.
  have hexch : ∀ (l₀ : List b.support) (j : b.support),
      ¬ b.IsPos ((wordVal l₀).1.indexEquiv j.1) →
      ∃ (l₁ l₂ : List b.support) (i : b.support),
        l₀ = l₁ ++ [i] ++ l₂ ∧ (wordVal l₂).1.indexEquiv j.1 = i.1 := by
    intro l₀
    induction l₀ with
    | nil =>
      intro j hj
      exact absurd (b.isPos_of_mem_support j.2) hj
    | cons i rest ih =>
      intro j hj
      let β := (wordVal rest).1.indexEquiv j.1
      by_cases hβ : b.IsPos β
      · have hβi : β = i.1 := by
          by_contra hne
          have h1 : b.IsPos (P.reflectionPerm i.1 β) := hβ.reflectionPerm i.2 hne
          apply hj
          have hstep : (wordVal (i :: rest)).1.indexEquiv j.1 = P.reflectionPerm i.1 β := rfl
          rwa [hstep]
        exact ⟨[], rest, i, rfl, hβi⟩
      · obtain ⟨l₁, l₂, i', hsplit, heq⟩ := ih j hβ
        exact ⟨i :: l₁, l₂, i', by simp [hsplit], heq⟩
  -- Pick a minimal-length word representing `w`.
  have hex : ∃ n : ℕ, ∃ l : List b.support, l.length = n ∧ wordVal l = w := by
    obtain ⟨l, hl⟩ := exists_list_simple_prod b w
    exact ⟨l.length, l, rfl, hl⟩
  let N := Nat.find hex
  obtain ⟨l, hlen, hlw⟩ := Nat.find_spec hex
  rcases List.eq_nil_or_concat l with rfl | ⟨l₀, j, rfl⟩
  · exact hlw.symm
  · -- `l = l₀ ++ [j]`, so `wordVal l₀` sends `j` to `- (w j)`, which is negative.
    rw [List.concat_eq_append] at hlen hlw
    have hneg : ¬ b.IsPos ((wordVal l₀).1.indexEquiv j.1) := by
      let := P.indexNeg
      have hwj : b.IsPos (w.1.indexEquiv j.1) := hpos j.1 (b.isPos_of_mem_support j.2)
      have hconcat : wordVal (l₀ ++ [j]) = wordVal l₀ * weylRefl P j.1 := by
        simp [wordVal]
      have hstep : w.1.indexEquiv j.1 = -((wordVal l₀).1.indexEquiv j.1) := by
        rw [← hlw, hconcat]
        have h1 : (wordVal l₀ * weylRefl P j.1).1.indexEquiv j.1 =
            (wordVal l₀).1.indexEquiv (P.reflectionPerm j.1 j.1) := rfl
        rw [h1]
        apply P.root.injective
        rw [root_indexNeg P _, ← RootPairing.Hom.root_weightMap_apply,
          ← RootPairing.Hom.root_weightMap_apply, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self, map_neg]
      rw [hstep, RootPairing.Base.IsPos.neg_iff_not] at hwj
      exact hwj
    obtain ⟨l₁, l₂, i, hsplit, heq⟩ := hexch l₀ j hneg
    -- `s_i * wordVal l₂ * s_j = wordVal l₂`, giving a shorter word `l₁ ++ l₂` for `w`.
    have hconj := weylRefl_conj (wordVal l₂) j.1
    rw [heq] at hconj
    have hcancel : weylRefl P i.1 * wordVal l₂ * weylRefl P j.1 = wordVal l₂ := by
      rw [← hconj]
      calc wordVal l₂ * weylRefl P j.1 * (wordVal l₂)⁻¹ * wordVal l₂ * weylRefl P j.1
          = wordVal l₂ * (weylRefl P j.1 * weylRefl P j.1) := by group
        _ = wordVal l₂ := by rw [weylRefl_mul_self, mul_one]
    have hshort : wordVal (l₁ ++ l₂) = w := by
      rw [← hlw, hsplit]
      simp only [wordVal, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one] at hcancel ⊢
      calc (l₁.map fun x => weylRefl P x.1).prod * (l₂.map fun x => weylRefl P x.1).prod
          = (l₁.map fun x => weylRefl P x.1).prod *
              (weylRefl P i.1 * (l₂.map fun x => weylRefl P x.1).prod * weylRefl P j.1) := by
            conv_lhs => rw [← hcancel]
        _ = _ := by group
    have hlt : (l₁ ++ l₂).length < N := by
      have hlen' : (l₁ ++ [i] ++ l₂ ++ [j]).length = N := by
        simpa [hsplit] using hlen
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen' ⊢
      omega
    exact absurd ⟨l₁ ++ l₂, rfl, hshort⟩ (Nat.find_min hex hlt)

lemma finite_weylGroup_of_base (b : P.Base) : Finite P.weylGroup := by
  refine Finite.of_injective (fun w : P.weylGroup => w.1.indexEquiv) ?_
  intro w₁ w₂ h
  dsimp only at h
  have h1 : w₁⁻¹ * w₂ = 1 := weylGroup_eq_one_of_forall_isPos b (w₁⁻¹ * w₂) fun α hα => by
    have hidx : (w₁⁻¹ * w₂).1.indexEquiv α = α := by
      change w₁⁻¹.1.indexEquiv (w₂.1.indexEquiv α) = α
      rw [← h]
      change (w₁⁻¹ * w₁).1.indexEquiv α = α
      rw [inv_mul_cancel]; rfl
    rwa [hidx]
  exact eq_of_inv_mul_eq_one h1

/-! ### Extended and ordinary affine Weyl groups -/

/-- Rational evaluation of any coweight `y : Y` as a functional in `RootDualQ P = Hom_ℤ(ℤΦ, ℚ)`. -/
def evalYQ (P : RootDatum ι X Y) (y : Y) : RootDualQ P where
  toFun x := (P.toLinearMap x.1 y : ℚ)
  map_add' x₁ x₂ := by simp
  map_smul' r x := by simp

omit [Finite ι] [RootPairing.IsReduced P] in
lemma evalYQ_apply (y : Y) (x : P.rootSpan ℤ) :
    evalYQ P y x = (P.toLinearMap x.1 y : ℚ) := rfl

omit [Finite ι] [RootPairing.IsReduced P] in
lemma evalYQ_zero : evalYQ P (0 : Y) = 0 := by ext x; simp [evalYQ]

omit [Finite ι] [RootPairing.IsReduced P] in
lemma evalYQ_add (y₁ y₂ : Y) : evalYQ P (y₁ + y₂) = evalYQ P y₁ + evalYQ P y₂ := by
  ext x; simp [evalYQ]

omit [Finite ι] [RootPairing.IsReduced P] in
lemma evalYQ_neg (y : Y) : evalYQ P (-y) = -evalYQ P y := by
  ext x; simp [evalYQ]

omit [Finite ι] [RootPairing.IsReduced P] in
lemma evalYQ_sub (y₁ y₂ : Y) : evalYQ P (y₁ - y₂) = evalYQ P y₁ - evalYQ P y₂ := by
  ext x; simp [evalYQ]

omit [Finite ι] [RootPairing.IsReduced P] in
lemma evalYQ_zsmul (m : ℤ) (y : Y) : evalYQ P (m • y) = (m : ℚ) • evalYQ P y := by
  ext x; simp [evalYQ]

omit [Finite ι] [RootPairing.IsReduced P] in
lemma evalYQ_corootSpan (t : P.corootSpan ℤ) : evalYQ P t.1 = evalCorootQ t := rfl

/-- Left action of `P.weylGroup` on the coweight lattice `Y`: `weylActY w y = w⁻¹.coweightMap y`. -/
def weylActY (w : P.weylGroup) (y : Y) : Y := w⁻¹.1.coweightMap y

omit [Finite ι] [RootPairing.IsReduced P] in
lemma pairing_weylActY (w : P.weylGroup) (x : X) (y : Y) :
    P.toLinearMap x (weylActY w y) = P.toLinearMap (w⁻¹.1.weightMap x) y := by
  have h := RootPairing.Hom.weight_coweight_transpose_apply P P y w⁻¹.1.toHom
  exact (congrArg (fun φ => φ x) h).symm

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActY_one (y : Y) : weylActY (1 : P.weylGroup) y = y := by
  dsimp only [weylActY]; rw [inv_one]; rfl

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActY_add (w : P.weylGroup) (y₁ y₂ : Y) :
    weylActY w (y₁ + y₂) = weylActY w y₁ + weylActY w y₂ :=
  map_add _ y₁ y₂

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActY_zero (w : P.weylGroup) : weylActY w (0 : Y) = 0 :=
  map_zero _

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActY_neg (w : P.weylGroup) (y : Y) : weylActY w (-y) = -weylActY w y :=
  map_neg _ y

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActY_sub (w : P.weylGroup) (y₁ y₂ : Y) :
    weylActY w (y₁ - y₂) = weylActY w y₁ - weylActY w y₂ :=
  map_sub _ y₁ y₂

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActY_zsmul (w : P.weylGroup) (m : ℤ) (y : Y) :
    weylActY w (m • y) = m • weylActY w y :=
  map_zsmul _ m y

lemma weylActY_mul {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (w₁ w₂ : P.weylGroup) (y : Y) :
    weylActY (w₁ * w₂) y = weylActY w₁ (weylActY w₂ y) := by
  apply P.flip.toPerfPair.injective
  ext x
  change P.toLinearMap x (weylActY (w₁ * w₂) y) = P.toLinearMap x (weylActY w₁ (weylActY w₂ y))
  rw [pairing_weylActY, pairing_weylActY, pairing_weylActY]
  have hinv : (w₁ * w₂)⁻¹.1.weightMap x = w₂⁻¹.1.weightMap (w₁⁻¹.1.weightMap x) := by
    rw [_root_.mul_inv_rev]; rfl
  rw [hinv]

lemma weylActY_refl {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (α : ι) (y : Y) :
    weylActY (weylRefl P α) y = y - P.toLinearMap (P.root α) y • P.coroot α := by
  apply P.flip.toPerfPair.injective
  ext x
  change P.toLinearMap x (weylActY (weylRefl P α) y) =
    P.toLinearMap x (y - P.toLinearMap (P.root α) y • P.coroot α)
  rw [pairing_weylActY, weylRefl_inv]
  change P.toLinearMap (P.reflection α x) y = _
  rw [RootPairing.reflection_apply, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_comm]
  rfl

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActY_coroot (w : P.weylGroup) (α : ι) :
    weylActY w (P.coroot α) = P.coroot (w.1.indexEquiv α) := by
  change w⁻¹.1.coweightMap (P.coroot α) = P.coroot (w.1.indexEquiv α)
  rw [RootPairing.Hom.coroot_coweightMap_apply P P α w⁻¹.1.toHom]
  rfl

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActY_mem_corootSpan (w : P.weylGroup) {y : Y} (hy : y ∈ P.corootSpan ℤ) :
    weylActY w y ∈ P.corootSpan ℤ := by
  have h := corootSpan_comap_weyl w⁻¹
  exact (SetLike.ext_iff.mp h y).mpr hy

/-- Every `w ∈ P.weylGroup` acts trivially on `Y ⧸ ℤΦ^∨`: `w • y - y ∈ ℤΦ^∨`. -/
lemma weylActY_sub_self_mem_corootSpan (w : P.weylGroup) (y : Y) :
    weylActY w y - y ∈ P.corootSpan ℤ := by
  let S : Subgroup P.weylGroup :=
    { carrier := {u | ∀ z : Y, weylActY u z - z ∈ P.corootSpan ℤ}
      one_mem' := fun z => by rw [weylActY_one, sub_self]; exact zero_mem _
      mul_mem' := fun {u v} hu hv z => by
        rw [weylActY_mul]
        have hsplit : weylActY u (weylActY v z) - z =
            (weylActY u (weylActY v z) - weylActY v z) + (weylActY v z - z) := by abel
        rw [hsplit]
        exact Submodule.add_mem _ (hu (weylActY v z)) (hv z)
      inv_mem' := fun {u} hu z => by
        have h1 : weylActY u (weylActY u⁻¹ z) - weylActY u⁻¹ z ∈ P.corootSpan ℤ := hu (weylActY u⁻¹ z)
        rw [← weylActY_mul, mul_inv_cancel, weylActY_one] at h1
        have hneg : -(z - weylActY u⁻¹ z) = weylActY u⁻¹ z - z := by abel
        rw [← hneg]
        exact Submodule.neg_mem _ h1 }
  have hwS : w ∈ S := by
    have hcl : w ∈ Subgroup.closure {v : P.weylGroup | ∃ α : ι, v = weylRefl P α} := by
      rw [weylGroup_closure_refl_eq_top P]; trivial
    refine Subgroup.closure_induction ?_ (one_mem S) (fun _ _ _ _ ha hb => S.mul_mem ha hb)
      (fun _ _ ha => S.inv_mem ha) hcl
    rintro _ ⟨α, rfl⟩ z
    rw [weylActY_refl]
    have hsub : z - P.toLinearMap (P.root α) z • P.coroot α - z =
        (-P.toLinearMap (P.root α) z) • P.coroot α := by
      rw [neg_smul]; abel
    rw [hsub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  exact hwS y

lemma weylActDualQ_evalYQ {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (w : P.weylGroup) (y : Y) :
    weylActDualQ w (evalYQ P y) = evalYQ P (weylActY w y) := by
  ext ⟨x, hx⟩
  change (P.toLinearMap (w⁻¹.1.weightMap x) y : ℚ) = (P.toLinearMap x (weylActY w y) : ℚ)
  rw [pairing_weylActY]

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActDualQ_one (f : RootDualQ P) : weylActDualQ (1 : P.weylGroup) f = f := by
  ext ⟨x, hx⟩
  apply congrArg f
  apply Subtype.ext
  change ((1 : P.weylGroup)⁻¹).1.weightMap x = x
  rw [inv_one]; rfl

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActDualQ_add (w : P.weylGroup) (f g : RootDualQ P) :
    weylActDualQ w (f + g) = weylActDualQ w f + weylActDualQ w g := by
  ext x; rfl

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActDualQ_smul (w : P.weylGroup) (c : ℚ) (f : RootDualQ P) :
    weylActDualQ w (c • f) = c • weylActDualQ w f := by
  ext x; rfl

/-- The extended affine Weyl group `W̃_a = W ⋉ Y`. -/
@[ext]
structure ExtendedAffineWeyl (P : RootDatum ι X Y) where
  w : P.weylGroup
  t : Y

instance : One (ExtendedAffineWeyl P) := ⟨⟨1, 0⟩⟩

instance : Mul (ExtendedAffineWeyl P) :=
  ⟨fun u v => ⟨u.w * v.w, u.t + weylActY u.w v.t⟩⟩

instance : Inv (ExtendedAffineWeyl P) :=
  ⟨fun u => ⟨u.w⁻¹, -weylActY u.w⁻¹ u.t⟩⟩

instance : Group (ExtendedAffineWeyl P) where
  mul_assoc a b c := by
    apply ExtendedAffineWeyl.ext
    · exact mul_assoc a.w b.w c.w
    · change a.t + weylActY a.w b.t + weylActY (a.w * b.w) c.t =
        a.t + weylActY a.w (b.t + weylActY b.w c.t)
      rw [weylActY_add, weylActY_mul, add_assoc]
  one_mul a := by
    apply ExtendedAffineWeyl.ext
    · exact one_mul a.w
    · change 0 + weylActY (1 : P.weylGroup) a.t = a.t
      rw [weylActY_one, zero_add]
  mul_one a := by
    apply ExtendedAffineWeyl.ext
    · exact mul_one a.w
    · change a.t + weylActY a.w 0 = a.t
      rw [weylActY_zero, add_zero]
  inv_mul_cancel a := by
    apply ExtendedAffineWeyl.ext
    · exact inv_mul_cancel a.w
    · change -weylActY a.w⁻¹ a.t + weylActY a.w⁻¹ a.t = 0
      exact neg_add_cancel _

@[simp] lemma ExtendedAffineWeyl.one_w {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] : (1 : ExtendedAffineWeyl P).w = 1 := rfl
@[simp] lemma ExtendedAffineWeyl.one_t {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] : (1 : ExtendedAffineWeyl P).t = 0 := rfl
@[simp] lemma ExtendedAffineWeyl.mul_w {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (u v : ExtendedAffineWeyl P) : (u * v).w = u.w * v.w := rfl
@[simp] lemma ExtendedAffineWeyl.mul_t {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (u v : ExtendedAffineWeyl P) :
    (u * v).t = u.t + weylActY u.w v.t := rfl
@[simp] lemma ExtendedAffineWeyl.inv_w {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (u : ExtendedAffineWeyl P) : u⁻¹.w = u.w⁻¹ := rfl
@[simp] lemma ExtendedAffineWeyl.inv_t {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (u : ExtendedAffineWeyl P) :
    u⁻¹.t = -weylActY u.w⁻¹ u.t := rfl

lemma ExtendedAffineWeyl.pow_w (u : ExtendedAffineWeyl P) (n : ℕ) : (u ^ n).w = u.w ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, mul_w, ih]

/-- The ordinary affine Weyl group `W_a = W ⋉ ℤΦ^∨` as a subgroup of `ExtendedAffineWeyl P`. -/
def affineWeylSubgroup (P : RootDatum ι X Y) [P.IsReduced] : Subgroup (ExtendedAffineWeyl P) where
  carrier := {u | u.t ∈ P.corootSpan ℤ}
  one_mem' := (P.corootSpan ℤ).zero_mem
  mul_mem' {u v} hu hv := Submodule.add_mem _ hu (weylActY_mem_corootSpan u.w (y := v.t) hv)
  inv_mem' {u} hu := Submodule.neg_mem _ (weylActY_mem_corootSpan u.w⁻¹ hu)

@[simp] lemma mem_affineWeylSubgroup {u : ExtendedAffineWeyl P} :
    u ∈ affineWeylSubgroup P ↔ u.t ∈ P.corootSpan ℤ := Iff.rfl

/-- Affine action of `ExtendedAffineWeyl P` on `RootDualQ P`: `(w, t) • f = w • f + evalYQ t`. -/
noncomputable def extAffAct (u : ExtendedAffineWeyl P) (f : RootDualQ P) : RootDualQ P :=
  weylActDualQ u.w f + evalYQ P u.t

lemma extAffAct_one {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced]
    (f : RootDualQ P) : extAffAct (1 : ExtendedAffineWeyl P) f = f := by
  simp [extAffAct, weylActDualQ_one, evalYQ_zero]

lemma extAffAct_mul (u v : ExtendedAffineWeyl P) (f : RootDualQ P) :
    extAffAct (u * v) f = extAffAct u (extAffAct v f) := by
  simp only [extAffAct, ExtendedAffineWeyl.mul_w, ExtendedAffineWeyl.mul_t, weylActDualQ_mul,
    weylActDualQ_add, weylActDualQ_evalYQ, evalYQ_add]
  abel

lemma extAffAct_apply_root {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (u : ExtendedAffineWeyl P) (f : RootDualQ P) (α : ι) :
    extAffAct u f (P.rootSpanMem ℤ α) =
      f (P.rootSpanMem ℤ (u.w⁻¹.1.indexEquiv α)) + (P.toLinearMap (P.root α) u.t : ℚ) := by
  simp [extAffAct, weylActDualQ_apply_root, evalYQ_apply]

/-- The affine reflection `s_{α, k} = (s_α, k • α^∨)` across the hyperplane `{f | f(α) = k}`. -/
def affRefl (P : RootDatum ι X Y) (α : ι) (k : ℤ) : ExtendedAffineWeyl P :=
  ⟨weylRefl P α, k • P.coroot α⟩

lemma affRefl_mem_affineWeyl (α : ι) (k : ℤ) :
    affRefl P α k ∈ affineWeylSubgroup P := by
  rw [mem_affineWeylSubgroup]
  exact Submodule.smul_mem _ k (Submodule.subset_span ⟨α, rfl⟩)

lemma affRefl_mul_self (α : ι) (k : ℤ) :
    affRefl P α k * affRefl P α k = 1 := by
  apply ExtendedAffineWeyl.ext
  · exact weylRefl_mul_self P α
  · change k • P.coroot α + weylActY (weylRefl P α) (k • P.coroot α) = 0
    rw [weylActY_zsmul, weylActY_refl, P.root_coroot_eq_pairing, P.pairing_same]
    have h1 : P.coroot α - (2 : ℤ) • P.coroot α = -P.coroot α := by rw [two_zsmul]; abel
    rw [h1, smul_neg, add_neg_cancel]

lemma affRefl_inv (α : ι) (k : ℤ) : (affRefl P α k)⁻¹ = affRefl P α k := by
  apply inv_eq_of_mul_eq_one_right
  exact affRefl_mul_self α k

lemma extAffAct_affRefl (α : ι) (k : ℤ) (f : RootDualQ P) :
    extAffAct (affRefl P α k) f =
      f - (f (P.rootSpanMem ℤ α) - (k : ℚ)) • evalCorootQ (P.flip.rootSpanMem ℤ α) := by
  simp only [extAffAct, affRefl, weylActDualQ_refl, evalYQ_zsmul]
  change f - f (P.rootSpanMem ℤ α) • evalCorootQ (P.flip.rootSpanMem ℤ α) +
      (k : ℚ) • evalCorootQ (P.flip.rootSpanMem ℤ α) = _
  rw [sub_smul]
  abel

lemma extAffAct_affRefl_eq_self_iff (α : ι) (k : ℤ) (f : RootDualQ P) :
    extAffAct (affRefl P α k) f = f ↔ f (P.rootSpanMem ℤ α) = (k : ℚ) := by
  rw [extAffAct_affRefl, sub_eq_self]
  constructor
  · intro h
    have h1 := congrArg (fun φ : RootDualQ P => φ (P.rootSpanMem ℤ α)) h
    simp only [LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      evalCorootQ_coroot_root, P.pairing_same, Int.cast_ofNat] at h1
    linarith
  · intro h
    rw [h, sub_self, zero_smul]

/-- **Universal affine reflection distance formula**:
`‖s_{α, k} • g - x₀‖² - ‖g - x₀‖² = (g(α) - k) * (x₀(α) - k) * ‖α^∨‖²`. -/
lemma dualFormQ_affRefl_sub (α : ι) (k : ℤ) (g x₀ : RootDualQ P) :
    dualFormQ (extAffAct (affRefl P α k) g - x₀) (extAffAct (affRefl P α k) g - x₀) -
      dualFormQ (g - x₀) (g - x₀) =
      (g (P.rootSpanMem ℤ α) - (k : ℚ)) * (x₀ (P.rootSpanMem ℤ α) - (k : ℚ)) *
        dualFormQ (evalCorootQ (P.flip.rootSpanMem ℤ α))
          (evalCorootQ (P.flip.rootSpanMem ℤ α)) := by
  let u := evalCorootQ (P.flip.rootSpanMem ℤ α)
  let c : ℚ := g (P.rootSpanMem ℤ α) - (k : ℚ)
  have h1 : extAffAct (affRefl P α k) g - x₀ = (g - x₀) - c • u := by
    rw [extAffAct_affRefl]; abel
  have hexp : ∀ a b : RootDualQ P,
      dualFormQ (a - b) (a - b) = dualFormQ a a - 2 * dualFormQ a b + dualFormQ b b := fun a b => by
    rw [sub_eq_add_neg, dualFormQ_add_left, dualFormQ_add_right, dualFormQ_add_right,
      dualFormQ_neg_right, dualFormQ_symm (-b) a, dualFormQ_neg_right,
      dualFormQ_neg_right, dualFormQ_symm (-b) b, dualFormQ_neg_right]
    ring
  rw [h1, hexp (g - x₀) (c • u), dualFormQ_smul_right, dualFormQ_smul_left, dualFormQ_smul_right]
  have h2 := two_mul_dualFormQ_evalCorootQ (g - x₀) α
  change 2 * dualFormQ (g - x₀) u = (g (P.rootSpanMem ℤ α) - x₀ (P.rootSpanMem ℤ α)) * dualFormQ u u at h2
  calc dualFormQ (g - x₀) (g - x₀) - 2 * (c * dualFormQ (g - x₀) u) + c * (c * dualFormQ u u) -
        dualFormQ (g - x₀) (g - x₀)
      = -c * (2 * dualFormQ (g - x₀) u) + c ^ 2 * dualFormQ u u := by ring
    _ = -c * ((g (P.rootSpanMem ℤ α) - x₀ (P.rootSpanMem ℤ α)) * dualFormQ u u) +
          c ^ 2 * dualFormQ u u := by rw [h2]
    _ = c * (x₀ (P.rootSpanMem ℤ α) - (k : ℚ)) * dualFormQ u u := by dsimp only [c]; ring

lemma affRefl_conj (u : ExtendedAffineWeyl P) (α : ι) (k : ℤ) :
    u * affRefl P α k * u⁻¹ =
      affRefl P (u.w.1.indexEquiv α) (k + P.toLinearMap (P.root (u.w.1.indexEquiv α)) u.t) := by
  let β := u.w.1.indexEquiv α
  apply ExtendedAffineWeyl.ext
  · simp only [ExtendedAffineWeyl.mul_w, ExtendedAffineWeyl.inv_w, affRefl]
    exact weylRefl_conj u.w α
  · simp only [ExtendedAffineWeyl.mul_t, ExtendedAffineWeyl.mul_w, ExtendedAffineWeyl.inv_t, affRefl]
    have h1 : weylActY (u.w * weylRefl P α) (-weylActY u.w⁻¹ u.t) =
        -weylActY (weylRefl P β) u.t := by
      rw [weylActY_neg, ← weylActY_mul, weylRefl_conj u.w α]
    rw [h1, weylActY_zsmul, weylActY_coroot, weylActY_refl]
    change u.t + k • P.coroot β + -(u.t - P.toLinearMap (P.root β) u.t • P.coroot β) =
      (k + P.toLinearMap (P.root β) u.t) • P.coroot β
    rw [add_zsmul]; abel

/-! ### General closed and open fundamental alcoves -/

/-- The closed fundamental alcove for an arbitrary finite reduced `P` with base `b`:
`{f : RootDualQ P | ∀ α > 0, 0 ≤ f(α) ≤ 1}`. -/
def closedAlcove (b : P.Base) : Set (RootDualQ P) :=
  {f | ∀ α : ι, b.IsPos α → 0 ≤ f (P.rootSpanMem ℤ α) ∧ f (P.rootSpanMem ℤ α) ≤ 1}

/-- The open fundamental alcove for `b`: `{f : RootDualQ P | ∀ α > 0, 0 < f(α) < 1}`. -/
def openAlcove (b : P.Base) : Set (RootDualQ P) :=
  {f | ∀ α : ι, b.IsPos α → 0 < f (P.rootSpanMem ℤ α) ∧ f (P.rootSpanMem ℤ α) < 1}

omit [Finite ι] [RootPairing.IsReduced P] in
lemma openAlcove_subset_closedAlcove (b : P.Base) : openAlcove b ⊆ closedAlcove b :=
  fun _ hf α hα => ⟨le_of_lt (hf α hα).1, le_of_lt (hf α hα).2⟩

/-- Wall characterisation of `closedAlcove b`: simple walls `0 ≤ f(α_j)` and highest-root walls
`f(θ_C) ≤ 1` for every irreducible component `C : Component b`. -/
lemma mem_closedAlcove_iff (b : P.Base) (f : RootDualQ P) :
    f ∈ closedAlcove b ↔
      (∀ j : b.support, 0 ≤ f (P.rootSpanMem ℤ j.1)) ∧
      (∀ C : Component b, f (P.rootSpanMem ℤ (highestRootOfComp b C)) ≤ 1) := by
  classical
  constructor
  · intro hf
    exact ⟨fun j => (hf j.1 (b.isPos_of_mem_support j.2)).1,
      fun C => (hf (highestRootOfComp b C) (isPos_highestRootOfComp b C)).2⟩
  · rintro ⟨hsimp, hhigh⟩ α hα
    have hα_sum : P.rootSpanMem ℤ α = ∑ j : b.support, rootCoeff b α j • P.rootSpanMem ℤ j.1 :=
      Subtype.ext (by simp only [Submodule.coe_sum, SetLike.val_smul]; exact root_eq_sum_rootCoeff b α)
    have hfα : f (P.rootSpanMem ℤ α) =
        ∑ j : b.support, (rootCoeff b α j : ℚ) * f (P.rootSpanMem ℤ j.1) := by
      rw [hα_sum, map_sum]; simp only [map_zsmul, zsmul_eq_mul]
    constructor
    · rw [hfα]
      refine Finset.sum_nonneg fun j _ =>
        mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b hα j) (hsimp j)
    · let C := compOfRoot b α
      let θ := highestRootOfComp b C
      have hθ_sum : P.rootSpanMem ℤ θ = ∑ j : b.support, rootCoeff b θ j • P.rootSpanMem ℤ j.1 :=
        Subtype.ext (by simp only [Submodule.coe_sum, SetLike.val_smul]; exact root_eq_sum_rootCoeff b θ)
      have hfθ : f (P.rootSpanMem ℤ θ) =
          ∑ j : b.support, (rootCoeff b θ j : ℚ) * f (P.rootSpanMem ℤ j.1) := by
        rw [hθ_sum, map_sum]; simp only [map_zsmul, zsmul_eq_mul]
      refine le_trans ?_ (hhigh C)
      rw [hfα, hfθ]
      refine Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hsimp j)
      have hle : rootCoeff b α j ≤ rootCoeff b θ j := by
        by_cases hjC : Quotient.mk (cartanSetoid b) j = C
        · exact rootCoeff_le_highestRootOfComp b (show α ∈ compRoots b C from rfl) j
        · rw [rootCoeff_eq_zero_of_comp_ne b (i := α) hjC,
            rootCoeff_eq_zero_of_comp_ne b (i := θ) (by rw [highestRootOfComp_mem b C]; exact hjC)]
      exact_mod_cast hle

/-- The open fundamental alcove is always nonempty (even when `ι = ∅` or `P` is reducible). -/
theorem openAlcove_nonempty (b : P.Base) : (openAlcove b).Nonempty := by
  classical
  let : Fintype (Component b) := Fintype.ofFinite _
  let H : ℕ := (∑ C : Component b, (b.height (highestRootOfComp b C)).toNat) + 1
  have hH_pos : (0 : ℚ) < (H : ℚ) := Nat.cast_pos.mpr (by omega)
  let x₀ : RootDualQ P :=
    b.toWeightBasisInt.constr ℤ fun _ : b.support => (1 / (H : ℚ))
  have hx₀_simple : ∀ j : b.support, x₀ (P.rootSpanMem ℤ j.1) = 1 / (H : ℚ) := fun j => by
    have hj : P.rootSpanMem ℤ j.1 = b.toWeightBasisInt j :=
      Subtype.ext (RootPairing.Base.coe_toWeightBasisInt_apply b j).symm
    rw [hj]; exact b.toWeightBasisInt.constr_basis ℤ _ j
  refine ⟨x₀, fun α hα => ?_⟩
  have hα_sum : P.rootSpanMem ℤ α = ∑ j : b.support, rootCoeff b α j • P.rootSpanMem ℤ j.1 :=
    Subtype.ext (by simp only [Submodule.coe_sum, SetLike.val_smul]; exact root_eq_sum_rootCoeff b α)
  have hx₀_α : x₀ (P.rootSpanMem ℤ α) = (b.height α : ℚ) / (H : ℚ) := by
    rw [hα_sum, map_sum]
    simp only [map_zsmul, zsmul_eq_mul, hx₀_simple, mul_one_div, ← Finset.sum_div]
    congr 1
    rw [height_eq_sum_rootCoeff b α, Int.cast_sum]
  rw [hx₀_α]
  constructor
  · exact div_pos (by exact_mod_cast hα) hH_pos
  · rw [div_lt_one hH_pos]
    let C := compOfRoot b α
    let θ := highestRootOfComp b C
    have hle_ht : b.height α ≤ b.height θ := by
      rw [height_eq_sum_rootCoeff b α, height_eq_sum_rootCoeff b θ]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hjC : Quotient.mk (cartanSetoid b) j = C
      · exact rootCoeff_le_highestRootOfComp b (show α ∈ compRoots b C from rfl) j
      · rw [rootCoeff_eq_zero_of_comp_ne b (i := α) hjC,
          rootCoeff_eq_zero_of_comp_ne b (i := θ) (by rw [highestRootOfComp_mem b C]; exact hjC)]
    have hθ_nn : 0 ≤ b.height θ := le_of_lt (isPos_highestRootOfComp b C)
    have hle_sum : (b.height θ).toNat ≤ ∑ C' : Component b, (b.height (highestRootOfComp b C')).toNat :=
      Finset.single_le_sum (f := fun C' : Component b => (b.height (highestRootOfComp b C')).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ C)
    have hlt_Z : b.height α < (H : ℤ) := by
      have h1 : ((b.height θ).toNat : ℤ) = b.height θ := Int.toNat_of_nonneg hθ_nn
      dsimp only [H]; omega
    exact_mod_cast hlt_Z

/-- **General discrete alcove minimisation**: for any finite reduced `P` (not necessarily
irreducible) and any `f : RootDualQ P`, there exists `u ∈ affineWeylSubgroup P` such that
`extAffAct u f ∈ closedAlcove b`. -/
theorem exists_mem_closedAlcove_general (b : P.Base) (f : RootDualQ P) :
    ∃ u ∈ affineWeylSubgroup P, extAffAct u f ∈ closedAlcove b := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := openAlcove_nonempty b
  -- Find a common denominator `D > 0` clearing denominators of `f` and `x₀` on `P.rootSpan ℤ`.
  let qf : ℕ := ∏ j : b.support, (f (P.rootSpanMem ℤ j.1)).den
  let qx : ℕ := ∏ j : b.support, (x₀ (P.rootSpanMem ℤ j.1)).den
  have hqf_pos : 0 < qf := Finset.prod_pos fun j _ => (f (P.rootSpanMem ℤ j.1)).pos
  have hqx_pos : 0 < qx := Finset.prod_pos fun j _ => (x₀ (P.rootSpanMem ℤ j.1)).pos
  have hclear : ∀ (g : RootDualQ P) (qg : ℕ),
      (∀ j : b.support, (g (P.rootSpanMem ℤ j.1)).den ∣ qg) →
      ∀ x : P.rootSpan ℤ, ∃ z : ℤ, (qg : ℚ) * g x = (z : ℚ) := by
    intro g qg hqg x
    rw [← b.toWeightBasisInt.sum_repr x, map_sum, Finset.mul_sum]
    have hterm : ∀ j : b.support, ∃ z : ℤ,
        (qg : ℚ) * g (b.toWeightBasisInt.repr x j • b.toWeightBasisInt j) = (z : ℚ) := by
      intro j
      rw [map_zsmul]
      have hj : b.toWeightBasisInt j = P.rootSpanMem ℤ j.1 :=
        Subtype.ext (RootPairing.Base.coe_toWeightBasisInt_apply b j)
      rw [hj, zsmul_eq_mul]
      have hdvd := hqg j
      generalize g (P.rootSpanMem ℤ j.1) = r at hdvd ⊢
      refine ⟨b.toWeightBasisInt.repr x j * r.num * (qg / r.den : ℕ), ?_⟩
      have hmulQ : ((qg / r.den : ℕ) : ℚ) * (r.den : ℚ) = (qg : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_mul : (r.den : ℚ) * r = (r.num : ℚ) := by
        conv_lhs => rhs; rw [← Rat.num_div_den r]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)
      have hqr : (qg : ℚ) * r = (r.num : ℚ) * ((qg / r.den : ℕ) : ℚ) := by
        calc (qg : ℚ) * r = ((qg / r.den : ℕ) : ℚ) * ((r.den : ℚ) * r) := by rw [← hmulQ]; ring
          _ = ((qg / r.den : ℕ) : ℚ) * (r.num : ℚ) := by rw [hden_mul]
          _ = (r.num : ℚ) * ((qg / r.den : ℕ) : ℚ) := by ring
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]
      calc (qg : ℚ) * ((b.toWeightBasisInt.repr x j : ℚ) * r)
          = (b.toWeightBasisInt.repr x j : ℚ) * ((qg : ℚ) * r) := by ring
        _ = (b.toWeightBasisInt.repr x j : ℚ) * ((r.num : ℚ) * ((qg / r.den : ℕ) : ℚ)) := by rw [hqr]
        _ = _ := by ring
    choose zs hzs using hterm
    exact ⟨∑ j : b.support, zs j, by rw [Int.cast_sum]; exact Finset.sum_congr rfl fun j _ => hzs j⟩
  let D : ℕ := qf * qx
  have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hqf_pos hqx_pos)
  have hnorm_nat : ∀ u ∈ affineWeylSubgroup P,
      ∃ N : ℕ, (D : ℚ) ^ 2 * dualFormQ (extAffAct u f - x₀) (extAffAct u f - x₀) = (N : ℚ) := by
    intro u _
    have hα_int : ∀ α : ι, ∃ z : ℤ, (D : ℚ) * ((extAffAct u f - x₀) (P.rootSpanMem ℤ α)) = (z : ℚ) := by
      intro α
      obtain ⟨zf, hzf⟩ := hclear f qf (fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
        (P.rootSpanMem ℤ (u.w⁻¹.1.indexEquiv α))
      obtain ⟨zx, hzx⟩ := hclear x₀ qx (fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
        (P.rootSpanMem ℤ α)
      refine ⟨(qx : ℤ) * zf + (D : ℤ) * P.toLinearMap (P.root α) u.t - (qf : ℤ) * zx, ?_⟩
      simp only [LinearMap.sub_apply, extAffAct_apply_root]
      have hD_cast : (D : ℚ) = (qf : ℚ) * (qx : ℚ) := by simp [D]
      push_cast
      calc (D : ℚ) * (f (P.rootSpanMem ℤ (u.w⁻¹.1.indexEquiv α)) +
            (P.toLinearMap (P.root α) u.t : ℚ) - x₀ (P.rootSpanMem ℤ α))
          = (qx : ℚ) * ((qf : ℚ) * f (P.rootSpanMem ℤ (u.w⁻¹.1.indexEquiv α))) +
            (D : ℚ) * (P.toLinearMap (P.root α) u.t : ℚ) -
            (qf : ℚ) * ((qx : ℚ) * x₀ (P.rootSpanMem ℤ α)) := by rw [hD_cast]; ring
        _ = (qx : ℚ) * (zf : ℚ) + (D : ℚ) * (P.toLinearMap (P.root α) u.t : ℚ) -
            (qf : ℚ) * (zx : ℚ) := by rw [hzf, hzx]
    choose zs hzs using hα_int
    refine ⟨∑ α : ι, (zs α).natAbs ^ 2, ?_⟩
    simp only [dualFormQ, Finset.mul_sum, Nat.cast_sum, Nat.cast_pow]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsq : ((zs α).natAbs : ℚ) ^ 2 = (zs α : ℚ) ^ 2 := by
      have hsqZ : ((zs α).natAbs : ℤ) ^ 2 = zs α ^ 2 := Int.natAbs_sq (zs α)
      calc ((zs α).natAbs : ℚ) ^ 2
          = ((((zs α).natAbs : ℤ) ^ 2 : ℤ) : ℚ) := by rw [Int.cast_pow, Int.cast_natCast]
        _ = ((zs α ^ 2 : ℤ) : ℚ) := by rw [hsqZ]
        _ = (zs α : ℚ) ^ 2 := by rw [Int.cast_pow]
    rw [hsq, ← hzs α]; ring
  let Pred : ℕ → Prop := fun N =>
    ∃ u ∈ affineWeylSubgroup P,
      (D : ℚ) ^ 2 * dualFormQ (extAffAct u f - x₀) (extAffAct u f - x₀) = (N : ℚ)
  have hex_Pred : ∃ N, Pred N := by
    obtain ⟨N, hN⟩ := hnorm_nat 1 (one_mem _)
    exact ⟨N, 1, one_mem _, hN⟩
  obtain ⟨u, hu_mem, hu_min⟩ := Nat.find_spec hex_Pred
  let g := extAffAct u f
  have hmin : ∀ u' ∈ affineWeylSubgroup P,
      dualFormQ (g - x₀) (g - x₀) ≤ dualFormQ (extAffAct u' f - x₀) (extAffAct u' f - x₀) := by
    intro u' hu'
    obtain ⟨N', hN'⟩ := hnorm_nat u' hu'
    have hleQ : ((Nat.find hex_Pred : ℕ) : ℚ) ≤ (N' : ℚ) :=
      Nat.cast_le.mpr (Nat.find_min' hex_Pred ⟨u', hu', hN'⟩)
    rw [← hu_min, ← hN'] at hleQ
    exact le_of_mul_le_mul_left hleQ (pow_pos hD_pos 2)
  refine ⟨u, hu_mem, (mem_closedAlcove_iff b g).mpr ⟨fun j => ?_, fun C => ?_⟩⟩
  · -- Simple wall `0 ≤ g(α_j)` via `affRefl P j.1 0`.
    have hle := hmin (affRefl P j.1 0 * u) ((affineWeylSubgroup P).mul_mem (affRefl_mem_affineWeyl j.1 0) hu_mem)
    rw [extAffAct_mul] at hle
    have hdiff := dualFormQ_affRefl_sub j.1 0 g x₀
    have hpos_x : 0 < x₀ (P.rootSpanMem ℤ j.1) := (hx₀ j.1 (b.isPos_of_mem_support j.2)).1
    have hpos_u : 0 < dualFormQ (evalCorootQ (P.flip.rootSpanMem ℤ j.1))
        (evalCorootQ (P.flip.rootSpanMem ℤ j.1)) := dualFormQ_evalCorootQ_pos j.1
    have hprod : 0 < x₀ (P.rootSpanMem ℤ j.1) * dualFormQ (evalCorootQ (P.flip.rootSpanMem ℤ j.1))
        (evalCorootQ (P.flip.rootSpanMem ℤ j.1)) := mul_pos hpos_x hpos_u
    simp only [Int.cast_zero, sub_zero] at hdiff
    nlinarith
  · -- Highest-root wall `g(θ_C) ≤ 1` via `affRefl P θ_C 1`.
    let θ := highestRootOfComp b C
    have hle := hmin (affRefl P θ 1 * u) ((affineWeylSubgroup P).mul_mem (affRefl_mem_affineWeyl θ 1) hu_mem)
    rw [extAffAct_mul] at hle
    have hdiff := dualFormQ_affRefl_sub θ 1 g x₀
    have hlt_x : x₀ (P.rootSpanMem ℤ θ) < 1 := (hx₀ θ (isPos_highestRootOfComp b C)).2
    have hpos_u : 0 < dualFormQ (evalCorootQ (P.flip.rootSpanMem ℤ θ))
        (evalCorootQ (P.flip.rootSpanMem ℤ θ)) := dualFormQ_evalCorootQ_pos θ
    have hneg_prod : (x₀ (P.rootSpanMem ℤ θ) - 1) * dualFormQ (evalCorootQ (P.flip.rootSpanMem ℤ θ))
        (evalCorootQ (P.flip.rootSpanMem ℤ θ)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hpos_u
    simp only [Int.cast_one] at hdiff
    nlinarith

/-! ### No nonzero coroot-lattice element maps into `closedAlcove b` -/

/-- **Cartan matrix integrality obstruction**: for every canonical simple Dynkin type `t`, no
integer vector `v` satisfies `t.cartanMatrix *ᵥ v = e_{i₀}` for a vertex `i₀` with
`t.highestRootCoeff i₀ = 1` (equivalently, no fundamental coweight dual to a cominuscule simple
root lies in the coroot lattice). -/
lemma not_exists_cartan_mulVec_single_of_highestRootCoeff_eq_one
    {t : SimpleDynkinType} (hcan : t.IsCanonical) (i₀ : Fin t.rank)
    (h1 : t.highestRootCoeff i₀ = 1) (v : Fin t.rank → ℤ)
    (hv : ∀ i : Fin t.rank, (t.cartanMatrix *ᵥ v) i = if i = i₀ then 1 else 0) : False := by
  -- Helper: dot product `(u ᵥ* M) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) = u i₀`.
  have hdot : ∀ u : Fin t.rank → ℤ, (u ᵥ* t.cartanMatrix) ⬝ᵥ v = u i₀ := fun u => by
    rw [← Matrix.dotProduct_mulVec]
    simp only [dotProduct]
    simp_rw [hv, mul_ite, mul_one, mul_zero]
    simp
  cases t with
  | G2 =>
    dsimp only [SimpleDynkinType.rank] at i₀ h1
    fin_cases i₀ <;> exact absurd h1 (by decide)
  | F4 =>
    dsimp only [SimpleDynkinType.rank] at i₀ h1
    fin_cases i₀ <;> exact absurd h1 (by decide)
  | E8 =>
    dsimp only [SimpleDynkinType.rank] at i₀ h1
    fin_cases i₀ <;> exact absurd h1 (by decide)
  | E6 =>
    dsimp only [SimpleDynkinType.rank] at i₀ h1 v hv hdot
    let u : Fin 6 → ℤ := ![4, 3, 5, 6, 4, 2]
    have hu : u ᵥ* CartanMatrix.E 6 = ![3, 0, 0, 0, 0, 0] := by decide
    have hval : (u ᵥ* CartanMatrix.E 6) ⬝ᵥ v = u i₀ := hdot u
    rw [hu] at hval
    have h3 : (3 : ℤ) * v 0 = u i₀ := by
      simpa [dotProduct, Fin.sum_univ_six] using hval
    fin_cases i₀ <;>
      (try exact absurd h1 (by decide)) <;>
      (have hmod := congrArg (· % 3) h3; rw [Int.mul_emod_right] at hmod; revert hmod; dsimp [u]; decide)
  | E7 =>
    dsimp only [SimpleDynkinType.rank] at i₀ h1 v hv hdot
    let u : Fin 7 → ℤ := ![2, 3, 4, 6, 5, 4, 3]
    have hu : u ᵥ* CartanMatrix.E 7 = ![0, 0, 0, 0, 0, 0, 2] := by decide
    have hval : (u ᵥ* CartanMatrix.E 7) ⬝ᵥ v = u i₀ := hdot u
    rw [hu] at hval
    have h2 : (2 : ℤ) * v 6 = u i₀ := by
      simpa [dotProduct, Fin.sum_univ_seven] using hval
    fin_cases i₀ <;> try exact absurd h1 (by decide)
    have hmod := congrArg (· % 2) h2
    rw [Int.mul_emod_right] at hmod
    revert hmod; dsimp [u]; decide
  | A n =>
    dsimp only [SimpleDynkinType.rank] at i₀ h1 v hv hdot
    have hn : 1 ≤ n := hcan
    let u : Fin n → ℤ := fun i => (i.val + 1 : ℤ)
    have hu : ∀ j : Fin n, (u ᵥ* CartanMatrix.A n) j =
        if j.val = n - 1 then (n + 1 : ℤ) else 0 := by
      intro j
      change ∑ i : Fin n, u i * CartanMatrix.A n i j = _
      have hA : ∀ i : Fin n, CartanMatrix.A n i j =
          if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 :=
        fun _ => rfl
      -- Split off `i = j`, `i = j - 1` (if `0 < j`), `i = j + 1` (if `j + 1 < n`).
      have hsupp : ∀ i : Fin n, u i * CartanMatrix.A n i j =
          (if i = j then 2 * u j else 0) +
          (if i.val + 1 = j.val then -u i else 0) +
          (if j.val + 1 = i.val then -u i else 0) := by
        intro i; rw [hA i]
        by_cases hij : i = j
        · subst hij; simp; ring
        · by_cases h1 : i.val + 1 = j.val
          · have h2 : ¬ j.val + 1 = i.val := by omega
            simp [hij, h1, h2]
          · by_cases h2 : j.val + 1 = i.val
            · simp [hij, h1, h2]
            · simp [hij, h1, h2]
      simp_rw [hsupp, Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin n, (if i = j then 2 * u j else 0) = 2 * u j := by simp
      have hs2 : ∑ i : Fin n, (if i.val + 1 = j.val then -u i else 0) =
          if 0 < j.val then -(j.val : ℤ) else 0 := by
        by_cases hj0 : 0 < j.val
        · rw [ite_eq_left hj0, Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin n)]
          · simp only [u, Nat.sub_add_cancel hj0, ↓reduceIte]; omega
          · intro i _ hi
            have : ¬ i.val + 1 = j.val := fun h => hi (Fin.ext (by dsimp; omega))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hj0]
          exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega)]
      have hs3 : ∑ i : Fin n, (if j.val + 1 = i.val then -u i else 0) =
          if j.val + 1 < n then -((j.val + 2 : ℕ) : ℤ) else 0 := by
        by_cases hj1 : j.val + 1 < n
        · rw [ite_eq_left hj1, Finset.sum_eq_single (⟨j.val + 1, hj1⟩ : Fin n)]
          · simp only [u, ↓reduceIte]; push_cast; ring
          · intro i _ hi
            have : ¬ j.val + 1 = i.val := fun h => hi (Fin.ext h.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hj1]
          exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega)]
      rw [hs1, hs2, hs3]
      dsimp only [u]
      split_ifs <;> omega
    have hval := hdot u
    change (u ᵥ* CartanMatrix.A n) ⬝ᵥ v = u i₀ at hval
    simp only [dotProduct] at hval
    simp_rw [hu] at hval
    have hsum : ∑ j : Fin n, (if j.val = n - 1 then (n + 1 : ℤ) else 0) * v j =
        (n + 1 : ℤ) * v ⟨n - 1, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · simp
      · intro j _ hj
        have : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hval
    dsimp only [u] at hval
    have hlt : i₀.val < n := i₀.isLt
    have hq : v ⟨n - 1, by omega⟩ ≤ 0 ∨ 1 ≤ v ⟨n - 1, by omega⟩ := by omega
    rcases hq with hle | hge
    · nlinarith
    · nlinarith
  | B n =>
    have hn : 2 ≤ n := hcan
    have hi₀ : i₀.val = 0 := by
      simp only [SimpleDynkinType.highestRootCoeff] at h1
      split_ifs at h1 with h
      · exact h
      · omega
    let u : Fin n → ℤ := fun i => if i.val % 2 = 0 then 1 else 0
    have hu_even : ∀ j : Fin n, (2 : ℤ) ∣ (u ᵥ* CartanMatrix.B n) j := by
      intro j
      change (2 : ℤ) ∣ ∑ i : Fin n, u i * CartanMatrix.B n i j
      by_cases hj_last : j.val = n - 1
      · -- Column `n - 1` of `B n` has every entry divisible by `2`.
        refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ (u i)
        simp only [CartanMatrix.B, Matrix.of_apply]
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          split_ifs with h1 h2
          · exact ⟨-1, by ring⟩
          · omega
          · exact dvd_zero 2
      · -- For `j < n - 1`, `B n i j` is `2` at `i = j`, `-1` at `i = j - 1` and `i = j + 1`, `0` elsewhere.
        have hcol : ∀ i : Fin n, u i * CartanMatrix.B n i j =
            (if i = j then 2 * u j else 0) +
            (if i.val + 1 = j.val then -u i else 0) +
            (if j.val + 1 = i.val then -u i else 0) := by
          intro i
          simp only [CartanMatrix.B, Matrix.of_apply]
          by_cases hij : i = j
          · subst hij; simp; ring
          · by_cases h1 : i.val + 1 = j.val
            · have h2 : ¬ j.val + 1 = i.val := by omega
              simp [hij, h1, hj_last, h2]
            · by_cases h2 : j.val + 1 = i.val
              · simp [hij, h1, h2]
              · simp [hij, h1, h2]
        simp_rw [hcol, Finset.sum_add_distrib]
        have hs1 : ∑ i : Fin n, (if i = j then 2 * u j else 0) = 2 * u j := by simp
        have hs2 : ∑ i : Fin n, (if i.val + 1 = j.val then -u i else 0) =
            if 0 < j.val then -u ⟨j.val - 1, by omega⟩ else 0 := by
          by_cases hj0 : 0 < j.val
          · rw [ite_eq_left hj0, Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin n)]
            · simp [Nat.sub_add_cancel hj0]
            · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext (by dsimp; omega)))]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hj0]
            exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega)]
        have hs3 : ∑ i : Fin n, (if j.val + 1 = i.val then -u i else 0) =
            -u ⟨j.val + 1, by omega⟩ := by
          rw [Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin n)]
          · simp
          · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1, hs2, hs3]
        by_cases hj0 : 0 < j.val
        · rw [ite_eq_left hj0]
          have hpar : (j.val - 1) % 2 = (j.val + 1) % 2 := by omega
          have hueq : u ⟨j.val - 1, by omega⟩ = u ⟨j.val + 1, by omega⟩ := by
            simp only [u, hpar]
          rw [hueq]
          exact ⟨u j - u ⟨j.val + 1, by omega⟩, by ring⟩
        · rw [ite_eq_right hj0]
          have hj_eq : j.val = 0 := by omega
          have hu1 : u ⟨j.val + 1, by omega⟩ = 0 := by simp [u, hj_eq]
          rw [hu1]
          exact ⟨u j, by ring⟩
    have hval := hdot u
    have hdvd : (2 : ℤ) ∣ u i₀ := by
      rw [← hval, dotProduct]
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hu_even j) (v j)
    have hui₀ : u i₀ = 1 := by simp [u, hi₀]
    rw [hui₀] at hdvd
    omega
  | C n =>
    dsimp only [SimpleDynkinType.rank] at i₀ h1 v hv hdot
    have hn : 3 ≤ n := hcan
    have hi₀ : i₀.val = n - 1 := by
      simp only [SimpleDynkinType.highestRootCoeff] at h1
      split_ifs at h1 with h
      · exact h
      · omega
    -- Row `n - 1` of `C n` has every entry even.
    have hrow_even : (2 : ℤ) ∣ (CartanMatrix.C n *ᵥ v) i₀ := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ (v j)
      simp only [CartanMatrix.C, Matrix.of_apply]
      by_cases hij : i₀ = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, hi₀]
        have hnot1 : ¬ (n - 1 + 1 = j.val) := by omega
        rw [ite_eq_right hnot1]
        by_cases h2 : j.val + 1 = n - 1
        · rw [ite_eq_left h2]; exact ⟨-1, by ring⟩
        · rw [ite_eq_right h2]; exact dvd_zero 2
    have h1' : (CartanMatrix.C n *ᵥ v) i₀ = 1 :=
      (hv i₀).trans (ite_eq_left rfl)
    rw [h1'] at hrow_even
    omega
  | D n =>
    dsimp only [SimpleDynkinType.rank] at i₀ h1 v hv hdot
    have hn : 4 ≤ n := hcan
    have hi₀_cases : i₀.val = 0 ∨ i₀.val = n - 2 ∨ i₀.val = n - 1 := by
      simp only [SimpleDynkinType.highestRootCoeff] at h1
      split_ifs at h1 with h
      · exact h
      · omega
    rcases hi₀_cases with hi₀ | hi₀
    · -- Case `i₀ = 0`: `u = (2, 4, ..., 2(n-2), n, n-2)` gives `u ᵥ* D n = 4 • e_{n-2}`, so `4 ∣ 2`.
      let u : Fin n → ℤ := fun i =>
        if i.val < n - 2 then 2 * (i.val + 1 : ℤ)
        else if i.val = n - 2 then (n : ℤ) else (n - 2 : ℤ)
      have hu : ∀ j : Fin n, (u ᵥ* CartanMatrix.DBourbaki n) j = if j.val = n - 2 then 4 else 0 := by
        intro j
        change ∑ i : Fin n, u i * CartanMatrix.DBourbaki n i j = _
        have hn2 : ¬ n ≤ 2 := by omega
        -- Split by `j.val`: `< n - 3`, `= n - 3`, `= n - 2`, `= n - 1`
        by_cases hj1 : j.val = n - 2
        · rw [ite_eq_left hj1]
          have hterm : ∀ i : Fin n, u i * CartanMatrix.DBourbaki n i j =
              (if i = j then 2 * u j else 0) + (if i.val = n - 3 then -u i else 0) := by
            intro i
            simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hn2, ↓reduceIte]
            by_cases hij : i = j
            · subst hij; simp [show ¬ i.val = n - 3 by omega]; ring
            · by_cases hi3 : i.val = n - 3
              · simp [hij, hi3, hj1]; omega
              · have hcond : ¬ (i.val + 1 = j.val ∧ j.val + 2 < n) ∧
                    ¬ (j.val + 1 = i.val ∧ i.val + 2 < n) ∧
                    ¬ (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∧
                    ¬ (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by omega
                simp [hij, hi3, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2]
          simp_rw [hterm, Finset.sum_add_distrib]
          have hs1 : ∑ i : Fin n, (if i = j then 2 * u j else 0) = 2 * u j := by simp
          have hs2 : ∑ i : Fin n, (if i.val = n - 3 then -u i else 0) = -u ⟨n - 3, by omega⟩ := by
            rw [Finset.sum_eq_single (⟨n - 3, by omega⟩ : Fin n)]
            · simp
            · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext h))]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hs1, hs2]
          have huj : u j = (n : ℤ) := by simp [u, hj1]
          have hu3 : u ⟨n - 3, by omega⟩ = 2 * ((n - 3 : ℕ) + 1 : ℤ) := by
            simp only [u, ite_eq_left (by omega : n - 3 < n - 2)]
          rw [huj, hu3]; omega
        · by_cases hj2 : j.val = n - 1
          · rw [ite_eq_right hj1]
            have hterm : ∀ i : Fin n, u i * CartanMatrix.DBourbaki n i j =
                (if i = j then 2 * u j else 0) + (if i.val = n - 3 then -u i else 0) := by
              intro i
              simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hn2, ↓reduceIte]
              by_cases hij : i = j
              · subst hij; simp [show ¬ i.val = n - 3 by omega]; ring
              · by_cases hi3 : i.val = n - 3
                · simp [hij, hi3, hj2]; omega
                · have hcond : ¬ (i.val + 1 = j.val ∧ j.val + 2 < n) ∧
                      ¬ (j.val + 1 = i.val ∧ i.val + 2 < n) ∧
                      ¬ (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∧
                      ¬ (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by omega
                  simp [hij, hi3, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2]
            simp_rw [hterm, Finset.sum_add_distrib]
            have hs1 : ∑ i : Fin n, (if i = j then 2 * u j else 0) = 2 * u j := by simp
            have hs2 : ∑ i : Fin n, (if i.val = n - 3 then -u i else 0) = -u ⟨n - 3, by omega⟩ := by
              rw [Finset.sum_eq_single (⟨n - 3, by omega⟩ : Fin n)]
              · simp
              · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext h))]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hs1, hs2]
            have huj : u j = (n - 2 : ℤ) := by
              simp only [u, ite_eq_right (by omega : ¬ j.val < n - 2), ite_eq_right hj1]
            have hu3 : u ⟨n - 3, by omega⟩ = 2 * ((n - 3 : ℕ) + 1 : ℤ) := by
              simp only [u, ite_eq_left (by omega : n - 3 < n - 2)]
            rw [huj, hu3]; omega
          · by_cases hj3 : j.val = n - 3
            · rw [ite_eq_right hj1]
              have hterm : ∀ i : Fin n, u i * CartanMatrix.DBourbaki n i j =
                  (if i = j then 2 * u j else 0) +
                  (if i.val + 1 = j.val then -u i else 0) +
                  (if i.val = n - 2 then -u i else 0) +
                  (if i.val = n - 1 then -u i else 0) := by
                intro i
                simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hn2, ↓reduceIte]
                by_cases hij : i = j
                · subst hij; simp [show ¬ i.val = n - 2 by omega,
                    show ¬ i.val = n - 1 by omega]; ring
                · by_cases h1 : i.val + 1 = j.val
                  · simp [hij, h1, show ¬ i.val = n - 2 by omega, show ¬ i.val = n - 1 by omega, hj3]; omega
                  · by_cases h2 : i.val = n - 2
                    · simp [hij, h2, hj3]; omega
                    · by_cases h3 : i.val = n - 1
                      · simp [hij, h3, hj3]; omega
                      · have hcond : ¬ (i.val + 1 = j.val ∧ j.val + 2 < n) ∧
                            ¬ (j.val + 1 = i.val ∧ i.val + 2 < n) ∧
                            ¬ (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∧
                            ¬ (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by omega
                        simp [hij, h1, h2, h3, hcond.2.1, hcond.2.2.1, hcond.2.2.2]
              simp_rw [hterm, Finset.sum_add_distrib]
              have hs1 : ∑ i : Fin n, (if i = j then 2 * u j else 0) = 2 * u j := by simp
              have hs2 : ∑ i : Fin n, (if i.val + 1 = j.val then -u i else 0) = -u ⟨n - 4, by omega⟩ := by
                rw [Finset.sum_eq_single (⟨n - 4, by omega⟩ : Fin n)]
                · simp [show n - 4 + 1 = j.val by omega]
                · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext (by dsimp; omega)))]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hs3 : ∑ i : Fin n, (if i.val = n - 2 then -u i else 0) = -u ⟨n - 2, by omega⟩ := by
                rw [Finset.sum_eq_single (⟨n - 2, by omega⟩ : Fin n)]
                · simp
                · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext h))]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hs4 : ∑ i : Fin n, (if i.val = n - 1 then -u i else 0) = -u ⟨n - 1, by omega⟩ := by
                rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
                · simp
                · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext h))]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hs1, hs2, hs3, hs4]
              have huj : u j = 2 * ((n - 3 : ℕ) + 1 : ℤ) := by
                simp only [u, ite_eq_left (by omega : j.val < n - 2), hj3]
              have hu4 : u ⟨n - 4, by omega⟩ = 2 * ((n - 4 : ℕ) + 1 : ℤ) := by
                simp only [u, ite_eq_left (by omega : n - 4 < n - 2)]
              have hu2 : u ⟨n - 2, by omega⟩ = (n : ℤ) := by
                simp only [u, ite_eq_right (by omega : ¬ n - 2 < n - 2), ↓reduceIte]
              have hu1 : u ⟨n - 1, by omega⟩ = (n - 2 : ℤ) := by
                simp only [u, ite_eq_right (by omega : ¬ n - 1 < n - 2), ite_eq_right (by omega : ¬ n - 1 = n - 2)]
              rw [huj, hu4, hu2, hu1]; omega
            · -- `j.val < n - 3`
              rw [ite_eq_right hj1]
              have hterm : ∀ i : Fin n, u i * CartanMatrix.DBourbaki n i j =
                  (if i = j then 2 * u j else 0) +
                  (if i.val + 1 = j.val then -u i else 0) +
                  (if j.val + 1 = i.val then -u i else 0) := by
                intro i
                simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hn2, ↓reduceIte]
                by_cases hij : i = j
                · subst hij; simp; ring
                · by_cases h1 : i.val + 1 = j.val
                  · simp [hij, h1, show ¬ j.val + 1 = i.val by omega]; omega
                  · by_cases h2 : j.val + 1 = i.val
                    · simp [hij, h1, h2]; omega
                    · have hcond : ¬ (i.val + 1 = j.val ∧ j.val + 2 < n) ∧
                          ¬ (j.val + 1 = i.val ∧ i.val + 2 < n) ∧
                          ¬ (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∧
                          ¬ (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by omega
                      simp [hij, h1, h2, hcond.2.2.1, hcond.2.2.2]
              simp_rw [hterm, Finset.sum_add_distrib]
              have hs1 : ∑ i : Fin n, (if i = j then 2 * u j else 0) = 2 * u j := by simp
              have hs2 : ∑ i : Fin n, (if i.val + 1 = j.val then -u i else 0) =
                  if 0 < j.val then -u ⟨j.val - 1, by omega⟩ else 0 := by
                by_cases hj0 : 0 < j.val
                · rw [ite_eq_left hj0, Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin n)]
                  · simp [Nat.sub_add_cancel hj0]
                  · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext (by dsimp; omega)))]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · rw [ite_eq_right hj0]
                  exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega)]
              have hs3 : ∑ i : Fin n, (if j.val + 1 = i.val then -u i else 0) =
                  -u ⟨j.val + 1, by omega⟩ := by
                rw [Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin n)]
                · simp
                · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext h.symm))]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hs1, hs2, hs3]
              have huj : u j = 2 * (j.val + 1 : ℤ) := by
                simp only [u, ite_eq_left (by omega : j.val < n - 2)]
              have hu_next : u ⟨j.val + 1, by omega⟩ = 2 * ((j.val + 1 : ℕ) + 1 : ℤ) := by
                simp only [u, ite_eq_left (by omega : j.val + 1 < n - 2)]
              by_cases hj0 : 0 < j.val
              · rw [ite_eq_left hj0]
                have hu_prev : u ⟨j.val - 1, by omega⟩ = 2 * ((j.val - 1 : ℕ) + 1 : ℤ) := by
                  simp only [u, ite_eq_left (by omega : j.val - 1 < n - 2)]
                rw [huj, hu_next, hu_prev]; omega
              · rw [ite_eq_right hj0, huj, hu_next]; omega
      have hval := hdot u
      change (u ᵥ* CartanMatrix.DBourbaki n) ⬝ᵥ v = u i₀ at hval
      simp only [dotProduct] at hval
      simp_rw [hu] at hval
      have hsum : ∑ j : Fin n, (if j.val = n - 2 then (4 : ℤ) else 0) * v j =
          4 * v ⟨n - 2, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨n - 2, by omega⟩ : Fin n)]
        · simp
        · intro j _ hj; rw [ite_eq_right (fun h => hj (Fin.ext h))]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hval
      have hui₀ : u i₀ = 2 := by simp [u, hi₀, show (0 : ℕ) < n - 2 by omega]
      rw [hui₀] at hval
      omega
    · -- Case `i₀ ∈ {n - 2, n - 1}`: `u = e_{n-2} + e_{n-1}` gives `2 ∣ (u ᵥ* D n)_j` for all `j`.
      let u : Fin n → ℤ := fun i => if i.val = n - 2 ∨ i.val = n - 1 then 1 else 0
      have hu_even : ∀ j : Fin n, (2 : ℤ) ∣ (u ᵥ* CartanMatrix.DBourbaki n) j := by
        intro j
        change (2 : ℤ) ∣ ∑ i : Fin n, u i * CartanMatrix.DBourbaki n i j
        have hsum : ∑ i : Fin n, u i * CartanMatrix.DBourbaki n i j =
            CartanMatrix.DBourbaki n ⟨n - 2, by omega⟩ j + CartanMatrix.DBourbaki n ⟨n - 1, by omega⟩ j := by
          have hsub : ∀ i : Fin n, u i * CartanMatrix.DBourbaki n i j =
              (if i = ⟨n - 2, by omega⟩ then CartanMatrix.DBourbaki n ⟨n - 2, by omega⟩ j else 0) +
              (if i = ⟨n - 1, by omega⟩ then CartanMatrix.DBourbaki n ⟨n - 1, by omega⟩ j else 0) := by
            intro i
            by_cases h1 : i = ⟨n - 2, by omega⟩
            · subst h1; simp [u, show ¬ n - 2 = n - 1 by omega]
            · by_cases h2 : i = ⟨n - 1, by omega⟩
              · subst h2; simp [u, h1]
              · have hu0 : u i = 0 := by
                  simp only [u]
                  exact ite_eq_right (fun h => h.elim (fun ha => h1 (Fin.ext ha)) (fun hb => h2 (Fin.ext hb)))
                simp [h1, h2, hu0]
          simp_rw [hsub, Finset.sum_add_distrib]
          simp
        rw [hsum]
        have hn2 : ¬ n ≤ 2 := by omega
        simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hn2, ↓reduceIte]
        by_cases hj1 : j.val = n - 2
        · have heq1 : (⟨n - 2, by omega⟩ : Fin n) = j := Fin.ext hj1.symm
          have hne2 : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [heq1, hne2, hj1]; omega
        · by_cases hj2 : j.val = n - 1
          · have hne1 : (⟨n - 2, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have heq2 : (⟨n - 1, by omega⟩ : Fin n) = j := Fin.ext hj2.symm
            simp [hne1, heq2, hj2]; omega
          · by_cases hj3 : j.val = n - 3
            · have hne1 : (⟨n - 2, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp [hne1, hne2, hj3]; omega
            · have hne1 : (⟨n - 2, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp only [hne1, hne2, ↓reduceIte]
              split_ifs <;> omega
      have hval := hdot u
      have hdvd : (2 : ℤ) ∣ u i₀ := by
        rw [← hval]
        simp only [dotProduct]
        exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hu_even j) (v j)
      have hui₀ : u i₀ = 1 := by simp [u, hi₀]
      rw [hui₀] at hdvd
      omega

omit [RootPairing.IsReduced P] in
/-- **Injectivity of `evalYQ P` on `P.corootSpan ℤ`**: if `t ∈ P.corootSpan ℤ` vanishes on
`P.rootSpan ℤ`, then `t = 0`. -/
lemma eq_zero_of_evalYQ_eq_zero_of_mem_corootSpan (b : P.Base) {t : Y}
    (ht : t ∈ P.corootSpan ℤ) (h0 : evalYQ P t = 0) : t = 0 := by
  classical
  let c : b.support → ℤ := fun j => b.flip.toWeightBasisInt.repr ⟨t, ht⟩ ⟨j.1, j.2⟩
  have ht_eq : t = ∑ j : b.support, c j • P.coroot j.1 := by
    have h := congrArg Subtype.val (b.flip.toWeightBasisInt.sum_repr ⟨t, ht⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcoe : (b.flip.toWeightBasisInt j).1 = P.coroot j.1 := by
      erw [RootPairing.Base.coe_toWeightBasisInt_apply]; rfl
    rw [hcoe]
  have hmul : b.cartanMatrix *ᵥ c = 0 := by
    ext j₀
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hpair : P.toLinearMap (P.root j₀.1) t = 0 := by
      have := congrArg (fun φ : RootDualQ P => φ (P.rootSpanMem ℤ j₀.1)) h0
      simp only [evalYQ_apply, LinearMap.zero_apply, Int.cast_eq_zero] at this
      exact this
    rw [ht_eq, map_sum] at hpair
    convert hpair using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
    congr 1
    change (algebraMap ℤ ℤ) (P.pairingIn ℤ j₀.1 j.1) = P.toLinearMap (P.root j₀.1) (P.coroot j.1)
    rw [P.algebraMap_pairingIn ℤ j₀.1 j.1, RootPairing.root_coroot_eq_pairing]
  have hdet_ne : b.cartanMatrix.det ≠ 0 := (isFiniteCartan_cartanMatrix_of_rootDatum P b).det_ne_zero
  have hc0 : c = 0 := by
    have h1 := congrArg (fun v => b.cartanMatrix.adjugate *ᵥ v) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    ext j
    have hj := congrFun h1 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left hdet_ne
  rw [ht_eq]
  exact Finset.sum_eq_zero fun j _ => by rw [hc0]; simp

/-- **Key alcove arithmetic theorem**: if `t ∈ P.corootSpan ℤ` satisfies
`evalYQ P t ∈ closedAlcove b`, then `t = 0`. -/
theorem eq_zero_of_evalCorootQ_mem_closedAlcove (b : P.Base) {t : Y}
    (ht : t ∈ P.corootSpan ℤ) (halc : evalYQ P t ∈ closedAlcove b) : t = 0 := by
  classical
  let c : b.support → ℤ := fun j => b.flip.toWeightBasisInt.repr ⟨t, ht⟩ ⟨j.1, j.2⟩
  have ht_eq : t = ∑ j : b.support, c j • P.coroot j.1 := by
    have h := congrArg Subtype.val (b.flip.toWeightBasisInt.sum_repr ⟨t, ht⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcoe : (b.flip.toWeightBasisInt j).1 = P.coroot j.1 := by
      erw [RootPairing.Base.coe_toWeightBasisInt_apply]; rfl
    rw [hcoe]
  by_contra ht0
  have hc_ne : ∃ j₁ : b.support, c j₁ ≠ 0 := by
    by_contra hall; push Not at hall
    exact ht0 (by rw [ht_eq]; exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul])
  obtain ⟨j₁, hj₁⟩ := hc_ne
  let C : Component b := Quotient.mk (cartanSetoid b) j₁
  let cC : compSupport b C → ℤ := fun j => c j.1
  have hmul_comp : ∀ j₀ : compSupport b C,
      (compCartan b C *ᵥ cC) j₀ = P.toLinearMap (P.root j₀.1.1) t := by
    intro j₀
    rw [ht_eq, map_sum]
    simp only [Matrix.mulVec, dotProduct, compCartan, Matrix.submatrix_apply, cC]
    let S : Finset b.support := Finset.univ.filter fun j => Quotient.mk (cartanSetoid b) j = C
    have hzero_out : ∀ j ∈ (Finset.univ : Finset b.support), j ∉ S →
        P.toLinearMap (P.root j₀.1.1) (c j • P.coroot j.1) = 0 := by
      intro j _ hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [map_zsmul, zsmul_eq_mul]
      have hpair0 : b.cartanMatrix j₀.1 j = 0 := by
        by_contra hne
        have hrel : cartanRel b j₀.1 j := Relation.ReflTransGen.single hne
        exact hj ((Quotient.sound hrel).symm.trans j₀.2)
      have hpeq : P.toLinearMap (P.root j₀.1.1) (P.coroot j.1) = b.cartanMatrix j₀.1 j := by
        rw [RootPairing.root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ j₀.1.1 j.1]; rfl
      rw [hpeq, hpair0, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ S) hzero_out]
    refine Finset.sum_bij (fun j _ => j.1)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
    congr 1
    change (algebraMap ℤ ℤ) (P.pairingIn ℤ j₀.1.1 j.1.1) = P.toLinearMap (P.root j₀.1.1) (P.coroot j.1.1)
    rw [P.algebraMap_pairingIn ℤ j₀.1.1 j.1.1, RootPairing.root_coroot_eq_pairing]
  -- `compCartan b C *ᵥ cC ≠ 0` since `cC ⟨j₁, rfl⟩ ≠ 0` and `(compCartan b C).det ≠ 0`.
  have hmv_ne : compCartan b C *ᵥ cC ≠ 0 := by
    intro h0
    have hdet : (compCartan b C).det ≠ 0 := (isFiniteCartan_compCartan b C).det_ne_zero
    have h1 := congrArg (fun v => (compCartan b C).adjugate *ᵥ v) h0
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    have h2 := congrFun h1 ⟨j₁, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    exact hj₁ ((mul_eq_zero.mp h2).resolve_left hdet)
  -- Every entry `P.toLinearMap (P.root j.1.1) t` is `≥ 0`, and their weighted sum with
  -- `rootCoeff b (highestRootOfComp b C)` is `≤ 1`.
  have hnn : ∀ j : compSupport b C, 0 ≤ (compCartan b C *ᵥ cC) j := fun j => by
    rw [hmul_comp j]
    have h := (halc j.1.1 (b.isPos_of_mem_support j.1.2)).1
    rw [evalYQ_apply] at h
    exact_mod_cast h
  obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : compSupport b C, (compCartan b C *ᵥ cC) j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hmv_ne (funext hall)
  have hj₀_pos : 1 ≤ (compCartan b C *ᵥ cC) j₀ := by have := hnn j₀; omega
  let θ := highestRootOfComp b C
  have hθ_le : P.toLinearMap (P.root θ) t ≤ 1 := by
    have h := (halc θ (isPos_highestRootOfComp b C)).2
    rw [evalYQ_apply] at h
    exact_mod_cast h
  have hθ_sum : P.toLinearMap (P.root θ) t =
      ∑ j : compSupport b C, rootCoeff b θ j.1 * (compCartan b C *ᵥ cC) j := by
    rw [root_eq_sum_rootCoeff b θ, map_sum, LinearMap.sum_apply]
    let S : Finset b.support := Finset.univ.filter fun j => Quotient.mk (cartanSetoid b) j = C
    have hout : ∀ j ∈ (Finset.univ : Finset b.support), j ∉ S →
        P.toLinearMap (rootCoeff b θ j • P.root j.1) t = 0 := by
      intro j _ hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [rootCoeff_eq_zero_of_comp_ne b (i := θ) (by rw [highestRootOfComp_mem b C]; exact hj),
        zero_smul, map_zero, LinearMap.zero_apply]
    rw [← Finset.sum_subset (Finset.subset_univ S) hout]
    refine (Finset.sum_bij (fun j _ => j.1)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ => ?_).symm
    rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hmul_comp j, Int.cast_id]
  have hcoeff_pos : ∀ j : compSupport b C, 1 ≤ rootCoeff b θ j.1 := fun j =>
    rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C) (isPos_highestRootOfComp b C)
      (pairing_highestRootOfComp_nonneg b C) j
  have hterm_nn : ∀ j : compSupport b C, 0 ≤ rootCoeff b θ j.1 * (compCartan b C *ᵥ cC) j := fun j =>
    mul_nonneg (by have := hcoeff_pos j; omega) (hnn j)
  -- Since `rootCoeff b θ j₀ ≥ 1`, `(compCartan b C *ᵥ cC) j₀ ≥ 1`, and the total sum `≤ 1`,
  -- we get `rootCoeff b θ j₀ = 1`, `(compCartan b C *ᵥ cC) j₀ = 1`, and `= 0` for all `j ≠ j₀`.
  have hj₀_term_le : rootCoeff b θ j₀.1 * (compCartan b C *ᵥ cC) j₀ ≤ 1 := by
    refine le_trans ?_ hθ_le
    rw [hθ_sum]
    exact Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ j₀)
  have hj₀_coeff : rootCoeff b θ j₀.1 = 1 := by
    have := hcoeff_pos j₀; nlinarith
  have hj₀_val : (compCartan b C *ᵥ cC) j₀ = 1 := by
    have := hcoeff_pos j₀; nlinarith
  have hother_zero : ∀ j : compSupport b C, j ≠ j₀ → (compCartan b C *ᵥ cC) j = 0 := by
    intro j hj
    have hpair_le : rootCoeff b θ j₀.1 * (compCartan b C *ᵥ cC) j₀ +
        rootCoeff b θ j.1 * (compCartan b C *ᵥ cC) j ≤ 1 := by
      refine le_trans ?_ hθ_le
      rw [hθ_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have h1 : rootCoeff b θ j.1 * (compCartan b C *ᵥ cC) j ≤
          ∑ k ∈ Finset.univ.erase j₀, rootCoeff b θ k.1 * (compCartan b C *ᵥ cC) k :=
        Finset.single_le_sum (fun k _ => hterm_nn k) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      linarith
    have := hcoeff_pos j; have := hnn j
    nlinarith
  -- Transport to `t_dyn := compDynkinType b C` via `σ := compEquiv b C`.
  let td := compDynkinType b C
  let σ : Fin td.rank ≃ compSupport b C := compEquiv b C
  let i₀ : Fin td.rank := σ.symm j₀
  have h1_td : td.highestRootCoeff i₀ = 1 := by
    have hcoeff := (highestRootOfComp_coeffs_eq b C).2 i₀
    simp only [i₀, σ, Equiv.apply_symm_apply] at hcoeff
    exact_mod_cast hcoeff.symm.trans hj₀_coeff
  let v : Fin td.rank → ℤ := fun i => cC (σ i)
  have hv : ∀ i : Fin td.rank, (td.cartanMatrix *ᵥ v) i = if i = i₀ then 1 else 0 := by
    intro i
    have hmat := compCartan_submatrix_compEquiv b C
    have hmul_eq : (td.cartanMatrix *ᵥ v) i = (compCartan b C *ᵥ cC) (σ i) := by
      rw [← hmat, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Fintype.sum_equiv σ _ _ fun k => ?_
      simp [Matrix.submatrix_apply, v, σ]
    rw [hmul_eq]
    by_cases hi : i = i₀
    · subst hi; simp [i₀, σ, hj₀_val]
    · rw [ite_eq_right hi]
      exact hother_zero (σ i) fun h => hi (σ.injective (by simpa [i₀, σ] using h))
  exact not_exists_cartan_mulVec_single_of_highestRootCoeff_eq_one
    (compDynkinType_isCanonical b C) i₀ h1_td v hv

/-- **Crucial alcove lemma**: if `u ∈ ExtendedAffineWeyl P` maps EVEN ONE point `x₀ ∈ openAlcove b`
into `openAlcove b`, then:
1. `evalYQ P u.t ∈ closedAlcove b`,
2. `u` maps all of `openAlcove b` into `openAlcove b`. -/
lemma extAffAct_openAlcove_of_mem_openAlcove (b : P.Base) (u : ExtendedAffineWeyl P)
    {x₀ : RootDualQ P} (hx₀ : x₀ ∈ openAlcove b) (hux₀ : extAffAct u x₀ ∈ openAlcove b) :
    evalYQ P u.t ∈ closedAlcove b ∧ ∀ x ∈ openAlcove b, extAffAct u x ∈ openAlcove b := by
  let := P.indexNeg
  have hstep : ∀ α : ι, b.IsPos α →
      (b.IsPos (u.w⁻¹.1.indexEquiv α) ∧ P.toLinearMap (P.root α) u.t = 0) ∨
      (¬ b.IsPos (u.w⁻¹.1.indexEquiv α) ∧ P.toLinearMap (P.root α) u.t = 1) := by
    intro α hα
    let β := u.w⁻¹.1.indexEquiv α
    let k := P.toLinearMap (P.root α) u.t
    have hux := hux₀ α hα
    rw [extAffAct_apply_root] at hux
    by_cases hβ : b.IsPos β
    · refine Or.inl ⟨hβ, ?_⟩
      have hxβ := hx₀ β hβ
      have hlt1 : (k : ℚ) < 1 := by linarith
      have hgt1 : (-1 : ℚ) < (k : ℚ) := by linarith
      have hltZ : k < 1 := by exact_mod_cast hlt1
      have hgtZ : -1 < k := by exact_mod_cast hgt1
      omega
    · refine Or.inr ⟨hβ, ?_⟩
      have hnegβ : b.IsPos (-β) := (RootPairing.Base.IsPos.neg_iff_not b β).mpr hβ
      have hxneg := hx₀ (-β) hnegβ
      have hxβ_neg : x₀ (P.rootSpanMem ℤ β) = -x₀ (P.rootSpanMem ℤ (-β)) := by
        have h1 : P.rootSpanMem ℤ (-β) = -P.rootSpanMem ℤ β := Subtype.ext (root_indexNeg P β)
        rw [h1, map_neg, neg_neg]
      have hlt2 : (k : ℚ) < 2 := by linarith
      have hgt0 : (0 : ℚ) < (k : ℚ) := by linarith
      have hltZ : k < 2 := by exact_mod_cast hlt2
      have hgtZ : 0 < k := by exact_mod_cast hgt0
      omega
  refine ⟨fun α hα => ?_, fun x hx α hα => ?_⟩
  · rw [evalYQ_apply]
    rcases hstep α hα with ⟨_, hk⟩ | ⟨_, hk⟩
    · rw [hk]; norm_num
    · rw [hk]; norm_num
  · rw [extAffAct_apply_root]
    rcases hstep α hα with ⟨hβ, hk⟩ | ⟨hβ, hk⟩
    · rw [hk, Int.cast_zero, add_zero]; exact hx _ hβ
    · rw [hk, Int.cast_one]
      have hnegβ : b.IsPos (-u.w⁻¹.1.indexEquiv α) := (RootPairing.Base.IsPos.neg_iff_not b _).mpr hβ
      have hxneg := hx _ hnegβ
      have hxβ_neg : x (P.rootSpanMem ℤ (u.w⁻¹.1.indexEquiv α)) =
          -x (P.rootSpanMem ℤ (-u.w⁻¹.1.indexEquiv α)) := by
        have h1 : P.rootSpanMem ℤ (-u.w⁻¹.1.indexEquiv α) = -P.rootSpanMem ℤ (u.w⁻¹.1.indexEquiv α) :=
          Subtype.ext (root_indexNeg P _)
        rw [h1, map_neg, neg_neg]
      constructor <;> linarith

/-- **Triviality of affine Weyl elements mapping `openAlcove b` into itself**:
if `u ∈ affineWeylSubgroup P` and `extAffAct u x₀ ∈ openAlcove b` for some `x₀ ∈ openAlcove b`,
then `u = 1`. -/
theorem eq_one_of_maps_openAlcove (b : P.Base) {u : ExtendedAffineWeyl P}
    (hu : u ∈ affineWeylSubgroup P) {x₀ : RootDualQ P}
    (hx₀ : x₀ ∈ openAlcove b) (hux₀ : extAffAct u x₀ ∈ openAlcove b) : u = 1 := by
  have hcl := (extAffAct_openAlcove_of_mem_openAlcove b u hx₀ hux₀).1
  have ht0 : u.t = 0 := eq_zero_of_evalCorootQ_mem_closedAlcove b (mem_affineWeylSubgroup.mp hu) hcl
  have hw_pos : ∀ α : ι, b.IsPos α → b.IsPos (u.w⁻¹.1.indexEquiv α) := by
    intro α hα
    have hux := hux₀ α hα
    rw [extAffAct_apply_root, ht0, map_zero, Int.cast_zero, add_zero] at hux
    by_contra hneg
    let := P.indexNeg
    have hpos_neg : b.IsPos (-u.w⁻¹.1.indexEquiv α) := (RootPairing.Base.IsPos.neg_iff_not b _).mpr hneg
    have h1 := (hx₀ _ hpos_neg).1
    have h2 : P.rootSpanMem ℤ (-u.w⁻¹.1.indexEquiv α) = -P.rootSpanMem ℤ (u.w⁻¹.1.indexEquiv α) :=
      Subtype.ext (root_indexNeg P _)
    rw [h2, map_neg] at h1
    linarith [hux.1]
  have hwinv : u.w⁻¹ = 1 := weylGroup_eq_one_of_forall_isPos b u.w⁻¹ hw_pos
  have hw1 : u.w = 1 := inv_eq_one.mp hwinv
  apply ExtendedAffineWeyl.ext
  · exact hw1
  · exact ht0

end AffineWeylTheory

end

end GroupScheme

end AlgebraicGeometry
