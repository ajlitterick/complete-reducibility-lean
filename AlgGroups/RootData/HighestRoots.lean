/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.Bases

/-!
# Irreducible components and highest roots of a root datum

The connected components of the Dynkin diagram (`Component`, `compCartan`, `compDynkinType`) and the highest root and highest coroot of each component.
-/

open Matrix

open scoped TensorProduct Matrix

open ReflectionParabolic

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Irreducible Components, Highest Root/Coroot, and Connection Index -/

section ComponentsAndHighestRoot

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootDatum ι X Y} (b : P.Base)

/-- The Cartan-matrix connectedness relation on simple roots `b.support`. -/
def cartanRel (i j : b.support) : Prop :=
  Relation.ReflTransGen (fun u v : b.support => b.cartanMatrix u v ≠ 0) i j

omit [Finite ι] in
lemma cartanRel_symm {i j : b.support} (h : cartanRel b i j) : cartanRel b j i := by
  induction h with
  | refl => exact .refl
  | @tail a c _ hac ih =>
    have hca : b.cartanMatrix c a ≠ 0 :=
      (not_iff_not.mpr b.cartanMatrix_apply_eq_zero_iff_symm).mp hac
    exact Relation.ReflTransGen.head hca ih

/-- Setoid of connected components of the Dynkin diagram of `b`. -/
def cartanSetoid : Setoid b.support where
  r := cartanRel b
  iseqv :=
    { refl := fun _ => .refl
      symm := fun h => cartanRel_symm b h
      trans := fun h1 h2 => h1.trans h2 }

/-- The type of irreducible components of a base `b`. -/
abbrev Component := Quotient (cartanSetoid b)

instance : Finite (Component b) := Quotient.finite _

/-- The simple-root indices belonging to component `C`. -/
abbrev compSupport (C : Component b) : Type _ :=
  {i : b.support // Quotient.mk (cartanSetoid b) i = C}

instance (C : Component b) : Nonempty (compSupport b C) := by
  obtain ⟨i, rfl⟩ := Quotient.exists_rep C
  exact ⟨⟨i, rfl⟩⟩

noncomputable instance (C : Component b) : Fintype (compSupport b C) :=
  Fintype.ofFinite _

/-- The Cartan submatrix on component `C`. -/
noncomputable def compCartan (C : Component b) : Matrix (compSupport b C) (compSupport b C) ℤ :=
  b.cartanMatrix.submatrix Subtype.val Subtype.val

lemma isFiniteCartan_compCartan [DecidableEq ι] (C : Component b) :
    (compCartan b C).IsFiniteCartan :=
  (isFiniteCartan_cartanMatrix_of_rootDatum P b).submatrix Subtype.val_injective

lemma isIndecomposable_compCartan (C : Component b) : (compCartan b C).IsIndecomposable := by
  rw [isIndecomposable_iff_reflTransGen]
  intro i j
  have hrel : cartanRel b i.1 j.1 := Quotient.exact (i.2.trans j.2.symm)
  have hstep : ∀ u v : b.support, cartanRel b u v →
      ∀ (hu : Quotient.mk (cartanSetoid b) u = C) (hv : Quotient.mk (cartanSetoid b) v = C),
        Relation.ReflTransGen (fun x y : compSupport b C => compCartan b C x y ≠ 0)
          ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | refl => intro hu hv; exact .refl
    | @tail a c hua hac ih =>
      intro hu hc
      have ha : Quotient.mk (cartanSetoid b) a = C := (Quotient.sound hua).symm.trans hu
      exact (ih hu ha).tail hac
  exact hstep i.1 j.1 hrel i.2 j.2

/-- The unique canonical `SimpleDynkinType` of irreducible component `C`. -/
noncomputable def compDynkinType (C : Component b) : SimpleDynkinType :=
  letI : DecidableEq ι := Classical.decEq _
  ((isFiniteCartan_compCartan b C).existsUnique_canonical_type
    (isIndecomposable_compCartan b C)).choose

lemma compDynkinType_spec (C : Component b) :
    (compDynkinType b C).IsCanonical ∧
    ∃ e : Fin (compDynkinType b C).rank ≃ compSupport b C,
      (compCartan b C).submatrix e e = (compDynkinType b C).cartanMatrix := by
  have : DecidableEq ι := Classical.decEq _
  exact ((isFiniteCartan_compCartan b C).existsUnique_canonical_type
    (isIndecomposable_compCartan b C)).choose_spec.1

/-- An explicit index equivalence `Fin (t.rank) ≃ compSupport b C` realising the canonical Cartan
matrix of component `C`. -/
noncomputable def compEquiv (C : Component b) :
    Fin (compDynkinType b C).rank ≃ compSupport b C :=
  (compDynkinType_spec b C).2.choose

lemma compCartan_submatrix_compEquiv (C : Component b) :
    (compCartan b C).submatrix (compEquiv b C) (compEquiv b C) =
      (compDynkinType b C).cartanMatrix :=
  (compDynkinType_spec b C).2.choose_spec

lemma compDynkinType_isCanonical (C : Component b) : (compDynkinType b C).IsCanonical :=
  (compDynkinType_spec b C).1

/-- The `ℤ`-coordinates of a root `i : ι` in the simple-root basis `b.toWeightBasisInt`. -/
noncomputable def rootCoeff (i : ι) (j : b.support) : ℤ :=
  b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j

omit [Finite ι] in
lemma root_eq_sum_rootCoeff (i : ι) :
    P.root i = ∑ j : b.support, rootCoeff b i j • P.root j := by
  have h := b.toWeightBasisInt.sum_repr (P.rootSpanMem ℤ i)
  have hcoe := congrArg Subtype.val h
  simpa only [rootCoeff, Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply]
    using hcoe.symm

-- Keep the finiteness argument of the original coefficient and height lemmas.
lemma rootCoeff_unique {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} (b : P.Base) {i : ι} {f : b.support → ℤ}
    (hf : P.root i = ∑ j : b.support, f j • P.root j) (j : b.support) :
    rootCoeff b i j = f j :=
  Fintype.linearIndependent_iffₛ.mp b.linearIndepOn_root (rootCoeff b i) f
    ((root_eq_sum_rootCoeff b i).symm.trans hf) j

lemma rootCoeff_of_mem_support [DecidableEq ι] (j k : b.support) :
    rootCoeff b j.1 k = if k = j then 1 else 0 := by
  have h := rootCoeff_unique b (i := j.1) (f := fun k => if k = j then 1 else 0) (by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h) k
  exact h

lemma rootCoeff_nonneg_of_isPos {i : ι} (hi : b.IsPos i) (j : b.support) :
    0 ≤ rootCoeff b i j := by
  obtain ⟨f, hf₀, hf₁, hf₂⟩ := b.exists_root_eq_sum_int i
  have hf_eq : ∀ k : b.support, rootCoeff b i k = f k := fun k =>
    rootCoeff_unique b (f := fun l : b.support => f l.1) (by rw [hf₂, ← b.support.sum_finset_coe]; rfl) k
  rw [hf_eq j]
  rcases hf₁ with hpos | hneg
  · exact hpos.le j
  · exfalso
    have hht : b.height i ≤ 0 := by
      rw [b.height_eq_sum hf₂]
      exact Finset.sum_nonpos fun l _ => hneg.le l
    exact not_lt_of_ge hht hi

lemma rootCoeff_neg (i : ι) (j : b.support) :
    rootCoeff b (P.reflectionPerm i i) j = -rootCoeff b i j := by
  refine rootCoeff_unique b (f := fun k => -rootCoeff b i k) ?_ j
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, root_eq_sum_rootCoeff b i]
  simp [Finset.sum_neg_distrib]

lemma rootCoeff_add {i j k : ι} (h : P.root k = P.root i + P.root j) (l : b.support) :
    rootCoeff b k l = rootCoeff b i l + rootCoeff b j l := by
  refine rootCoeff_unique b (f := fun m => rootCoeff b i m + rootCoeff b j m) ?_ l
  rw [h, root_eq_sum_rootCoeff b i, root_eq_sum_rootCoeff b j, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => (add_smul _ _ _).symm

lemma height_eq_sum_rootCoeff {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} (b : P.Base) (i : ι) :
    b.height i = ∑ j : b.support, rootCoeff b i j := by
  classical
  let f : ι → ℤ := fun u => if h : u ∈ b.support then rootCoeff b i ⟨u, h⟩ else 0
  have heq : P.root i = ∑ j ∈ b.support, f j • P.root j := by
    rw [root_eq_sum_rootCoeff b i, ← b.support.sum_finset_coe]
    refine Finset.sum_congr rfl fun j hj => by simp [f]
  rw [b.height_eq_sum heq, ← b.support.sum_finset_coe]
  refine Finset.sum_congr rfl fun j _ => by simp [f]

/-- The `ℤ`-coordinates of a coroot `i : ι` in the simple-coroot basis `b.flip.toWeightBasisInt`. -/
noncomputable def corootCoeff (i : ι) (j : b.support) : ℤ :=
  rootCoeff b.flip i j

lemma coroot_eq_sum_corootCoeff {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} (b : P.Base) (i : ι) :
    P.coroot i = ∑ j : b.support, corootCoeff b i j • P.coroot j :=
  root_eq_sum_rootCoeff b.flip i

/-- Key relation: `L_i * corootCoeff b i k = rootCoeff b i k * L_k` for every root `i` and simple
root `k`. -/
lemma rootForm_mul_corootCoeff (i : ι) (k : b.support) :
    letI : Fintype ι := Fintype.ofFinite ι
    P.RootForm (P.root i) (P.root i) * corootCoeff b i k =
      rootCoeff b i k * P.RootForm (P.root k) (P.root k) := by
  let : Fintype ι := Fintype.ofFinite ι
  have h1 := P.rootForm_self_smul_coroot i
  have hlhs : P.RootForm (P.root i) (P.root i) • P.coroot i =
      ∑ l : b.support, (P.RootForm (P.root i) (P.root i) * corootCoeff b i l) • P.coroot l := by
    rw [coroot_eq_sum_corootCoeff b i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_smul]
  have hrhs : (2 : ℕ) • P.Polarization (P.root i) =
      ∑ l : b.support, (rootCoeff b i l * P.RootForm (P.root l) (P.root l)) • P.coroot l := by
    rw [root_eq_sum_rootCoeff b i, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, smul_comm, mul_smul]
    exact congrArg (rootCoeff b i l • ·) (P.rootForm_self_smul_coroot l).symm
  have h2 : ∑ l : b.support, (P.RootForm (P.root i) (P.root i) * corootCoeff b i l) • P.coroot l =
      ∑ l : b.support, (rootCoeff b i l * P.RootForm (P.root l) (P.root l)) • P.coroot l :=
    hlhs.symm.trans (h1.trans hrhs)
  exact Fintype.linearIndependent_iffₛ.mp b.linearIndepOn_coroot _ _ h2 k

lemma corootCoeff_nonneg_of_isPos {i : ι} (hi : b.IsPos i) (j : b.support) :
    0 ≤ corootCoeff b i j := by
  let : Fintype ι := Fintype.ofFinite ι
  have hrel := rootForm_mul_corootCoeff b i j
  have hli_pos : 0 < P.RootForm (P.root i) (P.root i) := by
    obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq i
    have : P.RootForm (P.root i) (P.root i) = t := by simpa [RootPairing.posRootForm] using hteq.symm
    omega
  have hlj_pos : 0 < P.RootForm (P.root j) (P.root j) := by
    obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq j
    have : P.RootForm (P.root j) (P.root j) = t := by simpa [RootPairing.posRootForm] using hteq.symm
    omega
  have hr := rootCoeff_nonneg_of_isPos b hi j
  have hnn : 0 ≤ P.RootForm (P.root i) (P.root i) * corootCoeff b i j := by
    rw [hrel]
    exact mul_nonneg hr (le_of_lt hlj_pos)
  exact nonneg_of_mul_nonneg_right hnn hli_pos

/-- **Every root is supported on a single irreducible component of `b`.** -/
theorem existsUnique_component_support (i : ι) :
    ∃! C : Component b, ∀ j : b.support, rootCoeff b i j ≠ 0 →
      Quotient.mk (cartanSetoid b) j = C := by
  classical
  have hpos_ex : ∀ u : ι, b.IsPos u →
      ∃ C : Component b, ∀ j : b.support, rootCoeff b u j ≠ 0 →
        Quotient.mk (cartanSetoid b) j = C := by
    intro u hu
    have hrec : b.IsPos u ∧ ∃ C : Component b, ∀ j : b.support, rootCoeff b u j ≠ 0 →
        Quotient.mk (cartanSetoid b) j = C := by
      refine hu.induction_on_add
        (p := fun x => b.IsPos x ∧ ∃ C : Component b, ∀ j : b.support, rootCoeff b x j ≠ 0 →
          Quotient.mk (cartanSetoid b) j = C)
        (fun v hv => ⟨b.isPos_of_mem_support hv,
          ⟨Quotient.mk (cartanSetoid b) ⟨v, hv⟩, fun j hj => ?_⟩⟩)
        (fun a v w hw ⟨ha_pos, C, hC⟩ hv => ⟨ha_pos.add (b.isPos_of_mem_support hv) hw, C, ?_⟩)
      · rw [rootCoeff_of_mem_support b ⟨v, hv⟩ j] at hj
        have : j = ⟨v, hv⟩ := by by_contra h; simp [h] at hj
        rw [this]
      · -- Show `v` must lie in component `C`:
        have hvC : Quotient.mk (cartanSetoid b) ⟨v, hv⟩ = C := by
          by_contra hvne
          have hpair : P.pairing a v = 0 := by
            rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_rootCoeff b a, map_sum,
              LinearMap.sum_apply]
            refine Finset.sum_eq_zero fun l _ => ?_
            rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
            by_cases hl : rootCoeff b a l = 0
            · rw [hl, zero_mul]
            · have hlC : Quotient.mk (cartanSetoid b) l = C := hC l hl
              have h0 : b.cartanMatrix l ⟨v, hv⟩ = 0 := by
                by_contra hne
                exact hvne ((Quotient.sound (Relation.ReflTransGen.single hne)).symm.trans hlC)
              have hp0 : P.pairing l.1 v = 0 :=
                (b.cartanMatrix_apply_eq_zero_iff_pairing (i := l) (j := ⟨v, hv⟩)).mp h0
              rw [hp0, mul_zero]
          have hpwv : P.pairing w v = 2 := by
            rw [← RootPairing.root_coroot_eq_pairing, hw, map_add, LinearMap.add_apply,
              RootPairing.root_coroot_eq_pairing, RootPairing.root_coroot_eq_pairing, hpair,
              P.pairing_same, zero_add]
          have hsub : P.root (P.reflectionPerm v w) = P.root a - P.root v := by
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
              RootPairing.root_coroot'_eq_pairing, hpwv, hw]
            module
          -- Express `P.root a - P.root v` in `b.support`: positive at some `l₀ ∈ C`, `-1` at `v`.
          let f : ι → ℤ := fun x =>
            if hx : x ∈ b.support then
              (if x = v then -1 else rootCoeff b a ⟨x, hx⟩)
            else 0
          have hv_zero : rootCoeff b a ⟨v, hv⟩ = 0 := by
            by_contra hne; exact hvne (hC ⟨v, hv⟩ hne)
          have hsum_f : ∑ x ∈ b.support, f x • P.root x = P.root a - P.root v := by
            rw [root_eq_sum_rootCoeff b a, ← b.support.sum_finset_coe]
            have hsub' : (∑ x ∈ b.support, f x • P.root x) + P.root v =
                ∑ x ∈ b.support, (if hx : x ∈ b.support then rootCoeff b a ⟨x, hx⟩ else 0) • P.root x := by
              rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ _ hv]
              simp only [f, hv, ↓reduceDIte, ↓reduceIte, hv_zero, neg_one_smul, zero_smul]
              have hrest : ∑ x ∈ b.support.erase v,
                  (if hx : x ∈ b.support then (if x = v then (-1 : ℤ) else rootCoeff b a ⟨x, hx⟩) else 0) • P.root x =
                  ∑ x ∈ b.support.erase v,
                    (if hx : x ∈ b.support then rootCoeff b a ⟨x, hx⟩ else 0) • P.root x := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
                have hxs : x ∈ b.support := (Finset.mem_erase.mp hx).2
                simp [hxs, hxv]
              rw [hrest]; abel
            have hrhs : ∑ x ∈ b.support, (if hx : x ∈ b.support then rootCoeff b a ⟨x, hx⟩ else 0) • P.root x =
                ∑ x : b.support, rootCoeff b a x • P.root x := by
              rw [← b.support.sum_finset_coe]
              refine Finset.sum_congr rfl fun _ _ => by simp
            rw [hrhs] at hsub'
            rw [← b.support.sum_finset_coe] at hsub'
            exact eq_sub_of_add_eq hsub'
          have hsupp : f.support ⊆ b.support := fun x hx => by
            by_contra hnot
            have hnot' : x ∉ b.support := hnot
            exact (Function.mem_support.mp hx) (by simp [f, hnot'])
          have hmem_range : ∑ x ∈ b.support, f x • P.root x ∈ Set.range P.root :=
            ⟨P.reflectionPerm v w, hsub.trans hsum_f.symm⟩
          -- `f v = -1 < 0` and some `l₀ ∈ b.support` has `f l₀ > 0`.
          have hf_v : f v = -1 := by simp [f, hv]
          have hex_pos : ∃ l₀ : b.support, 0 < rootCoeff b a l₀ := by
            by_contra hall
            push Not at hall
            have hle : b.height a ≤ 0 := by
              rw [height_eq_sum_rootCoeff]
              exact Finset.sum_nonpos fun l _ => hall l
            exact not_lt_of_ge hle ha_pos
          obtain ⟨l₀, hl₀⟩ := hex_pos
          have hl₀_ne : l₀.1 ≠ v := fun h => by
            have : l₀ = ⟨v, hv⟩ := Subtype.ext h
            rw [this, hv_zero] at hl₀; omega
          have hf_l₀ : 0 < f l₀.1 := by
            simpa [f, l₀.2, hl₀_ne] using hl₀
          rcases b.pos_or_neg_of_sum_smul_root_mem f hmem_range hsupp with hpos | hneg
          · have hfv0 : 0 ≤ f v := hpos.le v; rw [hf_v] at hfv0; omega
          · have hfl0 : f l₀.1 ≤ 0 := hneg.le l₀.1; omega
        intro j hj
        rw [rootCoeff_add b hw j, rootCoeff_of_mem_support b ⟨v, hv⟩ j] at hj
        by_cases hjv : j = ⟨v, hv⟩
        · rw [hjv, hvC]
        · simp only [hjv, ↓reduceIte, add_zero] at hj
          exact hC j hj
    exact hrec.2
  have hex : ∃ C : Component b, ∀ j : b.support, rootCoeff b i j ≠ 0 →
      Quotient.mk (cartanSetoid b) j = C := by
    let := P.indexNeg
    rcases RootPairing.Base.IsPos.or_neg b i with hi | hi
    · exact hpos_ex i hi
    · obtain ⟨C, hC⟩ := hpos_ex (-i) hi
      refine ⟨C, fun j hj => hC j ?_⟩
      change rootCoeff b (P.reflectionPerm i i) j ≠ 0
      rw [rootCoeff_neg]
      exact neg_ne_zero.mpr hj
  obtain ⟨C, hC⟩ := hex
  refine ⟨C, hC, fun C' hC' => ?_⟩
  have hne : ∃ j : b.support, rootCoeff b i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply P.ne_zero i
    rw [root_eq_sum_rootCoeff b i]
    exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
  obtain ⟨j, hj⟩ := hne
  exact (hC' j hj).symm.trans (hC j hj)

/-- The unique irreducible component of `b` supporting a root `i : ι`. -/
noncomputable def compOfRoot (i : ι) : Component b :=
  (existsUnique_component_support b i).choose

lemma compOfRoot_eq_of_rootCoeff_ne_zero {i : ι} {j : b.support} (hj : rootCoeff b i j ≠ 0) :
    Quotient.mk (cartanSetoid b) j = compOfRoot b i :=
  (existsUnique_component_support b i).choose_spec.1 j hj

lemma rootCoeff_eq_zero_of_comp_ne {i : ι} {j : b.support}
    (h : Quotient.mk (cartanSetoid b) j ≠ compOfRoot b i) : rootCoeff b i j = 0 := by
  by_contra hne
  exact h (compOfRoot_eq_of_rootCoeff_ne_zero b hne)

lemma compOfRoot_of_mem_support (j : b.support) :
    compOfRoot b j.1 = Quotient.mk (cartanSetoid b) j := by
  classical
  symm
  apply compOfRoot_eq_of_rootCoeff_ne_zero
  rw [rootCoeff_of_mem_support]; simp

lemma compOfRoot_neg (i : ι) : compOfRoot b (P.reflectionPerm i i) = compOfRoot b i := by
  have hne : ∃ j : b.support, rootCoeff b i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact P.ne_zero i (by rw [root_eq_sum_rootCoeff b i]; exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul])
  obtain ⟨j, hj⟩ := hne
  have h1 := compOfRoot_eq_of_rootCoeff_ne_zero b hj
  have h2 := compOfRoot_eq_of_rootCoeff_ne_zero b (i := P.reflectionPerm i i) (j := j)
    (by rw [rootCoeff_neg]; exact neg_ne_zero.mpr hj)
  exact h2.symm.trans h1

lemma pairing_eq_zero_of_compOfRoot_ne {i j : ι} (h : compOfRoot b i ≠ compOfRoot b j) :
    P.pairing i j = 0 := by
  -- Expand `P.root i` in `b.support` and `P.coroot j` in `b.support`:
  -- every simple root in `compOfRoot b i` pairs to `0` with every simple coroot in `compOfRoot b j`.
  let : Fintype ι := Fintype.ofFinite ι
  have hcor : ∀ l : b.support, Quotient.mk (cartanSetoid b) l ≠ compOfRoot b j →
      corootCoeff b j l = 0 := by
    intro l hl
    have hrel := rootForm_mul_corootCoeff b j l
    rw [rootCoeff_eq_zero_of_comp_ne b hl, zero_mul] at hrel
    have hpos : P.RootForm (P.root j) (P.root j) ≠ 0 := by
      obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq j
      have : P.RootForm (P.root j) (P.root j) = t := by simpa [RootPairing.posRootForm] using hteq.symm
      omega
    exact (mul_eq_zero.mp hrel).resolve_left hpos
  rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_rootCoeff b i,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, coroot_eq_sum_corootCoeff b j, map_sum]
  by_cases hl : rootCoeff b i l = 0
  · rw [hl, zero_mul]
  · have hlC : Quotient.mk (cartanSetoid b) l = compOfRoot b i :=
      compOfRoot_eq_of_rootCoeff_ne_zero b hl
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => ?_)
    rw [map_zsmul, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
    by_cases hm : corootCoeff b j m = 0
    · rw [hm, zero_mul]
    · have hmC : Quotient.mk (cartanSetoid b) m = compOfRoot b j := by
        by_contra hne; exact hm (hcor m hne)
      have h0 : b.cartanMatrix l m = 0 := by
        by_contra hne
        exact h (hlC.symm.trans ((Quotient.sound (Relation.ReflTransGen.single hne)).trans hmC))
      have hp0 : P.pairing l.1 m.1 = 0 :=
        (b.cartanMatrix_apply_eq_zero_iff_pairing (i := l) (j := m)).mp h0
      rw [hp0, mul_zero]

lemma compOfRoot_reflectionPerm_of_mem_support {i : ι} {j : b.support} :
    compOfRoot b (P.reflectionPerm j.1 i) = compOfRoot b i := by
  classical
  by_cases hC : Quotient.mk (cartanSetoid b) j = compOfRoot b i
  · by_cases hpi : P.pairing i j.1 = 0
    · have heq : P.reflectionPerm j.1 i = i := P.root.injective (by
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
          RootPairing.root_coroot'_eq_pairing, hpi, zero_smul, sub_zero])
      rw [heq]
    · have hne : ∃ l : b.support, rootCoeff b (P.reflectionPerm j.1 i) l ≠ 0 := by
        by_contra hall; push Not at hall
        exact P.ne_zero _ (by rw [root_eq_sum_rootCoeff b _]; exact Finset.sum_eq_zero fun l _ => by rw [hall l, zero_smul])
      obtain ⟨l, hl⟩ := hne
      have hcoeff : rootCoeff b (P.reflectionPerm j.1 i) l =
          rootCoeff b i l - P.pairing i j.1 * (if l = j then 1 else 0) := by
        refine rootCoeff_unique b (f := fun m => rootCoeff b i m - P.pairing i j.1 * (if m = j then 1 else 0)) ?_ l
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
          RootPairing.root_coroot'_eq_pairing, root_eq_sum_rootCoeff b i]
        simp only [sub_smul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlC : Quotient.mk (cartanSetoid b) l = compOfRoot b i := by
        by_cases hlj : l = j
        · rw [hlj, hC]
        · simp only [hlj, ↓reduceIte, mul_zero, sub_zero] at hcoeff
          rw [hcoeff] at hl
          exact compOfRoot_eq_of_rootCoeff_ne_zero b hl
      exact (compOfRoot_eq_of_rootCoeff_ne_zero b hl).symm.trans hlC
  · have hpi : P.pairing i j.1 = 0 :=
      pairing_eq_zero_of_compOfRoot_ne b (by rw [compOfRoot_of_mem_support]; exact Ne.symm hC)
    have heq : P.reflectionPerm j.1 i = i := P.root.injective (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
        RootPairing.root_coroot'_eq_pairing, hpi, zero_smul, sub_zero])
    rw [heq]

/-- The set of roots belonging to component `C`. -/
def compRoots (C : Component b) : Set ι :=
  {i : ι | compOfRoot b i = C}

/-- Every root length in component `C` equals the length of some simple root in `C`. -/
lemma exists_mem_compSupport_rootForm_eq [P.IsReduced] {C : Component b}
    {i : ι} (hi : i ∈ compRoots b C) :
    letI : Fintype ι := Fintype.ofFinite ι
    ∃ j : compSupport b C, P.RootForm (P.root i) (P.root i) = P.RootForm (P.root j.1.1) (P.root j.1.1) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hrec : ∀ u : ι, compOfRoot b u = C →
      ∃ j : compSupport b C, P.RootForm (P.root u) (P.root u) = P.RootForm (P.root j.1.1) (P.root j.1.1) := by
    intro u
    refine b.induction_reflect
      (p := fun x => compOfRoot b x = C →
        ∃ j : compSupport b C, P.RootForm (P.root x) (P.root x) = P.RootForm (P.root j.1.1) (P.root j.1.1))
      u (fun a ih ha => ?_) (fun a ha haC => ?_) (fun a v ih hv ha => ?_)
    · rw [compOfRoot_neg] at ha
      obtain ⟨j, hj⟩ := ih ha
      refine ⟨j, ?_⟩
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      simpa using hj
    · exact ⟨⟨⟨a, ha⟩, (compOfRoot_of_mem_support b ⟨a, ha⟩).symm.trans haC⟩, rfl⟩
    · have haC : compOfRoot b a = C := by
        rwa [compOfRoot_reflectionPerm_of_mem_support (j := ⟨v, hv⟩)] at ha
      obtain ⟨j, hj⟩ := ih haC
      refine ⟨j, ?_⟩
      rw [RootPairing.root_reflectionPerm, P.rootForm_reflection_reflection_apply]
      exact hj
  exact hrec i hi

/-- The unique highest root of irreducible component `C`: maximises `b.height` among all roots
in `compRoots b C`. -/
noncomputable def highestRootOfComp [P.IsReduced] (C : Component b) : ι := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun i => compOfRoot b i = C
  have hSne : S.Nonempty := by
    obtain ⟨j⟩ : Nonempty (compSupport b C) := inferInstance
    exact ⟨j.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (compOfRoot_of_mem_support b j.1).trans j.2⟩⟩
  exact (Finset.exists_max_image S (b.height) hSne).choose

lemma highestRootOfComp_mem (C : Component b) [P.IsReduced] :
    highestRootOfComp b C ∈ compRoots b C := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun i => compOfRoot b i = C
  have hSne : S.Nonempty := by
    obtain ⟨j⟩ : Nonempty (compSupport b C) := inferInstance
    exact ⟨j.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (compOfRoot_of_mem_support b j.1).trans j.2⟩⟩
  exact (Finset.mem_filter.mp (Finset.exists_max_image S b.height hSne).choose_spec.1).2

lemma height_le_highestRootOfComp [P.IsReduced] {C : Component b} {i : ι}
    (hi : i ∈ compRoots b C) : b.height i ≤ b.height (highestRootOfComp b C) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun i => compOfRoot b i = C
  have hSne : S.Nonempty := by
    obtain ⟨j⟩ : Nonempty (compSupport b C) := inferInstance
    exact ⟨j.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (compOfRoot_of_mem_support b j.1).trans j.2⟩⟩
  exact (Finset.exists_max_image S b.height hSne).choose_spec.2 i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

lemma isPos_highestRootOfComp [P.IsReduced] (C : Component b) :
    b.IsPos (highestRootOfComp b C) := by
  obtain ⟨j⟩ : Nonempty (compSupport b C) := inferInstance
  have hj : j.1.1 ∈ compRoots b C := (compOfRoot_of_mem_support b j.1).trans j.2
  have hle := height_le_highestRootOfComp b hj
  rw [b.height_one_of_mem_support j.1.2] at hle
  rw [RootPairing.Base.isPos_iff]; omega

/-- Any root `β ∈ compRoots b C` that is dominant (`∀ j ∈ b.support, 0 ≤ P.pairing β j`) and
positive has strictly positive simple-root coordinates on every vertex of `C`. -/
lemma rootCoeff_pos_of_dominant {C : Component b} {β : ι}
    (hβC : β ∈ compRoots b C) (hβ_pos : b.IsPos β)
    (hdom : ∀ j : b.support, 0 ≤ P.pairing β j.1) (j : compSupport b C) :
    0 < rootCoeff b β j.1 := by
  have hex : ∃ j₀ : compSupport b C, 0 < rootCoeff b β j₀.1 := by
    by_contra hall; push Not at hall
    have hle : b.height β ≤ 0 := by
      rw [height_eq_sum_rootCoeff]
      refine Finset.sum_nonpos fun l _ => ?_
      by_cases hl : Quotient.mk (cartanSetoid b) l = C
      · exact hall ⟨l, hl⟩
      · rw [rootCoeff_eq_zero_of_comp_ne b (by rw [hβC]; exact hl)]
    exact not_lt_of_ge hle hβ_pos
  obtain ⟨j₀, hj₀⟩ := hex
  have hreach : Relation.ReflTransGen (fun u v : compSupport b C => compCartan b C u v ≠ 0) j₀ j :=
    (isIndecomposable_iff_reflTransGen (compCartan b C)).mp (isIndecomposable_compCartan b C) j₀ j
  induction hreach with
  | refl => exact hj₀
  | @tail u v _ huv ih =>
    by_contra hle0
    have hv0 : rootCoeff b β v.1 = 0 :=
      le_antisymm (not_lt.mp hle0) (rootCoeff_nonneg_of_isPos b hβ_pos v.1)
    have hne_uv : u.1 ≠ v.1 := by
      rintro heq
      have : u = v := Subtype.ext heq
      subst this; omega
    have hcart_neg : P.pairing u.1.1 v.1.1 < 0 := by
      have hle : b.cartanMatrix u.1 v.1 ≤ 0 := b.cartanMatrix_le_zero_of_ne u.1 v.1 hne_uv
      have hne : b.cartanMatrix u.1 v.1 ≠ 0 := huv
      have hp : P.pairing u.1.1 v.1.1 = b.cartanMatrix u.1 v.1 := (P.algebraMap_pairingIn ℤ _ _).symm
      omega
    have hpair_neg : P.pairing β v.1.1 < 0 := by
      rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_rootCoeff b β, map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_neg' (fun l _ => ?_) ⟨u.1, Finset.mem_univ _, ?_⟩
      · rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
        by_cases hlv : l = v.1
        · simp [hlv, hv0]
        · have hle : P.pairing l.1 v.1.1 ≤ 0 := by
            have := b.cartanMatrix_le_zero_of_ne l v.1 hlv
            have hp : P.pairing l.1 v.1.1 = b.cartanMatrix l v.1 := (P.algebraMap_pairingIn ℤ _ _).symm
            omega
          exact mul_nonpos_of_nonneg_of_nonpos (rootCoeff_nonneg_of_isPos b hβ_pos l) hle
      · rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
        exact mul_neg_of_pos_of_neg ih hcart_neg
    linarith [hdom v.1]

/-- The highest root `highestRootOfComp b C` is dominant. -/
lemma pairing_highestRootOfComp_nonneg [P.IsReduced] (C : Component b) (j : b.support) :
    0 ≤ P.pairing (highestRootOfComp b C) j.1 := by
  classical
  by_contra hneg
  push Not at hneg
  have hneg' : P.pairingIn ℤ (highestRootOfComp b C) j.1 < 0 := by
    have hp : P.pairingIn ℤ (highestRootOfComp b C) j.1 = P.pairing (highestRootOfComp b C) j.1 :=
      P.algebraMap_pairingIn ℤ _ _
    omega
  have hne : P.root (highestRootOfComp b C) ≠ -P.root j.1 := by
    intro heq
    have h1 : b.height (highestRootOfComp b C) = -b.height j.1 := by
      let := P.indexNeg
      have hidx : highestRootOfComp b C = -j.1 := P.root.injective (by simpa using heq)
      rw [hidx, b.height_reflectionPerm_self]
    rw [b.height_one_of_mem_support j.2] at h1
    have hpos : 0 < b.height (highestRootOfComp b C) := isPos_highestRootOfComp b C
    omega
  obtain ⟨k, hk⟩ := P.root_add_root_mem_of_pairingIn_neg hneg' hne
  have hkC : k ∈ compRoots b C := by
    -- `k` has nonzero coeff on `C` (same as `highestRootOfComp b C`, both positive).
    have hjC : Quotient.mk (cartanSetoid b) j = C := by
      by_contra hneC
      have hp0 := pairing_eq_zero_of_compOfRoot_ne b (i := highestRootOfComp b C) (j := j.1) (by
        rw [highestRootOfComp_mem b C, compOfRoot_of_mem_support]; exact Ne.symm hneC)
      omega
    have hk_j : rootCoeff b k j ≠ 0 := by
      rw [rootCoeff_add b hk j, rootCoeff_of_mem_support]
      have hnn := rootCoeff_nonneg_of_isPos b (isPos_highestRootOfComp b C) j
      simp; omega
    exact (compOfRoot_eq_of_rootCoeff_ne_zero b hk_j).symm.trans hjC
  have hht : b.height k = b.height (highestRootOfComp b C) + 1 := by
    rw [b.height_add hk, b.height_one_of_mem_support j.2]
  linarith [height_le_highestRootOfComp b hkC]

private lemma exists_dualSymmetriser_eq_one (t : SimpleDynkinType) (ht : t.IsCanonical) :
    ∃ i₀ : Fin t.rank, t.dualSymmetriser i₀ = 1 := by
  cases t with
  | A n => dsimp [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht ⊢; exact ⟨⟨0, by omega⟩, rfl⟩
  | B n => dsimp [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht ⊢; exact ⟨⟨0, by omega⟩, by simp [SimpleDynkinType.dualSymmetriser]; omega⟩
  | C n => dsimp [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht ⊢; exact ⟨⟨n - 1, by omega⟩, by simp [SimpleDynkinType.dualSymmetriser]⟩
  | D n => dsimp [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht ⊢; exact ⟨⟨0, by omega⟩, rfl⟩
  | G2 => exact ⟨⟨0, by decide⟩, rfl⟩
  | F4 => exact ⟨⟨0, by decide⟩, rfl⟩
  | E6 => exact ⟨⟨0, by decide⟩, rfl⟩
  | E7 => exact ⟨⟨0, by decide⟩, rfl⟩
  | E8 => exact ⟨⟨0, by decide⟩, rfl⟩

/-- **Exact identification of highest root and highest coroot coefficients with the classified
Dynkin type `t = compDynkinType b C`!**
For `θ = highestRootOfComp b C` and `e = compEquiv b C`:
1. `corootCoeff b θ (e i).1 = (t.highestCorootCoeff i : ℤ)`
2. `rootCoeff b θ (e i).1 = (t.highestRootCoeff i : ℤ)`
3. `θ` has maximal root length among all roots in `C`. -/
theorem highestRootOfComp_coeffs_eq [P.IsReduced] (C : Component b) :
    let t := compDynkinType b C
    let e := compEquiv b C
    let θ := highestRootOfComp b C
    (∀ i : Fin t.rank, corootCoeff b θ (e i).1 = (t.highestCorootCoeff i : ℤ)) ∧
    (∀ i : Fin t.rank, rootCoeff b θ (e i).1 = (t.highestRootCoeff i : ℤ)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let t := compDynkinType b C
  let e := compEquiv b C
  let ht : t.IsCanonical := compDynkinType_isCanonical b C
  let θ := highestRootOfComp b C
  -- Step 1: Identify `L (e i)` with `L_max / t.dualSymmetriser i`.
  let L : ι → ℤ := fun u => P.RootForm (P.root u) (P.root u)
  have hL_pos : ∀ u : ι, 0 < L u := fun u => by
    obtain ⟨s, hs, hseq⟩ := (P.posRootForm ℤ).exists_pos_eq u
    have : L u = s := by simpa [L, RootPairing.posRootForm] using hseq.symm
    omega
  have hC_eq : ∀ i j : Fin t.rank, P.pairing (e i).1.1 (e j).1.1 = t.cartanMatrix i j := fun i j => by
    have h1 := congrFun (congrFun (compCartan_submatrix_compEquiv b C) i) j
    have hp : P.pairingIn ℤ (e i).1.1 (e j).1.1 = P.pairing (e i).1.1 (e j).1.1 :=
      P.algebraMap_pairingIn ℤ _ _
    rw [← hp]
    exact h1
  have heL_const : ∀ i j : Fin t.rank,
      (t.dualSymmetriser i : ℤ) * L (e i).1.1 = (t.dualSymmetriser j : ℤ) * L (e j).1.1 := by
    intro i j
    have hreach := (isIndecomposable_iff_reflTransGen t.cartanMatrix).mp
      (SimpleDynkinType.isIndecomposable_cartanMatrix ht) i j
    induction hreach with
    | refl => rfl
    | @tail a c _ hac ih =>
      rw [ih]
      have hsym1 := SimpleDynkinType.dualSymmetriser_mul_cartanMatrix_symm ht a c
      have hsym2 := (P.posRootForm ℤ).toInvariantForm.pairing_mul_eq_pairing_mul_swap (e c).1.1 (e a).1.1
      change P.pairing (e a).1.1 (e c).1.1 * L (e c).1.1 = P.pairing (e c).1.1 (e a).1.1 * L (e a).1.1 at hsym2
      rw [hC_eq a c, hC_eq c a] at hsym2
      have hmul : ((t.dualSymmetriser a : ℤ) * L (e a).1.1) * t.cartanMatrix c a =
          ((t.dualSymmetriser c : ℤ) * L (e c).1.1) * t.cartanMatrix c a := by
        calc ((t.dualSymmetriser a : ℤ) * L (e a).1.1) * t.cartanMatrix c a
            = (t.dualSymmetriser a : ℤ) * (t.cartanMatrix c a * L (e a).1.1) := by ring
          _ = (t.dualSymmetriser a : ℤ) * (t.cartanMatrix a c * L (e c).1.1) := by rw [← hsym2]
          _ = ((t.dualSymmetriser a : ℤ) * t.cartanMatrix a c) * L (e c).1.1 := by ring
          _ = ((t.dualSymmetriser c : ℤ) * t.cartanMatrix c a) * L (e c).1.1 := by rw [hsym1]
          _ = ((t.dualSymmetriser c : ℤ) * L (e c).1.1) * t.cartanMatrix c a := by ring
      have hca : t.cartanMatrix c a ≠ 0 :=
        (not_iff_not.mpr ((SimpleDynkinType.isFiniteCartan_cartanMatrix t).zero_comm a c)).mp hac
      exact mul_right_cancel₀ hca hmul
  -- Pick a long simple root index `i₀ : Fin t.rank` (where `t.dualSymmetriser i₀ = 1`).
  obtain ⟨i₀, hi₀⟩ := exists_dualSymmetriser_eq_one t ht
  let Lmax : ℤ := L (e i₀).1.1
  have hLmax_eq : ∀ i : Fin t.rank, (t.dualSymmetriser i : ℤ) * L (e i).1.1 = Lmax := fun i => by
    rw [heL_const i i₀, hi₀, Nat.cast_one, one_mul]
  have hL_le_Lmax : ∀ u ∈ compRoots b C, L u ≤ Lmax := by
    intro u hu
    obtain ⟨j, hj⟩ := exists_mem_compSupport_rootForm_eq b hu
    have hmul := hLmax_eq (e.symm j)
    rw [e.apply_symm_apply] at hmul
    have hpos_d : 1 ≤ (t.dualSymmetriser (e.symm j) : ℤ) := by
      have := SimpleDynkinType.dualSymmetriser_pos t (e.symm j); omega
    have hpos_L : 0 < L j.1.1 := hL_pos j.1.1
    change L u = L j.1.1 at hj
    rw [hj]; nlinarith
  -- Step 2: Pick a root `β ∈ compRoots b C` of maximal length `Lmax` maximising `b.height`.
  let Slong : Finset ι := Finset.univ.filter fun u => compOfRoot b u = C ∧ L u = Lmax
  have hSlong_ne : Slong.Nonempty :=
    ⟨(e i₀).1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (compOfRoot_of_mem_support b (e i₀).1).trans (e i₀).2, rfl⟩⟩
  obtain ⟨β, hβ_mem, hβ_max⟩ := Finset.exists_max_image Slong b.height hSlong_ne
  have hβC : β ∈ compRoots b C := (Finset.mem_filter.mp hβ_mem).2.1
  have hβL : L β = Lmax := (Finset.mem_filter.mp hβ_mem).2.2
  have hβ_pos : b.IsPos β := by
    have hle := hβ_max (e i₀).1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (compOfRoot_of_mem_support b (e i₀).1).trans (e i₀).2, rfl⟩)
    rw [b.height_one_of_mem_support (e i₀).1.2] at hle
    rw [RootPairing.Base.isPos_iff]; omega
  -- `β` is dominant: if `P.pairing β j < 0`, then `s_j(β)` has the same length `Lmax` and larger height.
  have hβ_dom : ∀ j : b.support, 0 ≤ P.pairing β j.1 := by
    intro j
    by_contra hneg; push Not at hneg
    let β' := P.reflectionPerm j.1 β
    have hβ'C : compOfRoot b β' = C := by
      rw [compOfRoot_reflectionPerm_of_mem_support]; exact hβC
    have hβ'L : L β' = Lmax := by
      change P.RootForm (P.root (P.reflectionPerm j.1 β)) (P.root (P.reflectionPerm j.1 β)) = Lmax
      rw [RootPairing.root_reflectionPerm, P.rootForm_reflection_reflection_apply]
      exact hβL
    have hβ'ht : b.height β < b.height β' := by
      have heq : P.root β' = P.root β + (-P.pairing β j.1) • P.root j.1 := by
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
          RootPairing.root_coroot'_eq_pairing, neg_smul, sub_eq_add_neg]
      rw [b.height_add_zsmul heq, b.height_one_of_mem_support j.2, smul_eq_mul, mul_one]
      omega
    linarith [hβ_max β' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ'C, hβ'L⟩)]
  -- Step 3: Show `β = θ`.
  have hβ_eq_θ : β = θ := by
    by_contra hne
    -- Since `β` is nonzero and dominant, some `j ∈ C` has `0 < P.pairing β j.1`.
    have hθ_pos_all : ∀ j : compSupport b C, 0 < rootCoeff b θ j.1 :=
      rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C) (isPos_highestRootOfComp b C)
        (pairing_highestRootOfComp_nonneg b C)
    have hform_pos : 0 < P.RootForm (P.root β) (P.root θ) := by
      have hex_pos : ∃ j : compSupport b C, 0 < P.RootForm (P.root β) (P.root j.1.1) := by
        by_contra hall; push Not at hall
        have hself : P.RootForm (P.root β) (P.root β) ≤ 0 := by
          conv_lhs => arg 2; rw [root_eq_sum_rootCoeff b β]
          rw [map_sum]
          refine Finset.sum_nonpos fun l _ => ?_
          rw [map_zsmul, smul_eq_mul]
          by_cases hl : Quotient.mk (cartanSetoid b) l = C
          · exact mul_nonpos_of_nonneg_of_nonpos (rootCoeff_nonneg_of_isPos b hβ_pos l) (hall ⟨l, hl⟩)
          · simp [rootCoeff_eq_zero_of_comp_ne b (by rw [hβC]; exact hl)]
        have hLb : 0 < P.RootForm (P.root β) (P.root β) := hL_pos β
        linarith
      obtain ⟨j₁, hj₁⟩ := hex_pos
      rw [root_eq_sum_rootCoeff b θ, map_sum]
      refine Finset.sum_pos' (fun l _ => ?_) ⟨j₁.1, Finset.mem_univ _, ?_⟩
      · rw [map_zsmul, zsmul_eq_mul]
        have h2 : 2 * P.RootForm (P.root β) (P.root l.1) = P.pairing β l.1 * L l.1 :=
          (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root β l.1
        have hnn : 0 ≤ P.RootForm (P.root β) (P.root l.1) := by
          have := mul_nonneg (hβ_dom l) (le_of_lt (hL_pos l.1)); linarith
        exact mul_nonneg (rootCoeff_nonneg_of_isPos b (isPos_highestRootOfComp b C) l) hnn
      · rw [map_zsmul, zsmul_eq_mul]
        exact mul_pos (hθ_pos_all j₁) hj₁
    have hpair_pos : 0 < P.pairingIn ℤ θ β := by
      have h2 := (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root θ β
      change 2 * P.RootForm (P.root θ) (P.root β) = P.pairing θ β * L β at h2
      have hsym : P.RootForm (P.root θ) (P.root β) = P.RootForm (P.root β) (P.root θ) :=
        P.rootForm_symmetric.eq _ _
      have hp : P.pairingIn ℤ θ β = P.pairing θ β := P.algebraMap_pairingIn ℤ θ β
      have hLb := hL_pos β
      nlinarith
    obtain ⟨γ, hγ⟩ := P.root_sub_root_mem_of_pairingIn_pos hpair_pos (Ne.symm hne)
    have hht_γ : 0 < b.height γ := by
      have hge : b.height β ≤ b.height θ := height_le_highestRootOfComp b hβC
      have hne0 := b.height_ne_zero γ
      rw [b.height_sub hγ] at hne0 ⊢
      omega
    have hγ_pos : b.IsPos γ := hht_γ
    have hform_βγ : 0 ≤ P.RootForm (P.root β) (P.root γ) := by
      rw [root_eq_sum_rootCoeff b γ, map_sum]
      refine Finset.sum_nonneg fun l _ => ?_
      rw [map_zsmul, zsmul_eq_mul]
      have h2 := (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root β l.1
      change 2 * P.RootForm (P.root β) (P.root l.1) = P.pairing β l.1 * L l.1 at h2
      have hnn : 0 ≤ P.RootForm (P.root β) (P.root l.1) := by
        have := mul_nonneg (hβ_dom l) (le_of_lt (hL_pos l.1)); linarith
      exact mul_nonneg (rootCoeff_nonneg_of_isPos b hγ_pos l) hnn
    have hθ_eq : P.root θ = P.root β + P.root γ := eq_add_of_sub_eq' hγ.symm
    have hLθ_gt : Lmax < L θ := by
      have hsym : P.RootForm (P.root γ) (P.root β) = P.RootForm (P.root β) (P.root γ) :=
        P.rootForm_symmetric.eq _ _
      have hexp : L θ = L β + 2 * P.RootForm (P.root β) (P.root γ) + L γ := by
        change P.RootForm (P.root θ) (P.root θ) = _
        rw [hθ_eq]
        simp only [map_add, LinearMap.add_apply, hsym]
        change L β + P.RootForm (P.root β) (P.root γ) + (P.RootForm (P.root β) (P.root γ) + L γ) = _
        ring
      linarith [hL_pos γ, hβL]
    linarith [hL_le_Lmax θ (highestRootOfComp_mem b C)]
  -- Step 4: Apply `SimpleDynkinType.eq_highestCorootCoeff_of_dominant` to `corootCoeff` of `θ`.
  have hθL : L θ = Lmax := hβ_eq_θ ▸ hβL
  have hθ_dom : ∀ j : b.support, 0 ≤ P.pairing θ j.1 := pairing_highestRootOfComp_nonneg b C
  have hθ_pos_r : ∀ i : Fin t.rank, 0 < rootCoeff b θ (e i).1 := fun i =>
    rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C) (isPos_highestRootOfComp b C) hθ_dom (e i)
  have hrel_i : ∀ i : Fin t.rank,
      rootCoeff b θ (e i).1 = (t.dualSymmetriser i : ℤ) * corootCoeff b θ (e i).1 := by
    intro i
    have h1 := rootForm_mul_corootCoeff b θ (e i).1
    change L θ * corootCoeff b θ (e i).1 = rootCoeff b θ (e i).1 * L (e i).1.1 at h1
    rw [hθL, ← hLmax_eq i] at h1
    have hLi : L (e i).1.1 ≠ 0 := ne_of_gt (hL_pos (e i).1.1)
    exact (mul_right_cancel₀ hLi (by linarith)).symm
  let m' : Fin t.rank → ℕ := fun i => (corootCoeff b θ (e i).1).toNat
  have hm'_eq : ∀ i : Fin t.rank, (m' i : ℤ) = corootCoeff b θ (e i).1 := fun i =>
    Int.toNat_of_nonneg (corootCoeff_nonneg_of_isPos b (isPos_highestRootOfComp b C) (e i).1)
  have hm'_pos : ∀ i : Fin t.rank, 0 < m' i := fun i => by
    have h1 := hrel_i i
    have h2 := hθ_pos_r i
    have h3 : (0 : ℤ) < (t.dualSymmetriser i : ℤ) := Nat.cast_pos.mpr (SimpleDynkinType.dualSymmetriser_pos t i)
    have h4 := hm'_eq i
    have h5 : (0 : ℤ) < (m' i : ℤ) := by nlinarith
    exact Nat.cast_pos.mp h5
  have hsum_comp_eq : ∀ f : b.support → ℤ,
      (∀ l : b.support, Quotient.mk (cartanSetoid b) l ≠ C → f l = 0) →
      ∑ l : b.support, f l = ∑ i : Fin t.rank, f (e i).1 := by
    intro f hf
    let S : Finset b.support := Finset.univ.filter fun l => Quotient.mk (cartanSetoid b) l = C
    rw [← Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact hf l hl]
    symm
    exact Finset.sum_bij (fun i _ => (e i).1)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e i).2⟩)
      (fun i₁ _ i₂ _ h => e.injective (Subtype.ext h))
      (fun l hl => ⟨e.symm ⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  have hpair_mulVec : ∀ j : Fin t.rank,
      P.pairing θ (e j).1.1 = (t.dualSymmetriser j : ℤ) *
        (t.cartanMatrix *ᵥ fun i => (m' i : ℤ)) j := by
    intro j
    rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_rootCoeff b θ, map_sum,
      LinearMap.sum_apply]
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
    rw [hsum_comp_eq (fun l => rootCoeff b θ l * P.pairing l.1 (e j).1.1) (fun l hl => by
      have h0 : rootCoeff b θ l = 0 :=
        rootCoeff_eq_zero_of_comp_ne b (by dsimp only [θ]; rw [highestRootOfComp_mem b C]; exact hl)
      rw [h0, zero_mul])]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrel_i i, hC_eq i j, hm'_eq i]
    have hsym := SimpleDynkinType.dualSymmetriser_mul_cartanMatrix_symm ht i j
    calc ((t.dualSymmetriser i : ℤ) * corootCoeff b θ (e i).1) * t.cartanMatrix i j
        = ((t.dualSymmetriser i : ℤ) * t.cartanMatrix i j) * corootCoeff b θ (e i).1 := by ring
      _ = ((t.dualSymmetriser j : ℤ) * t.cartanMatrix j i) * corootCoeff b θ (e i).1 := by rw [hsym]
      _ = (t.dualSymmetriser j : ℤ) * (t.cartanMatrix j i * corootCoeff b θ (e i).1) := by ring
  have hm'_dom : ∀ j : Fin t.rank, 0 ≤ (t.cartanMatrix *ᵥ fun i => (m' i : ℤ)) j := by
    intro j
    have h1 := hθ_dom (e j).1
    rw [hpair_mulVec j] at h1
    have hd : (0 : ℤ) < (t.dualSymmetriser j : ℤ) := Nat.cast_pos.mpr (SimpleDynkinType.dualSymmetriser_pos t j)
    exact nonneg_of_mul_nonneg_right h1 hd
  have hm'_norm : (fun i => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i => (t.dualSymmetriser i : ℤ)) * t.cartanMatrix) *ᵥ
        (fun i => (m' i : ℤ)) = 2 := by
    have hstep : ∀ j : Fin t.rank,
        ((diagonal (fun i => (t.dualSymmetriser i : ℤ)) * t.cartanMatrix) *ᵥ
          (fun i => (m' i : ℤ))) j = P.pairing θ (e j).1.1 := by
      intro j
      rw [hpair_mulVec j]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc]
    simp only [dotProduct, hstep]
    simp only [hm'_eq]
    have hcor_zero : ∀ l : b.support, Quotient.mk (cartanSetoid b) l ≠ C →
        corootCoeff b θ l * P.pairing θ l.1 = 0 := fun l hl => by
      have hrel := rootForm_mul_corootCoeff b θ l
      have h0 : rootCoeff b θ l = 0 :=
        rootCoeff_eq_zero_of_comp_ne b (by dsimp only [θ]; rw [highestRootOfComp_mem b C]; exact hl)
      rw [h0, zero_mul] at hrel
      have hLne : P.RootForm (P.root θ) (P.root θ) ≠ 0 := ne_of_gt (hL_pos θ)
      rw [(mul_eq_zero.mp hrel).resolve_left hLne, zero_mul]
    rw [← hsum_comp_eq (fun l => corootCoeff b θ l * P.pairing θ l.1) hcor_zero]
    have h2 : P.pairing θ θ = 2 := P.pairing_same θ
    rw [← h2, ← RootPairing.root_coroot_eq_pairing, coroot_eq_sum_corootCoeff b θ, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
  have hm'_eq_highest : m' = t.highestCorootCoeff :=
    SimpleDynkinType.eq_highestCorootCoeff_of_dominant ht m' hm'_pos hm'_dom hm'_norm
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← hm'_eq i, hm'_eq_highest]
  · rw [hrel_i i, ← hm'_eq i, hm'_eq_highest, ← Nat.cast_mul,
      SimpleDynkinType.dualSymmetriser_mul_highestCorootCoeff ht i]

/-- Every root `γ ∈ compRoots b C` is bounded coordinatewise by `highestRootOfComp b C`. -/
theorem rootCoeff_le_highestRootOfComp [P.IsReduced] {C : Component b} {γ : ι}
    (hγC : γ ∈ compRoots b C) (j : b.support) :
    rootCoeff b γ j ≤ rootCoeff b (highestRootOfComp b C) j := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let θ := highestRootOfComp b C
  have hθC : θ ∈ compRoots b C := highestRootOfComp_mem b C
  have hθ_pos : b.IsPos θ := isPos_highestRootOfComp b C
  have hθ_dom : ∀ l : b.support, 0 ≤ P.pairing θ l.1 := pairing_highestRootOfComp_nonneg b C
  -- If `γ` is negative, `rootCoeff b γ j ≤ 0 ≤ rootCoeff b θ j`.
  by_cases hγ_pos : b.IsPos γ
  · -- Strong induction on `(b.height θ - b.height γ).toNat`.
    suffices hrec : ∀ d : ℕ, ∀ u : ι, u ∈ compRoots b C → b.IsPos u →
        (b.height θ - b.height u).toNat = d →
        ∀ l : b.support, rootCoeff b u l ≤ rootCoeff b θ l from
      hrec (b.height θ - b.height γ).toNat γ hγC hγ_pos rfl j
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u huC hu_pos hd l
      by_cases huθ : u = θ
      · subst huθ; exact le_rfl
      · by_cases hdom : ∀ m : b.support, 0 ≤ P.pairing u m.1
        · -- `u` is dominant and positive in `C`, hence `0 < RootForm(θ, u)`, hence `0 < P.pairing θ u`,
          -- hence `δ := θ - u` is a positive root.
          have hu_pos_all : ∀ m : compSupport b C, 0 < rootCoeff b u m.1 :=
            rootCoeff_pos_of_dominant b huC hu_pos hdom
          have hL_pos : ∀ a : ι, 0 < P.RootForm (P.root a) (P.root a) := fun a => by
            obtain ⟨s, hs, hseq⟩ := (P.posRootForm ℤ).exists_pos_eq a
            have : P.RootForm (P.root a) (P.root a) = s := by
              simpa [RootPairing.posRootForm] using hseq.symm
            omega
          have hform_pos : 0 < P.RootForm (P.root θ) (P.root u) := by
            have hex_pos : ∃ m : compSupport b C, 0 < P.RootForm (P.root θ) (P.root m.1.1) := by
              by_contra hall; push Not at hall
              have hself : P.RootForm (P.root θ) (P.root θ) ≤ 0 := by
                conv_lhs => arg 2; rw [root_eq_sum_rootCoeff b θ]
                rw [map_sum]
                refine Finset.sum_nonpos fun m _ => ?_
                rw [map_zsmul, smul_eq_mul]
                by_cases hm : Quotient.mk (cartanSetoid b) m = C
                · exact mul_nonpos_of_nonneg_of_nonpos (rootCoeff_nonneg_of_isPos b hθ_pos m) (hall ⟨m, hm⟩)
                · simp [rootCoeff_eq_zero_of_comp_ne b (by rw [hθC]; exact hm)]
              linarith [hL_pos θ]
            obtain ⟨m₁, hm₁⟩ := hex_pos
            rw [root_eq_sum_rootCoeff b u, map_sum]
            refine Finset.sum_pos' (fun m _ => ?_) ⟨m₁.1, Finset.mem_univ _, ?_⟩
            · rw [map_zsmul, zsmul_eq_mul]
              have h2 := (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root θ m.1
              change 2 * P.RootForm (P.root θ) (P.root m.1) =
                P.pairing θ m.1 * P.RootForm (P.root m.1) (P.root m.1) at h2
              have hnn : 0 ≤ P.RootForm (P.root θ) (P.root m.1) := by
                have := mul_nonneg (hθ_dom m) (le_of_lt (hL_pos m.1)); linarith
              exact mul_nonneg (rootCoeff_nonneg_of_isPos b hu_pos m) hnn
            · rw [map_zsmul, zsmul_eq_mul]
              exact mul_pos (hu_pos_all m₁) hm₁
          have hpair_pos : 0 < P.pairingIn ℤ θ u := by
            have h2 := (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root θ u
            change 2 * P.RootForm (P.root θ) (P.root u) =
              P.pairing θ u * P.RootForm (P.root u) (P.root u) at h2
            have hp : P.pairingIn ℤ θ u = P.pairing θ u := P.algebraMap_pairingIn ℤ θ u
            have hLu := hL_pos u
            nlinarith
          obtain ⟨δ, hδ⟩ := P.root_sub_root_mem_of_pairingIn_pos hpair_pos (Ne.symm huθ)
          have hht_δ : 0 < b.height δ := by
            have hle : b.height u ≤ b.height θ := height_le_highestRootOfComp b huC
            have hne0 := b.height_ne_zero δ
            rw [b.height_sub hδ] at hne0 ⊢
            omega
          have hδ_pos : b.IsPos δ := hht_δ
          have hθ_eq : P.root θ = P.root u + P.root δ := eq_add_of_sub_eq' hδ.symm
          have hadd := rootCoeff_add b hθ_eq l
          have hnn := rootCoeff_nonneg_of_isPos b hδ_pos l
          omega
        · -- `u` is not dominant: find `m ∈ b.support` with `P.pairing u m < 0`, so `u + m` is a root.
          push Not at hdom
          obtain ⟨m, hm_neg⟩ := hdom
          have hm_neg' : P.pairingIn ℤ u m.1 < 0 := by
            have hp : P.pairingIn ℤ u m.1 = P.pairing u m.1 := P.algebraMap_pairingIn ℤ _ _
            omega
          have hne_neg : P.root u ≠ -P.root m.1 := by
            intro heq
            let := P.indexNeg
            have hidx : u = -m.1 := P.root.injective (by simpa using heq)
            have h1 : b.height u = -b.height m.1 := by rw [hidx, b.height_reflectionPerm_self]
            rw [b.height_one_of_mem_support m.2] at h1
            have : 0 < b.height u := hu_pos
            omega
          obtain ⟨w, hw⟩ := P.root_add_root_mem_of_pairingIn_neg hm_neg' hne_neg
          have hmC : Quotient.mk (cartanSetoid b) m = C := by
            by_contra hneC
            have hp0 := pairing_eq_zero_of_compOfRoot_ne b (i := u) (j := m.1) (by
              rw [huC, compOfRoot_of_mem_support]; exact Ne.symm hneC)
            omega
          have hwC : w ∈ compRoots b C := by
            have hw_m : rootCoeff b w m ≠ 0 := by
              rw [rootCoeff_add b hw m, rootCoeff_of_mem_support]
              have hnn := rootCoeff_nonneg_of_isPos b hu_pos m
              simp; omega
            exact (compOfRoot_eq_of_rootCoeff_ne_zero b hw_m).symm.trans hmC
          have hw_pos : b.IsPos w := hu_pos.add (b.isPos_of_mem_support m.2) hw
          have hht_w : b.height w = b.height u + 1 := by
            rw [b.height_add hw, b.height_one_of_mem_support m.2]
          have hle_u : b.height u ≤ b.height θ := height_le_highestRootOfComp b huC
          have hle_w : b.height w ≤ b.height θ := height_le_highestRootOfComp b hwC
          have hd_lt : (b.height θ - b.height w).toNat < d := by omega
          have hle_wl := ih _ hd_lt w hwC hw_pos rfl l
          have hadd := rootCoeff_add b hw l
          have hmn : 0 ≤ rootCoeff b m.1 l := by
            rw [rootCoeff_of_mem_support]; split_ifs <;> omega
          omega
  · let := P.indexNeg
    have hneg_pos : b.IsPos (-γ) := (RootPairing.Base.IsPos.neg_iff_not b γ).mpr hγ_pos
    have h1 := rootCoeff_nonneg_of_isPos b hneg_pos j
    change 0 ≤ rootCoeff b (P.reflectionPerm γ γ) j at h1
    rw [rootCoeff_neg] at h1
    have h2 := rootCoeff_nonneg_of_isPos b hθ_pos j
    dsimp only [θ] at h2 ⊢
    omega

end ComponentsAndHighestRoot

end GroupScheme

end AlgebraicGeometry
