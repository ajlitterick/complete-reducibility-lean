/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.LatticeRootDatum

/-!
# Bases of finite reduced root data over `ℤ`

* `exists_regular_covector_of_free`: a finite root datum on a free lattice has a regular covector.
* `RootDatum.exists_base_pos_of_regular`, `nonempty_base_of_rootDatum`: a regular covector determines a base.
* `isFiniteCartan_cartanMatrix_of_rootDatum`: its Cartan matrix is of finite type.
-/

open Matrix

open scoped TensorProduct Matrix

open ReflectionParabolic

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Bases and Cartan matrices for any finite reduced `RootDatum` over `ℤ` -/

section RootDatumBases

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Every finite family of nonzero vectors in a finite-rank free `ℤ`-module `X` admits a linear
functional `f : X →+ ℤ` vanishing on none of them. -/
lemma exists_regular_covector_of_free {ι X : Type*} [Finite ι] [AddCommGroup X]
    [Module.Finite ℤ X] [Module.Free ℤ X] (v : ι → X) (hv : ∀ i, v i ≠ 0) :
    ∃ f : X →+ ℤ, ∀ i, f (v i) ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let b := Module.Free.chooseBasis ℤ X
  let κ := Module.Free.ChooseBasisIndex ℤ X
  let : Fintype κ := inferInstance
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let r := Fintype.card κ
  let M : ℤ := 1 + ∑ i : ι, ∑ j : Fin r, |b.repr (v i) (e j)|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : ι, ∑ j : Fin r, |b.repr (v i) (e j)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    omega
  have hM_gt : ∀ (i : ι) (j : Fin r), |b.repr (v i) (e j)| < M := fun i j => by
    have h1 : |b.repr (v i) (e j)| ≤ ∑ j' : Fin r, |b.repr (v i) (e j')| :=
      Finset.single_le_sum (f := fun j' : Fin r => |b.repr (v i) (e j')|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin r, |b.repr (v i) (e j')|) ≤
        ∑ i' : ι, ∑ j' : Fin r, |b.repr (v i') (e j')| :=
      Finset.single_le_sum (f := fun i' : ι => ∑ j' : Fin r, |b.repr (v i') (e j')|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    omega
  let f : X →+ ℤ :=
    { toFun := fun x => ∑ j : Fin r, b.repr x (e j) * M ^ j.val
      map_zero' := by simp
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib] }
  refine ⟨f, fun i => ?_⟩
  have hne : ∃ j : Fin r, b.repr (v i) (e j) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv i
    apply b.repr.injective
    ext k
    simpa [e.apply_symm_apply] using hall (e.symm k)
  let S : Finset (Fin r) := Finset.univ.filter fun j => b.repr (v i) (e j) ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let jmax := S.max' hSne
  have hjmax_mem : jmax ∈ S := Finset.max'_mem S hSne
  have hjmax_ne : b.repr (v i) (e jmax) ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
  have hhi : ∀ j : Fin r, jmax.val < j.val → b.repr (v i) (e j) = 0 := by
    intro j hj
    by_contra hne'
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
    have hle : j ≤ jmax := Finset.le_max' S j hmem
    exact not_lt_of_ge hle hj
  -- Split `f (v i)` at `jmax`: `|∑_{j < jmax} c_j M^j| < M^{jmax} ≤ |c_{jmax} M^{jmax}|`.
  have hbound : |∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
      b.repr (v i) (e j) * M ^ j.val| < M ^ jmax.val := by
    have hsum_le : |∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
        b.repr (v i) (e j) * M ^ j.val| ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
          (M - 1) * M ^ j.val := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_pow, abs_of_pos hM_pos]
      have hcj : |b.repr (v i) (e j)| ≤ M - 1 := by linarith [hM_gt i j]
      exact mul_le_mul_of_nonneg_right hcj (pow_nonneg (le_of_lt hM_pos) _)
    have hgeom : ∀ k : ℕ, ∑ m ∈ Finset.range k, (M - 1) * M ^ m = M ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have hinj : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
        (M - 1) * M ^ j.val = ∑ m ∈ Finset.range jmax.val, (M - 1) * M ^ m := by
      refine Finset.sum_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun j₁ _ j₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) jmax.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hinj, hgeom] at hsum_le
    omega
  have hsplit : f (v i) = b.repr (v i) (e jmax) * M ^ jmax.val +
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
        b.repr (v i) (e j) * M ^ j.val := by
    change ∑ j : Fin r, b.repr (v i) (e j) * M ^ j.val = _
    rw [← Finset.sum_subset (s₁ := insert jmax (Finset.univ.filter fun j : Fin r => j.val < jmax.val))
      (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp)]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt] at hj
      have hgt : jmax.val < j.val := lt_of_le_of_ne hj.2 fun h => hj.1 (Fin.ext h.symm)
      rw [hhi j hgt, zero_mul]
  intro hf0
  rw [hsplit] at hf0
  have heq : |b.repr (v i) (e jmax) * M ^ jmax.val| =
      |∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
        b.repr (v i) (e j) * M ^ j.val| := by
    rw [eq_neg_of_add_eq_zero_left hf0, abs_neg]
  rw [abs_mul, abs_pow, abs_of_pos hM_pos] at heq
  have hge1 : 1 ≤ |b.repr (v i) (e jmax)| := Int.one_le_abs hjmax_ne
  have hge : M ^ jmax.val ≤ |b.repr (v i) (e jmax)| * M ^ jmax.val :=
    le_mul_of_one_le_left (pow_nonneg (le_of_lt hM_pos) _) hge1
  linarith

/-- Helper: direct `ℤ`-proof of `baseOf P.root f ⊆ baseOf P.coroot g` using
`P.corootForm_self_smul_root`: `l i • α_i = l j • α_j + l k • α_k`. -/
lemma baseOf_root_subset_baseOf_coroot_datum [Finite ι]
    (P : RootDatum ι X Y) [P.IsReduced]
    (f : X →+ ℤ) (hf : ∀ i, f (P.root i) ≠ 0)
    (g : Y →+ ℤ) (hfg : ∀ i, 0 < f (P.root i) ↔ 0 < g (P.coroot i)) :
    IsAddIndecomposable.baseOf P.root f ⊆ IsAddIndecomposable.baseOf P.coroot g := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  let : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  let s := IsAddIndecomposable.baseOf P.root f
  have hli : LinearIndepOn ℤ P.root s := P.linearIndepOn_root_baseOf' (S := ℤ) f.toIntLinearMap hf
  intro i hi
  refine ⟨(hfg i).mp hi.1, fun j hj k hk contra => ?_⟩
  let l : ι → ℤ := fun u => P.CorootForm (P.coroot u) (P.coroot u)
  have hl_pos : ∀ u : ι, 0 < l u := fun u => by
    obtain ⟨t, ht, hteq⟩ := (P.flip.posRootForm ℤ).exists_pos_eq u
    have : l u = t := hteq.symm
    omega
  have hrel : l i • P.root i = l j • P.root j + l k • P.root k := by
    have hcop := congrArg (fun y => (2 : ℕ) • P.CoPolarization y) contra
    simp only [map_add, smul_add] at hcop
    have hsm : ∀ u : ι, (2 : ℕ) • P.CoPolarization (P.coroot u) = l u • P.root u := fun u =>
      (P.corootForm_self_smul_root u).symm
    rw [hsm i, hsm j, hsm k] at hcop
    exact hcop
  have hexp : ∀ u : ι, 0 < f (P.root u) →
      ∃ c : s → ℕ, ∑ x : s, (c x : ℤ) • P.root x = P.root u := by
    intro u hu
    have hmem : P.root u ∈ AddSubmonoid.closure (P.root '' s) := by
      rw [AddSubmonoid.closure_image_isAddIndecomposable_baseOf]
      exact AddSubmonoid.subset_closure ⟨u, hu, rfl⟩
    rw [← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid,
      Fintype.mem_span_image_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, by simpa [natCast_zsmul] using hc⟩
  obtain ⟨a, ha⟩ := hexp j ((hfg j).mpr hj)
  obtain ⟨b, hb⟩ := hexp k ((hfg k).mpr hk)
  let si : s := ⟨i, hi⟩
  have hsum_eq : ∑ x : s, (if x = si then l i else 0) • P.root x =
      ∑ x : s, (l j * a x + l k * b x) • P.root x := by
    have hlhs : ∑ x : s, (if x = si then l i else 0) • P.root x = l i • P.root i := by
      rw [Finset.sum_eq_single si]
      · simp [si]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : ∑ x : s, (l j * a x + l k * b x) • P.root x =
        l j • P.root j + l k • P.root k := by
      rw [← ha, ← hb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_smul, mul_smul, mul_smul]
    rw [hlhs, hrhs, hrel]
  have hcoeff : ∀ x : s, (if x = si then l i else 0) = l j * a x + l k * b x :=
    Fintype.linearIndependent_iffₛ.mp hli _ _ hsum_eq
  have ha_zero : ∀ x : s, x ≠ si → a x = 0 := by
    intro x hx
    have hcx := hcoeff x
    simp only [hx, ↓reduceIte] at hcx
    have h1 : 0 ≤ l j * a x := mul_nonneg (le_of_lt (hl_pos j)) (Nat.cast_nonneg _)
    have h2 : 0 ≤ l k * b x := mul_nonneg (le_of_lt (hl_pos k)) (Nat.cast_nonneg _)
    have h3 : l j * a x = 0 := by omega
    exact Int.ofNat_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (ne_of_gt (hl_pos j)))
  have hrootj : P.root j = (a si : ℤ) • P.root i := by
    rw [← ha]
    refine Finset.sum_eq_single si ?_ ?_
    · intro x _ hx; rw [ha_zero x hx, Nat.cast_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdep : ¬ LinearIndependent ℤ ![P.root i, P.root j] := by
    rw [LinearIndependent.pair_iff]
    push Not
    exact ⟨a si, -1, by simp [hrootj], fun _ h => by omega⟩
  rcases RootPairing.IsReduced.eq_or_eq_neg i j hdep with hij | hij
  · have hEq : i = j := P.root.injective hij
    subst hEq
    have hk0 : P.coroot k = 0 := by
      have := congrArg (fun y => y - P.coroot i) contra
      simpa using this.symm
    exact (P.flip.ne_zero k hk0).elim
  · have hpos_i : 0 < f (P.root i) := hi.1
    have hpos_j : 0 < f (P.root j) := (hfg j).mpr hj
    rw [hij, map_neg] at hpos_i
    omega

/-- Every regular covector `f` of a finite reduced root datum determines a base all of whose simple
roots are `f`-positive. -/
theorem _root_.RootDatum.exists_base_pos_of_regular [Finite ι]
    (P : RootDatum ι X Y) [P.IsReduced] (f : X →+ ℤ) (hf : ∀ i, f (P.root i) ≠ 0) :
    ∃ b : P.Base, ∀ i ∈ b.support, 0 < f (P.root i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  let : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  let g : Y →+ ℤ := (f.toIntLinearMap ∘ₗ P.CoPolarization).toAddMonoidHom
  have hgf : ∀ i : ι,
      2 * g (P.coroot i) = P.CorootForm (P.coroot i) (P.coroot i) * f (P.root i) := by
    intro i
    change 2 * f (P.CoPolarization (P.coroot i)) = _
    have h := congrArg f (P.corootForm_self_smul_root i)
    simp only [map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact h.symm
  have hl_pos : ∀ i : ι, 0 < P.CorootForm (P.coroot i) (P.coroot i) := fun i => by
    obtain ⟨t, ht, hteq⟩ := (P.flip.posRootForm ℤ).exists_pos_eq i
    have : P.CorootForm (P.coroot i) (P.coroot i) = t := hteq.symm
    omega
  have hfg : ∀ i : ι, 0 < f (P.root i) ↔ 0 < g (P.coroot i) := fun i => by
    have h1 := hgf i
    have h2 := hl_pos i
    constructor <;> intro h
    · nlinarith
    · nlinarith
  have hg : ∀ i : ι, g (P.coroot i) ≠ 0 := fun i h0 => by
    have h1 := hgf i
    rw [h0, mul_zero] at h1
    exact hf i ((mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt (hl_pos i)))
  have hbase_eq : IsAddIndecomposable.baseOf P.root f = IsAddIndecomposable.baseOf P.coroot g :=
    Set.Subset.antisymm
      (baseOf_root_subset_baseOf_coroot_datum P f hf g hfg)
      (baseOf_root_subset_baseOf_coroot_datum P.flip g hg f fun i => (hfg i).symm)
  let s := (Set.toFinite (IsAddIndecomposable.baseOf P.root f)).toFinset
  have hs_coe : (s : Set ι) = IsAddIndecomposable.baseOf P.root f := by simp [s]
  let := P.indexNeg
  refine ⟨{
    support := s
    linearIndepOn_root := by
      rw [hs_coe]; exact P.linearIndepOn_root_baseOf' (S := ℤ) f.toIntLinearMap hf
    linearIndepOn_coroot := by
      rw [hs_coe, hbase_eq]
      exact P.flip.linearIndepOn_root_baseOf' (S := ℤ) g.toIntLinearMap hg
    root_mem_or_neg_mem := fun i => by
      rw [hs_coe]
      exact IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.root f i (hf i) (by simp)
    coroot_mem_or_neg_mem := fun i => by
      rw [hs_coe, hbase_eq]
      exact IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.coroot g i (hg i) (by simp) },
    fun i hi => ?_⟩
  have hi' : i ∈ IsAddIndecomposable.baseOf P.root f := by
    rw [← hs_coe]; exact hi
  exact hi'.1

/-- **Every finite reduced `RootDatum` over `ℤ` admits a `RootPairing.Base`** (without requiring
field coefficients or `[P.IsRootSystem]`). -/
theorem nonempty_base_of_rootDatum [Finite ι] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [P.IsReduced] : Nonempty P.Base := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  let : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  let : Module.Free ℤ X := Module.free_of_finite_type_torsion_free'
  obtain ⟨f, hf⟩ := exists_regular_covector_of_free P.root (fun i => P.ne_zero i)
  exact ⟨(RootDatum.exists_base_pos_of_regular P f hf).choose⟩

/-- For any base `b` of a finite `RootDatum P` over `ℤ`, its Cartan matrix `b.cartanMatrix`
satisfies `Matrix.IsFiniteCartan` (without requiring `[P.IsRootSystem]`). -/
theorem isFiniteCartan_cartanMatrix_of_rootDatum [Finite ι] [DecidableEq ι]
    (P : RootDatum ι X Y) (b : P.Base) : b.cartanMatrix.IsFiniteCartan := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  let : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  have hdiag : ∀ i : b.support, b.cartanMatrix i i = 2 := b.cartanMatrix_apply_same
  have hoff : ∀ i j : b.support, i ≠ j → b.cartanMatrix i j ≤ 0 := b.cartanMatrix_le_zero_of_ne
  -- Symmetriser `d i := P.CorootForm (P.coroot i) (P.coroot i) > 0`:
  -- `(diagonal d * b.cartanMatrix) i j = d i * P.pairing i j = 2 * P.CorootForm (P.coroot i) (P.coroot j)`.
  let d : b.support → ℤ := fun i => P.CorootForm (P.coroot i) (P.coroot i)
  have hd_pos : ∀ i : b.support, 0 < d i := fun i => by
    obtain ⟨t, ht, hteq⟩ := (P.flip.posRootForm ℤ).exists_pos_eq i
    have : d i = t := hteq.symm
    omega
  have hQ_eq : ∀ i j : b.support,
      (diagonal d * b.cartanMatrix) i j = 2 * P.CorootForm (P.coroot i) (P.coroot j) := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, d, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def]
    have h1 := (P.flip.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root j i
    change 2 * P.CorootForm (P.coroot j) (P.coroot i) =
      P.pairing i j * P.CorootForm (P.coroot i) (P.coroot i) at h1
    have hsym : P.CorootForm (P.coroot j) (P.coroot i) = P.CorootForm (P.coroot i) (P.coroot j) :=
      P.flip.rootForm_symmetric.eq _ _
    have hp : P.pairingIn ℤ i j = P.pairing i j := P.algebraMap_pairingIn ℤ i j
    rw [hp, ← hsym, h1, mul_comm]
  have hQ_posDef : (diagonal d * b.cartanMatrix).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ_eq]
      exact congrArg (2 * ·) (P.flip.rootForm_symmetric.eq _ _)
    · let v : Y := ∑ i : b.support, x i • P.coroot i
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hx; funext i
        exact Fintype.linearIndependent_iff.mp b.linearIndepOn_coroot x hv0 i
      have hquad : star x ⬝ᵥ (diagonal d * b.cartanMatrix) *ᵥ x = 2 * P.CorootForm v v := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, hQ_eq]
        have hbil : P.CorootForm v v =
            ∑ i : b.support, ∑ j : b.support, x i * x j * P.CorootForm (P.coroot i) (P.coroot j) := by
          simp only [v, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hbil, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hquad]
      have hv_mem : v ∈ P.flip.rootSpan ℤ :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)
      have hv_pos : 0 < P.CorootForm v v := by
        have hv' : (⟨v, hv_mem⟩ : P.flip.rootSpan ℤ) ≠ 0 := fun h =>
          hv_ne (congrArg Subtype.val h)
        have hpos := P.flip.posRootForm_posForm_pos_of_ne_zero ℤ hv'
        have heq := P.flip.algebraMap_posRootForm_posForm ℤ ⟨v, hv_mem⟩ ⟨v, hv_mem⟩
        change ((P.flip.posRootForm ℤ).posForm ⟨v, hv_mem⟩) ⟨v, hv_mem⟩ = P.CorootForm v v at heq
        linarith
      linarith
  exact Matrix.IsFiniteCartan.mk_of_exists_posDef hdiag hoff ⟨d, hd_pos, hQ_posDef⟩

end RootDatumBases

end GroupScheme

end AlgebraicGeometry
