import AlgGroups.Structure.RootDatumBridge

/-!
# Dominant bases and covectors vanishing on prescribed roots

Lattice- and root-datum-level lemmas about finite free `ℤ`-lattices and finite root data over `ℤ`.
Nothing here mentions groups.

* `exists_addMonoidHom_eq_zero_iff_ratCast_proportional`: given finitely many vectors `v i` and
  `χ ≠ 0` in a finite free `ℤ`-module, there is a covector `c` with `c χ = 0` vanishing on
  exactly those `v i` that are rational multiples of `χ`.
* `exists_addMonoidHom_apply_ne_zero_of_forall_smul_not_mem`: if no nonzero multiple of `x` lies
  in a submodule `N`, some covector kills `N` but not `x`.
* `RootDatum.exists_base_pos_of_regular`, `RootDatum.exists_base_dominant`,
  `RootDatum.exists_base_dominant_coweight`: every regular covector determines a base on whose
  simple roots it is positive; every covector is dominant for some base.
* `RootPairing.Base.rootCoeff_eq_zero_of_dominant`,
  `RootPairing.Base.root_eq_sum_of_dominant_vanishing`: a root on which a dominant covector
  vanishes is a combination of simple roots on which it vanishes.
* `exists_smul_add_vanishing_iff`, `RootPairing.Base.nonneg_of_large_smul_add_dominant`: for
  `N ≫ 0`, `N • g₁ + g₂` vanishes on a vector iff `g₁` and `g₂` both do, and its nonnegativity
  forces that of `g₁`.
-/

open RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### Integer estimates -/

private lemma exists_int_abs_lt {ι : Type*} [Finite ι] (w : ι → ℤ) : ∃ N : ℤ, 0 < N ∧ ∀ i, |w i| < N := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  refine ⟨1 + ∑ i, |w i|, ?_, fun i => ?_⟩
  · have : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    omega
  · have : |w i| ≤ ∑ i, |w i| :=
      Finset.single_le_sum (f := fun i => |w i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    omega

private lemma mul_add_eq_zero_iff_of_abs_lt {N a b : ℤ} (hb : |b| < N) :
    (N * a + b = 0 ↔ a = 0 ∧ b = 0) ∧ (0 ≤ N * a + b → 0 ≤ a) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hb
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have : N * a ≤ -N := by nlinarith
    refine ⟨⟨fun h => by omega, fun h => by omega⟩, fun h => by omega⟩
  · subst ha; simp
  · have : N ≤ N * a := by nlinarith
    refine ⟨⟨fun h => by omega, fun h => by omega⟩, fun _ => ha.le⟩

/-! ### a covector vanishing exactly on the multiples of `χ` -/

section CovectorKill

variable {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- If `v` is not a rational multiple of `χ ≠ 0`, some covector kills `χ` but not `v`. -/
private lemma exists_addMonoidHom_apply_eq_zero_apply_ne_zero {χ v : X} (hχ : χ ≠ 0)
    (hv : ¬ ∃ m n : ℤ, n ≠ 0 ∧ n • v = m • χ) : ∃ f : X →+ ℤ, f χ = 0 ∧ f v ≠ 0 := by
  classical
  let bs := Module.Free.chooseBasis ℤ X
  obtain ⟨j, hj⟩ : ∃ j, bs.repr χ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hχ (bs.repr.injective (by ext j; simp [h j]))
  by_contra hall
  push Not at hall
  apply hv
  refine ⟨bs.repr v j, bs.repr χ j, hj, ?_⟩
  apply bs.repr.injective
  ext k
  have := hall ((bs.repr χ j • bs.coord k - bs.repr χ k • bs.coord j).toAddMonoidHom)
    (by simp [mul_comm])
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.Basis.coord_apply, smul_eq_mul] at this
  simp only [map_zsmul, smul_apply, smul_eq_mul]
  linarith

/-- Given finitely many vectors `v i` and `χ ≠ 0` in a finite free `ℤ`-module, there is a
covector `c` with `c χ = 0` such that `c (v i) = 0` iff `v i` is a rational multiple of `χ`. -/
theorem exists_addMonoidHom_eq_zero_iff_ratCast_proportional {ι : Type*} [Finite ι] (v : ι → X) {χ : X}
    (hχ : χ ≠ 0) :
    ∃ c : X →+ ℤ, c χ = 0 ∧ ∀ i, c (v i) = 0 ↔ ∃ m n : ℤ, n ≠ 0 ∧ n • v i = m • χ := by
  classical
  let κ := {i : ι // ¬ ∃ m n : ℤ, n ≠ 0 ∧ n • v i = m • χ}
  have hf : ∀ i : κ, ∃ f : X →+ ℤ, f χ = 0 ∧ f (v i) ≠ 0 :=
    fun i => exists_addMonoidHom_apply_eq_zero_apply_ne_zero hχ i.2
  choose f hf0 hf1 using hf
  let F : X →+ (κ → ℤ) := AddMonoidHom.pi f
  have hF : ∀ x k, F x k = f k x := fun _ _ => rfl
  obtain ⟨g, hg⟩ := exists_regular_covector_of_free (fun i : κ => F (v i))
    (fun i h => hf1 i (by rw [← hF, h]; rfl))
  have hFχ : F χ = 0 := funext fun k => by rw [hF]; exact hf0 k
  refine ⟨g.comp F, by simp [hFχ], fun i => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hp
    exact hg ⟨i, hp⟩ h
  · rintro ⟨m, n, hn, h⟩
    have := congrArg (g.comp F) h
    rw [map_zsmul, map_zsmul, AddMonoidHom.comp_apply g F χ, hFχ, map_zero, smul_zero,
      smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hn

end CovectorKill

/-! ### bases from regular covectors, dominant bases -/

section Bases

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Copy of the (private) helper `baseOf_root_subset_baseOf_coroot_datum` of
`RootDatumBridge.lean`. -/
private lemma baseOf_root_subset_baseOf_coroot_datum' [Finite ι]
    (P : RootDatum ι X Y) [P.IsReduced]
    (f : X →+ ℤ) (hf : ∀ i, f (P.root i) ≠ 0)
    (g : Y →+ ℤ) (hfg : ∀ i, 0 < f (P.root i) ↔ 0 < g (P.coroot i)) :
    IsAddIndecomposable.baseOf P.root f ⊆ IsAddIndecomposable.baseOf P.coroot g := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  letI : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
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
roots are `f`-positive (the construction of `nonempty_base_of_rootDatum`, with `f` prescribed). -/
theorem _root_.RootDatum.exists_base_pos_of_regular [Finite ι]
    (P : RootDatum ι X Y) [P.IsReduced] (f : X →+ ℤ) (hf : ∀ i, f (P.root i) ≠ 0) :
    ∃ b : P.Base, ∀ i ∈ b.support, 0 < f (P.root i) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  letI : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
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
      (baseOf_root_subset_baseOf_coroot_datum' P f hf g hfg)
      (baseOf_root_subset_baseOf_coroot_datum' P.flip g hg f fun i => (hfg i).symm)
  let s := (Set.toFinite (IsAddIndecomposable.baseOf P.root f)).toFinset
  have hs_coe : (s : Set ι) = IsAddIndecomposable.baseOf P.root f := by simp [s]
  letI := P.indexNeg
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

/-- Every covector `f₀` of a finite reduced root datum over `ℤ` is dominant for some base:
`0 ≤ f₀ α` for every simple root `α`. -/
theorem _root_.RootDatum.exists_base_dominant [Finite ι] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [P.IsReduced] (f₀ : X →+ ℤ) :
    ∃ b : P.Base, ∀ i ∈ b.support, 0 ≤ f₀ (P.root i) := by
  classical
  letI : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  letI : Module.Free ℤ X := Module.free_of_finite_type_torsion_free'
  obtain ⟨f₁, hf₁⟩ := exists_regular_covector_of_free P.root (fun i => P.ne_zero i)
  obtain ⟨N, -, hN⟩ := exists_int_abs_lt (fun i => f₁ (P.root i))
  have hval : ∀ i, (N • f₀ + f₁) (P.root i) = N * f₀ (P.root i) + f₁ (P.root i) := fun i => by
    simp
  obtain ⟨b, hb⟩ := RootDatum.exists_base_pos_of_regular P (N • f₀ + f₁) fun i h => by
    rw [hval] at h
    exact hf₁ i ((mul_add_eq_zero_iff_of_abs_lt (hN i)).1.mp h).2
  exact ⟨b, fun i hi => (mul_add_eq_zero_iff_of_abs_lt (hN i)).2 (by have := hb i hi; rw [hval] at this; omega)⟩

/-- cocharacter form: every `y₀ : Y` is dominant for some base, `0 ≤ ⟨α, y₀⟩` for every
simple root `α`. -/
theorem _root_.RootDatum.exists_base_dominant_coweight [Finite ι] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [P.IsReduced] (y₀ : Y) :
    ∃ b : P.Base, ∀ i ∈ b.support, 0 ≤ P.toLinearMap (P.root i) y₀ :=
  RootDatum.exists_base_dominant P (P.toLinearMap.flip y₀).toAddMonoidHom

end Bases

/-! ### roots in the zero set of a dominant covector; the N-trick -/

section Dominant

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootDatum ι X Y}

/-- Let `f₀` be dominant for the base `b`. If `f₀` vanishes on a root `α`, then every
simple root with nonzero coefficient in `α` lies in the zero set of `f₀`. -/
theorem _root_.RootPairing.Base.rootCoeff_eq_zero_of_dominant (b : P.Base) (f₀ : X →+ ℤ)
    (hdom : ∀ j ∈ b.support, 0 ≤ f₀ (P.root j)) {i : ι} (h0 : f₀ (P.root i) = 0)
    (j : b.support) (hj : f₀ (P.root j) ≠ 0) : rootCoeff b i j = 0 := by
  classical
  have key : ∀ i' : ι, b.IsPos i' → f₀ (P.root i') = 0 → rootCoeff b i' j = 0 := by
    intro i' hpos h0'
    have hsum : ∑ k : b.support, rootCoeff b i' k * f₀ (P.root k) = 0 := by
      have := congrArg f₀ (root_eq_sum_rootCoeff b i')
      rw [map_sum] at this
      simpa [map_zsmul, smul_eq_mul, h0'] using this.symm
    have hnn : ∀ k ∈ (Finset.univ : Finset b.support), 0 ≤ rootCoeff b i' k * f₀ (P.root k) :=
      fun k _ => mul_nonneg (rootCoeff_nonneg_of_isPos b hpos k) (hdom k k.2)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ _)
    exact (mul_eq_zero.mp hj0).resolve_right hj
  letI := P.indexNeg
  rcases RootPairing.Base.IsPos.or_neg b i with hpos | hneg
  · exact key i hpos h0
  · have h0' : f₀ (P.root (-i)) = 0 := by
      change f₀ (P.root (P.reflectionPerm i i)) = 0
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg, h0, neg_zero]
    have := key (-i) hneg h0'
    change rootCoeff b (P.reflectionPerm i i) j = 0 at this
    rw [rootCoeff_neg] at this
    omega

/-- sum form: a root killed by a `b`-dominant covector `f₀` is the `ℤ`-combination (with
coefficients `rootCoeff`, all of one sign) of the simple roots killed by `f₀`. -/
theorem _root_.RootPairing.Base.root_eq_sum_of_dominant_vanishing [DecidableEq ι] (b : P.Base) (f₀ : X →+ ℤ)
    (hdom : ∀ j ∈ b.support, 0 ≤ f₀ (P.root j)) {i : ι} (h0 : f₀ (P.root i) = 0) :
    P.root i = ∑ j ∈ Finset.univ.filter (fun j : b.support => f₀ (P.root j) = 0),
      rootCoeff b i j • P.root j := by
  rw [Finset.sum_filter, root_eq_sum_rootCoeff b i]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rfl
  · rw [RootPairing.Base.rootCoeff_eq_zero_of_dominant b f₀ hdom h0 j hj, zero_smul]

/-- **N-trick.** For finitely many vectors `v i` and covectors `g₁ g₂`, there is `N > 0`
such that `y₀ := N • g₁ + g₂` vanishes on `v i` iff both `g₁` and `g₂` do, and `0 ≤ y₀ (v i)`
forces `0 ≤ g₁ (v i)`. -/
theorem exists_smul_add_vanishing_iff {κ : Type*} [Finite κ] (v : κ → X) (g₁ g₂ : X →+ ℤ) :
    ∃ N : ℤ, 0 < N ∧ ∀ i, ((N • g₁ + g₂) (v i) = 0 ↔ g₁ (v i) = 0 ∧ g₂ (v i) = 0) ∧
      (0 ≤ (N • g₁ + g₂) (v i) → 0 ≤ g₁ (v i)) := by
  obtain ⟨N, hN0, hN⟩ := exists_int_abs_lt (fun i => g₂ (v i))
  refine ⟨N, hN0, fun i => ?_⟩
  have hval : (N • g₁ + g₂) (v i) = N * g₁ (v i) + g₂ (v i) := by simp
  rw [hval]
  exact mul_add_eq_zero_iff_of_abs_lt (hN i)

omit [Finite ι] in
/-- **N-trick for bases.** If `b` is a base for which `N • g₁ + g₂` is dominant (`N` from
`exists_smul_add_vanishing_iff` for the roots), then `g₁` is `b`-dominant and the zero set of `N • g₁ + g₂` on
roots is the common zero set of `g₁` and `g₂`. -/
theorem _root_.RootPairing.Base.nonneg_of_large_smul_add_dominant (b : P.Base) (g₁ g₂ : X →+ ℤ) (N : ℤ)
    (hN : ∀ i, ((N • g₁ + g₂) (P.root i) = 0 ↔ g₁ (P.root i) = 0 ∧ g₂ (P.root i) = 0) ∧
      (0 ≤ (N • g₁ + g₂) (P.root i) → 0 ≤ g₁ (P.root i)))
    (hdom : ∀ j ∈ b.support, 0 ≤ (N • g₁ + g₂) (P.root j)) :
    ∀ j ∈ b.support, 0 ≤ g₁ (P.root j) :=
  fun j hj => (hN j).2 (hdom j hj)

end Dominant

/-! ### Lattice duality -/

/-- If no nonzero multiple of `x` lies in the subgroup `N` of a finitely generated abelian group,
some covector kills `N` but not `x`. -/
lemma exists_addMonoidHom_apply_ne_zero_of_forall_smul_not_mem {X : Type*} [AddCommGroup X] [Module.Finite ℤ X]
    (N : Submodule ℤ X) (x : X) (hx : ∀ n : ℤ, n ≠ 0 → n • x ∉ N) :
    ∃ f : X →+ ℤ, (∀ v ∈ N, f v = 0) ∧ f x ≠ 0 := by
  classical
  let Q := X ⧸ N
  let T := Submodule.torsion ℤ Q
  let π : X →ₗ[ℤ] Q ⧸ T := T.mkQ ∘ₗ N.mkQ
  have : Module.Free ℤ (Q ⧸ T) := Module.free_of_finite_type_torsion_free'
  have hπx : π x ≠ 0 := by
    intro h
    have h' : N.mkQ x ∈ T := (Submodule.Quotient.mk_eq_zero T).mp h
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp h'
    apply hx a (nonZeroDivisors.coe_ne_zero a)
    rw [← Submodule.Quotient.mk_eq_zero N, Submodule.Quotient.mk_smul]
    exact ha
  let bs := Module.Free.chooseBasis ℤ (Q ⧸ T)
  obtain ⟨j, hj⟩ : ∃ j, bs.repr (π x) j ≠ 0 := by
    by_contra h
    push Not at h
    exact hπx (bs.repr.injective (by ext j; simp [h j]))
  refine ⟨(bs.coord j ∘ₗ π).toAddMonoidHom, fun v hv => ?_, ?_⟩
  · have : π v = 0 := by
      change T.mkQ (N.mkQ v) = 0
      rw [Submodule.mkQ_apply N v, (Submodule.Quotient.mk_eq_zero N).mpr hv, map_zero]
    simp [this]
  · simpa using hj

end GroupScheme
end AlgebraicGeometry
