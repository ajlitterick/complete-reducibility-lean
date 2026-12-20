import AlgGroups.Foundations.Dimension
import AlgGroups.Foundations.ReductiveGroup
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Multiplicative Jordan–Chevalley Decomposition, Kolchin's Theorem, and Unipotent Radical

This file establishes the intrinsic Jordan–Chevalley decomposition for `k`-points of affine
algebraic groups over an algebraically closed field `k`, Burnside's and Kolchin's theorems, and
the existence and characterization of the unipotent radical `R_u(G)`:

## Main results

1. **Linear algebra over `IsAlgClosed k`**:
   * `isSemisimple_iff_exists_eigenbasis`: semisimple endomorphisms on finite-dimensional spaces
     over `k = k̄` are diagonalizable.
   * `isSemisimple_prodMap`, `isSemisimple_tensorMap`, `isUnipotentElem_prodCongr`,
     `isUnipotentElem_tensorCongr`: stability under direct sums and tensor products.
   * `mul_jordan_chevalley_intertwine`: every linear map intertwining two automorphisms also
     intertwines their multiplicative Jordan–Chevalley parts.
   * `isSemisimpleElem_of_pow_eq_one`: finite-order automorphisms of order coprime to `char k`
     are semisimple.
   * `burnside_subalgebra_eq_top`: Burnside's theorem over `IsAlgClosed k`.
   * `kolchin_exists_common_fixed_vec` and `kolchin_upperUnitriangular_basis`: Kolchin's theorem
     for submonoids of unipotent automorphisms in arbitrary characteristic.
   * `exists_simultaneous_eigenbasis_of_commute`: simultaneous diagonalization of commuting
     semisimple endomorphisms.

2. **Intrinsic multiplicative Jordan–Chevalley in `G(k)`**:
   * `jordanSemisimple`, `jordanUnipotent`, `IsSemisimplePoint`, `IsUnipotentPoint`.
   * `jordan_mul`, `jordan_commute`, `jordan_unique`, `jordan_comodule`,
     `jordan_map_bialgHom`, `jordan_mem_ofHopfIdeal`, `jordan_conj`,
     `jordan_commute_of_commute`, `jordan_mul_of_commute`, `isSemisimplePoint_of_pow_eq_one`.

3. **Unipotent algebraic groups & unipotent radical `R_u(G)`**:
   * `isUnipotent_iff_forall_isUnipotentPoint`: Kolchin's theorem for smooth affine algebraic
     groups over `k = k̄`.
   * `isUnipotent_of_closedImmersion`, `isUnipotent_image_of_bialgHom`,
     `isUnipotentPoint_mul_of_normal`.
   * `unipotentRadicalIdeal`, `unipotentRadical`: the unique largest smooth connected normal
     unipotent closed subgroup scheme `R_u(G)` of a smooth affine algebraic group `G = Spec A`.
   * `isReductive_iff_unipotentRadical_trivial`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### 1. Linear Algebra: Semisimple, Unipotent, Burnside, and Kolchin -/

section LinearAlgebraHelpers

private lemma finsupp_finset_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (F : γ → α →₀ β) (a : α) :
    (∑ c ∈ s, F c) a = ∑ c ∈ s, F c a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons c s hc ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]

variable {k : Type u} [Field k]

/-- If the eigenspaces of `f : Module.End k V` span `V` (where `V` is finite-dimensional),
then there exists a finite `k`-basis of `V` consisting of eigenvectors of `f`. -/
lemma exists_eigenbasis_of_iSup_eigenspace_eq_top {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {f : Module.End k V}
    (hspan : (⨆ μ : k, f.eigenspace μ) = ⊤) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k V) (lam : Fin n → k),
      ∀ i, f (b i) = lam i • b i := by
  classical
  let S : Set V := ⋃ μ : k, (f.eigenspace μ : Set V)
  have hSspan : Submodule.span k S = ⊤ := by
    rw [Submodule.span_iUnion]
    simpa [Submodule.span_coe_eq_restrictScalars] using hspan
  obtain ⟨B, hBS, hBspan, hBind⟩ := exists_linearIndependent k S
  have hBtop : Submodule.span k B = ⊤ := hBspan.trans hSspan
  let bSet : Module.Basis B k V := Module.Basis.mk hBind (by rw [Subtype.range_coe]; exact hBtop.ge)
  have : Finite B := Module.Finite.finite_basis bSet
  let : Fintype B := Fintype.ofFinite B
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let b : Module.Basis (Fin (Fintype.card B)) k V := bSet.reindex e.symm
  have hmem : ∀ i : Fin (Fintype.card B), ∃ μ : k, f (b i) = μ • b i := by
    intro i
    have hbi : b i = (e i : V) := by simp [b, bSet]
    rw [hbi]
    have hmemS : (e i : V) ∈ S := hBS (e i).2
    obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp hmemS
    exact ⟨μ, Module.End.mem_eigenspace_iff.mp hμ⟩
  choose lam hlam using hmem
  exact ⟨Fintype.card B, b, lam, hlam⟩

/-- If `f : Module.End k V` has a finite eigenbasis, then `f.IsSemisimple`. -/
lemma isSemisimple_of_eigenbasis {V : Type*} [AddCommGroup V] [Module k V]
    {n : ℕ} (b : Module.Basis (Fin n) k V) (lam : Fin n → k)
    {f : Module.End k V} (hf : ∀ i, f (b i) = lam i • b i) :
    f.IsSemisimple := by
  classical
  let S : Finset k := Finset.univ.image lam
  let P : Polynomial k := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
  have hP_sep : ∀ T : Finset k, (∏ μ ∈ T, (Polynomial.X - Polynomial.C μ)).Separable := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [Polynomial.separable_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      refine (Polynomial.separable_X_sub_C).mul ih ?_
      refine IsCoprime.prod_right fun μ hμ => ?_
      have hne : a ≠ μ := fun h => ha (h ▸ hμ)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hne))
  have hP_sq : Squarefree P := (hP_sep S).squarefree
  have hP_kill : Polynomial.aeval f P = 0 := by
    apply b.ext; intro i
    rw [LinearMap.zero_apply]
    have hiS : lam i ∈ S := Finset.mem_image_of_mem lam (Finset.mem_univ i)
    have hsplit : P = (∏ μ ∈ S.erase (lam i), (Polynomial.X - Polynomial.C μ)) *
        (Polynomial.X - Polynomial.C (lam i)) := by
      rw [mul_comm, Finset.mul_prod_erase S (fun μ => Polynomial.X - Polynomial.C μ) hiS]
    rw [hsplit, map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, LinearMap.sub_apply, hf i]
    change (Polynomial.aeval f _) (lam i • b i - lam i • b i) = 0
    rw [sub_self, map_zero]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hP_sq hP_kill

/-- Over an algebraically closed field `k`, a linear endomorphism `f` of a finite-dimensional
vector space `V` is semisimple iff it admits an eigenbasis. -/
lemma isSemisimple_iff_exists_eigenbasis [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {f : Module.End k V} :
    f.IsSemisimple ↔
      ∃ (n : ℕ) (b : Module.Basis (Fin n) k V) (lam : Fin n → k), ∀ i, f (b i) = lam i • b i :=
  ⟨fun hf => exists_eigenbasis_of_iSup_eigenspace_eq_top hf.iSup_eigenspace_eq_top,
   fun ⟨_, b, lam, h⟩ => isSemisimple_of_eigenbasis b lam h⟩

/-- Direct sum of two semisimple endomorphisms over `IsAlgClosed k` is semisimple. -/
lemma isSemisimple_prodMap [IsAlgClosed k] {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {f : Module.End k V} {g : Module.End k W}
    (hf : f.IsSemisimple) (hg : g.IsSemisimple) :
    Module.End.IsSemisimple (f.prodMap g) := by
  obtain ⟨nV, bV, lamV, hV⟩ := isSemisimple_iff_exists_eigenbasis.mp hf
  obtain ⟨nW, bW, lamW, hW⟩ := isSemisimple_iff_exists_eigenbasis.mp hg
  let bSum : Module.Basis (Fin nV ⊕ Fin nW) k (V × W) := bV.prod bW
  let e : Fin (nV + nW) ≃ Fin nV ⊕ Fin nW := finSumFinEquiv.symm
  let b : Module.Basis (Fin (nV + nW)) k (V × W) := bSum.reindex e.symm
  let lam : Fin (nV + nW) → k := fun idx => (e idx).elim lamV lamW
  refine isSemisimple_of_eigenbasis b lam fun idx => ?_
  have hb : b idx = bSum (e idx) := by simp [b]
  rw [hb]
  cases h : e idx with
  | inl i => simp [lam, h, bSum, LinearMap.prodMap_apply, hV i]
  | inr j => simp [lam, h, bSum, LinearMap.prodMap_apply, hW j]

/-- Tensor product of two semisimple endomorphisms over `IsAlgClosed k` is semisimple. -/
lemma isSemisimple_tensorMap [IsAlgClosed k] {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {f : Module.End k V} {g : Module.End k W}
    (hf : f.IsSemisimple) (hg : g.IsSemisimple) :
    Module.End.IsSemisimple (TensorProduct.map f g) := by
  obtain ⟨nV, bV, lamV, hV⟩ := isSemisimple_iff_exists_eigenbasis.mp hf
  obtain ⟨nW, bW, lamW, hW⟩ := isSemisimple_iff_exists_eigenbasis.mp hg
  let bProd : Module.Basis (Fin nV × Fin nW) k (V ⊗[k] W) := bV.tensorProduct bW
  let e : Fin (nV * nW) ≃ Fin nV × Fin nW := finProdFinEquiv.symm
  let b : Module.Basis (Fin (nV * nW)) k (V ⊗[k] W) := bProd.reindex e.symm
  let lam : Fin (nV * nW) → k := fun idx => lamV (e idx).1 * lamW (e idx).2
  refine isSemisimple_of_eigenbasis b lam fun idx => ?_
  have hb : b idx = bV (e idx).1 ⊗ₜ[k] bW (e idx).2 := by
    dsimp only [b, bProd]
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact bV.tensorProduct_apply bW (e idx).1 (e idx).2
  rw [hb, TensorProduct.map_tmul, hV, hW, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', smul_smul, mul_comm]; rfl

/-- Tensor product of two semisimple automorphisms over `IsAlgClosed k` is semisimple. -/
lemma isSemisimpleElem_tensorCongr [IsAlgClosed k] {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {gV : V ≃ₗ[k] V} {gW : W ≃ₗ[k] W}
    (hV : IsSemisimpleElem gV) (hW : IsSemisimpleElem gW) :
    IsSemisimpleElem (TensorProduct.congr gV gW) :=
  isSemisimple_tensorMap hV hW

/-- Direct sum of two unipotent automorphisms is unipotent. -/
lemma isUnipotentElem_prodCongr {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {uV : V ≃ₗ[k] V} {uW : W ≃ₗ[k] W}
    (hV : IsUnipotentElem uV) (hW : IsUnipotentElem uW) :
    IsUnipotentElem (uV.prodCongr uW) := by
  obtain ⟨a, ha⟩ := hV
  obtain ⟨b, hb⟩ := hW
  refine ⟨max a b, ?_⟩
  have hsub : (uV.prodCongr uW).toLinearMap - 1 =
      (uV.toLinearMap - 1).prodMap (uW.toLinearMap - 1) := by
    apply LinearMap.ext; rintro ⟨v, w⟩; simp
  rw [hsub]
  have hpow : ∀ m : ℕ, ((uV.toLinearMap - 1).prodMap (uW.toLinearMap - 1)) ^ m =
      ((uV.toLinearMap - 1) ^ m).prodMap ((uW.toLinearMap - 1) ^ m) := by
    intro m
    induction m with
    | zero => apply LinearMap.ext; rintro ⟨v, w⟩; rfl
    | succ m ih =>
      rw [pow_succ, pow_succ, pow_succ, ih]
      apply LinearMap.ext; rintro ⟨v, w⟩; rfl
  rw [hpow]
  have h1 : (uV.toLinearMap - 1) ^ max a b = 0 := by
    rw [← Nat.add_sub_of_le (le_max_left a b), pow_add, ha, zero_mul]
  have h2 : (uW.toLinearMap - 1) ^ max a b = 0 := by
    rw [← Nat.add_sub_of_le (le_max_right a b), pow_add, hb, zero_mul]
  rw [h1, h2]
  apply LinearMap.ext; rintro ⟨v, w⟩; simp

/-- Tensor product of two unipotent automorphisms is unipotent. -/
lemma isUnipotentElem_tensorCongr {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {uV : V ≃ₗ[k] V} {uW : W ≃ₗ[k] W}
    (hV : IsUnipotentElem uV) (hW : IsUnipotentElem uW) :
    IsUnipotentElem (TensorProduct.congr uV uW) := by
  let nV : Module.End k V := uV.toLinearMap - 1
  let nW : Module.End k W := uW.toLinearMap - 1
  let A : Module.End k (V ⊗[k] W) := TensorProduct.map nV (LinearMap.id : Module.End k W)
  let B : Module.End k (V ⊗[k] W) := TensorProduct.map (LinearMap.id : Module.End k V) nW
  have hdecomp : (TensorProduct.congr uV uW).toLinearMap - 1 = A + B + A * B := by
    apply TensorProduct.ext'; intro v w
    change uV v ⊗ₜ[k] uW w - v ⊗ₜ[k] w =
      (uV v - v) ⊗ₜ[k] w + v ⊗ₜ[k] (uW w - w) + (uV v - v) ⊗ₜ[k] (uW w - w)
    rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_sub]
    abel
  have hAB : Commute A B := by
    apply TensorProduct.ext'; intro v w
    change nV v ⊗ₜ[k] nW w = nV v ⊗ₜ[k] nW w
    rfl
  have hAnil : IsNilpotent A := by
    obtain ⟨a, ha⟩ := hV
    refine ⟨a, ?_⟩
    have hpow : ∀ m : ℕ, A ^ m = TensorProduct.map (nV ^ m) (LinearMap.id : Module.End k W) := by
      intro m; induction m with
      | zero => apply TensorProduct.ext'; intro v w; rfl
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]
        apply TensorProduct.ext'; intro v w; rfl
    rw [hpow, ha]
    apply TensorProduct.ext'; intro v w; simp
  have hBnil : IsNilpotent B := by
    obtain ⟨b, hb⟩ := hW
    refine ⟨b, ?_⟩
    have hpow : ∀ m : ℕ, B ^ m = TensorProduct.map (LinearMap.id : Module.End k V) (nW ^ m) := by
      intro m; induction m with
      | zero => apply TensorProduct.ext'; intro v w; rfl
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]
        apply TensorProduct.ext'; intro v w; rfl
    rw [hpow, hb]
    apply TensorProduct.ext'; intro v w; simp
  change IsNilpotent ((TensorProduct.congr uV uW).toLinearMap - 1)
  rw [hdecomp]
  have h1 : IsNilpotent (A + B) := hAB.isNilpotent_add hAnil hBnil
  have h2 : IsNilpotent (A * B) := hAB.isNilpotent_mul_right hAnil
  have hcomm12 : Commute (A + B) (A * B) :=
    (Commute.refl A |>.mul_right hAB).add_left (hAB.symm.mul_right (Commute.refl B))
  exact hcomm12.isNilpotent_add h1 h2

/-- An automorphism that is both semisimple and unipotent is the identity. -/
lemma eq_one_of_isSemisimpleElem_of_isUnipotentElem [PerfectField k] {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {g : V ≃ₗ[k] V}
    (hs : IsSemisimpleElem g) (hu : IsUnipotentElem g) : g = 1 := by
  have huniq := mul_jordan_chevalley_unique hs isUnipotentElem_one (Commute.one_right g)
    isSemisimpleElem_one hu (Commute.one_left g) (by ext v; rfl)
  exact huniq.1

/-- The inverse of a semisimple automorphism is semisimple. -/
lemma isSemisimpleElem_inv {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {g : V ≃ₗ[k] V} (hs : IsSemisimpleElem g) : IsSemisimpleElem g⁻¹ := by
  have hg_inv_mem : g.symm.toLinearMap ∈ Algebra.adjoin k {g.toLinearMap} := by
    have : FiniteDimensional k (Algebra.adjoin k {g.toLinearMap}) := inferInstance
    let gSub : Algebra.adjoin k {g.toLinearMap} :=
      ⟨g.toLinearMap, Algebra.self_mem_adjoin_singleton k g.toLinearMap⟩
    have hg_inv_g : g.symm.toLinearMap * g.toLinearMap = 1 := by ext v; simp
    have hinj : Function.Injective (LinearMap.mulLeft k gSub) := by
      intro x y hxy
      apply Subtype.ext
      have h' : g.toLinearMap * x.1 = g.toLinearMap * y.1 := congrArg Subtype.val hxy
      have h'' := congrArg (g.symm.toLinearMap * ·) h'
      simpa only [← mul_assoc, hg_inv_g, one_mul] using h''
    obtain ⟨⟨t, ht_mem⟩, ht⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
    have hgt : g.toLinearMap * t = 1 := congrArg Subtype.val ht
    have hteq : t = g.symm.toLinearMap := by
      calc t = (g.symm.toLinearMap * g.toLinearMap) * t := by rw [hg_inv_g, one_mul]
        _ = g.symm.toLinearMap * (g.toLinearMap * t) := mul_assoc _ _ _
        _ = g.symm.toLinearMap := by rw [hgt, mul_one]
    exact hteq ▸ ht_mem
  exact hs.of_mem_adjoin_singleton hg_inv_mem

/-- The inverse of a unipotent automorphism is unipotent. -/
lemma isUnipotentElem_inv {V : Type*} [AddCommGroup V] [Module k V]
    {g : V ≃ₗ[k] V} (hu : IsUnipotentElem g) : IsUnipotentElem g⁻¹ := by
  change IsNilpotent (g.symm.toLinearMap - 1)
  have hsub : g.symm.toLinearMap - 1 = (-g.symm.toLinearMap) * (g.toLinearMap - 1) := by
    ext v; simp [sub_eq_add_neg]
  rw [hsub]
  have hcomm : Commute (-g.symm.toLinearMap) (g.toLinearMap - 1) := by
    have h1 : Commute g.symm.toLinearMap g.toLinearMap := by ext v; simp
    exact (h1.sub_right (Commute.one_right _)).neg_left
  exact hcomm.isNilpotent_mul_left hu

/-- Product of two commuting semisimple automorphisms is semisimple. -/
lemma isSemisimpleElem_mul_of_commute [PerfectField k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {g h : V ≃ₗ[k] V}
    (hg : IsSemisimpleElem g) (hh : IsSemisimpleElem h) (hc : Commute g h) :
    IsSemisimpleElem (g * h) := by
  have hc' : Commute g.toLinearMap h.toLinearMap := by
    ext v; exact LinearEquiv.congr_fun hc v
  exact hg.mul_of_commute hc' hh

/-- Product of two commuting unipotent automorphisms is unipotent. -/
lemma isUnipotentElem_mul_of_commute {V : Type*} [AddCommGroup V] [Module k V]
    {g h : V ≃ₗ[k] V} (hg : IsUnipotentElem g) (hh : IsUnipotentElem h) (hc : Commute g h) :
    IsUnipotentElem (g * h) := by
  have hc' : Commute g.toLinearMap h.toLinearMap := by
    ext v; exact LinearEquiv.congr_fun hc v
  let n₁ : Module.End k V := g.toLinearMap - 1
  let n₂ : Module.End k V := h.toLinearMap - 1
  have hcn : Commute n₁ n₂ := (hc'.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have hdecomp : (g * h).toLinearMap - 1 = n₁ + n₂ + n₁ * n₂ := by
    change g.toLinearMap * h.toLinearMap - 1 =
      (g.toLinearMap - 1) + (h.toLinearMap - 1) + (g.toLinearMap - 1) * (h.toLinearMap - 1)
    rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one]
    abel
  change IsNilpotent ((g * h).toLinearMap - 1)
  rw [hdecomp]
  have h1 : IsNilpotent (n₁ + n₂) := hcn.isNilpotent_add hg hh
  have h2 : IsNilpotent (n₁ * n₂) := hcn.isNilpotent_mul_right hg
  have hcomm12 : Commute (n₁ + n₂) (n₁ * n₂) :=
    (Commute.refl n₁ |>.mul_right hcn).add_left (hcn.symm.mul_right (Commute.refl n₂))
  exact hcomm12.isNilpotent_add h1 h2

/-- Conjugating a semisimple automorphism preserves semisimplicity. -/
lemma isSemisimpleElem_conj {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W) {g : V ≃ₗ[k] V}
    (hg : IsSemisimpleElem g) : IsSemisimpleElem ((e.symm.trans g).trans e) := by
  change Module.End.IsSemisimple ((e.symm.trans g).trans e).toLinearMap
  rw [Module.End.isSemisimple_iff]
  have hg' : Module.End.IsSemisimple g.toLinearMap := hg
  rw [Module.End.isSemisimple_iff] at hg'
  intro p hp
  let p' : Submodule k V := p.comap e.toLinearMap
  have hp' : p' ∈ Module.End.invtSubmodule g.toLinearMap := by
    intro v hv
    have h1 : ((e.symm.trans g).trans e).toLinearMap (e v) ∈ p := hp hv
    simpa [p', LinearEquiv.trans_apply] using h1
  obtain ⟨q', hq'inv, hcompl⟩ := hg' p' hp'
  refine ⟨q'.map e.toLinearMap, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := hw
    refine ⟨g v, hq'inv hv, ?_⟩
    simp [LinearEquiv.trans_apply]
  · rw [isCompl_iff] at hcompl ⊢
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro w ⟨hwp, hwq⟩
      obtain ⟨v, hvq, rfl⟩ := hwq
      have hv0 : v = 0 := (Submodule.mem_bot k).mp (hcompl.1.le_bot ⟨hwp, hvq⟩)
      simp [hv0]
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      have hv : e.symm w ∈ p' ⊔ q' := hcompl.2.eq_top ▸ Submodule.mem_top
      obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp hv
      have hw_eq : w = e v₁ + e v₂ := by
        rw [← map_add, hsum, e.apply_symm_apply]
      rw [hw_eq]
      exact Submodule.add_mem_sup (by simpa [p'] using hv₁) ⟨v₂, hv₂, rfl⟩

/-- Conjugating a unipotent automorphism preserves unipotence. -/
lemma isUnipotentElem_conj {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W) {g : V ≃ₗ[k] V}
    (hg : IsUnipotentElem g) : IsUnipotentElem ((e.symm.trans g).trans e) := by
  obtain ⟨m, hm⟩ := hg
  refine ⟨m, ?_⟩
  have hsub : ((e.symm.trans g).trans e).toLinearMap - 1 = e.conj (g.toLinearMap - 1) := by
    ext w; simp [LinearEquiv.conj_apply]
  have hpow : ∀ n : ℕ, (e.conj (g.toLinearMap - 1)) ^ n = e.conj ((g.toLinearMap - 1) ^ n) := by
    intro n; induction n with
    | zero => ext w; simp [LinearEquiv.conj_apply]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      ext w; simp [LinearEquiv.conj_apply]
  rw [hsub, hpow, hm, map_zero]

/-- **Intertwining property of multiplicative Jordan–Chevalley**: if `T : V →ₗ[k] W` intertwines
`gV` and `gW` (`T ∘ gV = gW ∘ T`), then `T` also intertwines their semisimple and unipotent parts. -/
theorem mul_jordan_chevalley_intertwine [IsAlgClosed k] {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {gV gsV guV : V ≃ₗ[k] V} {gW gsW guW : W ≃ₗ[k] W}
    (hsV : IsSemisimpleElem gsV) (huV : IsUnipotentElem guV) (hcV : Commute gsV guV)
    (heqV : gV = gsV * guV)
    (hsW : IsSemisimpleElem gsW) (huW : IsUnipotentElem guW) (hcW : Commute gsW guW)
    (heqW : gW = gsW * guW)
    (T : V →ₗ[k] W) (hT : T ∘ₗ gV.toLinearMap = gW.toLinearMap ∘ₗ T) :
    T ∘ₗ gsV.toLinearMap = gsW.toLinearMap ∘ₗ T ∧
      T ∘ₗ guV.toLinearMap = guW.toLinearMap ∘ₗ T := by
  let gVW : (V × W) ≃ₗ[k] (V × W) := gV.prodCongr gW
  let gsVW : (V × W) ≃ₗ[k] (V × W) := gsV.prodCongr gsW
  let guVW : (V × W) ≃ₗ[k] (V × W) := guV.prodCongr guW
  have hsVW : IsSemisimpleElem gsVW := isSemisimple_prodMap hsV hsW
  have huVW : IsUnipotentElem guVW := isUnipotentElem_prodCongr huV huW
  have hcVW : Commute gsVW guVW := by
    ext ⟨v, w⟩
    · exact LinearEquiv.congr_fun hcV v
    · exact LinearEquiv.congr_fun hcW w
  have heqVW : gVW = gsVW * guVW := by
    ext ⟨v, w⟩
    · exact LinearEquiv.congr_fun heqV v
    · exact LinearEquiv.congr_fun heqW w
  obtain ⟨s', u', hs', hu', hc', heq', hs'_mem, hu'_mem⟩ := exists_mul_jordan_chevalley gVW
  obtain ⟨rfl, rfl⟩ := mul_jordan_chevalley_unique hsVW huVW hcVW hs' hu' hc' (heqVW.symm.trans heq')
  have hinter : ∀ (A : Module.End k V) (B : Module.End k W),
      A.prodMap B ∈ Algebra.adjoin k {gVW.toLinearMap} → T ∘ₗ A = B ∘ₗ T := by
    intro A B hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨P, hP⟩ := hmem
    have hPA : Polynomial.aeval gV.toLinearMap P = A := by
      ext v
      have h1 := LinearMap.congr_fun hP (v, (0 : W))
      have hprod : ∀ Q : Polynomial k, Polynomial.aeval gVW.toLinearMap Q (v, (0 : W)) =
          (Polynomial.aeval gV.toLinearMap Q v, 0) := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c =>
          simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
          have hpow : ∀ m : ℕ, (gVW.toLinearMap ^ m) (v, (0 : W)) = ((gV.toLinearMap ^ m) v, 0) := by
            intro m; induction m with
            | zero => rfl
            | succ m ih =>
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
              simp [gVW]
          simp [hpow]
      have h2 := congrArg Prod.fst ((hprod P).symm.trans h1)
      simpa using h2
    have hPB : Polynomial.aeval gW.toLinearMap P = B := by
      ext w
      have h1 := LinearMap.congr_fun hP ((0 : V), w)
      have hprod : ∀ Q : Polynomial k, Polynomial.aeval gVW.toLinearMap Q ((0 : V), w) =
          (0, Polynomial.aeval gW.toLinearMap Q w) := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c =>
          simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
          have hpow : ∀ m : ℕ, (gVW.toLinearMap ^ m) ((0 : V), w) = (0, (gW.toLinearMap ^ m) w) := by
            intro m; induction m with
            | zero => rfl
            | succ m ih =>
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
              simp [gVW]
          simp [hpow]
      have h2 := congrArg Prod.snd ((hprod P).symm.trans h1)
      simpa using h2
    rw [← hPA, ← hPB]
    have hpoly : ∀ Q : Polynomial k, T ∘ₗ Polynomial.aeval gV.toLinearMap Q =
        Polynomial.aeval gW.toLinearMap Q ∘ₗ T := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
      | monomial n c =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, LinearMap.comp_smul, LinearMap.smul_comp]
        congr 1
        induction n with
        | zero => ext v; simp
        | succ n ih =>
          rw [pow_succ', pow_succ']
          change T ∘ₗ (gV.toLinearMap ∘ₗ gV.toLinearMap ^ n) = (gW.toLinearMap ∘ₗ gW.toLinearMap ^ n) ∘ₗ T
          rw [← LinearMap.comp_assoc, hT, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
    exact hpoly P
  exact ⟨hinter gsV.toLinearMap gsW.toLinearMap hs'_mem,
    hinter guV.toLinearMap guW.toLinearMap hu'_mem⟩

/-- An automorphism of finite order `m` with `(m : k) ≠ 0` is semisimple (since `X^m - 1` is
separable). -/
lemma isSemisimpleElem_of_pow_eq_one {V : Type*} [AddCommGroup V] [Module k V]
    {g : V ≃ₗ[k] V} {m : ℕ} (hm : (m : k) ≠ 0) (hpow : g ^ m = 1) :
    IsSemisimpleElem g := by
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
    subst hm0; exact hm (by simp)
  let P : Polynomial k := Polynomial.X ^ m - 1
  have hP_sep : P.Separable := by
    rw [Polynomial.Separable]
    refine ⟨-1, Polynomial.C (m : k)⁻¹ * Polynomial.X, ?_⟩
    have hderiv : Polynomial.derivative P = Polynomial.C (m : k) * Polynomial.X ^ (m - 1) := by
      simp [P, Polynomial.derivative_X_pow]
    rw [hderiv]
    have hX : Polynomial.X * Polynomial.X ^ (m - 1) = (Polynomial.X : Polynomial k) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm_pos]
    calc (-1 : Polynomial k) * (Polynomial.X ^ m - 1) +
            Polynomial.C (m : k)⁻¹ * Polynomial.X * (Polynomial.C (m : k) * Polynomial.X ^ (m - 1))
        = -Polynomial.X ^ m + 1 +
            (Polynomial.C (m : k)⁻¹ * Polynomial.C (m : k)) * (Polynomial.X * Polynomial.X ^ (m - 1)) := by
          ring
      _ = -Polynomial.X ^ m + 1 + 1 * Polynomial.X ^ m := by
          rw [← map_mul, inv_mul_cancel₀ hm, map_one, hX]
      _ = 1 := by ring
  have hP_kill : Polynomial.aeval g.toLinearMap P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_one]
    have hpow' : g.toLinearMap ^ m = 1 := by
      have h1 : ∀ r : ℕ, (g ^ r).toLinearMap = g.toLinearMap ^ r := by
        intro r; induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ, pow_succ, ← ih]; rfl
      rw [← h1, hpow]; rfl
    rw [hpow', sub_self]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hP_sep.squarefree hP_kill

/-- **Burnside's Theorem** over an algebraically closed field `k`: if a `k`-subalgebra
`R ⊆ Module.End k W` acts irreducibly on a finite-dimensional vector space `W`, then `R = ⊤`. -/
theorem burnside_subalgebra_eq_top [IsAlgClosed k] {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (R : Subalgebra k (Module.End k W))
    [IsSimpleModule R W] : R = ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  let D := Module.End R W
  let : DivisionRing D := inferInstance
  -- Every `d : Module.End R W` is `k`-linear because `k` sits in `R` via `algebraMap k R`
  have hd_smul : ∀ (d : D) (c : k) (w : W), d (c • w) = c • d w := fun d c w => by
    have h := d.map_smul (algebraMap k R c) w
    have hact : ∀ x : W, (algebraMap k R c) • x = c • x := fun x => by
      change (algebraMap k (Module.End k W) c) x = c • x
      simp [Algebra.algebraMap_eq_smul_one]
    rwa [hact, hact] at h
  let algD : k →+* D :=
    { toFun := fun c =>
        { toFun := fun w => c • w
          map_add' := fun _ _ => smul_add c _ _
          map_smul' := fun r w => by
            change c • (r.1 w) = r.1 (c • w)
            rw [map_smul] }
      map_one' := by ext w; simp
      map_mul' := fun c₁ c₂ => by
        ext w; change (c₁ * c₂) • w = c₁ • (c₂ • w); rw [mul_smul]
      map_zero' := by ext w; simp
      map_add' := fun c₁ c₂ => by
        ext w; change (c₁ + c₂) • w = c₁ • w + c₂ • w; rw [add_smul] }
  let : Algebra k D :=
    { algebraMap := algD
      smul := fun c d => algD c * d
      smul_def' := fun _ _ => rfl
      commutes' := fun c d => by
        ext w
        change c • d w = d (c • w)
        exact (hd_smul d c w).symm }
  let forget : D →ₗ[k] Module.End k W :=
    { toFun := fun d =>
        { toFun := d
          map_add' := d.map_add
          map_smul' := fun c w => hd_smul d c w }
      map_add' := fun _ _ => by ext w; rfl
      map_smul' := fun _ _ => by ext w; rfl }
  have hforget_inj : Function.Injective forget := fun d₁ d₂ h => by
    ext w; exact LinearMap.congr_fun h w
  have : FiniteDimensional k D := FiniteDimensional.of_injective forget hforget_inj
  have : Algebra.IsIntegral k D := Algebra.IsIntegral.of_finite k D
  have hsurj : Function.Surjective (algebraMap k D) := by
    intro d
    have hint : _root_.IsIntegral k d := Algebra.IsIntegral.isIntegral d
    have hpoly : ∀ (n : ℕ) (P : Polynomial k), P.natDegree ≤ n → P ≠ 0 →
        Polynomial.aeval d P = 0 → ∃ c : k, algebraMap k D c = d := by
      intro n
      induction n with
      | zero =>
        intro P hdeg hne hkill
        have hP0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
        rw [Polynomial.eq_C_of_natDegree_eq_zero hP0] at hne hkill
        have hc0 : P.coeff 0 ≠ 0 := fun h => hne (by rw [h, map_zero])
        rw [Polynomial.aeval_C] at hkill
        exact absurd (RingHom.injective (algebraMap k D) (hkill.trans (map_zero _).symm)) hc0
      | succ n ih =>
        intro P hdeg hne hkill
        by_cases h0 : P.natDegree = 0
        · exact ih P (by omega) hne hkill
        · have hdeg_ne : P.degree ≠ 0 := by
            intro hd0; exact h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0))
          obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg_ne
          obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hα
          have hQne : Q ≠ 0 := fun h => hne (by rw [hPQ, h, mul_zero])
          have hQdeg : Q.natDegree ≤ n := by
            have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hQne
            rw [← hPQ, Polynomial.natDegree_X_sub_C] at h1
            omega
          rw [hPQ, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hkill
          rcases mul_eq_zero.mp hkill with hda | hQkill
          · exact ⟨α, (sub_eq_zero.mp hda).symm⟩
          · exact ih Q hQdeg hQne hQkill
    obtain ⟨P, hPmonic, hPkill⟩ := hint
    exact hpoly P.natDegree P le_rfl hPmonic.ne_zero (by simpa [Polynomial.aeval_def] using hPkill)
  -- Every `f : Module.End k W` commutes with `D`, so it is `D`-linear!
  let fD : Module.End D W :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun d w => by
        obtain ⟨c, rfl⟩ := hsurj d
        change f (c • w) = c • f w
        exact f.map_smul c w }
  let b : Module.Basis (Fin (Module.finrank k W)) k W := Module.finBasis k W
  let s : Finset W := Finset.univ.image b
  obtain ⟨r, hr⟩ := jacobson_density (R := R) (M := W) fD s
  have hreq : f = r.1 := by
    apply b.ext; intro i
    have hmem : b i ∈ s := Finset.mem_image_of_mem b (Finset.mem_univ i)
    exact hr (b i) hmem
  rw [hreq]
  exact r.2

/-- **Kolchin's Theorem (common fixed vector)**: any submonoid `S` of unipotent automorphisms of
a nonzero finite-dimensional vector space `V` over an algebraically closed field `k` has a nonzero
common fixed vector (valid in ALL characteristics). -/
theorem kolchin_exists_common_fixed_vec [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] (S : Set (V ≃ₗ[k] V))
    (hS_mul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) (hS_unip : ∀ g ∈ S, IsUnipotentElem g) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ S, g v = v := by
  classical
  -- Form the `k`-subalgebra `R` generated by `S`, and pick a minimal nonzero `R`-submodule `W ≤ V`
  let R : Subalgebra k (Module.End k V) :=
    Algebra.adjoin k ((fun g : V ≃ₗ[k] V => g.toLinearMap) '' S)
  let nonZeroSub : Set (Submodule R V) := {M | M ≠ ⊥}
  have hne : nonZeroSub.Nonempty := ⟨⊤, top_ne_bot⟩
  let ranks : Set ℕ := (fun M : Submodule R V => Module.finrank k (M.restrictScalars k)) '' nonZeroSub
  have hranks_ne : ranks.Nonempty := ⟨_, ⟨⊤, top_ne_bot, rfl⟩⟩
  have hranks_ex : ∃ n : ℕ, n ∈ ranks := hranks_ne
  let d₀ := Nat.find hranks_ex
  obtain ⟨W, hWne, hWrank⟩ := Nat.find_spec hranks_ex
  have hWmin : ∀ M : Submodule R V, M ≠ ⊥ →
      Module.finrank k (W.restrictScalars k) ≤ Module.finrank k (M.restrictScalars k) := by
    intro M hM
    dsimp only at hWrank
    rw [hWrank]
    exact Nat.find_min' hranks_ex ⟨M, hM, rfl⟩
  -- `W` is a simple `R`-module!
  have : Nontrivial W := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    exact ⟨⟨⟨w, hw⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
  have hW_simple : IsSimpleModule R W := by
    rw [isSimpleModule_iff]
    refine ⟨fun N => ?_⟩
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      let N' : Submodule R V := N.map W.subtype
      have hN'le : N' ≤ W := Submodule.map_subtype_le W N
      have hN'ne : N' ≠ ⊥ := by
        intro hbot
        apply hN
        rw [Submodule.eq_bot_iff]
        intro x hx
        have hx0 : (x : V) = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_map_of_mem hx)
        exact Subtype.ext hx0
      have hfin_eq : Module.finrank k (N'.restrictScalars k) =
          Module.finrank k (W.restrictScalars k) :=
        le_antisymm (Submodule.finrank_mono hN'le) (hWmin N' hN'ne)
      have hNW : N' = W := by
        have hsub : N'.restrictScalars k = W.restrictScalars k :=
          Submodule.eq_of_le_of_finrank_eq hN'le hfin_eq
        exact SetLike.ext fun v => by
          change v ∈ N'.restrictScalars k ↔ v ∈ W.restrictScalars k
          rw [hsub]
      rw [eq_top_iff]
      intro w _
      have hwN' : (w : V) ∈ N' := hNW.symm ▸ w.2
      obtain ⟨x, hx, hxw⟩ := hwN'
      have : x = w := Subtype.ext hxw
      exact this ▸ hx
  -- Restrict `R` to a subalgebra `R_W ⊆ Module.End k Wk` where `Wk = W.restrictScalars k`
  let Wk : Submodule k V := W.restrictScalars k
  let res : R →ₐ[k] Module.End k Wk :=
    { toFun := fun r =>
        { toFun := fun w => ⟨r.1 w.1, W.smul_mem r w.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add r.1 _ _)
          map_smul' := fun c w => Subtype.ext (map_smul r.1 c w.1) }
      map_one' := by ext w; rfl
      map_mul' := fun _ _ => by ext w; rfl
      map_zero' := by ext w; rfl
      map_add' := fun _ _ => by ext w; rfl
      commutes' := fun _ => by ext w; rfl }
  let RW : Subalgebra k (Module.End k Wk) := res.range
  have : IsSimpleModule RW Wk := by
    have : Nontrivial Wk := by
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
      exact ⟨⟨⟨w, hw⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
    rw [isSimpleModule_iff]
    refine ⟨fun N => ?_⟩
    let N_R : Submodule R W :=
      { carrier := {w : W | (⟨w.1, w.2⟩ : Wk) ∈ N}
        add_mem' := fun hx hy => N.add_mem hx hy
        zero_mem' := N.zero_mem
        smul_mem' := fun r w hw => N.smul_mem ⟨res r, ⟨r, rfl⟩⟩ hw }
    rcases hW_simple.eq_bot_or_eq_top N_R with hbot | htop
    · left; exact SetLike.ext fun w => SetLike.ext_iff.mp hbot ⟨w.1, w.2⟩
    · right; exact SetLike.ext fun w => SetLike.ext_iff.mp htop ⟨w.1, w.2⟩
  have hRW_top : RW = ⊤ := burnside_subalgebra_eq_top RW
  -- Notice `R` is `k`-spanned by `{1} ∪ {g.toLinearMap | g ∈ S}` because `S` is closed under `*`!
  have hR_span : ∀ r : R, r.1 ∈ Submodule.span k
      (insert (1 : Module.End k V) ((fun g : V ≃ₗ[k] V => g.toLinearMap) '' S)) := by
    intro r
    let M : Submodule k (Module.End k V) :=
      Submodule.span k (insert (1 : Module.End k V) ((fun g : V ≃ₗ[k] V => g.toLinearMap) '' S))
    have hM_alg : R ≤
        { carrier := M
          mul_mem' := fun {x y} hx hy => by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
            · intro u hu
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
              · intro v hv
                rcases hu with rfl | ⟨g, hg, rfl⟩
                · rw [one_mul]; exact Submodule.subset_span hv
                · rcases hv with rfl | ⟨h, hh, rfl⟩
                  · rw [mul_one]; exact Submodule.subset_span (Or.inr ⟨g, hg, rfl⟩)
                  · exact Submodule.subset_span (Or.inr ⟨g * h, hS_mul g hg h hh, rfl⟩)
              · simp
              · intro v₁ v₂ _ _ h₁ h₂; rw [mul_add]; exact M.add_mem h₁ h₂
              · intro c v _ hv; rw [mul_smul_comm]; exact M.smul_mem c hv
            · simp
            · intro u₁ u₂ _ _ h₁ h₂; rw [add_mul]; exact M.add_mem h₁ h₂
            · intro c u _ hu; rw [smul_mul_assoc]; exact M.smul_mem c hu
          one_mem' := Submodule.subset_span (Or.inl rfl)
          add_mem' := M.add_mem'
          zero_mem' := M.zero_mem'
          algebraMap_mem' := fun c => by
            rw [Algebra.algebraMap_eq_smul_one]
            exact M.smul_mem c (Submodule.subset_span (Or.inl rfl)) } := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨g, hg, rfl⟩
      exact Submodule.subset_span (Or.inr ⟨g, hg, rfl⟩)
    exact hM_alg r.2
  -- Restrict every `g ∈ S` to `gW : Module.End k Wk`
  let gW (g : V ≃ₗ[k] V) (hg : g ∈ S) : Module.End k Wk :=
    res ⟨g.toLinearMap, Algebra.subset_adjoin ⟨g, hg, rfl⟩⟩
  have hgW_nil : ∀ g (hg : g ∈ S), IsNilpotent (gW g hg - 1) := fun g hg => by
    obtain ⟨m, hm⟩ := hS_unip g hg
    refine ⟨m, ?_⟩
    ext ⟨w, hw⟩
    have hpow : ∀ n : ℕ, (((gW g hg - 1) ^ n) ⟨w, hw⟩ : V) = ((g.toLinearMap - 1) ^ n) w := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change g ((((gW g hg - 1) ^ n) ⟨w, hw⟩ : V)) - (((gW g hg - 1) ^ n) ⟨w, hw⟩ : V) =
          g (((g.toLinearMap - 1) ^ n) w) - ((g.toLinearMap - 1) ^ n) w
        rw [ih]
    change (((gW g hg - 1) ^ m) ⟨w, hw⟩ : V) = 0
    rw [hpow, hm, LinearMap.zero_apply]
  have htr_sub : ∀ g (hg : g ∈ S), LinearMap.trace k Wk (gW g hg - 1) = 0 := fun g hg =>
    (LinearMap.isNilpotent_trace_of_isNilpotent (hgW_nil g hg)).eq_zero
  -- For any `g ∈ S`, `trace((gW - 1) * A) = 0` for ALL `A : Module.End k Wk`!
  have htr_zero : ∀ g (hg : g ∈ S) (A : Module.End k Wk),
      LinearMap.trace k Wk ((gW g hg - 1) * A) = 0 := by
    intro g hg A
    have hA_mem : A ∈ RW := by rw [hRW_top]; trivial
    obtain ⟨r, rfl⟩ := hA_mem
    have hr_span := hR_span r
    have hres_mem : res r ∈ Submodule.span k
        (insert (1 : Module.End k Wk) {f | ∃ (h : V ≃ₗ[k] V) (hh : h ∈ S), f = gW h hh}) := by
      have hsub : ∀ x ∈ Submodule.span k
          (insert (1 : Module.End k V) ((fun h : V ≃ₗ[k] V => h.toLinearMap) '' S)),
          ∀ (hxR : x ∈ R), res ⟨x, hxR⟩ ∈ Submodule.span k
            (insert (1 : Module.End k Wk) {f | ∃ (h : V ≃ₗ[k] V) (hh : h ∈ S), f = gW h hh}) := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro u (rfl | ⟨h, hh, rfl⟩) huR
          · exact Submodule.subset_span (Or.inl rfl)
          · exact Submodule.subset_span (Or.inr ⟨h, hh, rfl⟩)
        · intro _; change res 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
        · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂ h12
          have h1R : x₁ ∈ R := by
            refine Submodule.span_induction ?_ (Subalgebra.zero_mem R)
              (fun _ _ _ _ => Subalgebra.add_mem R) (fun c _ _ hx => Subalgebra.smul_mem R hx c) hx₁
            rintro u (rfl | ⟨h, hh, rfl⟩)
            · exact Subalgebra.one_mem R
            · exact Algebra.subset_adjoin ⟨h, hh, rfl⟩
          have h2R : x₂ ∈ R := by
            refine Submodule.span_induction ?_ (Subalgebra.zero_mem R)
              (fun _ _ _ _ => Subalgebra.add_mem R) (fun c _ _ hx => Subalgebra.smul_mem R hx c) hx₂
            rintro u (rfl | ⟨h, hh, rfl⟩)
            · exact Subalgebra.one_mem R
            · exact Algebra.subset_adjoin ⟨h, hh, rfl⟩
          have heq : (⟨x₁ + x₂, h12⟩ : R) = ⟨x₁, h1R⟩ + ⟨x₂, h2R⟩ := rfl
          rw [heq, map_add]
          exact Submodule.add_mem _ (ih₁ h1R) (ih₂ h2R)
        · intro c x hx ih hcx
          have hxR : x ∈ R := by
            refine Submodule.span_induction ?_ (Subalgebra.zero_mem R)
              (fun _ _ _ _ => Subalgebra.add_mem R) (fun d _ _ hx => Subalgebra.smul_mem R hx d) hx
            rintro u (rfl | ⟨h, hh, rfl⟩)
            · exact Subalgebra.one_mem R
            · exact Algebra.subset_adjoin ⟨h, hh, rfl⟩
          have heq : (⟨c • x, hcx⟩ : R) = c • (⟨x, hxR⟩ : R) := rfl
          rw [heq, map_smul]
          exact Submodule.smul_mem _ c (ih hxR)
      exact hsub r.1 hr_span r.2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hres_mem
    · rintro u (rfl | ⟨h, hh, rfl⟩)
      · rw [mul_one]; exact htr_sub g hg
      · have hprod : (gW g hg - 1) * gW h hh = (gW (g * h) (hS_mul g hg h hh) - 1) - (gW h hh - 1) := by
          have hm : gW g hg * gW h hh = gW (g * h) (hS_mul g hg h hh) := by
            ext ⟨w, hw⟩; rfl
          rw [sub_mul, one_mul, hm]; abel
        rw [hprod, map_sub, htr_sub (g * h) (hS_mul g hg h hh), htr_sub h hh, sub_self]
    · rw [mul_zero, map_zero]
    · intro x y _ _ hx hy; rw [mul_add, map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [mul_smul_comm, map_smul, hx, smul_zero]
  -- Since `trace((gW - 1) * A) = 0` for all `A`, `gW = 1`!
  have hgW_one : ∀ g (hg : g ∈ S), gW g hg = 1 := by
    intro g hg
    let b := Module.finBasis k Wk
    have hM0 : LinearMap.toMatrix b b (gW g hg - 1) = 0 := by
      ext i j
      let Eji : Module.End k Wk := (LinearMap.toMatrix b b).symm (Matrix.single j i 1)
      have h0 := htr_zero g hg Eji
      rw [LinearMap.trace_eq_matrix_trace k b] at h0
      change (LinearMap.toMatrixAlgEquiv b ((gW g hg - 1) * Eji)).trace = 0 at h0
      rw [map_mul] at h0
      change (LinearMap.toMatrix b b (gW g hg - 1) * LinearMap.toMatrix b b Eji).trace = 0 at h0
      rw [LinearEquiv.apply_symm_apply] at h0
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, Matrix.of_apply] at h0
      -- Only `(l = j, k = i)` survives!
      have hsum : ∑ r, ∑ c, LinearMap.toMatrix b b (gW g hg - 1) r c *
          (if j = c ∧ i = r then (1 : k) else 0) =
          LinearMap.toMatrix b b (gW g hg - 1) i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro c _ hcj; simp [Ne.symm hcj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro r _ hri
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [Ne.symm hri]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact hsum.symm.trans h0
    have hsub0 : gW g hg - 1 = 0 := (LinearMap.toMatrix b b).injective (hM0.trans (map_zero _).symm)
    exact sub_eq_zero.mp hsub0
  -- Pick any nonzero `w ∈ W`!
  obtain ⟨w, hwW, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  refine ⟨w, hw_ne, fun g hg => ?_⟩
  have h1 := LinearMap.congr_fun (hgW_one g hg) ⟨w, hwW⟩
  exact congrArg Subtype.val h1

/-- **Kolchin's Theorem (simultaneous upper unitriangularization)**: for any submonoid `S` of
unipotent automorphisms of a finite-dimensional vector space `V` over `IsAlgClosed k`, there exists
a `k`-basis `b : Module.Basis (Fin (Module.finrank k V)) k V` in which every `g ∈ S` is upper
unitriangular (`M i i = 1` and `j < i → M i j = 0`). -/
theorem kolchin_upperUnitriangular_basis [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (S : Set (V ≃ₗ[k] V))
    (hS_mul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) (hS_unip : ∀ g ∈ S, IsUnipotentElem g) :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V,
      ∀ g ∈ S, (∀ i, LinearMap.toMatrix b b g.toLinearMap i i = 1) ∧
        (∀ i j, j < i → LinearMap.toMatrix b b g.toLinearMap i j = 0) := by
  -- Strong induction on `d = Module.finrank k V`
  suffices h : ∀ (d : ℕ) (V : Type _) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      Module.finrank k V = d →
      ∀ (S : Set (V ≃ₗ[k] V)),
        (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) → (∀ g ∈ S, IsUnipotentElem g) →
        ∃ b : Module.Basis (Fin d) k V,
          ∀ g ∈ S, (∀ i, LinearMap.toMatrix b b g.toLinearMap i i = 1) ∧
            (∀ i j, j < i → LinearMap.toMatrix b b g.toLinearMap i j = 0) by
    exact h (Module.finrank k V) V rfl S hS_mul hS_unip
  intro d
  induction d with
  | zero =>
    intro V _ _ _ hd S _ _
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    let b : Module.Basis (Fin 0) k V :=
      Module.Basis.mk (v := (Fin.elim0 : Fin 0 → V)) linearIndependent_empty_type (by
        intro v _; rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _)
    exact ⟨b, fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ d ih =>
    intro V _ _ _ hd S hSmul hSunip
    have hnt : Nontrivial V := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      have h0 : Module.finrank k V = 0 := Module.finrank_zero_of_subsingleton
      omega
    obtain ⟨v₀, hv₀_ne, hv₀_fix⟩ := kolchin_exists_common_fixed_vec S hSmul hSunip
    let L : Submodule k V := k ∙ v₀
    let Q := V ⧸ L
    have hLrank : Module.finrank k L = 1 := finrank_span_singleton hv₀_ne
    have hQrank : Module.finrank k Q = d := by
      have hadd := Submodule.finrank_quotient_add_finrank L
      dsimp only [Q]
      omega
    -- Push `S` to `Q = V ⧸ L`
    have hL_inv : ∀ g ∈ S, ∀ x ∈ L, g x ∈ L := by
      intro g hg x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hv₀_fix g hg]
      exact Submodule.smul_mem L c (Submodule.mem_span_singleton_self v₀)
    have hL_inv_symm : ∀ g ∈ S, ∀ x ∈ L, g.symm x ∈ L := by
      intro g hg x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hfix' : g.symm v₀ = v₀ := by
        apply g.injective; rw [g.apply_symm_apply, hv₀_fix g hg]
      rw [map_smul, hfix']
      exact Submodule.smul_mem L c (Submodule.mem_span_singleton_self v₀)
    let toQ (g : V ≃ₗ[k] V) (hg : g ∈ S) : Q ≃ₗ[k] Q :=
      LinearEquiv.ofLinearMap
        (L.mapQ L g.toLinearMap (fun x hx => hL_inv g hg x hx))
        (L.mapQ L g.symm.toLinearMap (fun x hx => hL_inv_symm g hg x hx))
        (by
          apply Submodule.linearMap_qext; ext v
          change L.mkQ (g (g.symm v)) = L.mkQ v
          rw [g.apply_symm_apply])
        (by
          apply Submodule.linearMap_qext; ext v
          change L.mkQ (g.symm (g v)) = L.mkQ v
          rw [g.symm_apply_apply])
    let SQ : Set (Q ≃ₗ[k] Q) := {f | ∃ (g : V ≃ₗ[k] V) (hg : g ∈ S), f = toQ g hg}
    have hSQ_mul : ∀ f₁ ∈ SQ, ∀ f₂ ∈ SQ, f₁ * f₂ ∈ SQ := by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
      refine ⟨g * h, hSmul g hg h hh, ?_⟩
      apply LinearEquiv.toLinearMap_injective
      apply Submodule.linearMap_qext; ext v; rfl
    have hSQ_unip : ∀ f ∈ SQ, IsUnipotentElem f := by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨m, hm⟩ := hSunip g hg
      refine ⟨m, ?_⟩
      apply Submodule.linearMap_qext; ext v
      have hpow : ∀ r : ℕ, (((toQ g hg).toLinearMap - 1) ^ r) (L.mkQ v) =
          L.mkQ (((g.toLinearMap - 1) ^ r) v) := by
        intro r; induction r with
        | zero => rfl
        | succ r ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
          change L.mkQ (g (((g.toLinearMap - 1) ^ r) v)) - L.mkQ (((g.toLinearMap - 1) ^ r) v) = _
          rw [← map_sub]; rfl
      change (((toQ g hg).toLinearMap - 1) ^ m) (L.mkQ v) = 0
      rw [hpow, hm, LinearMap.zero_apply, map_zero]
    obtain ⟨bQ, hbQ⟩ := ih Q hQrank SQ hSQ_mul hSQ_unip
    -- Lift `bQ` to `w : Fin d → V` and prepend `v₀`!
    choose w hw using fun j : Fin d => Submodule.mkQ_surjective L (bQ j)
    let vec : Fin (d + 1) → V := Fin.cons v₀ w
    have hvec_indep : LinearIndependent k vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum
      have hsum' : c 0 • v₀ + ∑ j : Fin d, c j.succ • w j = 0 := by
        rwa [Fin.sum_univ_succ] at hsum
      have hQ0 : ∑ j : Fin d, c j.succ • bQ j = 0 := by
        have h1 := congrArg L.mkQ hsum'
        have hv0_mk : L.mkQ v₀ = 0 :=
          (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀)
        rw [map_add, map_smul, map_sum, map_zero, hv0_mk, smul_zero, zero_add] at h1
        simpa only [map_smul, hw] using h1
      have hc_succ : ∀ j : Fin d, c j.succ = 0 :=
        Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hQ0
      have hc0 : c 0 = 0 := by
        have hrest : ∑ j : Fin d, c j.succ • w j = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hc_succ j, zero_smul]
        rw [hrest, add_zero] at hsum'
        exact (smul_eq_zero.mp hsum').resolve_right hv₀_ne
      intro i
      refine Fin.cases hc0 hc_succ i
    let b : Module.Basis (Fin (d + 1)) k V :=
      basisOfLinearIndependentOfCardEqFinrank hvec_indep (by rw [Fintype.card_fin, hd])
    have hb_apply : ∀ i : Fin (d + 1), b i = vec i := fun i => by
      simp [b]
    refine ⟨b, fun g hg => ?_⟩
    have hQmat := hbQ (toQ g hg) ⟨g, hg, rfl⟩
    -- Compute `b.repr (g (b j))` for `j = 0` and `j = k.succ`!
    have hcol0 : ∀ i : Fin (d + 1), LinearMap.toMatrix b b g.toLinearMap i 0 = if i = 0 then 1 else 0 := by
      intro i
      rw [LinearMap.toMatrix_apply, hb_apply 0]
      change b.repr (g v₀) i = _
      have hb0 : b 0 = v₀ := hb_apply 0
      rw [hv₀_fix g hg, ← hb0, b.repr_self]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    have hcol_succ : ∀ (i' : Fin d) (j : Fin d),
        LinearMap.toMatrix b b g.toLinearMap i'.succ j.succ =
        LinearMap.toMatrix bQ bQ (toQ g hg).toLinearMap i' j := by
      intro i' j
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      -- Compare `L.mkQ` applied to `g (b j.succ) = ∑ l, b.repr (g (b j.succ)) l • b l`!
      have hdecomp : g (b j.succ) = ∑ l : Fin (d + 1), b.repr (g (b j.succ)) l • b l :=
        (b.sum_repr (g (b j.succ))).symm
      have hmkQ : (toQ g hg) (bQ j) = ∑ l : Fin d, b.repr (g (b j.succ)) l.succ • bQ l := by
        have h1 : (toQ g hg) (bQ j) = L.mkQ (g (b j.succ)) := by
          rw [hb_apply j.succ]; change (toQ g hg) (bQ j) = L.mkQ (g (w j))
          rw [← hw j]; rfl
        have hb0 : b 0 = v₀ := hb_apply 0
        have h0 : L.mkQ v₀ = 0 :=
          (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀)
        rw [h1]
        conv_lhs => rw [hdecomp]
        rw [map_sum, Fin.sum_univ_succ, map_smul, hb0, h0, smul_zero, zero_add]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, hb_apply l.succ]; exact congrArg (_ • ·) (hw l)
      have hrepr := congrArg (fun q => bQ.repr q i') hmkQ
      rw [map_sum, finsupp_finset_sum_apply] at hrepr
      simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hrepr
      exact hrepr.symm
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [hcol0 0]
      · rw [hcol_succ j j]
        exact hQmat.1 j
    · refine Fin.cases (fun h => ?_) (fun j' h => ?_) j hij
      · have hi0 : i ≠ 0 := ne_of_gt h
        rw [hcol0 i]; simp [hi0]
      · have hi0 : i ≠ 0 := ne_of_gt (lt_trans (Fin.zero_le j'.succ |>.lt_of_ne (Fin.succ_ne_zero j').symm) h)
        obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        rw [hcol_succ i' j']
        exact hQmat.2 i' j' (Fin.succ_lt_succ_iff.mp h)

/-- **Simultaneous diagonalization**: any set `S` of pairwise commuting semisimple endomorphisms
on a finite-dimensional vector space `V` over `IsAlgClosed k` admits a common eigenbasis. -/
theorem exists_simultaneous_eigenbasis_of_commute [IsAlgClosed k] {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (S : Set (Module.End k V)) (hS_ss : ∀ f ∈ S, f.IsSemisimple)
    (hS_comm : ∀ f ∈ S, ∀ g ∈ S, Commute f g) :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V,
      ∀ f ∈ S, ∀ i, ∃ μ : k, f (b i) = μ • b i := by
  classical
  -- Induct on `d = Module.finrank k V`
  suffices h : ∀ (d : ℕ) (V : Type _) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      Module.finrank k V = d →
      ∀ (S : Set (Module.End k V)),
        (∀ f ∈ S, f.IsSemisimple) → (∀ f ∈ S, ∀ g ∈ S, Commute f g) →
        ∃ b : Module.Basis (Fin d) k V, ∀ f ∈ S, ∀ i, ∃ μ : k, f (b i) = μ • b i by
    exact h (Module.finrank k V) V rfl S hS_ss hS_comm
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd S hSss hScomm
    by_cases hscalar : ∀ f ∈ S, ∃ μ : k, f = μ • (1 : Module.End k V)
    · let b : Module.Basis (Fin d) k V := (Module.finBasis k V).reindex (finCongr hd)
      refine ⟨b, fun f hf i => ?_⟩
      obtain ⟨μ, rfl⟩ := hscalar f hf
      exact ⟨μ, by simp⟩
    · push Not at hscalar
      obtain ⟨f₀, hf₀S, hf₀_nscalar⟩ := hscalar
      -- Since `f₀` is semisimple and not a scalar, pick an eigenspace `W₁ = f₀.eigenspace μ₀`
      -- with `0 < finrank W₁ < d`!
      have hspan := (hSss f₀ hf₀S).iSup_eigenspace_eq_top
      have hex_eig : ∃ μ₀ : k, f₀.eigenspace μ₀ ≠ ⊥ ∧ f₀.eigenspace μ₀ ≠ ⊤ := by
        have hex_ne : ∃ μ₀ : k, f₀.eigenspace μ₀ ≠ ⊥ := by
          by_contra hall; push Not at hall
          have htop : (⊤ : Submodule k V) = ⊥ := by
            rw [← hspan]; simp [hall]
          have hsub : Subsingleton V := ⟨fun a b => by
            have ha' : a ∈ (⊥ : Submodule k V) := htop ▸ (Submodule.mem_top : a ∈ (⊤ : Submodule k V))
            have hb' : b ∈ (⊥ : Submodule k V) := htop ▸ (Submodule.mem_top : b ∈ (⊤ : Submodule k V))
            rw [(Submodule.mem_bot k).mp ha', (Submodule.mem_bot k).mp hb']⟩
          exact hf₀_nscalar 0 (by ext v; exact Subsingleton.elim _ _)
        obtain ⟨μ₀, hμ₀⟩ := hex_ne
        refine ⟨μ₀, hμ₀, fun htop => hf₀_nscalar μ₀ ?_⟩
        ext v
        have hv : v ∈ f₀.eigenspace μ₀ := htop ▸ Submodule.mem_top
        exact Module.End.mem_eigenspace_iff.mp hv
      obtain ⟨μ₀, hμ₀_bot, hμ₀_top⟩ := hex_eig
      let W₁ : Submodule k V := f₀.eigenspace μ₀
      let W₂ : Submodule k V := ⨆ (μ : k) (_ : μ ≠ μ₀), f₀.eigenspace μ
      -- Both `W₁` and `W₂` are `S`-invariant, complementary (`V = W₁ ⊕ W₂`), and strictly smaller than `V`!
      have hW₁_inv : ∀ f ∈ S, ∀ v ∈ W₁, f v ∈ W₁ := by
        intro f hf v hv
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        have hc := LinearMap.congr_fun (hScomm f₀ hf₀S f hf) v
        change f₀ (f v) = f (f₀ v) at hc
        rw [hc, hv, map_smul]
      have hW₂_inv : ∀ f ∈ S, ∀ v ∈ W₂, f v ∈ W₂ := by
        intro f hf v hv
        have hle : W₂ ≤ W₂.comap f := by
          refine iSup₂_le fun μ hμ => ?_
          intro x hx
          change f x ∈ W₂
          refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_)
          rw [Module.End.mem_eigenspace_iff] at hx ⊢
          have hc := LinearMap.congr_fun (hScomm f₀ hf₀S f hf) x
          change f₀ (f x) = f (f₀ x) at hc
          rw [hc, hx, map_smul]
        exact hle hv
      have hcompl : IsCompl W₁ W₂ := by
        rw [isCompl_iff]
        refine ⟨?_, ?_⟩
        · rw [disjoint_iff, eq_bot_iff]
          intro v ⟨hv1, hv2⟩
          exact (f₀.eigenspaces_iSupIndep μ₀).le_bot ⟨hv1, hv2⟩
        · rw [codisjoint_iff, eq_top_iff, ← hspan]
          refine iSup_le fun μ => ?_
          by_cases hμ : μ = μ₀
          · subst hμ; exact le_sup_left
          · exact le_trans (le_iSup₂ (f := fun μ (_ : μ ≠ μ₀) => f₀.eigenspace μ) μ hμ) le_sup_right
      have hsum_dim : Module.finrank k W₁ + Module.finrank k W₂ = d := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
        rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hd] at h
        exact h.symm
      have hd₁_pos : 0 < Module.finrank k W₁ := by
        by_contra h0; push Not at h0
        have h1 : Module.finrank k W₁ = 0 := Nat.eq_zero_of_le_zero h0
        exact hμ₀_bot ((Submodule.finrank_eq_zero).mp h1)
      have hd₂_pos : 0 < Module.finrank k W₂ := by
        by_contra h0; push Not at h0
        have h2 : Module.finrank k W₂ = 0 := Nat.eq_zero_of_le_zero h0
        have hW2bot : W₂ = ⊥ := (Submodule.finrank_eq_zero).mp h2
        have hW1top : W₁ = ⊤ := by
          have := hcompl.sup_eq_top
          rwa [hW2bot, sup_bot_eq] at this
        exact hμ₀_top hW1top
      let resW (W : Submodule k V) (hW : ∀ f ∈ S, ∀ v ∈ W, f v ∈ W)
          (f : Module.End k V) (hf : f ∈ S) : Module.End k W :=
        f.restrict (hW f hf)
      let S₁ : Set (Module.End k W₁) := {g | ∃ (f : Module.End k V) (hf : f ∈ S), g = resW W₁ hW₁_inv f hf}
      let S₂ : Set (Module.End k W₂) := {g | ∃ (f : Module.End k V) (hf : f ∈ S), g = resW W₂ hW₂_inv f hf}
      obtain ⟨b₁, hb₁⟩ := ih (Module.finrank k W₁) (by omega) W₁ rfl S₁
        (by rintro _ ⟨f, hf, rfl⟩; exact (hSss f hf).restrict (hW₁_inv f hf))
        (by
          rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
          ext ⟨v, hv⟩
          exact LinearMap.congr_fun (hScomm f₁ hf₁ f₂ hf₂) v)
      obtain ⟨b₂, hb₂⟩ := ih (Module.finrank k W₂) (by omega) W₂ rfl S₂
        (by rintro _ ⟨f, hf, rfl⟩; exact (hSss f hf).restrict (hW₂_inv f hf))
        (by
          rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
          ext ⟨v, hv⟩
          exact LinearMap.congr_fun (hScomm f₁ hf₁ f₂ hf₂) v)
      -- Combine `b₁` and `b₂` via `V ≃ₗ[k] W₁ × W₂`!
      let eProd : (W₁ × W₂) ≃ₗ[k] V := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
      let bSum : Module.Basis (Fin (Module.finrank k W₁) ⊕ Fin (Module.finrank k W₂)) k V :=
        (b₁.prod b₂).map eProd
      let eFin : Fin d ≃ Fin (Module.finrank k W₁) ⊕ Fin (Module.finrank k W₂) :=
        (finCongr hsum_dim.symm).trans finSumFinEquiv.symm
      let b : Module.Basis (Fin d) k V := bSum.reindex eFin.symm
      refine ⟨b, fun f hf i => ?_⟩
      have hb : b i = bSum (eFin i) := by simp [b]
      rw [hb]
      cases h : eFin i with
      | inl i₁ =>
        obtain ⟨μ, hμ⟩ := hb₁ (resW W₁ hW₁_inv f hf) ⟨f, hf, rfl⟩ i₁
        refine ⟨μ, ?_⟩
        have h1 : bSum (Sum.inl i₁) = (b₁ i₁ : V) := by simp [bSum, eProd]
        rw [h1]
        exact congrArg Subtype.val hμ
      | inr i₂ =>
        obtain ⟨μ, hμ⟩ := hb₂ (resW W₂ hW₂_inv f hf) ⟨f, hf, rfl⟩ i₂
        refine ⟨μ, ?_⟩
        have h2 : bSum (Sum.inr i₂) = (b₂ i₂ : V) := by simp [bSum, eProd]
        rw [h2]
        exact congrArg Subtype.val hμ

end LinearAlgebraHelpers

/-! ### 2. Intrinsic Multiplicative Jordan–Chevalley Decomposition in `G(k)` -/

section IntrinsicJordan

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- For a subcomodule `W` of `regularComodule k A`, `W.toComodule.toAutHom g` agrees with
`rightTransAlgEquiv g` restricted to `W`. -/
lemma regularSubcomodule_toAutHom_apply (W : (regularComodule k A).Subcomodule)
    (g : WithConv (A →ₐ[k] k)) (w : W.toSubmodule) :
    ((W.toComodule.toAutHom g w) : A) = rightTransAlgHom g w.1 := by
  have hco := W.toComodule_coact w
  change ((W.toComodule.evalEnd g.ofConv w) : A) = (rightTransAlgHom g).toLinearMap w.1
  rw [rightTransAlgHom_toLinearMap]
  change W.toSubmodule.subtype ((TensorProduct.rid k W.toSubmodule)
      (g.ofConv.toLinearMap.lTensor W.toSubmodule (W.toComodule.coact w))) =
    (TensorProduct.rid k A) (g.ofConv.toLinearMap.lTensor A (Coalgebra.comul (R := k) w.1))
  have hmap : W.toSubmodule.subtype ∘ₗ (TensorProduct.rid k W.toSubmodule).toLinearMap ∘ₗ
        g.ofConv.toLinearMap.lTensor W.toSubmodule =
      (TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A ∘ₗ
        W.toSubmodule.subtype.rTensor A := by
    apply TensorProduct.ext'; intro x a
    simp [TensorProduct.rid_tmul]
  have h1 := LinearMap.congr_fun hmap (W.toComodule.coact w)
  have hco' : (W.toSubmodule.subtype.rTensor A) (W.toComodule.coact w) = Coalgebra.comul (R := k) w.1 :=
    hco
  rw [← hco']
  exact h1

/-- The supremum of two subcomodules is a subcomodule. -/
def subcomoduleSup {V : Type*} [AddCommGroup V] [Module k V] {ρ : Comodule k A V}
    (W₁ W₂ : ρ.Subcomodule) : ρ.Subcomodule where
  toSubmodule := W₁.toSubmodule ⊔ W₂.toSubmodule
  coact_mem := by
    intro v hv
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    have hle₁ : LinearMap.range (W₁.toSubmodule.subtype.rTensor A) ≤
        LinearMap.range ((W₁.toSubmodule ⊔ W₂.toSubmodule).subtype.rTensor A) := by
      rintro _ ⟨z, rfl⟩
      have hincl : W₁.toSubmodule.subtype =
          (W₁.toSubmodule ⊔ W₂.toSubmodule).subtype ∘ₗ Submodule.inclusion le_sup_left := rfl
      rw [hincl, LinearMap.rTensor_comp]
      exact ⟨(Submodule.inclusion le_sup_left).rTensor A z, rfl⟩
    have hle₂ : LinearMap.range (W₂.toSubmodule.subtype.rTensor A) ≤
        LinearMap.range ((W₁.toSubmodule ⊔ W₂.toSubmodule).subtype.rTensor A) := by
      rintro _ ⟨z, rfl⟩
      have hincl : W₂.toSubmodule.subtype =
          (W₁.toSubmodule ⊔ W₂.toSubmodule).subtype ∘ₗ Submodule.inclusion le_sup_right := rfl
      rw [hincl, LinearMap.rTensor_comp]
      exact ⟨(Submodule.inclusion le_sup_right).rTensor A z, rfl⟩
    exact Submodule.add_mem _ (hle₁ (W₁.coact_mem _ hv₁)) (hle₂ (W₂.coact_mem _ hv₂))

/-- The product span `W₁ * W₂` of two subcomodules of `regularComodule k A` is a subcomodule. -/
noncomputable def regularSubcomoduleMul
    (W₁ W₂ : (regularComodule k A).Subcomodule) : (regularComodule k A).Subcomodule where
  toSubmodule := Submodule.span k {x | ∃ w₁ ∈ W₁.toSubmodule, ∃ w₂ ∈ W₂.toSubmodule, x = w₁ * w₂}
  coact_mem := by
    let W₃ : Submodule k A :=
      Submodule.span k {x | ∃ w₁ ∈ W₁.toSubmodule, ∃ w₂ ∈ W₂.toSubmodule, x = w₁ * w₂}
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      obtain ⟨z₁, hz₁⟩ := W₁.coact_mem _ hw₁
      obtain ⟨z₂, hz₂⟩ := W₂.coact_mem _ hw₂
      change (LinearMap.rTensor A W₁.toSubmodule.subtype) z₁ = Coalgebra.comul (R := k) w₁ at hz₁
      change (LinearMap.rTensor A W₂.toSubmodule.subtype) z₂ = Coalgebra.comul (R := k) w₂ at hz₂
      change Coalgebra.comul (R := k) (w₁ * w₂) ∈ LinearMap.range (W₃.subtype.rTensor A)
      have hmul : Coalgebra.comul (R := k) (w₁ * w₂) =
          Coalgebra.comul (R := k) w₁ * Coalgebra.comul (R := k) w₂ :=
        map_mul (Bialgebra.comulAlgHom k A) w₁ w₂
      rw [hmul, ← hz₁, ← hz₂]
      clear hz₁ hz₂
      -- Show `(W₁.subtype.rTensor A z₁) * (W₂.subtype.rTensor A z₂) ∈ range (W₃.subtype.rTensor A)`
      induction z₁ using TensorProduct.inductionOn with
      | tmul x₁ a₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul x₂ a₂ =>
          refine ⟨⟨x₁.1 * x₂.1, Submodule.subset_span ⟨x₁.1, x₁.2, x₂.1, x₂.2, rfl⟩⟩ ⊗ₜ[k] (a₁ * a₂), ?_⟩
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        | add u v hu hv =>
          rw [map_add, mul_add]; exact Submodule.add_mem _ hu hv
      | add u v hu hv =>
        rw [map_add, add_mul]; exact Submodule.add_mem _ hu hv
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

omit [IsAlgClosed k] in
/-- Finite-dimensionality of `regularSubcomoduleMul W₁ W₂`. -/
instance finiteDimensional_regularSubcomoduleMul
    (W₁ W₂ : (regularComodule k A).Subcomodule)
    [FiniteDimensional k W₁.toSubmodule] [FiniteDimensional k W₂.toSubmodule] :
    FiniteDimensional k (regularSubcomoduleMul W₁ W₂).toSubmodule := by
  let mulLM : W₁.toSubmodule ⊗[k] W₂.toSubmodule →ₗ[k] A :=
    TensorProduct.lift (LinearMap.mk₂ k (fun x y => x.1 * y.1)
      (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
      (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_smul_comm _ _ _))
  have hrange : LinearMap.range mulLM = (regularSubcomoduleMul W₁ W₂).toSubmodule := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul x y => exact Submodule.subset_span ⟨x.1, x.2, y.1, y.2, rfl⟩
      | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    · dsimp only [regularSubcomoduleMul]
      rw [Submodule.span_le]
      rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      exact ⟨⟨w₁, hw₁⟩ ⊗ₜ[k] ⟨w₂, hw₂⟩, rfl⟩
  rw [← hrange]
  infer_instance

/-- The 1-dimensional trivial subcomodule `k · 1` of `regularComodule k A`. -/
noncomputable def regularSubcomoduleOne : (regularComodule k A).Subcomodule where
  toSubmodule := k ∙ (1 : A)
  coact_mem := by
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨⟨c • 1, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)⟩ ⊗ₜ[k] 1, ?_⟩
    change (c • (1 : A)) ⊗ₜ[k] (1 : A) = Coalgebra.comul (R := k) (c • (1 : A))
    rw [map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']

/-- For a finite-dimensional subcomodule `W` of `regularComodule k A` and `g ∈ G(k)`, extract
the semisimple and unipotent parts of `W.toComodule.toAutHom g`. -/
private noncomputable def subcomoduleJordanS (W : (regularComodule k A).Subcomodule)
    [FiniteDimensional k W.toSubmodule] (g : WithConv (A →ₐ[k] k)) :
    W.toSubmodule ≃ₗ[k] W.toSubmodule :=
  Classical.choose (exists_mul_jordan_chevalley (W.toComodule.toAutHom g))

private noncomputable def subcomoduleJordanU (W : (regularComodule k A).Subcomodule)
    [FiniteDimensional k W.toSubmodule] (g : WithConv (A →ₐ[k] k)) :
    W.toSubmodule ≃ₗ[k] W.toSubmodule :=
  Classical.choose (Classical.choose_spec (exists_mul_jordan_chevalley (W.toComodule.toAutHom g)))

private lemma subcomoduleJordan_spec (W : (regularComodule k A).Subcomodule)
    [FiniteDimensional k W.toSubmodule] (g : WithConv (A →ₐ[k] k)) :
    IsSemisimpleElem (subcomoduleJordanS W g) ∧
    IsUnipotentElem (subcomoduleJordanU W g) ∧
    Commute (subcomoduleJordanS W g) (subcomoduleJordanU W g) ∧
    W.toComodule.toAutHom g = subcomoduleJordanS W g * subcomoduleJordanU W g := by
  have h := Classical.choose_spec (Classical.choose_spec
    (exists_mul_jordan_chevalley (W.toComodule.toAutHom g)))
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Coherence: `subcomoduleJordanS` and `subcomoduleJordanU` agree on the overlap of any two
finite-dimensional subcomodules of `regularComodule k A`. -/
private lemma subcomoduleJordan_cohere (W₁ W₂ : (regularComodule k A).Subcomodule)
    [FiniteDimensional k W₁.toSubmodule] [FiniteDimensional k W₂.toSubmodule]
    (g : WithConv (A →ₐ[k] k)) {a : A} (h₁ : a ∈ W₁.toSubmodule) (h₂ : a ∈ W₂.toSubmodule) :
    ((subcomoduleJordanS W₁ g ⟨a, h₁⟩ : A) = (subcomoduleJordanS W₂ g ⟨a, h₂⟩ : A)) ∧
    ((subcomoduleJordanU W₁ g ⟨a, h₁⟩ : A) = (subcomoduleJordanU W₂ g ⟨a, h₂⟩ : A)) := by
  let W₃ := subcomoduleSup W₁ W₂
  have : FiniteDimensional k W₃.toSubmodule := by
    change FiniteDimensional k (W₁.toSubmodule ⊔ W₂.toSubmodule : Submodule k A)
    infer_instance
  have hspec₁ := subcomoduleJordan_spec W₁ g
  have hspec₂ := subcomoduleJordan_spec W₂ g
  have hspec₃ := subcomoduleJordan_spec W₃ g
  let ι₁ : W₁.toSubmodule →ₗ[k] W₃.toSubmodule := Submodule.inclusion le_sup_left
  let ι₂ : W₂.toSubmodule →ₗ[k] W₃.toSubmodule := Submodule.inclusion le_sup_right
  have hι₁ : ι₁ ∘ₗ (W₁.toComodule.toAutHom g).toLinearMap =
      (W₃.toComodule.toAutHom g).toLinearMap ∘ₗ ι₁ := by
    ext x
    change ((W₁.toComodule.toAutHom g x) : A) = ((W₃.toComodule.toAutHom g (ι₁ x)) : A)
    rw [regularSubcomodule_toAutHom_apply, regularSubcomodule_toAutHom_apply]; rfl
  have hι₂ : ι₂ ∘ₗ (W₂.toComodule.toAutHom g).toLinearMap =
      (W₃.toComodule.toAutHom g).toLinearMap ∘ₗ ι₂ := by
    ext x
    change ((W₂.toComodule.toAutHom g x) : A) = ((W₃.toComodule.toAutHom g (ι₂ x)) : A)
    rw [regularSubcomodule_toAutHom_apply, regularSubcomodule_toAutHom_apply]; rfl
  have hint₁ := mul_jordan_chevalley_intertwine hspec₁.1 hspec₁.2.1 hspec₁.2.2.1 hspec₁.2.2.2
    hspec₃.1 hspec₃.2.1 hspec₃.2.2.1 hspec₃.2.2.2 ι₁ hι₁
  have hint₂ := mul_jordan_chevalley_intertwine hspec₂.1 hspec₂.2.1 hspec₂.2.2.1 hspec₂.2.2.2
    hspec₃.1 hspec₃.2.1 hspec₃.2.2.1 hspec₃.2.2.2 ι₂ hι₂
  constructor
  · have e₁ := congrArg Subtype.val (LinearMap.congr_fun hint₁.1 ⟨a, h₁⟩)
    have e₂ := congrArg Subtype.val (LinearMap.congr_fun hint₂.1 ⟨a, h₂⟩)
    exact e₁.trans e₂.symm
  · have e₁ := congrArg Subtype.val (LinearMap.congr_fun hint₁.2 ⟨a, h₁⟩)
    have e₂ := congrArg Subtype.val (LinearMap.congr_fun hint₂.2 ⟨a, h₂⟩)
    exact e₁.trans e₂.symm

/-- Global semisimple linear operator `s_A` on `A` attached to `g ∈ G(k)`. -/
private noncomputable def jordanSEnd (g : WithConv (A →ₐ[k] k)) (a : A) : A :=
  let h := (regularComodule k A).exists_fg_subcomodule_mem a
  let W := Classical.choose h
  have : FiniteDimensional k W.toSubmodule := (Classical.choose_spec h).1
  (subcomoduleJordanS W g ⟨a, (Classical.choose_spec h).2⟩).1

/-- Global unipotent linear operator `u_A` on `A` attached to `g ∈ G(k)`. -/
private noncomputable def jordanUEnd (g : WithConv (A →ₐ[k] k)) (a : A) : A :=
  let h := (regularComodule k A).exists_fg_subcomodule_mem a
  let W := Classical.choose h
  have : FiniteDimensional k W.toSubmodule := (Classical.choose_spec h).1
  (subcomoduleJordanU W g ⟨a, (Classical.choose_spec h).2⟩).1

private lemma jordanSEnd_eq (W : (regularComodule k A).Subcomodule)
    [FiniteDimensional k W.toSubmodule] (g : WithConv (A →ₐ[k] k)) (w : W.toSubmodule) :
    jordanSEnd g w.1 = (subcomoduleJordanS W g w).1 := by
  dsimp [jordanSEnd]
  have : FiniteDimensional k (Classical.choose ((regularComodule k A).exists_fg_subcomodule_mem w.1)).toSubmodule :=
    (Classical.choose_spec ((regularComodule k A).exists_fg_subcomodule_mem w.1)).1
  exact (subcomoduleJordan_cohere _ W g _ w.2).1

private lemma jordanUEnd_eq (W : (regularComodule k A).Subcomodule)
    [FiniteDimensional k W.toSubmodule] (g : WithConv (A →ₐ[k] k)) (w : W.toSubmodule) :
    jordanUEnd g w.1 = (subcomoduleJordanU W g w).1 := by
  dsimp [jordanUEnd]
  have : FiniteDimensional k (Classical.choose ((regularComodule k A).exists_fg_subcomodule_mem w.1)).toSubmodule :=
    (Classical.choose_spec ((regularComodule k A).exists_fg_subcomodule_mem w.1)).1
  exact (subcomoduleJordan_cohere _ W g _ w.2).2

/-- Multiplication linear map `W₁ ⊗ W₂ →ₗ regularSubcomoduleMul W₁ W₂`. -/
private noncomputable def regularSubcomoduleMulMap
    (W₁ W₂ : (regularComodule k A).Subcomodule) :
    W₁.toSubmodule ⊗[k] W₂.toSubmodule →ₗ[k] (regularSubcomoduleMul W₁ W₂).toSubmodule :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun x y => (⟨x.1 * y.1, Submodule.subset_span ⟨x.1, x.2, y.1, y.2, rfl⟩⟩ :
      (regularSubcomoduleMul W₁ W₂).toSubmodule))
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _)))

omit [IsAlgClosed k] in
private lemma regularSubcomoduleMulMap_tmul_val
    (W₁ W₂ : (regularComodule k A).Subcomodule) (x : W₁.toSubmodule) (y : W₂.toSubmodule) :
    ((regularSubcomoduleMulMap W₁ W₂ (x ⊗ₜ[k] y)) : A) = x.1 * y.1 := by
  simp only [regularSubcomoduleMulMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

omit [IsAlgClosed k] in
private lemma regularSubcomoduleMulMap_intertwine
    (W₁ W₂ : (regularComodule k A).Subcomodule) (g : WithConv (A →ₐ[k] k)) :
    regularSubcomoduleMulMap W₁ W₂ ∘ₗ
        (TensorProduct.congr (W₁.toComodule.toAutHom g) (W₂.toComodule.toAutHom g)).toLinearMap =
      ((regularSubcomoduleMul W₁ W₂).toComodule.toAutHom g).toLinearMap ∘ₗ
        regularSubcomoduleMulMap W₁ W₂ := by
  apply TensorProduct.ext'; intro x y
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul]
  rw [regularSubcomoduleMulMap_tmul_val, regularSubcomodule_toAutHom_apply,
    regularSubcomodule_toAutHom_apply, regularSubcomodule_toAutHom_apply,
    regularSubcomoduleMulMap_tmul_val, map_mul]

omit [IsAlgClosed k] in
private lemma tensorCongr_mul {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f₁ f₂ : V ≃ₗ[k] V) (g₁ g₂ : W ≃ₗ[k] W) :
    TensorProduct.congr (f₁ * f₂) (g₁ * g₂) =
      TensorProduct.congr f₁ g₁ * TensorProduct.congr f₂ g₂ := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'; intro x y
  simp only [LinearEquiv.coe_coe, mul_apply_eq_comp, TensorProduct.congr_tmul]

/-- Abstract tensor-product intertwining for multiplicative Jordan–Chevalley, keeping `V₁, V₂, V₃`
abstract so typeclass synthesis on `V₁ ⊗[k] V₂` never encounters concrete `Submodule` diamonds. -/
private lemma mul_jordan_chevalley_intertwine_tensor
    {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₃]
    {g₁ gs₁ gu₁ : V₁ ≃ₗ[k] V₁} {g₂ gs₂ gu₂ : V₂ ≃ₗ[k] V₂} {g₃ gs₃ gu₃ : V₃ ≃ₗ[k] V₃}
    (hs₁ : IsSemisimpleElem gs₁) (hu₁ : IsUnipotentElem gu₁) (hc₁ : Commute gs₁ gu₁)
    (heq₁ : g₁ = gs₁ * gu₁)
    (hs₂ : IsSemisimpleElem gs₂) (hu₂ : IsUnipotentElem gu₂) (hc₂ : Commute gs₂ gu₂)
    (heq₂ : g₂ = gs₂ * gu₂)
    (hs₃ : IsSemisimpleElem gs₃) (hu₃ : IsUnipotentElem gu₃) (hc₃ : Commute gs₃ gu₃)
    (heq₃ : g₃ = gs₃ * gu₃)
    (T : V₁ ⊗[k] V₂ →ₗ[k] V₃)
    (hT : T ∘ₗ (TensorProduct.congr g₁ g₂).toLinearMap = g₃.toLinearMap ∘ₗ T) :
    T ∘ₗ (TensorProduct.congr gs₁ gs₂).toLinearMap = gs₃.toLinearMap ∘ₗ T ∧
    T ∘ₗ (TensorProduct.congr gu₁ gu₂).toLinearMap = gu₃.toLinearMap ∘ₗ T := by
  have hcomm_ten : Commute (TensorProduct.congr gs₁ gs₂) (TensorProduct.congr gu₁ gu₂) := by
    rw [Commute, SemiconjBy, ← tensorCongr_mul, ← tensorCongr_mul, hc₁.eq, hc₂.eq]
  have hmul_ten : TensorProduct.congr g₁ g₂ =
      TensorProduct.congr gs₁ gs₂ * TensorProduct.congr gu₁ gu₂ := by
    rw [← tensorCongr_mul, heq₁, heq₂]
  exact mul_jordan_chevalley_intertwine
    (gV := TensorProduct.congr g₁ g₂)
    (gsV := TensorProduct.congr gs₁ gs₂)
    (guV := TensorProduct.congr gu₁ gu₂)
    (isSemisimpleElem_tensorCongr hs₁ hs₂)
    (isUnipotentElem_tensorCongr hu₁ hu₂)
    hcomm_ten hmul_ten hs₃ hu₃ hc₃ heq₃ T hT

private lemma jordanEnd_mul_subcomodule
    (W₁ W₂ : (regularComodule k A).Subcomodule)
    [FiniteDimensional k W₁.toSubmodule] [FiniteDimensional k W₂.toSubmodule]
    (g : WithConv (A →ₐ[k] k)) :
    regularSubcomoduleMulMap W₁ W₂ ∘ₗ
        (TensorProduct.congr (subcomoduleJordanS W₁ g) (subcomoduleJordanS W₂ g)).toLinearMap =
      (subcomoduleJordanS (regularSubcomoduleMul W₁ W₂) g).toLinearMap ∘ₗ
        regularSubcomoduleMulMap W₁ W₂ ∧
    regularSubcomoduleMulMap W₁ W₂ ∘ₗ
        (TensorProduct.congr (subcomoduleJordanU W₁ g) (subcomoduleJordanU W₂ g)).toLinearMap =
      (subcomoduleJordanU (regularSubcomoduleMul W₁ W₂) g).toLinearMap ∘ₗ
        regularSubcomoduleMulMap W₁ W₂ := by
  have hsp₁ := subcomoduleJordan_spec W₁ g
  have hsp₂ := subcomoduleJordan_spec W₂ g
  have hsp₃ := subcomoduleJordan_spec (regularSubcomoduleMul W₁ W₂) g
  exact mul_jordan_chevalley_intertwine_tensor
    hsp₁.1 hsp₁.2.1 hsp₁.2.2.1 hsp₁.2.2.2
    hsp₂.1 hsp₂.2.1 hsp₂.2.2.1 hsp₂.2.2.2
    hsp₃.1 hsp₃.2.1 hsp₃.2.2.1 hsp₃.2.2.2
    (regularSubcomoduleMulMap W₁ W₂) (regularSubcomoduleMulMap_intertwine W₁ W₂ g)

/-- Both `jordanSEnd g` and `jordanUEnd g` are multiplicative on `A`. -/
private lemma jordanEnd_mul (g : WithConv (A →ₐ[k] k)) (a b : A) :
    jordanSEnd g (a * b) = jordanSEnd g a * jordanSEnd g b ∧
    jordanUEnd g (a * b) = jordanUEnd g a * jordanUEnd g b := by
  obtain ⟨W₁, hW₁fin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
  obtain ⟨W₂, hW₂fin, hb⟩ := (regularComodule k A).exists_fg_subcomodule_mem b
  let W₃ := regularSubcomoduleMul W₁ W₂
  have : FiniteDimensional k W₃.toSubmodule := finiteDimensional_regularSubcomoduleMul W₁ W₂
  have hint := jordanEnd_mul_subcomodule W₁ W₂ g
  have hmab : regularSubcomoduleMulMap W₁ W₂ (⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩) =
      ⟨a * b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩⟩ :=
    Subtype.ext (regularSubcomoduleMulMap_tmul_val W₁ W₂ _ _)
  constructor
  · have hval := congrArg Subtype.val (LinearMap.congr_fun hint.1 (⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul] at hval
    rw [regularSubcomoduleMulMap_tmul_val, hmab] at hval
    rw [jordanSEnd_eq W₃ g ⟨a * b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩⟩,
      jordanSEnd_eq W₁ g ⟨a, ha⟩, jordanSEnd_eq W₂ g ⟨b, hb⟩]
    exact hval.symm
  · have hval := congrArg Subtype.val (LinearMap.congr_fun hint.2 (⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul] at hval
    rw [regularSubcomoduleMulMap_tmul_val, hmab] at hval
    rw [jordanUEnd_eq W₃ g ⟨a * b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩⟩,
      jordanUEnd_eq W₁ g ⟨a, ha⟩, jordanUEnd_eq W₂ g ⟨b, hb⟩]
    exact hval.symm

/-- `jordanSEnd g` is a `k`-algebra endomorphism of `A`! -/
private noncomputable def jordanSAlgHom (g : WithConv (A →ₐ[k] k)) : A →ₐ[k] A where
  toFun := jordanSEnd g
  map_one' := by
    let W := regularSubcomoduleOne (k := k) (A := A)
    have : FiniteDimensional k W.toSubmodule := by
      change FiniteDimensional k (k ∙ (1 : A))
      infer_instance
    have h1 : W.toComodule.toAutHom g = 1 := by
      ext ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change ((W.toComodule.toAutHom g ⟨c • 1, hx⟩) : A) = c • 1
      rw [regularSubcomodule_toAutHom_apply, map_smul, map_one]
    have hspec := subcomoduleJordan_spec W g
    have huniq := mul_jordan_chevalley_unique hspec.1 hspec.2.1 hspec.2.2.1
      isSemisimpleElem_one isUnipotentElem_one (Commute.one_left 1)
      (by rw [← hspec.2.2.2, h1]; ext x; rfl)
    rw [jordanSEnd_eq W g ⟨1, Submodule.mem_span_singleton_self 1⟩, huniq.1]; rfl
  map_mul' := fun a b => (jordanEnd_mul g a b).1
  map_zero' := by
    let W := regularSubcomoduleOne (k := k) (A := A)
    have : FiniteDimensional k W.toSubmodule := by
      change FiniteDimensional k (k ∙ (1 : A)); infer_instance
    rw [jordanSEnd_eq W g ⟨0, Submodule.zero_mem _⟩]
    change ((subcomoduleJordanS W g (0 : W.toSubmodule)) : A) = 0
    rw [map_zero]; rfl
  map_add' := fun a b => by
    obtain ⟨W₁, hW₁fin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
    obtain ⟨W₂, hW₂fin, hb⟩ := (regularComodule k A).exists_fg_subcomodule_mem b
    let W₃ := subcomoduleSup W₁ W₂
    have : FiniteDimensional k W₃.toSubmodule := by
      change FiniteDimensional k (W₁.toSubmodule ⊔ W₂.toSubmodule : Submodule k A); infer_instance
    have ha₃ : a ∈ W₃.toSubmodule := Submodule.mem_sup_left ha
    have hb₃ : b ∈ W₃.toSubmodule := Submodule.mem_sup_right hb
    rw [jordanSEnd_eq W₃ g ⟨a + b, W₃.toSubmodule.add_mem ha₃ hb₃⟩,
      jordanSEnd_eq W₃ g ⟨a, ha₃⟩, jordanSEnd_eq W₃ g ⟨b, hb₃⟩]
    exact congrArg Subtype.val (map_add (subcomoduleJordanS W₃ g) ⟨a, ha₃⟩ ⟨b, hb₃⟩)
  commutes' := fun c => by
    let W := regularSubcomoduleOne (k := k) (A := A)
    have : FiniteDimensional k W.toSubmodule := by
      change FiniteDimensional k (k ∙ (1 : A)); infer_instance
    have h1 : W.toComodule.toAutHom g = 1 := by
      ext ⟨x, hx⟩
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change ((W.toComodule.toAutHom g ⟨d • 1, hx⟩) : A) = d • 1
      rw [regularSubcomodule_toAutHom_apply, map_smul, map_one]
    have hspec := subcomoduleJordan_spec W g
    have huniq := mul_jordan_chevalley_unique hspec.1 hspec.2.1 hspec.2.2.1
      isSemisimpleElem_one isUnipotentElem_one (Commute.one_left 1)
      (by rw [← hspec.2.2.2, h1]; ext x; rfl)
    rw [Algebra.algebraMap_eq_smul_one,
      jordanSEnd_eq W g ⟨c • 1, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)⟩,
      huniq.1]; rfl

/-- `jordanUEnd g` is a `k`-algebra endomorphism of `A`! -/
private noncomputable def jordanUAlgHom (g : WithConv (A →ₐ[k] k)) : A →ₐ[k] A where
  toFun := jordanUEnd g
  map_one' := by
    let W := regularSubcomoduleOne (k := k) (A := A)
    have : FiniteDimensional k W.toSubmodule := by
      change FiniteDimensional k (k ∙ (1 : A)); infer_instance
    have h1 : W.toComodule.toAutHom g = 1 := by
      ext ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change ((W.toComodule.toAutHom g ⟨c • 1, hx⟩) : A) = c • 1
      rw [regularSubcomodule_toAutHom_apply, map_smul, map_one]
    have hspec := subcomoduleJordan_spec W g
    have huniq := mul_jordan_chevalley_unique hspec.1 hspec.2.1 hspec.2.2.1
      isSemisimpleElem_one isUnipotentElem_one (Commute.one_left 1)
      (by rw [← hspec.2.2.2, h1]; ext x; rfl)
    rw [jordanUEnd_eq W g ⟨1, Submodule.mem_span_singleton_self 1⟩, huniq.2]; rfl
  map_mul' := fun a b => (jordanEnd_mul g a b).2
  map_zero' := by
    let W := regularSubcomoduleOne (k := k) (A := A)
    have : FiniteDimensional k W.toSubmodule := by
      change FiniteDimensional k (k ∙ (1 : A)); infer_instance
    rw [jordanUEnd_eq W g ⟨0, Submodule.zero_mem _⟩]
    change ((subcomoduleJordanU W g (0 : W.toSubmodule)) : A) = 0
    rw [map_zero]; rfl
  map_add' := fun a b => by
    obtain ⟨W₁, hW₁fin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
    obtain ⟨W₂, hW₂fin, hb⟩ := (regularComodule k A).exists_fg_subcomodule_mem b
    let W₃ := subcomoduleSup W₁ W₂
    have : FiniteDimensional k W₃.toSubmodule := by
      change FiniteDimensional k (W₁.toSubmodule ⊔ W₂.toSubmodule : Submodule k A); infer_instance
    have ha₃ : a ∈ W₃.toSubmodule := Submodule.mem_sup_left ha
    have hb₃ : b ∈ W₃.toSubmodule := Submodule.mem_sup_right hb
    rw [jordanUEnd_eq W₃ g ⟨a + b, W₃.toSubmodule.add_mem ha₃ hb₃⟩,
      jordanUEnd_eq W₃ g ⟨a, ha₃⟩, jordanUEnd_eq W₃ g ⟨b, hb₃⟩]
    exact congrArg Subtype.val (map_add (subcomoduleJordanU W₃ g) ⟨a, ha₃⟩ ⟨b, hb₃⟩)
  commutes' := fun c => by
    let W := regularSubcomoduleOne (k := k) (A := A)
    have : FiniteDimensional k W.toSubmodule := by
      change FiniteDimensional k (k ∙ (1 : A)); infer_instance
    have h1 : W.toComodule.toAutHom g = 1 := by
      ext ⟨x, hx⟩
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change ((W.toComodule.toAutHom g ⟨d • 1, hx⟩) : A) = d • 1
      rw [regularSubcomodule_toAutHom_apply, map_smul, map_one]
    have hspec := subcomoduleJordan_spec W g
    have huniq := mul_jordan_chevalley_unique hspec.1 hspec.2.1 hspec.2.2.1
      isSemisimpleElem_one isUnipotentElem_one (Commute.one_left 1)
      (by rw [← hspec.2.2.2, h1]; ext x; rfl)
    rw [Algebra.algebraMap_eq_smul_one,
      jordanUEnd_eq W g ⟨c • 1, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)⟩,
      huniq.2]; rfl

/-- The intrinsic **semisimple part** `g_s ∈ G(k)` of `g ∈ G(k)`. -/
noncomputable def jordanSemisimple (g : WithConv (A →ₐ[k] k)) : WithConv (A →ₐ[k] k) :=
  WithConv.toConv ((Bialgebra.counitAlgHom k A).comp (jordanSAlgHom g))

/-- The intrinsic **unipotent part** `g_u ∈ G(k)` of `g ∈ G(k)`. -/
noncomputable def jordanUnipotent (g : WithConv (A →ₐ[k] k)) : WithConv (A →ₐ[k] k) :=
  WithConv.toConv ((Bialgebra.counitAlgHom k A).comp (jordanUAlgHom g))

/-- Key identity: `rightTransAlgHom (jordanSemisimple g) = jordanSAlgHom g` and
`rightTransAlgHom (jordanUnipotent g) = jordanUAlgHom g`. -/
private lemma rightTransAlgHom_jordan (g : WithConv (A →ₐ[k] k)) :
    rightTransAlgHom (jordanSemisimple g) = jordanSAlgHom g ∧
      rightTransAlgHom (jordanUnipotent g) = jordanUAlgHom g := by
  classical
  -- For any `a : A`, find finite-dim subcomodules `W ∋ a` and `W'` such that `comul(W) ⊆ W ⊗ W'`!
  have hpt : ∀ a : A, rightTransAlgHom (jordanSemisimple g) a = jordanSAlgHom g a ∧
      rightTransAlgHom (jordanUnipotent g) a = jordanUAlgHom g a := by
    intro a
    obtain ⟨W, hWfin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
    let bW := Module.finBasis k W.toSubmodule
    -- All matrix coefficients `W.toComodule.matrixCoeff bW i j` form a finite set `S ⊆ A`;
    -- choose a finite-dim subcomodule `W'` containing `S`!
    let S : Finset A := Finset.univ.biUnion fun i =>
      Finset.univ.image fun j => W.toComodule.matrixCoeff bW i j
    obtain ⟨W', hW'fin, hSW'⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
    -- Define `ΔW : W →ₗ[k] W ⊗[k] W'` sending `bW j ↦ ∑ i, bW i ⊗ ⟨matrixCoeff bW i j, ...⟩`!
    let ΔW : W.toSubmodule →ₗ[k] W.toSubmodule ⊗[k] W'.toSubmodule :=
      bW.constr k fun j =>
        ∑ i, bW i ⊗ₜ[k] (⟨W.toComodule.matrixCoeff bW i j,
          hSW' _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)⟩ : W'.toSubmodule)
    have hΔW_eq : ∀ w : W.toSubmodule,
        TensorProduct.map W.toSubmodule.subtype W'.toSubmodule.subtype (ΔW w) =
        Coalgebra.comul (R := k) w.1 := by
      intro w
      have hw1 : w.1 = ∑ j, bW.repr w j • (bW j).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (bW.sum_repr w).symm
      conv_lhs => rw [← bW.sum_repr w, map_sum, map_sum]
      conv_rhs => rw [hw1, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, map_smul, bW.constr_basis, map_sum]
      have hco := W.toComodule_coact (bW j)
      rw [W.toComodule.coact_basis bW j, map_sum] at hco
      exact congrArg (bW.repr w j • ·) (by simpa [regularComodule] using hco)
    -- `ΔW` intertwines `R_g|_W` with `id_W ⊗ R_g|_{W'}` (by coassociativity!)
    have hΔW_inter : ΔW ∘ₗ (W.toComodule.toAutHom g).toLinearMap =
        (TensorProduct.congr (LinearEquiv.refl k W.toSubmodule) (W'.toComodule.toAutHom g)).toLinearMap ∘ₗ
          ΔW := by
      -- Inject into `A ⊗[k] A` via `W.subtype ⊗ W'.subtype`!
      have hinj : Function.Injective (TensorProduct.map W.toSubmodule.subtype W'.toSubmodule.subtype) := by
        have h1 : TensorProduct.map W.toSubmodule.subtype W'.toSubmodule.subtype =
            W.toSubmodule.subtype.rTensor A ∘ₗ W'.toSubmodule.subtype.lTensor W.toSubmodule := by
          apply TensorProduct.ext'; intro x y; rfl
        rw [h1]
        exact (Module.Flat.rTensor_preserves_injective_linearMap W.toSubmodule.subtype
          W.toSubmodule.subtype_injective).comp
          (Module.Flat.lTensor_preserves_injective_linearMap W'.toSubmodule.subtype
            W'.toSubmodule.subtype_injective)
      ext w
      apply hinj
      change TensorProduct.map W.toSubmodule.subtype W'.toSubmodule.subtype
          (ΔW (W.toComodule.toAutHom g w)) =
        TensorProduct.map W.toSubmodule.subtype W'.toSubmodule.subtype
          ((TensorProduct.map LinearMap.id (W'.toComodule.toAutHom g).toLinearMap) (ΔW w))
      rw [hΔW_eq, regularSubcomodule_toAutHom_apply]
      have hRHS_map : TensorProduct.map W.toSubmodule.subtype W'.toSubmodule.subtype ∘ₗ
            TensorProduct.map LinearMap.id (W'.toComodule.toAutHom g).toLinearMap =
          TensorProduct.map LinearMap.id (rightTransAlgHom g).toLinearMap ∘ₗ
            TensorProduct.map W.toSubmodule.subtype W'.toSubmodule.subtype := by
        apply TensorProduct.ext'; intro x y
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          Submodule.coe_subtype, AlgHom.toLinearMap_apply]
        exact congrArg (x.1 ⊗ₜ[k] ·) (regularSubcomodule_toAutHom_apply W' g y)
      rw [← LinearMap.comp_apply, hRHS_map, LinearMap.comp_apply, hΔW_eq]
      -- Coassociativity: `comul (R_g w.1) = (id ⊗ R_g) (comul w.1)`!
      have hcoassoc : (Coalgebra.comul (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) w.1) =
          (TensorProduct.assoc k A A A)
            ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) w.1)) :=
        (LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := A)) w.1).symm
      have hL : Coalgebra.comul (R := k) (rightTransAlgHom g w.1) =
          ((TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ
            g.ofConv.toLinearMap.lTensor (A ⊗[k] A) ∘ₗ
            (Coalgebra.comul (R := k) (A := A)).rTensor A) (Coalgebra.comul (R := k) w.1) := by
        change Coalgebra.comul (R := k) ((rightTransAlgHom g).toLinearMap w.1) = _
        rw [rightTransAlgHom_toLinearMap]
        have hm : Coalgebra.comul (R := k) (A := A) ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
              g.ofConv.toLinearMap.lTensor A =
            (TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ
              g.ofConv.toLinearMap.lTensor (A ⊗[k] A) ∘ₗ
              (Coalgebra.comul (R := k) (A := A)).rTensor A := by
          apply TensorProduct.ext'; intro a₁ a₂
          simp [TensorProduct.rid_tmul]
        exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) w.1)
      have hR : (TensorProduct.map LinearMap.id (rightTransAlgHom g).toLinearMap) (Coalgebra.comul (R := k) w.1) =
          ((TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ
            g.ofConv.toLinearMap.lTensor (A ⊗[k] A) ∘ₗ
            (TensorProduct.assoc k A A A).symm.toLinearMap)
            ((Coalgebra.comul (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) w.1)) := by
        have hm : TensorProduct.map (LinearMap.id : Module.End k A) (rightTransAlgHom g).toLinearMap =
            ((TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ
              g.ofConv.toLinearMap.lTensor (A ⊗[k] A) ∘ₗ
              (TensorProduct.assoc k A A A).symm.toLinearMap) ∘ₗ
            (Coalgebra.comul (R := k) (A := A)).lTensor A := by
          apply TensorProduct.ext'; intro a₁ a₂
          rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
            LinearMap.id_apply, rightTransAlgHom_toLinearMap]
          change a₁ ⊗ₜ[k] ((TensorProduct.rid k A) (g.ofConv.toLinearMap.lTensor A (Coalgebra.comul (R := k) a₂))) = _
          induction (Coalgebra.comul (R := k) a₂) using TensorProduct.inductionOn with
          | tmul b₁ b₂ =>
            simp [TensorProduct.rid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          | add u v hu hv =>
            simp only [map_add, TensorProduct.tmul_add, hu, hv]
        exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) w.1)
      rw [hL, hR, hcoassoc]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    -- Apply `mul_jordan_chevalley_intertwine` to `ΔW`!
    have hspW := subcomoduleJordan_spec W g
    have hspW' := subcomoduleJordan_spec W' g
    have hint := mul_jordan_chevalley_intertwine
      hspW.1 hspW.2.1 hspW.2.2.1 hspW.2.2.2
      (isSemisimpleElem_tensorCongr isSemisimpleElem_one hspW'.1)
      (isUnipotentElem_tensorCongr isUnipotentElem_one hspW'.2.1)
      (by
        apply LinearEquiv.toLinearMap_injective; apply TensorProduct.ext'; intro x y
        change x ⊗ₜ[k] (subcomoduleJordanS W' g (subcomoduleJordanU W' g y)) =
          x ⊗ₜ[k] (subcomoduleJordanU W' g (subcomoduleJordanS W' g y))
        have hc := LinearEquiv.congr_fun hspW'.2.2.1 y
        simp only [mul_apply_eq_comp] at hc
        rw [hc])
      (by
        apply LinearEquiv.toLinearMap_injective; apply TensorProduct.ext'; intro x y
        change x ⊗ₜ[k] (W'.toComodule.toAutHom g y) =
          x ⊗ₜ[k] (subcomoduleJordanS W' g (subcomoduleJordanU W' g y))
        have hm := LinearEquiv.congr_fun hspW'.2.2.2 y
        simp only [mul_apply_eq_comp] at hm
        rw [hm])
      ΔW hΔW_inter
    -- Apply `(TensorProduct.rid k A) ∘ (id_A ⊗ ε_A) ∘ (W.subtype ⊗ W'.subtype)` to `hint` on `⟨a, ha⟩`!
    let ev : W.toSubmodule ⊗[k] W'.toSubmodule →ₗ[k] A :=
      (TensorProduct.rid k A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := A)).lTensor A ∘ₗ
        TensorProduct.map W.toSubmodule.subtype W'.toSubmodule.subtype
    have hev_Δ : ∀ x : W.toSubmodule, ev (ΔW x) = x.1 := fun x => by
      dsimp only [ev, LinearMap.comp_apply]
      rw [hΔW_eq]
      exact LinearMap.congr_fun (regularComodule k A).counit x.1
    have hS_step : ev ((TensorProduct.congr (LinearEquiv.refl k W.toSubmodule)
          (subcomoduleJordanS W' g)) (ΔW ⟨a, ha⟩)) =
        rightTransAlgHom (jordanSemisimple g) a := by
      change _ = (rightTransAlgHom (jordanSemisimple g)).toLinearMap a
      rw [rightTransAlgHom_toLinearMap]
      have hm : ev ∘ₗ TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule)
            (subcomoduleJordanS W' g).toLinearMap =
          ((TensorProduct.rid k A).toLinearMap ∘ₗ
            (jordanSemisimple g).ofConv.toLinearMap.lTensor A) ∘ₗ
          TensorProduct.map W.toSubmodule.subtype W'.toSubmodule.subtype := by
        apply TensorProduct.ext'; intro x y
        simp only [ev, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
          Submodule.coe_subtype, AlgHom.toLinearMap_apply]
        congr 1
        change Coalgebra.counit (R := k) (subcomoduleJordanS W' g y).1 =
          Coalgebra.counit (R := k) (jordanSEnd g y.1)
        rw [jordanSEnd_eq W' g y]
      have h1 := LinearMap.congr_fun hm (ΔW ⟨a, ha⟩)
      change ev ((TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule)
          (subcomoduleJordanS W' g).toLinearMap) (ΔW ⟨a, ha⟩)) = _
      simpa only [LinearMap.comp_apply, hΔW_eq] using h1
    have hU_step : ev ((TensorProduct.congr (LinearEquiv.refl k W.toSubmodule)
          (subcomoduleJordanU W' g)) (ΔW ⟨a, ha⟩)) =
        rightTransAlgHom (jordanUnipotent g) a := by
      change _ = (rightTransAlgHom (jordanUnipotent g)).toLinearMap a
      rw [rightTransAlgHom_toLinearMap]
      have hm : ev ∘ₗ TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule)
            (subcomoduleJordanU W' g).toLinearMap =
          ((TensorProduct.rid k A).toLinearMap ∘ₗ
            (jordanUnipotent g).ofConv.toLinearMap.lTensor A) ∘ₗ
          TensorProduct.map W.toSubmodule.subtype W'.toSubmodule.subtype := by
        apply TensorProduct.ext'; intro x y
        simp only [ev, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
          Submodule.coe_subtype, AlgHom.toLinearMap_apply]
        congr 1
        change Coalgebra.counit (R := k) (subcomoduleJordanU W' g y).1 =
          Coalgebra.counit (R := k) (jordanUEnd g y.1)
        rw [jordanUEnd_eq W' g y]
      have h1 := LinearMap.congr_fun hm (ΔW ⟨a, ha⟩)
      change ev ((TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule)
          (subcomoduleJordanU W' g).toLinearMap) (ΔW ⟨a, ha⟩)) = _
      simpa only [LinearMap.comp_apply, hΔW_eq] using h1
    constructor
    · have h1 := LinearMap.congr_fun hint.1 ⟨a, ha⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
      rw [← hS_step, ← h1, hev_Δ]
      exact (jordanSEnd_eq W g ⟨a, ha⟩).symm
    · have h1 := LinearMap.congr_fun hint.2 ⟨a, ha⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
      rw [← hU_step, ← h1, hev_Δ]
      exact (jordanUEnd_eq W g ⟨a, ha⟩).symm
  exact ⟨AlgHom.ext fun a => (hpt a).1, AlgHom.ext fun a => (hpt a).2⟩

/-- **Compatibility with EVERY finite-dimensional rational representation**: for any
finite-dimensional comodule `ρ : Comodule k A V`, `ρ(g_s)` and `ρ(g_u)` are the semisimple and
unipotent parts of `ρ(g)`. -/
theorem jordan_comodule {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Comodule k A V) (g : WithConv (A →ₐ[k] k)) :
    IsSemisimpleElem (ρ.toAutHom (jordanSemisimple g)) ∧
    IsUnipotentElem (ρ.toAutHom (jordanUnipotent g)) ∧
    Commute (ρ.toAutHom (jordanSemisimple g)) (ρ.toAutHom (jordanUnipotent g)) ∧
    ρ.toAutHom g = ρ.toAutHom (jordanSemisimple g) * ρ.toAutHom (jordanUnipotent g) := by
  classical
  let bV := Module.finBasis k V
  let S : Finset A := Finset.univ.biUnion fun i =>
    Finset.univ.image fun j => ρ.matrixCoeff bV i j
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  -- Lift `ρ.coact : V →ₗ[k] V ⊗[k] A` to `coW : V →ₗ[k] V ⊗[k] W`
  let coW : V →ₗ[k] V ⊗[k] W.toSubmodule :=
    bV.constr k fun j =>
      ∑ i, bV i ⊗ₜ[k] (⟨ρ.matrixCoeff bV i j,
        hSW _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)⟩ : W.toSubmodule)
  have hcoW_eq : ∀ v : V,
      TensorProduct.map (LinearMap.id : Module.End k V) W.toSubmodule.subtype (coW v) =
      ρ.coact v := by
    intro v
    rw [← bV.sum_repr v, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_smul, bV.constr_basis, map_sum, ρ.coact_basis bV j]
    rfl
  -- For ANY `h : WithConv (A →ₐ[k] k)`, `(id ⊗ R_h) ∘ ρ.coact = ρ.coact ∘ ρ(h)`!
  have hco_inter : ∀ h : WithConv (A →ₐ[k] k),
      coW ∘ₗ (ρ.toAutHom h).toLinearMap =
        (TensorProduct.congr (LinearEquiv.refl k V) (W.toComodule.toAutHom h)).toLinearMap ∘ₗ coW := by
    intro h
    have hinj : Function.Injective
        (TensorProduct.map (LinearMap.id : Module.End k V) W.toSubmodule.subtype) :=
      Module.Flat.lTensor_preserves_injective_linearMap W.toSubmodule.subtype
        W.toSubmodule.subtype_injective
    ext v
    apply hinj
    change TensorProduct.map LinearMap.id W.toSubmodule.subtype (coW (ρ.toAutHom h v)) =
      TensorProduct.map LinearMap.id W.toSubmodule.subtype
        (TensorProduct.map LinearMap.id (W.toComodule.toAutHom h).toLinearMap (coW v))
    rw [hcoW_eq]
    have hRHS_map : TensorProduct.map (LinearMap.id : Module.End k V) W.toSubmodule.subtype ∘ₗ
          TensorProduct.map LinearMap.id (W.toComodule.toAutHom h).toLinearMap =
        TensorProduct.map LinearMap.id (rightTransAlgHom h).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id W.toSubmodule.subtype := by
      apply TensorProduct.ext'; intro x y
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        Submodule.coe_subtype, AlgHom.toLinearMap_apply]
      exact congrArg (x ⊗ₜ[k] ·) (regularSubcomodule_toAutHom_apply W h y)
    rw [← LinearMap.comp_apply, hRHS_map, LinearMap.comp_apply, hcoW_eq]
    -- Coassociativity of `ρ`: `(id ⊗ comul) ∘ ρ.coact = assoc ∘ (ρ.coact ⊗ id) ∘ ρ.coact`
    have hcoassoc : (Coalgebra.comul (R := k) (A := A)).lTensor V (ρ.coact v) =
        (TensorProduct.assoc k V A A) (ρ.coact.rTensor A (ρ.coact v)) :=
      (LinearMap.congr_fun ρ.coassoc v).symm
    have hL : ρ.coact (ρ.evalEnd h.ofConv v) =
        ((TensorProduct.rid k (V ⊗[k] A)).toLinearMap ∘ₗ
          h.ofConv.toLinearMap.lTensor (V ⊗[k] A) ∘ₗ
          ρ.coact.rTensor A) (ρ.coact v) := by
      have hm : ρ.coact ∘ₗ (TensorProduct.rid k V).toLinearMap ∘ₗ h.ofConv.toLinearMap.lTensor V =
          (TensorProduct.rid k (V ⊗[k] A)).toLinearMap ∘ₗ
            h.ofConv.toLinearMap.lTensor (V ⊗[k] A) ∘ₗ ρ.coact.rTensor A := by
        apply TensorProduct.ext'; intro x a
        simp [TensorProduct.rid_tmul]
      exact LinearMap.congr_fun hm (ρ.coact v)
    have hR : (TensorProduct.map LinearMap.id (rightTransAlgHom h).toLinearMap) (ρ.coact v) =
        ((TensorProduct.rid k (V ⊗[k] A)).toLinearMap ∘ₗ
          h.ofConv.toLinearMap.lTensor (V ⊗[k] A) ∘ₗ
          (TensorProduct.assoc k V A A).symm.toLinearMap)
          ((Coalgebra.comul (R := k) (A := A)).lTensor V (ρ.coact v)) := by
      have hm : TensorProduct.map (LinearMap.id : Module.End k V) (rightTransAlgHom h).toLinearMap =
          ((TensorProduct.rid k (V ⊗[k] A)).toLinearMap ∘ₗ
            h.ofConv.toLinearMap.lTensor (V ⊗[k] A) ∘ₗ
            (TensorProduct.assoc k V A A).symm.toLinearMap) ∘ₗ
          (Coalgebra.comul (R := k) (A := A)).lTensor V := by
        apply TensorProduct.ext'; intro x a
        rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, rightTransAlgHom_toLinearMap]
        change x ⊗ₜ[k] ((TensorProduct.rid k A) (h.ofConv.toLinearMap.lTensor A (Coalgebra.comul (R := k) a))) = _
        induction (Coalgebra.comul (R := k) a) using TensorProduct.inductionOn with
        | tmul b₁ b₂ =>
          simp [TensorProduct.rid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        | add u₁ u₂ hu₁ hu₂ =>
          simp only [map_add, TensorProduct.tmul_add, hu₁, hu₂]
      exact LinearMap.congr_fun hm (ρ.coact v)
    change ρ.coact (ρ.evalEnd h.ofConv v) = _
    rw [hL, hR, hcoassoc]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  obtain ⟨sV, uV, hsV, huV, hcV, heqV, _, _⟩ := exists_mul_jordan_chevalley (ρ.toAutHom g)
  have hspW := subcomoduleJordan_spec W g
  have hint := mul_jordan_chevalley_intertwine
    hsV huV hcV heqV
    (isSemisimpleElem_tensorCongr isSemisimpleElem_one hspW.1)
    (isUnipotentElem_tensorCongr isUnipotentElem_one hspW.2.1)
    (by
      apply LinearEquiv.toLinearMap_injective; apply TensorProduct.ext'; intro x y
      change x ⊗ₜ[k] (subcomoduleJordanS W g (subcomoduleJordanU W g y)) =
        x ⊗ₜ[k] (subcomoduleJordanU W g (subcomoduleJordanS W g y))
      have hc := LinearEquiv.congr_fun hspW.2.2.1 y
      simp only [mul_apply_eq_comp] at hc
      rw [hc])
    (by
      apply LinearEquiv.toLinearMap_injective; apply TensorProduct.ext'; intro x y
      change x ⊗ₜ[k] (W.toComodule.toAutHom g y) =
        x ⊗ₜ[k] (subcomoduleJordanS W g (subcomoduleJordanU W g y))
      have hm := LinearEquiv.congr_fun hspW.2.2.2 y
      simp only [mul_apply_eq_comp] at hm
      rw [hm])
    coW (hco_inter g)
  -- Apply `(TensorProduct.rid k V) ∘ (id_V ⊗ ε_A) ∘ (id_V ⊗ W.subtype)` to deduce `sV = ρ(g_s)` and `uV = ρ(g_u)`!
  let ev : V ⊗[k] W.toSubmodule →ₗ[k] V :=
    (TensorProduct.rid k V).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := A)).lTensor V ∘ₗ
      TensorProduct.map (LinearMap.id : Module.End k V) W.toSubmodule.subtype
  have hev_co : ∀ v : V, ev (coW v) = v := fun v => by
    dsimp only [ev, LinearMap.comp_apply]
    rw [hcoW_eq]
    exact LinearMap.congr_fun ρ.counit v
  have hsV_eq : sV = ρ.toAutHom (jordanSemisimple g) := by
    ext v
    have h1 := congrArg ev (LinearMap.congr_fun hint.1 v)
    dsimp only [LinearMap.comp_apply] at h1
    rw [hev_co] at h1
    change sV v = ev ((TensorProduct.map (LinearMap.id : Module.End k V)
      (subcomoduleJordanS W g).toLinearMap) (coW v)) at h1
    rw [h1]
    have hm : ev ∘ₗ TensorProduct.map (LinearMap.id : Module.End k V) (subcomoduleJordanS W g).toLinearMap =
        ((TensorProduct.rid k V).toLinearMap ∘ₗ (jordanSemisimple g).ofConv.toLinearMap.lTensor V) ∘ₗ
          TensorProduct.map LinearMap.id W.toSubmodule.subtype := by
      apply TensorProduct.ext'; intro x y
      simp only [ev, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, Submodule.coe_subtype,
        AlgHom.toLinearMap_apply]
      congr 1
      change Coalgebra.counit (R := k) (subcomoduleJordanS W g y).1 =
        Coalgebra.counit (R := k) (jordanSEnd g y.1)
      rw [jordanSEnd_eq W g y]
    have h2 := LinearMap.congr_fun hm (coW v)
    simp only [LinearMap.comp_apply, hcoW_eq] at h2
    exact h2
  have huV_eq : uV = ρ.toAutHom (jordanUnipotent g) := by
    ext v
    have h1 := congrArg ev (LinearMap.congr_fun hint.2 v)
    dsimp only [LinearMap.comp_apply] at h1
    rw [hev_co] at h1
    change uV v = ev ((TensorProduct.map (LinearMap.id : Module.End k V)
      (subcomoduleJordanU W g).toLinearMap) (coW v)) at h1
    rw [h1]
    have hm : ev ∘ₗ TensorProduct.map (LinearMap.id : Module.End k V) (subcomoduleJordanU W g).toLinearMap =
        ((TensorProduct.rid k V).toLinearMap ∘ₗ (jordanUnipotent g).ofConv.toLinearMap.lTensor V) ∘ₗ
          TensorProduct.map LinearMap.id W.toSubmodule.subtype := by
      apply TensorProduct.ext'; intro x y
      simp only [ev, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, Submodule.coe_subtype,
        AlgHom.toLinearMap_apply]
      congr 1
      change Coalgebra.counit (R := k) (subcomoduleJordanU W g y).1 =
        Coalgebra.counit (R := k) (jordanUEnd g y.1)
      rw [jordanUEnd_eq W g y]
    have h2 := LinearMap.congr_fun hm (coW v)
    simp only [LinearMap.comp_apply, hcoW_eq] at h2
    exact h2
  rw [← hsV_eq, ← huV_eq]
  exact ⟨hsV, huV, hcV, heqV⟩

/-- `g = g_s * g_u` in `G(k)`. -/
theorem jordan_mul (g : WithConv (A →ₐ[k] k)) :
    g = jordanSemisimple g * jordanUnipotent g := by
  have hR := rightTransAlgHom_jordan g
  have hcomp : rightTransAlgHom (jordanSemisimple g * jordanUnipotent g) = rightTransAlgHom g := by
    rw [rightTransAlgHom_mul, hR.1, hR.2]
    ext a
    obtain ⟨W, hWfin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
    have hsp := subcomoduleJordan_spec W g
    change jordanSEnd g (jordanUEnd g a) = rightTransAlgHom g a
    rw [jordanUEnd_eq W g ⟨a, ha⟩, jordanSEnd_eq W g (subcomoduleJordanU W g ⟨a, ha⟩),
      ← regularSubcomodule_toAutHom_apply W g ⟨a, ha⟩, hsp.2.2.2]
    rfl
  apply WithConv.ofConv_injective
  have h1 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) (jordanSemisimple g * jordanUnipotent g)
  have h2 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) g
  rw [one_mul] at h1 h2
  rw [← h2, ← h1, hcomp]

/-- `g_s` and `g_u` commute in `G(k)`. -/
theorem jordan_commute (g : WithConv (A →ₐ[k] k)) :
    Commute (jordanSemisimple g) (jordanUnipotent g) := by
  have hR := rightTransAlgHom_jordan g
  have hcomp : rightTransAlgHom (jordanSemisimple g * jordanUnipotent g) =
      rightTransAlgHom (jordanUnipotent g * jordanSemisimple g) := by
    rw [rightTransAlgHom_mul, rightTransAlgHom_mul, hR.1, hR.2]
    ext a
    obtain ⟨W, hWfin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
    have hsp := subcomoduleJordan_spec W g
    change jordanSEnd g (jordanUEnd g a) = jordanUEnd g (jordanSEnd g a)
    rw [jordanUEnd_eq W g ⟨a, ha⟩, jordanSEnd_eq W g ⟨a, ha⟩,
      jordanSEnd_eq W g (subcomoduleJordanU W g ⟨a, ha⟩),
      jordanUEnd_eq W g (subcomoduleJordanS W g ⟨a, ha⟩)]
    exact congrArg Subtype.val (LinearEquiv.congr_fun hsp.2.2.1 ⟨a, ha⟩)
  apply WithConv.ofConv_injective
  have h1 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) (jordanSemisimple g * jordanUnipotent g)
  have h2 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) (jordanUnipotent g * jordanSemisimple g)
  rw [one_mul] at h1 h2
  rw [← h1, ← h2, hcomp]

/-- An element `g ∈ G(k)` is **semisimple** if `g = g_s` (equivalently, `R_g` is semisimple on
every finite-dimensional subcomodule of `A`). -/
def IsSemisimplePoint (g : WithConv (A →ₐ[k] k)) : Prop :=
  g = jordanSemisimple g

/-- An element `g ∈ G(k)` is **unipotent** if `g = g_u` (equivalently, `R_g` is unipotent on
every finite-dimensional subcomodule of `A`). -/
def IsUnipotentPoint (g : WithConv (A →ₐ[k] k)) : Prop :=
  g = jordanUnipotent g

/-- Characterization of `IsSemisimplePoint` via all finite-dimensional subcomodules of `A`. -/
lemma isSemisimplePoint_iff_forall_subcomodule (g : WithConv (A →ₐ[k] k)) :
    IsSemisimplePoint g ↔
      ∀ (W : (regularComodule k A).Subcomodule) [FiniteDimensional k W.toSubmodule],
        IsSemisimpleElem (W.toComodule.toAutHom g) := by
  constructor
  · intro hg W _
    rw [hg]
    exact (jordan_comodule W.toComodule g).1
  · intro hall
    have hR := rightTransAlgHom_jordan g
    have heq : rightTransAlgHom g = rightTransAlgHom (jordanSemisimple g) := by
      rw [hR.1]
      ext a
      obtain ⟨W, hWfin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
      have hsp := subcomoduleJordan_spec W g
      have huniq := mul_jordan_chevalley_unique hsp.1 hsp.2.1 hsp.2.2.1
        (hall W) isUnipotentElem_one (Commute.one_right _)
        (by rw [← hsp.2.2.2]; rfl)
      change rightTransAlgHom g a = jordanSEnd g a
      rw [jordanSEnd_eq W g ⟨a, ha⟩, ← regularSubcomodule_toAutHom_apply W g ⟨a, ha⟩, huniq.1]
    apply WithConv.ofConv_injective
    have h1 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) g
    have h2 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) (jordanSemisimple g)
    rw [one_mul] at h1 h2
    rw [← h1, ← h2, heq]

/-- Characterization of `IsUnipotentPoint` via all finite-dimensional subcomodules of `A`. -/
lemma isUnipotentPoint_iff_forall_subcomodule (g : WithConv (A →ₐ[k] k)) :
    IsUnipotentPoint g ↔
      ∀ (W : (regularComodule k A).Subcomodule) [FiniteDimensional k W.toSubmodule],
        IsUnipotentElem (W.toComodule.toAutHom g) := by
  constructor
  · intro hg W _
    rw [hg]
    exact (jordan_comodule W.toComodule g).2.1
  · intro hall
    have hR := rightTransAlgHom_jordan g
    have heq : rightTransAlgHom g = rightTransAlgHom (jordanUnipotent g) := by
      rw [hR.2]
      ext a
      obtain ⟨W, hWfin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
      have hsp := subcomoduleJordan_spec W g
      have huniq := mul_jordan_chevalley_unique hsp.1 hsp.2.1 hsp.2.2.1
        isSemisimpleElem_one (hall W) (Commute.one_left _)
        (by rw [← hsp.2.2.2]; rfl)
      change rightTransAlgHom g a = jordanUEnd g a
      rw [jordanUEnd_eq W g ⟨a, ha⟩, ← regularSubcomodule_toAutHom_apply W g ⟨a, ha⟩, huniq.2]
    apply WithConv.ofConv_injective
    have h1 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) g
    have h2 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) (jordanUnipotent g)
    rw [one_mul] at h1 h2
    rw [← h1, ← h2, heq]

lemma isSemisimplePoint_jordanSemisimple (g : WithConv (A →ₐ[k] k)) :
    IsSemisimplePoint (jordanSemisimple g) :=
  (isSemisimplePoint_iff_forall_subcomodule _).mpr fun W _ => (jordan_comodule W.toComodule g).1

lemma isUnipotentPoint_jordanUnipotent (g : WithConv (A →ₐ[k] k)) :
    IsUnipotentPoint (jordanUnipotent g) :=
  (isUnipotentPoint_iff_forall_subcomodule _).mpr fun W _ => (jordan_comodule W.toComodule g).2.1

lemma isSemisimplePoint_one : IsSemisimplePoint (1 : WithConv (A →ₐ[k] k)) :=
  (isSemisimplePoint_iff_forall_subcomodule _).mpr fun W _ => by
    rw [map_one]; exact isSemisimpleElem_one

lemma isUnipotentPoint_one : IsUnipotentPoint (1 : WithConv (A →ₐ[k] k)) :=
  (isUnipotentPoint_iff_forall_subcomodule _).mpr fun W _ => by
    rw [map_one]; exact isUnipotentElem_one

/-- **Uniqueness of intrinsic Jordan–Chevalley decomposition in `G(k)`**. -/
theorem jordan_unique {g s u : WithConv (A →ₐ[k] k)}
    (hs : IsSemisimplePoint s) (hu : IsUnipotentPoint u)
    (hc : Commute s u) (heq : g = s * u) :
    s = jordanSemisimple g ∧ u = jordanUnipotent g := by
  have hsub : ∀ (W : (regularComodule k A).Subcomodule) [FiniteDimensional k W.toSubmodule],
      W.toComodule.toAutHom s = W.toComodule.toAutHom (jordanSemisimple g) ∧
      W.toComodule.toAutHom u = W.toComodule.toAutHom (jordanUnipotent g) := by
    intro W _
    have hW := jordan_comodule W.toComodule g
    have hsW := (isSemisimplePoint_iff_forall_subcomodule s).mp hs W
    have huW := (isUnipotentPoint_iff_forall_subcomodule u).mp hu W
    have hcW : Commute (W.toComodule.toAutHom s) (W.toComodule.toAutHom u) :=
      hc.map W.toComodule.toAutHom
    have heqW : W.toComodule.toAutHom s * W.toComodule.toAutHom u =
        W.toComodule.toAutHom (jordanSemisimple g) * W.toComodule.toAutHom (jordanUnipotent g) := by
      rw [← map_mul, ← heq, hW.2.2.2]
    exact mul_jordan_chevalley_unique hsW huW hcW hW.1 hW.2.1 hW.2.2.1 heqW
  have hRs : rightTransAlgHom s = rightTransAlgHom (jordanSemisimple g) := by
    ext a
    obtain ⟨W, hWfin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
    rw [← regularSubcomodule_toAutHom_apply W s ⟨a, ha⟩,
      ← regularSubcomodule_toAutHom_apply W (jordanSemisimple g) ⟨a, ha⟩, (hsub W).1]
  have hRu : rightTransAlgHom u = rightTransAlgHom (jordanUnipotent g) := by
    ext a
    obtain ⟨W, hWfin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
    rw [← regularSubcomodule_toAutHom_apply W u ⟨a, ha⟩,
      ← regularSubcomodule_toAutHom_apply W (jordanUnipotent g) ⟨a, ha⟩, (hsub W).2]
  constructor
  · apply WithConv.ofConv_injective
    have h1 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) s
    have h2 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) (jordanSemisimple g)
    rw [one_mul] at h1 h2; rw [← h1, ← h2, hRs]
  · apply WithConv.ofConv_injective
    have h1 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) u
    have h2 := comp_rightTransAlgHom (1 : WithConv (A →ₐ[k] k)) (jordanUnipotent g)
    rw [one_mul] at h1 h2; rw [← h1, ← h2, hRu]

lemma eq_one_of_isSemisimplePoint_of_isUnipotentPoint {g : WithConv (A →ₐ[k] k)}
    (hs : IsSemisimplePoint g) (hu : IsUnipotentPoint g) : g = 1 := by
  have h1 := jordan_unique hs isUnipotentPoint_one (Commute.one_right g) (mul_one g).symm
  have h2 := jordan_unique isSemisimplePoint_one hu (Commute.one_left g) (one_mul g).symm
  exact h1.1.trans h2.1.symm

/-- **Functoriality of Jordan–Chevalley under group scheme homomorphisms**: for any `BialgHom`
`φ : B →ₐc[k] A`, `(g ∘ φ)_s = g_s ∘ φ` and `(g ∘ φ)_u = g_u ∘ φ`. -/
theorem jordan_map_bialgHom {B : Type u} [CommRing B] [HopfAlgebra k B]
    (φ : B →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) :
    jordanSemisimple (WithConv.toConv (g.ofConv.comp φ.toAlgHom)) =
      WithConv.toConv ((jordanSemisimple g).ofConv.comp φ.toAlgHom) ∧
    jordanUnipotent (WithConv.toConv (g.ofConv.comp φ.toAlgHom)) =
      WithConv.toConv ((jordanUnipotent g).ofConv.comp φ.toAlgHom) := by
  let push (h : WithConv (A →ₐ[k] k)) : WithConv (B →ₐ[k] k) :=
    WithConv.toConv (h.ofConv.comp φ.toAlgHom)
  -- `push` is a group homomorphism `WithConv (A →ₐ[k] k) →* WithConv (B →ₐ[k] k)`!
  have hpush_mul : ∀ h₁ h₂ : WithConv (A →ₐ[k] k), push (h₁ * h₂) = push h₁ * push h₂ := by
    intro h₁ h₂
    apply WithConv.ofConv_injective; ext b
    change (LinearMap.mul' k k) ((TensorProduct.map h₁.ofConv.toLinearMap h₂.ofConv.toLinearMap)
        (Coalgebra.comul (R := k) (φ b))) =
      (LinearMap.mul' k k) ((TensorProduct.map (h₁.ofConv.comp φ.toAlgHom).toLinearMap
        (h₂.ofConv.comp φ.toAlgHom).toLinearMap) (Coalgebra.comul (R := k) b))
    have hcom := LinearMap.congr_fun φ.map_comp_comul b
    change (TensorProduct.map φ.toLinearMap φ.toLinearMap) (Coalgebra.comul (R := k) b) =
      Coalgebra.comul (R := k) (φ b) at hcom
    rw [← hcom]
    have hm : TensorProduct.map h₁.ofConv.toLinearMap h₂.ofConv.toLinearMap ∘ₗ
          TensorProduct.map φ.toLinearMap φ.toLinearMap =
        TensorProduct.map (h₁.ofConv.comp φ.toAlgHom).toLinearMap
          (h₂.ofConv.comp φ.toAlgHom).toLinearMap := by
      apply TensorProduct.ext'; intro b₁ b₂; rfl
    exact congrArg (LinearMap.mul' k k) (LinearMap.congr_fun hm (Coalgebra.comul (R := k) b))
  -- Show `push (jordanSemisimple g)` is semisimple and `push (jordanUnipotent g)` is unipotent!
  have hpush_S : IsSemisimplePoint (push (jordanSemisimple g)) := by
    rw [isSemisimplePoint_iff_forall_subcomodule]
    intro W _
    -- `φ` pulls back `W` to a comodule `W_A` over `A`!
    let ρA : Comodule k A W.toSubmodule :=
      { coact := TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule) φ.toLinearMap ∘ₗ
          W.toComodule.coact
        coassoc := by
          ext w
          have hW := LinearMap.congr_fun W.toComodule.coassoc w
          have hφ := φ.map_comp_comul
          change ((TensorProduct.assoc k W.toSubmodule A A).toLinearMap ∘ₗ
              (TensorProduct.map LinearMap.id φ.toLinearMap ∘ₗ W.toComodule.coact).rTensor A ∘ₗ
              TensorProduct.map LinearMap.id φ.toLinearMap ∘ₗ W.toComodule.coact) w =
            ((Coalgebra.comul (R := k) (A := A)).lTensor W.toSubmodule ∘ₗ
              TensorProduct.map LinearMap.id φ.toLinearMap ∘ₗ W.toComodule.coact) w
          have hL : (TensorProduct.assoc k W.toSubmodule A A).toLinearMap ∘ₗ
                (TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule) φ.toLinearMap ∘ₗ
                  W.toComodule.coact).rTensor A ∘ₗ
                TensorProduct.map LinearMap.id φ.toLinearMap =
              TensorProduct.map LinearMap.id (TensorProduct.map φ.toLinearMap φ.toLinearMap) ∘ₗ
                (TensorProduct.assoc k W.toSubmodule B B).toLinearMap ∘ₗ
                W.toComodule.coact.rTensor B := by
            apply TensorProduct.ext'; intro x b
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearMap.rTensor_tmul]
            induction (W.toComodule.coact x) using TensorProduct.inductionOn with
            | tmul y b₁ => simp
            | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
          have hR : (Coalgebra.comul (R := k) (A := A)).lTensor W.toSubmodule ∘ₗ
                TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule) φ.toLinearMap =
              TensorProduct.map LinearMap.id (TensorProduct.map φ.toLinearMap φ.toLinearMap) ∘ₗ
                (Coalgebra.comul (R := k) (A := B)).lTensor W.toSubmodule := by
            apply TensorProduct.ext'; intro x b
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearMap.lTensor_tmul]
            exact congrArg (x ⊗ₜ[k] ·) (LinearMap.congr_fun hφ b).symm
          have hstep := congrArg (TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule)
            (TensorProduct.map φ.toLinearMap φ.toLinearMap)) hW
          simpa only [LinearMap.comp_apply, ← LinearMap.comp_assoc, hL, hR] using hstep
        counit := by
          ext w
          have hW := LinearMap.congr_fun W.toComodule.counit w
          have hc : (Coalgebra.counit (R := k) (A := A)).lTensor W.toSubmodule ∘ₗ
              TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule) φ.toLinearMap =
              (Coalgebra.counit (R := k) (A := B)).lTensor W.toSubmodule := by
            apply TensorProduct.ext'; intro x b
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearMap.lTensor_tmul]
            exact congrArg (x ⊗ₜ[k] ·) (LinearMap.congr_fun φ.counit_comp b)
          exact congrArg Subtype.val (by simpa only [LinearMap.comp_apply, ← LinearMap.comp_assoc, hc] using hW) }
    have hact : ∀ h : WithConv (A →ₐ[k] k), W.toComodule.toAutHom (push h) = ρA.toAutHom h := by
      intro h; apply LinearEquiv.ext; intro w
      have hm : (h.ofConv.comp φ.toAlgHom).toLinearMap.lTensor W.toSubmodule =
          h.ofConv.toLinearMap.lTensor W.toSubmodule ∘ₗ
            TensorProduct.map LinearMap.id φ.toLinearMap := by
        apply TensorProduct.ext'; intro x b; rfl
      exact congrArg (TensorProduct.rid k W.toSubmodule) (LinearMap.congr_fun hm (W.toComodule.coact w))
    rw [hact]
    exact (jordan_comodule ρA g).1
  have hpush_U : IsUnipotentPoint (push (jordanUnipotent g)) := by
    rw [isUnipotentPoint_iff_forall_subcomodule]
    intro W _
    let ρA : Comodule k A W.toSubmodule :=
      { coact := TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule) φ.toLinearMap ∘ₗ
          W.toComodule.coact
        coassoc := by
          ext w
          have hW := LinearMap.congr_fun W.toComodule.coassoc w
          have hφ := φ.map_comp_comul
          have hL : (TensorProduct.assoc k W.toSubmodule A A).toLinearMap ∘ₗ
                (TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule) φ.toLinearMap ∘ₗ
                  W.toComodule.coact).rTensor A ∘ₗ
                TensorProduct.map LinearMap.id φ.toLinearMap =
              TensorProduct.map LinearMap.id (TensorProduct.map φ.toLinearMap φ.toLinearMap) ∘ₗ
                (TensorProduct.assoc k W.toSubmodule B B).toLinearMap ∘ₗ
                W.toComodule.coact.rTensor B := by
            apply TensorProduct.ext'; intro x b
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearMap.rTensor_tmul]
            induction (W.toComodule.coact x) using TensorProduct.inductionOn with
            | tmul y b₁ => simp
            | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
          have hR : (Coalgebra.comul (R := k) (A := A)).lTensor W.toSubmodule ∘ₗ
                TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule) φ.toLinearMap =
              TensorProduct.map LinearMap.id (TensorProduct.map φ.toLinearMap φ.toLinearMap) ∘ₗ
                (Coalgebra.comul (R := k) (A := B)).lTensor W.toSubmodule := by
            apply TensorProduct.ext'; intro x b
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearMap.lTensor_tmul]
            exact congrArg (x ⊗ₜ[k] ·) (LinearMap.congr_fun hφ b).symm
          have hstep := congrArg (TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule)
            (TensorProduct.map φ.toLinearMap φ.toLinearMap)) hW
          simpa only [LinearMap.comp_apply, ← LinearMap.comp_assoc, hL, hR] using hstep
        counit := by
          ext w
          have hW := LinearMap.congr_fun W.toComodule.counit w
          have hc : (Coalgebra.counit (R := k) (A := A)).lTensor W.toSubmodule ∘ₗ
              TensorProduct.map (LinearMap.id : Module.End k W.toSubmodule) φ.toLinearMap =
              (Coalgebra.counit (R := k) (A := B)).lTensor W.toSubmodule := by
            apply TensorProduct.ext'; intro x b
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearMap.lTensor_tmul]
            exact congrArg (x ⊗ₜ[k] ·) (LinearMap.congr_fun φ.counit_comp b)
          exact congrArg Subtype.val (by simpa only [LinearMap.comp_apply, ← LinearMap.comp_assoc, hc] using hW) }
    have hact : ∀ h : WithConv (A →ₐ[k] k), W.toComodule.toAutHom (push h) = ρA.toAutHom h := by
      intro h; apply LinearEquiv.ext; intro w
      have hm : (h.ofConv.comp φ.toAlgHom).toLinearMap.lTensor W.toSubmodule =
          h.ofConv.toLinearMap.lTensor W.toSubmodule ∘ₗ
            TensorProduct.map LinearMap.id φ.toLinearMap := by
        apply TensorProduct.ext'; intro x b; rfl
      exact congrArg (TensorProduct.rid k W.toSubmodule) (LinearMap.congr_fun hm (W.toComodule.coact w))
    rw [hact]
    exact (jordan_comodule ρA g).2.1
  have huniq := jordan_unique hpush_S hpush_U
    (by
      change push (jordanSemisimple g) * push (jordanUnipotent g) =
        push (jordanUnipotent g) * push (jordanSemisimple g)
      rw [← hpush_mul, ← hpush_mul, jordan_commute g])
    (by rw [← hpush_mul, ← jordan_mul g])
  exact ⟨huniq.1.symm, huniq.2.symm⟩

/-- Closed subgroup schemes are closed under taking semisimple and unipotent parts! -/
theorem jordan_mem_ofHopfIdeal (I : Ideal A) [I.IsHopfIdeal k] {g : WithConv (A →ₐ[k] k)}
    (hg : ∀ a ∈ I, g.ofConv a = 0) :
    (∀ a ∈ I, (jordanSemisimple g).ofConv a = 0) ∧
    (∀ a ∈ I, (jordanUnipotent g).ofConv a = 0) := by
  let gQ : WithConv ((A ⧸ I) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I g.ofConv hg)
  let π : A →ₐc[k] (A ⧸ I) := Bialgebra.Quotient.mkBialgHom I
  have hg_eq : g = WithConv.toConv (gQ.ofConv.comp π.toAlgHom) := by
    apply WithConv.ofConv_injective; ext a; rfl
  have hmap := jordan_map_bialgHom π gQ
  rw [← hg_eq] at hmap
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [hmap.1]
    change (jordanSemisimple gQ).ofConv (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · rw [hmap.2]
    change (jordanUnipotent gQ).ofConv (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- If `g` has a faithful finite-dimensional representation (e.g. from `exists_closedImmersion_GLScheme`),
semisimplicity and unipotence of `g` can be checked on that single representation. -/
lemma isSemisimplePoint_iff_of_faithful [Algebra.FiniteType k A]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Comodule k A V) (hfaith : Function.Injective ρ.toAutHom)
    (g : WithConv (A →ₐ[k] k)) :
    IsSemisimplePoint g ↔ IsSemisimpleElem (ρ.toAutHom g) := by
  constructor
  · intro hg; rw [hg]; exact (jordan_comodule ρ g).1
  · intro hss
    have hρ := jordan_comodule ρ g
    have huniq := mul_jordan_chevalley_unique hρ.1 hρ.2.1 hρ.2.2.1
      hss isUnipotentElem_one (Commute.one_right _)
      (by rw [← hρ.2.2.2]; rfl)
    exact (hfaith huniq.1).symm

lemma isUnipotentPoint_iff_of_faithful [Algebra.FiniteType k A]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Comodule k A V) (hfaith : Function.Injective ρ.toAutHom)
    (g : WithConv (A →ₐ[k] k)) :
    IsUnipotentPoint g ↔ IsUnipotentElem (ρ.toAutHom g) := by
  constructor
  · intro hg; rw [hg]; exact (jordan_comodule ρ g).2.1
  · intro hunip
    have hρ := jordan_comodule ρ g
    have huniq := mul_jordan_chevalley_unique hρ.1 hρ.2.1 hρ.2.2.1
      isSemisimpleElem_one hunip (Commute.one_left _)
      (by rw [← hρ.2.2.2]; rfl)
    exact (hfaith huniq.2).symm

/-- Conjugation preserves Jordan–Chevalley decomposition. -/
theorem jordan_conj (h g : WithConv (A →ₐ[k] k)) :
    jordanSemisimple (h * g * h⁻¹) = h * jordanSemisimple g * h⁻¹ ∧
    jordanUnipotent (h * g * h⁻¹) = h * jordanUnipotent g * h⁻¹ := by
  have hs : IsSemisimplePoint (h * jordanSemisimple g * h⁻¹) := by
    rw [isSemisimplePoint_iff_forall_subcomodule]
    intro W _
    have h1 : W.toComodule.toAutHom (h * jordanSemisimple g * h⁻¹) =
        ((W.toComodule.toAutHom h).symm.trans (W.toComodule.toAutHom (jordanSemisimple g))).trans
          (W.toComodule.toAutHom h) := by
      ext w
      simp [map_mul, map_inv]
    rw [h1]
    exact isSemisimpleElem_conj (W.toComodule.toAutHom h) (jordan_comodule W.toComodule g).1
  have hu : IsUnipotentPoint (h * jordanUnipotent g * h⁻¹) := by
    rw [isUnipotentPoint_iff_forall_subcomodule]
    intro W _
    have h1 : W.toComodule.toAutHom (h * jordanUnipotent g * h⁻¹) =
        ((W.toComodule.toAutHom h).symm.trans (W.toComodule.toAutHom (jordanUnipotent g))).trans
          (W.toComodule.toAutHom h) := by
      ext w
      simp [map_mul, map_inv]
    rw [h1]
    exact isUnipotentElem_conj (W.toComodule.toAutHom h) (jordan_comodule W.toComodule g).2.1
  have hc : Commute (h * jordanSemisimple g * h⁻¹) (h * jordanUnipotent g * h⁻¹) := by
    change (h * jordanSemisimple g * h⁻¹) * (h * jordanUnipotent g * h⁻¹) =
      (h * jordanUnipotent g * h⁻¹) * (h * jordanSemisimple g * h⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (jordanSemisimple g), jordan_commute g, mul_assoc]
  have hprod : h * g * h⁻¹ = (h * jordanSemisimple g * h⁻¹) * (h * jordanUnipotent g * h⁻¹) := by
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (jordanSemisimple g), ← jordan_mul g]
  have huniq := jordan_unique hs hu hc hprod
  exact ⟨huniq.1.symm, huniq.2.symm⟩

/-- If `g` and `h` commute, then `g_s` and `g_u` both commute with `h`. -/
lemma jordan_commute_of_commute {g h : WithConv (A →ₐ[k] k)} (hc : Commute g h) :
    Commute (jordanSemisimple g) h ∧ Commute (jordanUnipotent g) h := by
  have hconj : h * g * h⁻¹ = g := by rw [← hc, mul_inv_cancel_right]
  have hj := jordan_conj h g
  rw [hconj] at hj
  constructor
  · exact (eq_mul_inv_iff_mul_eq.mp hj.1)
  · exact (eq_mul_inv_iff_mul_eq.mp hj.2)

/-- Inverse of a semisimple/unipotent point is semisimple/unipotent. -/
lemma isSemisimplePoint_inv {g : WithConv (A →ₐ[k] k)} (hg : IsSemisimplePoint g) :
    IsSemisimplePoint g⁻¹ :=
  (isSemisimplePoint_iff_forall_subcomodule _).mpr fun W _ => by
    rw [map_inv]
    exact isSemisimpleElem_inv ((isSemisimplePoint_iff_forall_subcomodule g).mp hg W)

lemma isUnipotentPoint_inv {g : WithConv (A →ₐ[k] k)} (hg : IsUnipotentPoint g) :
    IsUnipotentPoint g⁻¹ :=
  (isUnipotentPoint_iff_forall_subcomodule _).mpr fun W _ => by
    rw [map_inv]
    exact isUnipotentElem_inv ((isUnipotentPoint_iff_forall_subcomodule g).mp hg W)

/-- Product of commuting semisimple/unipotent points is semisimple/unipotent. -/
lemma isSemisimplePoint_mul_of_commute {g h : WithConv (A →ₐ[k] k)}
    (hg : IsSemisimplePoint g) (hh : IsSemisimplePoint h) (hc : Commute g h) :
    IsSemisimplePoint (g * h) :=
  (isSemisimplePoint_iff_forall_subcomodule _).mpr fun W _ => by
    rw [map_mul]
    exact isSemisimpleElem_mul_of_commute
      ((isSemisimplePoint_iff_forall_subcomodule g).mp hg W)
      ((isSemisimplePoint_iff_forall_subcomodule h).mp hh W)
      (hc.map W.toComodule.toAutHom)

lemma isUnipotentPoint_mul_of_commute {g h : WithConv (A →ₐ[k] k)}
    (hg : IsUnipotentPoint g) (hh : IsUnipotentPoint h) (hc : Commute g h) :
    IsUnipotentPoint (g * h) :=
  (isUnipotentPoint_iff_forall_subcomodule _).mpr fun W _ => by
    rw [map_mul]
    exact isUnipotentElem_mul_of_commute
      ((isUnipotentPoint_iff_forall_subcomodule g).mp hg W)
      ((isUnipotentPoint_iff_forall_subcomodule h).mp hh W)
      (hc.map W.toComodule.toAutHom)

/-- For commuting `g, h ∈ G(k)`, `(g * h)_s = g_s * h_s` and `(g * h)_u = g_u * h_u`. -/
theorem jordan_mul_of_commute {g h : WithConv (A →ₐ[k] k)} (hc : Commute g h) :
    jordanSemisimple (g * h) = jordanSemisimple g * jordanSemisimple h ∧
    jordanUnipotent (g * h) = jordanUnipotent g * jordanUnipotent h := by
  have hc1 := jordan_commute_of_commute hc
  have hc_gs_h := jordan_commute_of_commute hc1.1.symm
  have hc_gu_h := jordan_commute_of_commute hc1.2.symm
  have hs : IsSemisimplePoint (jordanSemisimple g * jordanSemisimple h) :=
    isSemisimplePoint_mul_of_commute (isSemisimplePoint_jordanSemisimple g)
      (isSemisimplePoint_jordanSemisimple h) hc_gs_h.1.symm
  have hu : IsUnipotentPoint (jordanUnipotent g * jordanUnipotent h) :=
    isUnipotentPoint_mul_of_commute (isUnipotentPoint_jordanUnipotent g)
      (isUnipotentPoint_jordanUnipotent h) hc_gu_h.2.symm
  have hcomm : Commute (jordanSemisimple g * jordanSemisimple h)
      (jordanUnipotent g * jordanUnipotent h) :=
    ((jordan_commute g).mul_left hc_gu_h.1).mul_right (hc_gs_h.2.symm.mul_left (jordan_commute h))
  have hprod : g * h = (jordanSemisimple g * jordanSemisimple h) *
      (jordanUnipotent g * jordanUnipotent h) := by
    calc g * h
        = (jordanSemisimple g * jordanUnipotent g) * (jordanSemisimple h * jordanUnipotent h) := by
            rw [← jordan_mul g, ← jordan_mul h]
      _ = jordanSemisimple g * (jordanUnipotent g * jordanSemisimple h) * jordanUnipotent h := by
            simp [mul_assoc]
      _ = jordanSemisimple g * (jordanSemisimple h * jordanUnipotent g) * jordanUnipotent h := by
            rw [hc_gu_h.1.symm]
      _ = (jordanSemisimple g * jordanSemisimple h) * (jordanUnipotent g * jordanUnipotent h) := by
            simp [mul_assoc]
  have huniq := jordan_unique hs hu hcomm hprod
  exact ⟨huniq.1.symm, huniq.2.symm⟩

/-- An element `g ∈ G(k)` of finite order `m` with `(m : k) ≠ 0` is semisimple. -/
theorem isSemisimplePoint_of_pow_eq_one {g : WithConv (A →ₐ[k] k)} {m : ℕ}
    (hm : (m : k) ≠ 0) (hpow : g ^ m = 1) : IsSemisimplePoint g :=
  (isSemisimplePoint_iff_forall_subcomodule g).mpr fun W _ =>
    isSemisimpleElem_of_pow_eq_one hm (by rw [← map_pow, hpow, map_one])

end IntrinsicJordan

/-! ### 3. Unipotent Algebraic Groups and the Unipotent Radical `R_u(G)` -/

section UnipotentRadical

open scoped CategoryTheory.MonObj

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- Helper: every upper unitriangular matrix `M ∈ GL_m(k)` defines a unipotent automorphism of
`Fin m → k`. -/
lemma isUnipotentElem_of_upperUnitriangular {m : ℕ} (M : Matrix (Fin m) (Fin m) k)
    (hdiag : ∀ i, M i i = 1) (hlow : ∀ i j, j < i → M i j = 0) :
    IsNilpotent (M - 1) := by
  -- Prove by induction on `r : ℕ` that `((M - 1) ^ r) i j = 0` whenever `j.1 < i.1 + r`!
  let N : Matrix (Fin m) (Fin m) k := M - 1
  have hN : ∀ i j : Fin m, j.1 ≤ i.1 → N i j = 0 := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · have : j = i := Fin.ext heq
      subst this; simp [N, hdiag]
    · have hij' : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
      simp [N, hlow i j hlt, Matrix.one_apply_ne hij']
  have hpow : ∀ r : ℕ, ∀ i j : Fin m, j.1 < i.1 + r → (N ^ r) i j = 0 := by
    intro r
    induction r with
    | zero => intro i j h; exact Matrix.one_apply_ne fun h' => by omega
    | succ r ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l.1 < i.1 + r
      · rw [ih i l hl, zero_mul]
      · have hjl : j.1 ≤ l.1 := by omega
        rw [hN l j hjl, mul_zero]
  refine ⟨m, ?_⟩
  ext i j
  exact hpow m i j (by omega)

/-- **Kolchin's Theorem for smooth affine algebraic groups**: over an algebraically closed field `k`,
a smooth (reduced) finite-type affine group scheme `Spec A` is unipotent (`IsUnipotent k (Spec A)`)
if and only if every `k`-point `g ∈ G(k)` is unipotent (`IsUnipotentPoint g`). -/
theorem isUnipotent_iff_forall_isUnipotentPoint [Algebra.FiniteType k A] [_root_.IsReduced A] :
    IsUnipotent k ((Spec ↧A).asOver (Spec ↧k)) ↔
      ∀ g : WithConv (A →ₐ[k] k), IsUnipotentPoint g := by
  constructor
  · rintro ⟨m, φ, hmon, hclosed⟩ g
    have : IsMonHom φ := hmon
    have : IsClosedImmersion φ.left := hclosed
    -- Composing `φ : Spec A ⟶ U_m` with `U_m ↪ GL_m` gives a closed immersion `Spec A ⟶ GL_m`,
    -- i.e. a surjective `BialgHom` `f : GLHopf k (Fin m) →ₐc[k] A` killing `unipotentIdeal k m`!
    let ψ : (Spec ↧A).asOver (Spec ↧k) ⟶ GLScheme k (Fin m) :=
      φ ≫ (upperUnipotentSubgroup k m).incl
    have : IsMonHom ψ := inferInstance
    let f : GLHopf k (Fin m) →ₐc[k] A := comorph ψ
    -- `f` kills `unipotentIdeal k m` because `ψ` factors through `upperUnipotentSubgroup k m`
    let φ' : (Spec ↧A).asOver (Spec ↧k) ⟶
        (Spec ↧(GLHopf k (Fin m) ⧸ unipotentIdeal k m)).asOver (Spec ↧k) := φ
    have : IsMonHom φ' := hmon
    let fU : (GLHopf k (Fin m) ⧸ unipotentIdeal k m) →ₐc[k] A := comorph φ'
    have hf_eq : f.toAlgHom = fU.toAlgHom.comp (Ideal.Quotient.mkₐ k (unipotentIdeal k m)) := by
      have hspec : Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom) =
          Spec.map (CommRingCat.ofHom (fU.toAlgHom.comp (Ideal.Quotient.mkₐ k (unipotentIdeal k m))).toRingHom) := by
        have hcomp : CommRingCat.ofHom (fU.toAlgHom.comp (Ideal.Quotient.mkₐ k (unipotentIdeal k m))).toRingHom =
            CommRingCat.ofHom (Ideal.Quotient.mkₐ k (unipotentIdeal k m)).toRingHom ≫
              CommRingCat.ofHom fU.toAlgHom.toRingHom := rfl
        rw [hcomp, Spec.map_comp, specMap_comorph ψ, specMap_comorph φ']
        rfl
      have hring := Spec.map_injective hspec
      exact AlgHom.ext fun x => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hring) x
    -- `f` is surjective because `ψ = φ ≫ incl` is a closed immersion!
    have hψ_closed : IsClosedImmersion ψ.left := by
      change IsClosedImmersion (φ.left ≫ (upperUnipotentSubgroup k m).incl.left)
      infer_instance
    have hf_surj : Function.Surjective f := by
      have : IsAffine (GLScheme k (Fin m)).left := inferInstanceAs (IsAffine (Spec ↧(GLHopf k (Fin m))))
      have h1 : Function.Surjective (Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom)).appTop := by
        have h0 := (IsClosedImmersion.isAffine_surjective_of_isAffine ψ.left).2
        rw [← specMap_comorph ψ] at h0
        exact h0
      intro a
      obtain ⟨x, hx⟩ := h1 ((Scheme.ΓSpecIso ↧A).inv a)
      refine ⟨(Scheme.ΓSpecIso ↧(GLHopf k (Fin m))).hom x, ?_⟩
      have hnat : (Scheme.ΓSpecIso ↧A).hom
          ((Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom)).appTop x) = a := by
        simpa using congrArg (Scheme.ΓSpecIso ↧A).hom hx
      have hcomm := congrArg (fun g : Γ(Spec ↧(GLHopf k (Fin m)), ⊤) ⟶ ↧A => g x)
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toAlgHom.toRingHom))
      simpa [CommRingCat.comp_apply] using hcomm.symm.trans hnat
    -- Therefore the pushforward `g ↦ g ∘ f` is INJECTIVE on `WithConv (A →ₐ[k] k)`!
    -- Better: `g ∘ f` is a `k`-point of `GL_m` lying in `U_m(k)`, hence unipotent in `GL_m`!
    -- Wait: by `jordan_map_bialgHom f`, `g_s ∘ f = (g ∘ f)_s = 1 = 1 ∘ f`; since `f` is surjective, `g_s = 1`!
    let gGL : WithConv (GLHopf k (Fin m) →ₐ[k] k) := WithConv.toConv (g.ofConv.comp f.toAlgHom)
    -- Show `IsUnipotentPoint gGL` using the standard faithful representation of `GL_m` on `Fin m → k`!
    let M : Matrix (Fin m) (Fin m) k := Matrix.of fun i j => gGL.ofConv (glX k (Fin m) i j)
    have hM_diag : ∀ i, M i i = 1 := fun i => by
      have hmem : glX k (Fin m) i i - 1 ∈ unipotentIdeal k m :=
        Ideal.subset_span (Or.inr ⟨i, rfl⟩)
      have h0 : f (glX k (Fin m) i i - 1) = 0 := by
        have := AlgHom.congr_fun hf_eq (glX k (Fin m) i i - 1)
        simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hmem] using this
      have h0' : g.ofConv (f (glX k (Fin m) i i - 1)) = 0 := by rw [h0, map_zero]
      rw [map_sub, map_sub, map_one, map_one, sub_eq_zero] at h0'
      exact h0'
    have hM_low : ∀ i j, j < i → M i j = 0 := fun i j hij => by
      have hmem : glX k (Fin m) i j ∈ unipotentIdeal k m :=
        Ideal.subset_span (Or.inl ⟨i, j, hij, rfl⟩)
      have h0 : f (glX k (Fin m) i j) = 0 := by
        have := AlgHom.congr_fun hf_eq (glX k (Fin m) i j)
        simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hmem] using this
      change g.ofConv (f (glX k (Fin m) i j)) = 0
      rw [h0, map_zero]
    -- Show `g_s ∘ f = 1` directly on generators `glX i j`!
    -- Define the standard comodule `ρStd` of `GLHopf k (Fin m)` on `Fin m → k`!
    let eStd : Module.Basis (Fin m) k (Fin m → k) := Pi.basisFun k (Fin m)
    let ρStd : Comodule k (GLHopf k (Fin m)) (Fin m → k) :=
      { coact := eStd.constr k fun j => ∑ i, eStd i ⊗ₜ[k] glX k (Fin m) i j
        coassoc := by
          apply eStd.ext; intro j
          simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_sum,
            LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          change ∑ l, (eStd i ⊗ₜ[k] (glX k (Fin m) i l ⊗ₜ[k] glX k (Fin m) l j)) =
            eStd i ⊗ₜ[k] glComul k (Fin m) (glX k (Fin m) i j)
          rw [glComul_glX, TensorProduct.tmul_sum]
        counit := by
          apply eStd.ext; intro j
          simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_sum,
            LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
            LinearMap.id_apply]
          change ∑ i, glCounit k (Fin m) (glX k (Fin m) i j) • eStd i = eStd j
          simp [glCounit_glX] }
    have hρ_mat : ∀ h : WithConv (GLHopf k (Fin m) →ₐ[k] k),
        LinearMap.toMatrix eStd eStd (ρStd.toAutHom h).toLinearMap =
        Matrix.of fun i j => h.ofConv (glX k (Fin m) i j) := by
      intro h; ext i j
      rw [LinearMap.toMatrix_apply]
      have hval : (ρStd.toAutHom h) (eStd j) =
          (TensorProduct.rid k (Fin m → k))
            (h.ofConv.toLinearMap.lTensor (Fin m → k) (∑ l, eStd l ⊗ₜ[k] glX k (Fin m) l j)) := by
        change (TensorProduct.rid k (Fin m → k))
            (h.ofConv.toLinearMap.lTensor (Fin m → k) (ρStd.coact (eStd j))) = _
        simp [ρStd]
      change eStd.repr ((ρStd.toAutHom h) (eStd j)) i = h.ofConv (glX k (Fin m) i j)
      rw [hval]
      simp [map_sum, TensorProduct.rid_tmul, eStd.repr_self, Finsupp.single_apply]
    have hρ_faith : Function.Injective ρStd.toAutHom := by
      intro h₁ h₂ hEq
      apply WithConv.ofConv_injective
      apply glHopf_algHom_ext k (Fin m)
      intro i j
      have hm := congrArg (fun E => LinearMap.toMatrix eStd eStd E.toLinearMap i j) hEq
      rw [hρ_mat, hρ_mat] at hm
      exact hm
    have hgGL_unip : IsUnipotentElem (ρStd.toAutHom gGL) := by
      obtain ⟨r, hr⟩ := isUnipotentElem_of_upperUnitriangular M hM_diag hM_low
      refine ⟨r, ?_⟩
      apply (LinearMap.toMatrixAlgEquiv eStd).injective
      rw [map_pow, map_sub, map_one, map_zero]
      change (LinearMap.toMatrix eStd eStd (ρStd.toAutHom gGL).toLinearMap - 1) ^ r = 0
      rw [hρ_mat]
      exact hr
    have hgGL_isU : IsUnipotentPoint gGL :=
      (isUnipotentPoint_iff_of_faithful ρStd hρ_faith gGL).mpr hgGL_unip
    have hgGL_s1 : jordanSemisimple gGL = 1 := by
      have h1 := jordan_unique isSemisimplePoint_one hgGL_isU (Commute.one_left gGL) (one_mul gGL).symm
      exact h1.1.symm
    have hmap := jordan_map_bialgHom f g
    have hgs_1 : jordanSemisimple g = 1 := by
      apply WithConv.ofConv_injective; ext a
      obtain ⟨x, rfl⟩ := hf_surj a
      have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hmap.1.symm.trans hgGL_s1)) x
      change (jordanSemisimple g).ofConv (f x) = (Bialgebra.counitAlgHom k (GLHopf k (Fin m))) x at h1
      rw [h1]
      exact (LinearMap.congr_fun f.counit_comp x).symm
    rw [IsUnipotentPoint]
    have hmul := jordan_mul g
    rw [hgs_1, one_mul] at hmul
    exact hmul
  · intro hall
    -- Obtain a finite-dim subcomodule `W ⊆ A` containing a finite algebra generating set `S` of `A`
    obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
    obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
    let m : ℕ := Module.finrank k W.toSubmodule
    -- Every `g ∈ G(k)` acts unipotently on `W`!
    let SAut : Set (W.toSubmodule ≃ₗ[k] W.toSubmodule) := Set.range W.toComodule.toAutHom
    have hSAut_mul : ∀ f₁ ∈ SAut, ∀ f₂ ∈ SAut, f₁ * f₂ ∈ SAut := by
      rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
      exact ⟨g₁ * g₂, map_mul _ g₁ g₂⟩
    have hSAut_unip : ∀ f ∈ SAut, IsUnipotentElem f := by
      rintro _ ⟨g, rfl⟩
      exact (isUnipotentPoint_iff_forall_subcomodule g).mp (hall g) W
    -- Apply Kolchin's theorem to get a basis `b : Module.Basis (Fin m) k W.toSubmodule`
    -- in which every `W.toComodule.toAutHom g` is upper unitriangular!
    obtain ⟨b, hb⟩ := kolchin_upperUnitriangular_basis SAut hSAut_mul hSAut_unip
    let f : GLHopf k (Fin m) →ₐc[k] A := W.toComodule.glBialgHom b
    -- `f` is surjective (exact same 15-line proof as `exists_closedImmersion_GLScheme`!)
    have hf_surj : Function.Surjective f := by
      have hWmem : ∀ w : W.toSubmodule, w.1 ∈ f.toAlgHom.range := by
        intro w
        have hbj : ∀ j : Fin m, (b j).1 ∈ f.toAlgHom.range := by
          intro j
          have hco := W.toComodule_coact (b j)
          rw [W.toComodule.coact_basis b j, map_sum] at hco
          have hlc := congrArg (TensorProduct.lid k A).toLinearMap
            (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) (b j).1)
          simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
            TensorProduct.lid_tmul, one_smul] at hlc
          have hco' : Coalgebra.comul (R := k) (b j).1 =
              ∑ i : Fin m, (b i).1 ⊗ₜ[k] W.toComodule.matrixCoeff b i j := by
            simpa [regularComodule] using hco.symm
          rw [hco', map_sum, map_sum] at hlc
          rw [← hlc]
          refine Subalgebra.sum_mem _ fun i _ => ?_
          simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
          refine Subalgebra.smul_mem _ ?_ _
          exact ⟨glX k (Fin m) i j, W.toComodule.glBialgHom_glX b i j⟩
        have hw1 : w.1 = ∑ j : Fin m, b.repr w j • (b j).1 := by
          simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (b.sum_repr w).symm
        rw [hw1]
        exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hbj j) _
      have htop : (⊤ : Subalgebra k A) ≤ f.toAlgHom.range := by
        rw [← hS, Algebra.adjoin_le_iff]
        intro s hs; exact hWmem ⟨s, hSW _ hs⟩
      intro a; exact htop trivial
    -- Every `k`-point `g : A →ₐ[k] k` kills `f (unipotentIdeal k m)`; since `A` is reduced, `f` kills `unipotentIdeal k m`!
    have hmat_g : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin m),
        g.ofConv (f (glX k (Fin m) i j)) =
        LinearMap.toMatrix b b (W.toComodule.toAutHom g).toLinearMap i j := by
      intro g i j
      rw [W.toComodule.glBialgHom_glX, LinearMap.toMatrix_apply]
      change g.ofConv (W.toComodule.matrixCoeff b i j) =
        b.repr ((TensorProduct.rid k W.toSubmodule)
          (g.ofConv.toLinearMap.lTensor W.toSubmodule (W.toComodule.coact (b j)))) i
      rw [W.toComodule.coact_basis b j, map_sum, map_sum, map_sum, finsupp_finset_sum_apply]
      simp [TensorProduct.rid_tmul, b.repr_self, Finsupp.single_apply]
    have hkill : ∀ x ∈ unipotentIdeal k m, f x = 0 := by
      intro x hx
      by_contra hne
      obtain ⟨g₀, hg₀⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A) hne
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv g₀
      have hkill_g : ∀ y ∈ unipotentIdeal k m, g.ofConv (f y) = 0 := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
          · rw [hmat_g g i j]
            exact (hb _ ⟨g, rfl⟩).2 i j hij
          · rw [map_sub, map_sub, map_one, map_one, hmat_g g i i, (hb _ ⟨g, rfl⟩).1 i, sub_self]
        · simp
        · intro u v _ _ hu hv; rw [map_add, map_add, hu, hv, add_zero]
        · intro c u _ hu; rw [smul_eq_mul, map_mul, map_mul, hu, mul_zero]
      exact hg₀ (hkill_g x hx)
    -- Factor `f` through `GLHopf k (Fin m) ⧸ unipotentIdeal k m` as a surjective `BialgHom`!
    let fU_alg : (GLHopf k (Fin m) ⧸ unipotentIdeal k m) →ₐ[k] A :=
      Ideal.Quotient.liftₐ (unipotentIdeal k m) f.toAlgHom hkill
    have hfU_surj : Function.Surjective fU_alg := fun a => by
      obtain ⟨x, rfl⟩ := hf_surj a
      exact ⟨Ideal.Quotient.mk _ x, rfl⟩
    let fU : (GLHopf k (Fin m) ⧸ unipotentIdeal k m) →ₐc[k] A :=
      { __ := fU_alg
        map_smul' := fun c x => map_smul fU_alg c x
        counit_comp := by
          apply LinearMap.ext; intro x
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (f y) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk (unipotentIdeal k m) y)
          have h1 := LinearMap.congr_fun f.counit_comp y
          have h2 := LinearMap.congr_fun (Bialgebra.Quotient.mkBialgHom (R := k) (unipotentIdeal k m)).counit_comp y
          exact h1.trans h2.symm
        map_comp_comul := by
          apply LinearMap.ext; intro x
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          change (TensorProduct.map fU_alg.toLinearMap fU_alg.toLinearMap)
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk (unipotentIdeal k m) y)) =
            Coalgebra.comul (R := k) (f y)
          have hmk : Coalgebra.comul (R := k) (Ideal.Quotient.mk (unipotentIdeal k m) y) =
              TensorProduct.map (Ideal.Quotient.mkₐ k (unipotentIdeal k m)).toLinearMap
                (Ideal.Quotient.mkₐ k (unipotentIdeal k m)).toLinearMap
                (Coalgebra.comul (R := k) y) :=
            (LinearMap.congr_fun (Bialgebra.Quotient.mkBialgHom (R := k) (unipotentIdeal k m)).map_comp_comul y).symm
          rw [hmk]
          have hm : TensorProduct.map fU_alg.toLinearMap fU_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k (unipotentIdeal k m)).toLinearMap
                  (Ideal.Quotient.mkₐ k (unipotentIdeal k m)).toLinearMap =
              TensorProduct.map f.toLinearMap f.toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          exact (LinearMap.congr_fun hm (Coalgebra.comul (R := k) y)).trans
            (LinearMap.congr_fun f.map_comp_comul y) }
    refine ⟨m, ofBialgHom fU, isMonHom_ofBialgHom fU,
      isClosedImmersion_ofBialgHom_of_surjective fU hfU_surj⟩

omit [IsAlgClosed k] in
/-- A closed subgroup scheme of a unipotent group scheme is unipotent. -/
lemma isUnipotent_of_closedImmersion {G H : Over (Spec ↧k)} [GrpObj G] [GrpObj H]
    (φ : H ⟶ G) [IsMonHom φ] [IsClosedImmersion φ.left] (hG : IsUnipotent k G) :
    IsUnipotent k H := by
  obtain ⟨m, ψ, hψ_mon, hψ_closed⟩ := hG
  have : IsMonHom ψ := hψ_mon
  have : IsClosedImmersion ψ.left := hψ_closed
  exact ⟨m, φ ≫ ψ, inferInstance, by rw [Over.comp_left]; infer_instance⟩

/-- The smooth image closure of a unipotent group under any `BialgHom` is unipotent. -/
lemma isUnipotent_image_of_bialgHom {B : Type u} [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k A] [_root_.IsReduced A] [Algebra.FiniteType k B]
    (φ : B →ₐc[k] A) (hA : IsUnipotent k ((Spec ↧A).asOver (Spec ↧k))) :
    let J := RingHom.ker φ.toAlgHom.toRingHom
    have : J.IsHopfIdeal k := isHopfIdeal_ker_bialgHom φ
    IsUnipotent k (ClosedSubgroupScheme.ofHopfIdeal k B J).carrier := by
  intro J hJ
  have hinj : Function.Injective (Ideal.Quotient.liftₐ J φ.toAlgHom fun _ hb => hb) := by
    intro x y hxy
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    change φ (b₁ - b₂) = 0
    rw [map_sub, sub_eq_zero]; exact hxy
  have : _root_.IsReduced (B ⧸ J) := by
    refine ⟨fun x hx => ?_⟩
    exact hinj ((hx.map (Ideal.Quotient.liftₐ J φ.toAlgHom fun _ hb => hb)).eq_zero.trans (map_zero _).symm)
  change IsUnipotent k ((Spec ↧(B ⧸ J)).asOver (Spec ↧k))
  rw [isUnipotent_iff_forall_isUnipotentPoint]
  intro y
  -- By the Closed Image Theorem (`image_pointsSubgroup_eq_imageClosure`), `y` lifts to a `k`-point `g` of `Spec A`!
  have hy_mem : affinePointsEquiv (WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k J))) ∈
      (ClosedSubgroupScheme.imageClosure (ofBialgHom φ)).pointsSubgroup (baseSpec k) := by
    have hcom : (comorph (ofBialgHom φ)).toAlgHom.toRingHom = φ.toAlgHom.toRingHom :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective (specMap_comorph (ofBialgHom φ)))
    rw [ClosedSubgroupScheme.imageClosure,
      ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
    intro b hb
    have hbJ : b ∈ J := by
      change (comorph (ofBialgHom φ)).toAlgHom.toRingHom b = 0 at hb
      rw [hcom] at hb
      exact hb
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv _)).ofConv) b = 0
    rw [MulEquiv.symm_apply_apply]
    change y.ofConv (Ideal.Quotient.mk J b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hbJ, map_zero]
  rw [← image_pointsSubgroup_eq_imageClosure (ofBialgHom φ)] at hy_mem
  obtain ⟨gPt, hgPt⟩ := hy_mem
  let g : WithConv (A →ₐ[k] k) := affinePointsEquiv.symm gPt
  have hgy : WithConv.toConv (g.ofConv.comp φ.toAlgHom) =
      WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k J)) := by
    have h1 := congrArg affinePointsEquiv.symm hgPt
    rw [MulEquiv.symm_apply_apply] at h1
    apply WithConv.ofConv_injective; ext b
    have h2 : (affinePointsEquiv.symm (homPoints (ofBialgHom φ) (baseSpec k) (affinePointsEquiv g))).ofConv b =
        g.ofConv (φ b) := by
      have hspec : (affinePointsEquiv g ≫ ofBialgHom φ).left =
          Spec.map (CommRingCat.ofHom (g.ofConv.comp φ.toAlgHom).toRingHom) := by
        rw [Over.comp_left]
        change Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫
            Spec.map (CommRingCat.ofHom φ.toAlgHom.toRingHom) = _
        rw [← Spec.map_comp]; rfl
      have hEq : affinePointsEquiv g ≫ ofBialgHom φ =
          affinePointsEquiv (WithConv.toConv (g.ofConv.comp φ.toAlgHom)) := by
        ext1; exact hspec
      change (affinePointsEquiv.symm (affinePointsEquiv g ≫ ofBialgHom φ)).ofConv b = _
      rw [hEq, MulEquiv.symm_apply_apply]; rfl
    have hg_eq : affinePointsEquiv g = gPt := Equiv.apply_symm_apply _ _
    rw [← hg_eq] at h1
    change g.ofConv (φ b) = _
    rw [← h2, h1]
  have hgU : IsUnipotentPoint g := isUnipotent_iff_forall_isUnipotentPoint.mp hA g
  have hmap := jordan_map_bialgHom φ g
  rw [hgy] at hmap
  have hpi := jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) J) y
  have hpi2 : jordanUnipotent (WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k J))) =
      WithConv.toConv ((jordanUnipotent y).ofConv.comp (Ideal.Quotient.mkₐ k J)) := hpi.2
  have hEq : WithConv.toConv ((jordanUnipotent y).ofConv.comp (Ideal.Quotient.mkₐ k J)) =
      WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k J)) := by
    rw [← hpi2, hmap.2, ← hgU, hgy]
  apply WithConv.ofConv_injective; ext z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (AlgHom.congr_fun (congrArg WithConv.ofConv hEq) b).symm

/-- **Product of a normal unipotent subgroup with any unipotent element is unipotent**:
if `N ≤ GL(V)` is a subgroup of unipotent automorphisms normalized by `v` (and `v⁻¹`) and `v` is
unipotent, then `u * v` is unipotent for every `u ∈ N`. -/
lemma isUnipotentElem_mul_of_normal_unipotent {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (N : Subgroup (V ≃ₗ[k] V)) (hN_unip : ∀ u ∈ N, IsUnipotentElem u)
    {v : V ≃ₗ[k] V} (hv_norm : ∀ u ∈ N, v * u * v⁻¹ ∈ N)
    (hv_norm' : ∀ u ∈ N, v⁻¹ * u * v ∈ N) (hv_unip : IsUnipotentElem v) :
    ∀ u ∈ N, IsUnipotentElem (u * v) := by
  suffices h : ∀ (d : ℕ) (V : Type _) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      Module.finrank k V = d →
      ∀ (N : Subgroup (V ≃ₗ[k] V)), (∀ u ∈ N, IsUnipotentElem u) →
      ∀ (v : V ≃ₗ[k] V), (∀ u ∈ N, v * u * v⁻¹ ∈ N) → (∀ u ∈ N, v⁻¹ * u * v ∈ N) →
      IsUnipotentElem v → ∀ u ∈ N, IsUnipotentElem (u * v) by
    exact h (Module.finrank k V) V rfl N hN_unip v hv_norm hv_norm' hv_unip
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd N hNunip v hvnorm hvnorm' hvunip u hu
    by_cases hd0 : d = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp (hd.trans hd0)
      exact ⟨1, by ext x; exact Subsingleton.elim _ _⟩
    · have hnt : Nontrivial V := by
        by_contra hnot
        rw [not_nontrivial_iff_subsingleton] at hnot
        exact hd0 (hd.symm.trans Module.finrank_zero_of_subsingleton)
      -- Let `W = V^N = {x ∈ V | ∀ n ∈ N, n x = x}`! By Kolchin, `W ≠ ⊥`!
      let W : Submodule k V :=
        { carrier := {x | ∀ n ∈ N, n x = x}
          add_mem' := fun hx hy n hn => by rw [map_add, hx n hn, hy n hn]
          zero_mem' := fun n _ => map_zero n
          smul_mem' := fun c x hx n hn => by rw [map_smul, hx n hn] }
      have hWne : W ≠ ⊥ := by
        obtain ⟨x, hx0, hxfix⟩ := kolchin_exists_common_fixed_vec (N : Set (V ≃ₗ[k] V))
          (fun _ h₁ _ h₂ => N.mul_mem h₁ h₂) hNunip
        intro hbot
        exact hx0 ((Submodule.mem_bot k).mp (hbot ▸ hxfix))
      have hW_v : ∀ x ∈ W, v x ∈ W := fun x hx n hn => by
        have hvn : v⁻¹ * n * v ∈ N := hvnorm' n hn
        have h1 : (v⁻¹ * n * v) x = x := hx _ hvn
        have h2 := congrArg v h1
        simpa [mul_apply_eq_comp] using h2
      have hW_vinv : ∀ x ∈ W, v.symm x ∈ W := fun x hx n hn => by
        have hvn : v * n * v⁻¹ ∈ N := hvnorm n hn
        have h1 : (v * n * v⁻¹) x = x := hx _ hvn
        have h2 := congrArg v.symm h1
        simpa [mul_apply_eq_comp] using h2
      have hW_n : ∀ n ∈ N, ∀ x ∈ W, n x ∈ W := fun n hn x hx => by
        rw [hx n hn]; exact hx
      -- Push `N` and `v` to `Q = V ⧸ W` (which has strictly smaller dimension!)
      let Q := V ⧸ W
      have hW_pos : 0 < Module.finrank k W := by
        by_contra h0; push Not at h0
        exact hWne ((Submodule.finrank_eq_zero).mp (Nat.eq_zero_of_le_zero h0))
      have hQ_lt : Module.finrank k Q < d := by
        have hadd := Submodule.finrank_quotient_add_finrank W
        dsimp only [Q]
        omega
      let mapQ (g : V ≃ₗ[k] V) (hg : ∀ x ∈ W, g x ∈ W) (hg' : ∀ x ∈ W, g.symm x ∈ W) : Q ≃ₗ[k] Q :=
        LinearEquiv.ofLinearMap
          (W.mapQ W g.toLinearMap hg) (W.mapQ W g.symm.toLinearMap hg')
          (by apply Submodule.linearMap_qext; ext x; change W.mkQ (g (g.symm x)) = W.mkQ x; simp)
          (by apply Submodule.linearMap_qext; ext x; change W.mkQ (g.symm (g x)) = W.mkQ x; simp)
      have hmapQ_unip : ∀ (g : V ≃ₗ[k] V) (hg : ∀ x ∈ W, g x ∈ W) (hg' : ∀ x ∈ W, g.symm x ∈ W),
          IsUnipotentElem g → IsUnipotentElem (mapQ g hg hg') := by
        intro g hg hg' ⟨m, hm⟩
        refine ⟨m, ?_⟩
        apply Submodule.linearMap_qext; ext x
        have hpow : ∀ r : ℕ, (((mapQ g hg hg').toLinearMap - 1) ^ r) (W.mkQ x) =
            W.mkQ (((g.toLinearMap - 1) ^ r) x) := by
          intro r; induction r with
          | zero => rfl
          | succ r ih =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
            change W.mkQ (g (((g.toLinearMap - 1) ^ r) x)) - W.mkQ (((g.toLinearMap - 1) ^ r) x) = _
            rw [← map_sub]; rfl
        change (((mapQ g hg hg').toLinearMap - 1) ^ m) (W.mkQ x) = 0
        rw [hpow, hm, LinearMap.zero_apply, map_zero]
      let vQ : Q ≃ₗ[k] Q := mapQ v hW_v hW_vinv
      let NQ : Subgroup (Q ≃ₗ[k] Q) :=
        { carrier := {f | ∃ (n : V ≃ₗ[k] V) (hn : n ∈ N),
            f = mapQ n (hW_n n hn) (hW_n n⁻¹ (N.inv_mem hn))}
          mul_mem' := by
            rintro _ _ ⟨n₁, hn₁, rfl⟩ ⟨n₂, hn₂, rfl⟩
            refine ⟨n₁ * n₂, N.mul_mem hn₁ hn₂, ?_⟩
            apply LinearEquiv.toLinearMap_injective; apply Submodule.linearMap_qext; ext x; rfl
          one_mem' := ⟨1, N.one_mem, by
            apply LinearEquiv.toLinearMap_injective; apply Submodule.linearMap_qext; ext x; rfl⟩
          inv_mem' := by
            rintro _ ⟨n, hn, rfl⟩
            refine ⟨n⁻¹, N.inv_mem hn, ?_⟩
            apply LinearEquiv.toLinearMap_injective; apply Submodule.linearMap_qext; ext x; rfl }
      have hNQ_unip : ∀ f ∈ NQ, IsUnipotentElem f := by
        rintro _ ⟨n, hn, rfl⟩
        exact hmapQ_unip n _ _ (hNunip n hn)
      have hvQ_norm : ∀ f ∈ NQ, vQ * f * vQ⁻¹ ∈ NQ := by
        rintro _ ⟨n, hn, rfl⟩
        refine ⟨v * n * v⁻¹, hvnorm n hn, ?_⟩
        apply LinearEquiv.toLinearMap_injective; apply Submodule.linearMap_qext; ext x; rfl
      have hvQ_norm' : ∀ f ∈ NQ, vQ⁻¹ * f * vQ ∈ NQ := by
        rintro _ ⟨n, hn, rfl⟩
        refine ⟨v⁻¹ * n * v, hvnorm' n hn, ?_⟩
        apply LinearEquiv.toLinearMap_injective; apply Submodule.linearMap_qext; ext x; rfl
      let uQ : Q ≃ₗ[k] Q := mapQ u (hW_n u hu) (hW_n u⁻¹ (N.inv_mem hu))
      have huvQ_unip : IsUnipotentElem (uQ * vQ) :=
        ih (Module.finrank k Q) hQ_lt Q rfl NQ hNQ_unip vQ hvQ_norm hvQ_norm'
          (hmapQ_unip v hW_v hW_vinv hvunip) uQ ⟨u, hu, rfl⟩
      obtain ⟨b, hb⟩ := huvQ_unip
      obtain ⟨a, ha⟩ := hvunip
      -- Show `((u * v) - 1) ^ (a + b) = 0`!
      refine ⟨a + b, ?_⟩
      ext x
      rw [pow_add, mul_apply_eq_comp, LinearMap.zero_apply]
      -- First: `((u * v) - 1) ^ b x ∈ W` (since its image in `Q` is `((uQ * vQ) - 1)^b (mkQ x) = 0`)!
      have hmemW : (((u * v).toLinearMap - 1) ^ b) x ∈ W := by
        rw [← Submodule.Quotient.mk_eq_zero]
        have hpow : ∀ r : ℕ, W.mkQ ((((u * v).toLinearMap - 1) ^ r) x) =
            (((uQ * vQ).toLinearMap - 1) ^ r) (W.mkQ x) := by
          intro r; induction r with
          | zero => rfl
          | succ r ih =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
            change W.mkQ ((u (v ((((u * v).toLinearMap - 1) ^ r) x))) - (((u * v).toLinearMap - 1) ^ r) x) =
              W.mkQ (u (v ((((u * v).toLinearMap - 1) ^ r) x))) - W.mkQ ((((u * v).toLinearMap - 1) ^ r) x)
            rw [map_sub]
        change W.mkQ ((((u * v).toLinearMap - 1) ^ b) x) = 0
        rw [hpow, hb, LinearMap.zero_apply]
      -- Second: on `W`, `u * v` agrees with `v`, so `((u * v) - 1)^a w = (v - 1)^a w = 0`!
      have honW : ∀ r : ℕ, ∀ w ∈ W, (((u * v).toLinearMap - 1) ^ r) w = ((v.toLinearMap - 1) ^ r) w ∧
          (((u * v).toLinearMap - 1) ^ r) w ∈ W := by
        intro r; induction r with
        | zero => intro w hw; exact ⟨rfl, hw⟩
        | succ r ih =>
          intro w hw
          obtain ⟨heq, hW⟩ := ih w hw
          have hvW : v ((((u * v).toLinearMap - 1) ^ r) w) ∈ W := hW_v _ hW
          have hu_fix : u (v ((((u * v).toLinearMap - 1) ^ r) w)) = v ((((u * v).toLinearMap - 1) ^ r) w) :=
            hvW u hu
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          change u (v ((((u * v).toLinearMap - 1) ^ r) w)) - (((u * v).toLinearMap - 1) ^ r) w =
              v (((v.toLinearMap - 1) ^ r) w) - ((v.toLinearMap - 1) ^ r) w ∧
            u (v ((((u * v).toLinearMap - 1) ^ r) w)) - (((u * v).toLinearMap - 1) ^ r) w ∈ W
          rw [hu_fix]
          exact ⟨by rw [heq], W.sub_mem hvW hW⟩
      rw [(honW a _ hmemW).1, ha, LinearMap.zero_apply]

/-- For a normal subgroup `N ◁ G(k)` of unipotent points and any unipotent point `v ∈ G(k)`,
`u * v` is unipotent for all `u ∈ N`. -/
lemma isUnipotentPoint_mul_of_normal {N : Subgroup (WithConv (A →ₐ[k] k))} [N.Normal]
    (hN : ∀ u ∈ N, IsUnipotentPoint u) {v : WithConv (A →ₐ[k] k)} (hv : IsUnipotentPoint v)
    {u : WithConv (A →ₐ[k] k)} (hu : u ∈ N) : IsUnipotentPoint (u * v) := by
  rw [isUnipotentPoint_iff_forall_subcomodule]
  intro W _
  rw [map_mul]
  let NW : Subgroup (W.toSubmodule ≃ₗ[k] W.toSubmodule) := N.map W.toComodule.toAutHom
  have hNW_unip : ∀ f ∈ NW, IsUnipotentElem f := by
    rintro _ ⟨n, hn, rfl⟩
    exact (isUnipotentPoint_iff_forall_subcomodule n).mp (hN n hn) W
  have hv_norm : ∀ f ∈ NW, W.toComodule.toAutHom v * f * (W.toComodule.toAutHom v)⁻¹ ∈ NW := by
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨v * n * v⁻¹, (‹N.Normal›).conj_mem n hn v, ?_⟩
    simp [map_mul, map_inv]
  have hv_norm' : ∀ f ∈ NW, (W.toComodule.toAutHom v)⁻¹ * f * W.toComodule.toAutHom v ∈ NW := by
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨v⁻¹ * n * v, by
      have := (‹N.Normal›).conj_mem n hn v⁻¹
      simpa using this, ?_⟩
    simp [map_mul, map_inv]
  exact isUnipotentElem_mul_of_normal_unipotent NW hNW_unip hv_norm hv_norm'
    ((isUnipotentPoint_iff_forall_subcomodule v).mp hv W)
    (W.toComodule.toAutHom u) ⟨u, hu, rfl⟩

/-- The join of any family of normal subgroups of `G(k)` consisting of unipotent points consists
entirely of unipotent points! -/
lemma isUnipotentPoint_of_mem_iSup_normal {Idx : Type*}
    (N : Idx → Subgroup (WithConv (A →ₐ[k] k))) [∀ i, (N i).Normal]
    (hN : ∀ i, ∀ u ∈ N i, IsUnipotentPoint u) :
    ∀ g ∈ ⨆ i, N i, IsUnipotentPoint g := by
  -- First prove for finite joins `⨆ i ∈ s, N i` by induction on `s : Finset Idx`!
  have hfin : ∀ s : Finset Idx, (⨆ i ∈ s, N i).Normal ∧ ∀ g ∈ ⨆ i ∈ s, N i, IsUnipotentPoint g := by
    classical
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, iSup_false, iSup_bot]
      exact ⟨inferInstance, fun g hg => by rw [Subgroup.mem_bot.mp hg]; exact isUnipotentPoint_one⟩
    | insert a t ha ih =>
      rw [Finset.iSup_insert]
      let K : Subgroup (WithConv (A →ₐ[k] k)) := ⨆ i ∈ t, N i
      have hK_norm : K.Normal := ih.1
      have hmem_mul : ∀ g ∈ N a ⊔ K, ∃ u ∈ N a, ∃ v ∈ K, u * v = g := by
        intro g hg
        rw [Subgroup.sup_eq_closure] at hg
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
        · rintro x (hx | hx)
          · exact ⟨x, hx, 1, K.one_mem, mul_one x⟩
          · exact ⟨1, (N a).one_mem, x, hx, one_mul x⟩
        · exact ⟨1, (N a).one_mem, 1, K.one_mem, mul_one 1⟩
        · rintro _ _ _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
          refine ⟨u₁ * (v₁ * u₂ * v₁⁻¹),
            (N a).mul_mem hu₁ ((‹∀ i, (N i).Normal› a).conj_mem u₂ hu₂ v₁),
            v₁ * v₂, K.mul_mem hv₁ hv₂, by group⟩
        · rintro _ _ ⟨u, hu, v, hv, rfl⟩
          refine ⟨v⁻¹ * u⁻¹ * v, by
            have := (‹∀ i, (N i).Normal› a).conj_mem u⁻¹ ((N a).inv_mem hu) v⁻¹
            simpa using this, v⁻¹, K.inv_mem hv, by group⟩
      have hsup_norm : (N a ⊔ K).Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨u, hu, v, hv, rfl⟩ := hmem_mul x hx
        have h1 : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
        rw [h1]
        exact Subgroup.mul_mem _
          ((le_sup_left : N a ≤ N a ⊔ K) ((‹∀ i, (N i).Normal› a).conj_mem u hu g))
          ((le_sup_right : K ≤ N a ⊔ K) (hK_norm.conj_mem v hv g))
      refine ⟨hsup_norm, fun g hg => ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := hmem_mul g hg
      exact isUnipotentPoint_mul_of_normal (hN a) (ih.2 v hv) hu
  -- Every `g ∈ ⨆ i, N i` lies in some finite sub-join `⨆ i ∈ s, N i`!
  intro g hg
  have hclosure : (⨆ i, N i) = Subgroup.closure (⋃ i, (N i : Set _)) := by
    rw [Subgroup.closure_iUnion]
    simp [Subgroup.closure_eq]
  rw [hclosure] at hg
  -- Induct on `Subgroup.closure` keeping track of a finite `s : Finset Idx`!
  suffices hex : ∃ s : Finset Idx, g ∈ ⨆ i ∈ s, N i by
    obtain ⟨s, hs⟩ := hex
    exact (hfin s).2 g hs
  classical
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    refine ⟨{i}, ?_⟩
    simp only [Finset.mem_singleton, iSup_iSup_eq_left]
    exact hi
  · exact ⟨∅, Subgroup.one_mem _⟩
  · rintro x y _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    refine ⟨s₁ ∪ s₂, Subgroup.mul_mem _ ?_ ?_⟩
    · exact (biSup_mono (f := fun i => N i) Finset.subset_union_left :
        (⨆ i ∈ s₁, N i) ≤ ⨆ i ∈ s₁ ∪ s₂, N i) hs₁
    · exact (biSup_mono (f := fun i => N i) Finset.subset_union_right :
        (⨆ i ∈ s₂, N i) ≤ ⨆ i ∈ s₁ ∪ s₂, N i) hs₂
  · rintro x _ ⟨s, hs⟩
    exact ⟨s, Subgroup.inv_mem _ hs⟩

/-- The type of Hopf ideals cutting out smooth connected normal unipotent closed subgroup schemes
of `Spec A`. -/
structure NormalUnipotentIdeals (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] where
  ideal : Ideal A
  [isHopfIdeal : ideal.IsHopfIdeal k]
  [isDomain : IsDomain (A ⧸ ideal)]
  [isNormal : (ClosedSubgroupScheme.ofHopfIdeal k A ideal).IsNormal]
  isUnipotent : IsUnipotent k (ClosedSubgroupScheme.ofHopfIdeal k A ideal).carrier

attribute [instance] NormalUnipotentIdeals.isHopfIdeal NormalUnipotentIdeals.isDomain
  NormalUnipotentIdeals.isNormal

/-- The subgroup of `G(k)` generated by all smooth connected normal unipotent closed subgroup
schemes of `Spec A`. -/
noncomputable def unipotentRadicalPoints (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] :
    Subgroup (WithConv (A →ₐ[k] k)) :=
  Subgroup.closure
    {g | ∃ h : NormalUnipotentIdeals k A,
      affinePointsEquiv g ∈
        (ClosedSubgroupScheme.ofHopfIdeal k A h.ideal).pointsSubgroup (baseSpec k)}

/-- The Hopf ideal cutting out the **unipotent radical** `R_u(G)` of a smooth affine algebraic
group `G = Spec A` over `k = k̄`. -/
noncomputable def unipotentRadicalIdeal (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A]
    [HopfAlgebra k A] : Ideal A :=
  vanishingIdeal k A (unipotentRadicalPoints k A)

instance isHopfIdeal_unipotentRadicalIdeal (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A]
    [HopfAlgebra k A] : (unipotentRadicalIdeal k A).IsHopfIdeal k :=
  isHopfIdeal_vanishingIdeal k A (unipotentRadicalPoints k A)

/-- The **unipotent radical** `R_u(G)` of a smooth affine algebraic group `G = Spec A` over
`k = k̄`: the unique largest smooth connected normal unipotent closed subgroup scheme of `G`. -/
noncomputable def unipotentRadical (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A]
    [HopfAlgebra k A] : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A (unipotentRadicalIdeal k A)

/-- **Existence and universal property of the unipotent radical `R_u(G)`**: for any smooth
(reduced) finite-type affine group scheme `G = Spec A` over `k = k̄`, `R_u(G)` is smooth,
connected (`IsDomain`), normal, unipotent, and contains every smooth connected normal unipotent
closed subgroup scheme of `G`! -/
theorem unipotentRadical_spec [Algebra.FiniteType k A] [_root_.IsReduced A] :
    IsDomain (A ⧸ unipotentRadicalIdeal k A) ∧
    (unipotentRadical k A).IsNormal ∧
    IsUnipotent k (unipotentRadical k A).carrier ∧
    (∀ (I : Ideal A) [I.IsHopfIdeal k], IsDomain (A ⧸ I) →
      (ClosedSubgroupScheme.ofHopfIdeal k A I).IsNormal →
      IsUnipotent k (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier →
      ClosedSubgroupScheme.ofHopfIdeal k A I ≤ unipotentRadical k A) := by
  let Idx := NormalUnipotentIdeals k A
  let I : Idx → Ideal A := fun h => h.ideal
  have : ∀ h : Idx, (I h).IsHopfIdeal k := fun h => h.isHopfIdeal
  have : ∀ h : Idx, IsDomain (A ⧸ I h) := fun h => h.isDomain
  have hgen := subgroup_generated_by_connected_subgroups (k := k) (A := A) I
  have hdom : IsDomain (A ⧸ unipotentRadicalIdeal k A) := hgen.1
  have hpts_eq : ∀ g : WithConv (A →ₐ[k] k),
      affinePointsEquiv g ∈ (unipotentRadical k A).pointsSubgroup (baseSpec k) →
      g ∈ unipotentRadicalPoints k A := hgen.2.1
  -- Normality of `unipotentRadicalPoints k A`: join of normal subgroups!
  let N : Idx → Subgroup (WithConv (A →ₐ[k] k)) := fun h =>
    ((ClosedSubgroupScheme.ofHopfIdeal k A (I h)).pointsSubgroup (baseSpec k)).comap
      (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom
  have hN_norm : ∀ h : Idx, (N h).Normal := fun h => by
    have : ((ClosedSubgroupScheme.ofHopfIdeal k A (I h)).pointsSubgroup (baseSpec k)).Normal :=
      h.isNormal.normal_points (baseSpec k)
    infer_instance
  have hpts_iSup : unipotentRadicalPoints k A = ⨆ h : Idx, N h := by
    rw [Subgroup.iSup_eq_closure]
    apply congrArg Subgroup.closure; ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, N]
    rfl
  have hpts_normal : (unipotentRadicalPoints k A).Normal := by
    rw [hpts_iSup]
    -- A join of normal subgroups is normal!
    refine ⟨fun x hx y => ?_⟩
    rw [Subgroup.iSup_eq_closure] at hx ⊢
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · intro z hz
      obtain ⟨h, hzN⟩ := Set.mem_iUnion.mp hz
      exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨h, (hN_norm h).conj_mem z hzN y⟩)
    · simp
    · intro z₁ z₂ _ _ h₁ h₂
      have heq : y * (z₁ * z₂) * y⁻¹ = (y * z₁ * y⁻¹) * (y * z₂ * y⁻¹) := by group
      rw [heq]; exact Subgroup.mul_mem _ h₁ h₂
    · intro z _ hz
      have heq : y * z⁻¹ * y⁻¹ = (y * z * y⁻¹)⁻¹ := by group
      rw [heq]; exact Subgroup.inv_mem _ hz
  -- Every `N h` consists of unipotent points!
  have hN_unip : ∀ h : Idx, ∀ u ∈ N h, IsUnipotentPoint u := by
    intro h u hu
    have hu_kill : ∀ a ∈ I h, u.ofConv a = 0 := by
      intro a ha
      have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff (I h) _).mp hu a ha
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv u)).ofConv) a = 0 at h1
      rwa [MulEquiv.symm_apply_apply] at h1
    let uQ : WithConv ((A ⧸ I h) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ (I h) u.ofConv hu_kill)
    have huQ_unip : IsUnipotentPoint uQ :=
      isUnipotent_iff_forall_isUnipotentPoint.mp h.isUnipotent uQ
    have hmap2 : jordanUnipotent (WithConv.toConv (uQ.ofConv.comp (Ideal.Quotient.mkₐ k (I h)))) =
        WithConv.toConv ((jordanUnipotent uQ).ofConv.comp (Ideal.Quotient.mkₐ k (I h))) :=
      (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) (I h)) uQ).2
    have hu_eq : u = WithConv.toConv (uQ.ofConv.comp (Ideal.Quotient.mkₐ k (I h))) := by
      apply WithConv.ofConv_injective; ext a; rfl
    rw [hu_eq, IsUnipotentPoint, hmap2, ← huQ_unip]
  have hall_unip : ∀ g ∈ unipotentRadicalPoints k A, IsUnipotentPoint g := by
    rw [hpts_iSup]
    exact isUnipotentPoint_of_mem_iSup_normal N hN_unip
  -- `R_u(G)` is scheme-theoretically normal (by `isNormal_ofHopfIdeal_iff_kPoints`!)
  have hRu_normal : (unipotentRadical k A).IsNormal := by
    dsimp only [unipotentRadical]
    rw [ClosedSubgroupScheme.isNormal_ofHopfIdeal_iff_kPoints (k := k) (A := A) (unipotentRadicalIdeal k A)]
    refine ⟨fun h hh g => ?_⟩
    let gA := affinePointsEquiv.symm g
    let hA := affinePointsEquiv.symm h
    have hh_mem : hA ∈ unipotentRadicalPoints k A := by
      apply hpts_eq hA
      rwa [MulEquiv.apply_symm_apply]
    have hconj_mem : gA * hA * gA⁻¹ ∈ unipotentRadicalPoints k A :=
      hpts_normal.conj_mem hA hh_mem gA
    have hpts_sub : ∀ x ∈ unipotentRadicalPoints k A,
        affinePointsEquiv x ∈ (unipotentRadical k A).pointsSubgroup (baseSpec k) := by
      intro x hx
      dsimp only [unipotentRadical]
      rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
      intro a ha
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv x)).ofConv) a = 0
      rw [MulEquiv.symm_apply_apply]
      exact ha x hx
    have hres := hpts_sub _ hconj_mem
    have heq : affinePointsEquiv (gA * hA * gA⁻¹) = g * h * g⁻¹ := by
      simp [gA, hA, map_mul, map_inv]
    rwa [heq] at hres
  -- `R_u(G)` is unipotent (by `isUnipotent_iff_forall_isUnipotentPoint`!)
  have hRu_unip : IsUnipotent k (unipotentRadical k A).carrier := by
    change IsUnipotent k ((Spec ↧(A ⧸ unipotentRadicalIdeal k A)).asOver (Spec ↧k))
    rw [isUnipotent_iff_forall_isUnipotentPoint]
    intro y
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k _))
    have hg_mem : g ∈ unipotentRadicalPoints k A := by
      apply hpts_eq g
      dsimp only [unipotentRadical]
      rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
      intro a ha
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) a = 0
      rw [MulEquiv.symm_apply_apply]
      change y.ofConv (Ideal.Quotient.mk _ a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hg_unip : IsUnipotentPoint g := hall_unip g hg_mem
    have hmap2 : jordanUnipotent (WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k (unipotentRadicalIdeal k A)))) =
        WithConv.toConv ((jordanUnipotent y).ofConv.comp (Ideal.Quotient.mkₐ k (unipotentRadicalIdeal k A))) :=
      (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) (unipotentRadicalIdeal k A)) y).2
    have hEq : WithConv.toConv ((jordanUnipotent y).ofConv.comp (Ideal.Quotient.mkₐ k _)) = g := by
      rw [← hmap2]; exact hg_unip.symm
    apply WithConv.ofConv_injective; ext z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (AlgHom.congr_fun (congrArg WithConv.ofConv hEq) a).symm
  refine ⟨hdom, hRu_normal, hRu_unip, fun J _ hJdom hJnorm hJunip => ?_⟩
  exact hgen.2.2 ⟨J, hJunip⟩

/-- A `k`-point `g ∈ G(k)` is unipotent iff `R_g - id` is locally nilpotent on `A`. -/
theorem isUnipotentPoint_iff_forall_nilpotent {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] (g : WithConv (A →ₐ[k] k)) :
    IsUnipotentPoint g ↔
      ∀ a : A, ∃ n : ℕ, (((rightTransAlgHom g).toLinearMap - (1 : Module.End k A)) ^ n) a = 0 := by
  have hpow : ∀ (W : (regularComodule k A).Subcomodule) (m : ℕ) (w : W.toSubmodule),
      ((((W.toComodule.toAutHom g).toLinearMap - (1 : Module.End k W.toSubmodule)) ^ m) w : A) =
        (((rightTransAlgHom g).toLinearMap - (1 : Module.End k A)) ^ m) w.1 := by
    intro W m
    induction m with
    | zero => intro w; rfl
    | succ m ih =>
      intro w
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self,
        Submodule.coe_sub, LinearEquiv.coe_coe, regularSubcomodule_toAutHom_apply, ih w]
      rfl
  constructor
  · intro hg a
    obtain ⟨W, hW_fin, ha⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
    have hunip : IsUnipotentElem (W.toComodule.toAutHom g) :=
      (isUnipotentPoint_iff_forall_subcomodule g).mp hg W
    obtain ⟨n, hn⟩ := hunip
    refine ⟨n, ?_⟩
    have h1 := hpow W n ⟨a, ha⟩
    rw [hn, LinearMap.zero_apply] at h1
    exact h1.symm
  · intro hnil
    rw [isUnipotentPoint_iff_forall_subcomodule]
    intro W _
    let b := Module.finBasis k W.toSubmodule
    choose n hn using fun i => hnil (b i).1
    let N : ℕ := Finset.univ.sup n
    refine ⟨N, ?_⟩
    apply b.ext
    intro i
    rw [LinearMap.zero_apply]
    apply Subtype.ext
    rw [hpow W N (b i), ZeroMemClass.coe_zero]
    have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp, hn i, map_zero]

section ReductiveCharacterization

private lemma isMonHom_iso_inv {S : Scheme.{u}} {G₁ G₂ : Over S} [GrpObj G₁] [GrpObj G₂]
    (e : G₁ ≅ G₂) [IsMonHom e.hom] : IsMonHom e.inv where
  one_hom := by
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id, IsMonHom.one_hom]
  mul_hom := by
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id,
      Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      e.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

private noncomputable def baseChangePairIso {S S' : Scheme.{u}} (f : S' ⟶ S) (g : S ⟶ S')
    (hgf : g ≫ f = 𝟙 S) (hfg : f ≫ g = 𝟙 S') (G : Over S) :
    baseChange g (baseChange f G) ≅ G where
  hom := Over.homMk (pullback.fst (pullback.snd G.hom f) g ≫ pullback.fst G.hom f)
    (by
      dsimp [baseChange]
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc, hgf, Category.comp_id])
  inv := Over.homMk
    (pullback.lift (pullback.lift (𝟙 G.left) (G.hom ≫ g) (by simp [Category.assoc, hgf]))
      G.hom (by simp))
    (by simp [baseChange])
  hom_inv_id := by
    ext1
    simp only [Over.comp_left, Over.homMk_left, Over.id_left]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · simp
      · simp only [Category.assoc, pullback.lift_snd]
        dsimp only [baseChange]
        rw [pullback.condition_assoc, hfg, Category.comp_id]
        rfl
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
      dsimp only [baseChange]
      rw [pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
        hgf, Category.comp_id]
      rfl
  inv_hom_id := by
    ext1
    simp [baseChange]

private lemma isMonHom_baseChangePairIso {S S' : Scheme.{u}} (f : S' ⟶ S) (g : S ⟶ S')
    (hgf : g ≫ f = 𝟙 S) (hfg : f ≫ g = 𝟙 S') (G : Over S) [GrpObj G] :
    IsMonHom (baseChangePairIso f g hgf hfg G).hom := by
  let X := baseChange g (baseChange f G)
  let φ : X ⟶ G := (baseChangePairIso f g hgf hfg G).hom
  let ψ : ∀ T : Over S, Points X T →* Points G T := fun T =>
    let T' : Over S' := (Over.map g).obj T
    let eT : (Over.map f).obj T' ≅ T :=
      Over.isoMk (Iso.refl T.left) (by simp [T', Category.assoc, hgf])
    (mapPoints G eT.inv).comp
      ((baseChangePointsEquiv f G T').toMonoidHom.comp
        (baseChangePointsEquiv g (baseChange f G) T).toMonoidHom)
  have hψ : ∀ (T : Over S) (p : Points X T), ψ T p = p ≫ φ := by
    intro T p
    ext1
    simp [ψ, φ, baseChangePairIso, mapPoints, baseChangePointsEquiv, baseChangeFst]
  refine ⟨?_, ?_⟩
  · have h1 := map_one (ψ (𝟙_ (Over S)))
    rw [hψ] at h1
    have honeX : (1 : Points X (𝟙_ (Over S))) = η[X] := by
      change toUnit (𝟙_ (Over S)) ≫ η[X] = η[X]
      rw [show toUnit (𝟙_ (Over S)) = 𝟙 (𝟙_ (Over S)) from Subsingleton.elim _ _, Category.id_comp]
    have honeG : (1 : Points G (𝟙_ (Over S))) = η[G] := by
      change toUnit (𝟙_ (Over S)) ≫ η[G] = η[G]
      rw [show toUnit (𝟙_ (Over S)) = 𝟙 (𝟙_ (Over S)) from Subsingleton.elim _ _, Category.id_comp]
    rw [honeX, honeG] at h1
    exact h1
  · have hm := map_mul (ψ (X ⊗ X)) (fst X X) (snd X X)
    rw [hψ, hψ, hψ] at hm
    have hmulX : ((fst X X : Points X (X ⊗ X)) * (snd X X : Points X (X ⊗ X))) = μ[X] := by
      change lift (fst X X) (snd X X) ≫ μ[X] = μ[X]
      rw [lift_fst_snd, Category.id_comp]
    have hmulG : ((fst X X ≫ φ : Points G (X ⊗ X)) * (snd X X ≫ φ : Points G (X ⊗ X))) =
        (φ ⊗ₘ φ) ≫ μ[G] := by
      change lift (fst X X ≫ φ) (snd X X ≫ φ) ≫ μ[G] = (φ ⊗ₘ φ) ≫ μ[G]
      have hlift : lift (fst X X ≫ φ) (snd X X ≫ φ) = φ ⊗ₘ φ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hlift]
    rw [hmulX, hmulG] at hm
    exact hm

/-- Over an algebraically closed field `k`, a smooth affine group scheme `G = Spec A` is
reductive iff it has no nontrivial smooth connected normal unipotent closed subgroup scheme over
`k`, equivalently iff `unipotentRadicalIdeal k A = RingHom.ker (Bialgebra.counitAlgHom k A)`,
equivalently iff `unipotentRadicalPoints k A = ⊥`. -/
theorem isReductive_iff_unipotentRadical_trivial [Algebra.FiniteType k A] [_root_.IsReduced A] :
    IsReductive k ((Spec ↧A).asOver (Spec ↧k)) ↔
      unipotentRadicalIdeal k A = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
  let L := AlgebraicClosure k
  have hbij : Function.Bijective (algebraMap k L) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let eKL : k ≃+* L := RingEquiv.ofBijective (algebraMap k L) hbij
  let f : Spec ↧L ⟶ Spec ↧k := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let g : Spec ↧k ⟶ Spec ↧L := Spec.map (CommRingCat.ofHom eKL.symm.toRingHom)
  have hfg : f ≫ g = 𝟙 (Spec ↧L) := by
    rw [← Spec.map_comp]
    have h1 : CommRingCat.ofHom eKL.symm.toRingHom ≫ CommRingCat.ofHom (algebraMap k L) = 𝟙 _ := by
      ext x; exact eKL.apply_symm_apply x
    rw [h1, Spec.map_id]
  have hgf : g ≫ f = 𝟙 (Spec ↧k) := by
    rw [← Spec.map_comp]
    have h1 : CommRingCat.ofHom (algebraMap k L) ≫ CommRingCat.ofHom eKL.symm.toRingHom = 𝟙 _ := by
      ext x; exact eKL.symm_apply_apply x
    rw [h1, Spec.map_id]
  have : IsIso f := ⟨⟨g, hfg, hgf⟩⟩
  have : IsIso g := ⟨⟨f, hgf, hfg⟩⟩
  have hiso_iff : ∀ (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)],
      IsIso (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier.hom ↔
      I = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
    intro I _ _
    constructor
    · intro hiso
      have heq_hom : (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier.hom =
          Scheme.Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ I))).op := rfl
      rw [heq_hom] at hiso
      have : IsIso (Scheme.Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ I))).op) := hiso
      have hring_iso_op : IsIso (CommRingCat.ofHom (algebraMap k (A ⧸ I))).op :=
        isIso_of_fully_faithful Scheme.Spec _
      have hring_iso : IsIso (CommRingCat.ofHom (algebraMap k (A ⧸ I))) :=
        isIso_of_op _
      have hsurj : Function.Surjective (algebraMap k (A ⧸ I)) :=
        (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (algebraMap k (A ⧸ I)))).2
      apply le_antisymm
      · intro a ha
        change Coalgebra.counit (R := k) a = 0
        have h1 := LinearMap.congr_fun (Bialgebra.Quotient.mkBialgHom (R := k) I).counit_comp a
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) = Coalgebra.counit (R := k) a at h1
        rw [← h1, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      · intro a ha
        obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk I a)
        have h0 : c = 0 := by
          have h1 := congrArg (Bialgebra.counitAlgHom k (A ⧸ I)) hc
          rw [AlgHom.commutes] at h1
          have h2 : Bialgebra.counitAlgHom k (A ⧸ I) (Ideal.Quotient.mk I a) =
              Bialgebra.counitAlgHom k A a :=
            LinearMap.congr_fun (Bialgebra.Quotient.mkBialgHom (R := k) I).counit_comp a
          rw [h2, show Bialgebra.counitAlgHom k A a = 0 from ha] at h1
          simpa using h1
        rw [h0, map_zero] at hc
        exact Ideal.Quotient.eq_zero_iff_mem.mp hc.symm
    · intro hI
      have hbijA : Function.Bijective (algebraMap k (A ⧸ I)) := by
        refine ⟨RingHom.injective _, fun z => ?_⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        refine ⟨Bialgebra.counitAlgHom k A a, ?_⟩
        apply Ideal.Quotient.eq.mpr
        rw [hI]
        change Bialgebra.counitAlgHom k A (algebraMap k A (Bialgebra.counitAlgHom k A a) - a) = 0
        simp
      have hring_iso : IsIso (CommRingCat.ofHom (algebraMap k (A ⧸ I))) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr hbijA
      change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ I))))
      infer_instance
  have htransfer_iso : ∀ {K : Type u} [Field K] (G₁ G₂ : Over (Spec ↧K)) [GrpObj G₁] [GrpObj G₂],
      (∃ e : G₁ ≅ G₂, IsMonHom e.hom) → (IsUnipotent K G₁ ↔ IsUnipotent K G₂) := by
    rintro K _ G₁ G₂ _ _ ⟨e, he⟩
    have : IsMonHom e.inv := isMonHom_iso_inv e
    have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
    have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
    exact ⟨fun ⟨m, φ, _, _⟩ => ⟨m, e.inv ≫ φ, inferInstance, by rw [Over.comp_left]; infer_instance⟩,
           fun ⟨m, φ, _, _⟩ => ⟨m, e.hom ≫ φ, inferInstance, by rw [Over.comp_left]; infer_instance⟩⟩
  have hunip_baseChange : ∀ (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)],
      IsUnipotent k (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier ↔
      IsUnipotent L ((ClosedSubgroupScheme.ofHopfIdeal k A I).baseChange f).carrier := by
    intro I hIh hIdom
    let B := A ⧸ I
    let liftB : L ⊗[k] B →ₐ[k] B :=
      Algebra.TensorProduct.lift
        ({ toRingHom := (Algebra.ofId k B).toRingHom.comp eKL.symm.toRingHom
           commutes' := fun c => by
             change algebraMap k B (eKL.symm (eKL c)) = algebraMap k B c
             rw [eKL.symm_apply_apply] } : L →ₐ[k] B)
        (AlgHom.id k B) (fun _ _ => Commute.all _ _)
    let eB : (L ⊗[k] B) ≃+* B :=
      RingEquiv.ofBijective liftB.toRingHom (by
        have hleft : Function.LeftInverse (fun z : B => (1 : L) ⊗ₜ[k] z) liftB := by
          intro z; induction z using TensorProduct.inductionOn with
          | tmul l b =>
            obtain ⟨c, rfl⟩ := hbij.2 l
            simp only [liftB, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.coe_mk,
              RingHom.coe_comp, Function.comp_apply]
            change (1 : L) ⊗ₜ[k] (algebraMap k B (eKL.symm (eKL c)) * b) =
              (algebraMap k L c) ⊗ₜ[k] b
            rw [eKL.symm_apply_apply, ← Algebra.smul_def, ← TensorProduct.smul_tmul,
              Algebra.smul_def, mul_one]
          | add u v hu hv =>
            dsimp only at hu hv ⊢
            rw [map_add, TensorProduct.tmul_add, hu, hv]
        have hright : Function.RightInverse (fun z : B => (1 : L) ⊗ₜ[k] z) liftB := by
          intro b; simp [liftB, Algebra.TensorProduct.lift_tmul]
        exact ⟨hleft.injective, hright.surjective⟩)
    have heB_tmul : ∀ (l : L) (b : B), eB (l ⊗ₜ[k] b) = algebraMap k B (eKL.symm l) * b :=
      fun l b => by simp [eB, liftB, Algebra.TensorProduct.lift_tmul]
    have : _root_.IsReduced (L ⊗[k] B) := by
      refine ⟨fun x hx => eB.injective ?_⟩
      rw [map_zero]
      exact IsNilpotent.eq_zero (hx.map eB.toRingHom)
    have : Algebra.FiniteType L (L ⊗[k] B) := inferInstance
    change IsUnipotent k ((Spec ↧B).asOver (Spec ↧k)) ↔
      IsUnipotent L (extendScalars k L ((Spec ↧B).asOver (Spec ↧k)))
    rw [htransfer_iso (extendScalars k L ((Spec ↧B).asOver (Spec ↧k)))
        ((Spec ↧(L ⊗[k] B)).asOver (Spec ↧L))
        ⟨affineBaseChangeIso k L B, instIsMonHomAffineBaseChangeIso k L B⟩]
    rw [isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := B),
        isUnipotent_iff_forall_isUnipotentPoint (k := L) (A := L ⊗[k] B)]
    let toL : WithConv (B →ₐ[k] k) → WithConv ((L ⊗[k] B) →ₐ[L] L) := fun g =>
      WithConv.toConv
        { toRingHom := eKL.toRingHom.comp (g.ofConv.toRingHom.comp eB.toRingHom)
          commutes' := fun l => by
            change eKL (g.ofConv (eB (l ⊗ₜ[k] 1))) = l
            rw [heB_tmul, mul_one, AlgHom.commutes]
            exact eKL.apply_symm_apply l }
    let ofL : WithConv ((L ⊗[k] B) →ₐ[L] L) → WithConv (B →ₐ[k] k) := fun gL =>
      WithConv.toConv
        { toRingHom := eKL.symm.toRingHom.comp (gL.ofConv.toRingHom.comp eB.symm.toRingHom)
          commutes' := fun c => by
            have hsymm : eB.symm (algebraMap k B c) = algebraMap L (L ⊗[k] B) (eKL c) := by
              apply eB.injective
              rw [eB.apply_symm_apply]
              change algebraMap k B c = eB ((eKL c) ⊗ₜ[k] 1)
              rw [heB_tmul, mul_one, eKL.symm_apply_apply]
            change eKL.symm (gL.ofConv (eB.symm (algebraMap k B c))) = c
            rw [hsymm, AlgHom.commutes]
            change eKL.symm (eKL c) = c
            exact eKL.symm_apply_apply c }
    have htoL_ofL : ∀ gL, toL (ofL gL) = gL := by
      intro gL; apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      change eKL (eKL.symm (gL.ofConv (eB.symm (eB z)))) = gL.ofConv z
      rw [eB.symm_apply_apply, eKL.apply_symm_apply]
    have hconj : ∀ (g : WithConv (B →ₐ[k] k)) (z : L ⊗[k] B),
        eB (rightTransAlgHom (toL g) z) = rightTransAlgHom g (eB z) := by
      intro g z
      induction z using TensorProduct.inductionOn with
      | tmul l b =>
        have hlt : l ⊗ₜ[k] b = algebraMap L (L ⊗[k] B) l * ((1 : L) ⊗ₜ[k] b) := by
          change l ⊗ₜ[k] b = (l ⊗ₜ[k] (1 : B)) * ((1 : L) ⊗ₜ[k] b)
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hlt, map_mul, AlgHom.commutes, map_mul]
        have h1 : eB (algebraMap L (L ⊗[k] B) l) = algebraMap k B (eKL.symm l) := by
          change eB (l ⊗ₜ[k] 1) = _; rw [heB_tmul, mul_one]
        have h1b : eB ((1 : L) ⊗ₜ[k] b) = b := by
          rw [heB_tmul, map_one, map_one, one_mul]
        rw [map_mul, h1, h1b, map_mul, AlgHom.commutes]
        congr 1
        have hcomul : Bialgebra.comulAlgHom L (L ⊗[k] B) ((1 : L) ⊗ₜ[k] b) =
            Algebra.TensorProduct.mapRingHom (algebraMap k L)
              (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := B)).toRingHom
              (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := B)).toRingHom
              (by ext r; simp [← IsScalarTower.algebraMap_apply])
              (by ext r; simp [← IsScalarTower.algebraMap_apply])
              (Bialgebra.comulAlgHom k B b) := by
          have := RingHom.congr_fun (Bialgebra.comul_includeRight (R := k) (A := L) (B := B)) b
          simpa using this
        change eB ((Algebra.TensorProduct.lift (AlgHom.id L (L ⊗[k] B))
          ((Algebra.ofId L (L ⊗[k] B)).comp (toL g).ofConv) (fun _ _ => Commute.all _ _))
            (Bialgebra.comulAlgHom L (L ⊗[k] B) ((1 : L) ⊗ₜ[k] b))) =
          (Algebra.TensorProduct.lift (AlgHom.id k B)
            ((Algebra.ofId k B).comp g.ofConv) (fun _ _ => Commute.all _ _))
              (Bialgebra.comulAlgHom k B b)
        rw [hcomul]
        induction Bialgebra.comulAlgHom k B b using TensorProduct.inductionOn with
        | tmul b₁ b₂ =>
          simp only [Algebra.TensorProduct.mapRingHom_tmul, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
            Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.coe_comp,
            Function.comp_apply, Algebra.ofId_apply, map_mul]
          have h2 : eB ((1 : L) ⊗ₜ[k] b₁) = b₁ := by rw [heB_tmul, map_one, map_one, one_mul]
          have h3 : eB (algebraMap L (L ⊗[k] B) ((toL g).ofConv ((1 : L) ⊗ₜ[k] b₂))) =
              algebraMap k B (g.ofConv b₂) := by
            change eB (((toL g).ofConv ((1 : L) ⊗ₜ[k] b₂)) ⊗ₜ[k] 1) = _
            rw [heB_tmul, mul_one]
            change algebraMap k B (eKL.symm (eKL (g.ofConv (eB ((1 : L) ⊗ₜ[k] b₂))))) = _
            rw [eKL.symm_apply_apply, heB_tmul, map_one, map_one, one_mul]
          rw [h2, h3]
        | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    have hconj_pow : ∀ (g : WithConv (B →ₐ[k] k)) (n : ℕ) (z : L ⊗[k] B),
        eB ((((rightTransAlgHom (toL g)).toLinearMap - (1 : Module.End L (L ⊗[k] B))) ^ n) z) =
          (((rightTransAlgHom g).toLinearMap - (1 : Module.End k B)) ^ n) (eB z) := by
      intro g n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self,
          AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_sub, hconj, ih z]
    have hpt_iff : ∀ g : WithConv (B →ₐ[k] k),
        IsUnipotentPoint g ↔ IsUnipotentPoint (toL g) := by
      intro g
      rw [isUnipotentPoint_iff_forall_nilpotent, isUnipotentPoint_iff_forall_nilpotent]
      constructor
      · intro h z
        obtain ⟨n, hn⟩ := h (eB z)
        refine ⟨n, eB.injective ?_⟩
        rw [map_zero, hconj_pow, hn]
      · intro h b
        obtain ⟨n, hn⟩ := h (eB.symm b)
        refine ⟨n, ?_⟩
        have h1 := hconj_pow g n (eB.symm b)
        rw [hn, map_zero, eB.apply_symm_apply] at h1
        exact h1.symm
    constructor
    · intro h gL
      rw [← htoL_ofL gL]
      exact (hpt_iff (ofL gL)).mp (h (ofL gL))
    · intro h g
      exact (hpt_iff g).mpr (h (toL g))
  constructor
  · intro hRed
    have hRu := unipotentRadical_spec (k := k) (A := A)
    have : IsDomain (A ⧸ unipotentRadicalIdeal k A) := hRu.1
    have hIso_bc : IsIso ((unipotentRadical k A).baseChange f).carrier.hom := by
      apply hRed.unipotentRadical_trivial ((unipotentRadical k A).baseChange f)
      · have : (unipotentRadical k A).IsNormal := hRu.2.1
        infer_instance
      · have : Smooth (unipotentRadical k A).carrier.hom :=
          isSmooth_spec_of_isReduced_of_isAlgClosed (k := k) (A := A ⧸ unipotentRadicalIdeal k A)
        exact instSmoothBaseChange f (unipotentRadical k A).carrier
      · have : GeometricallyConnected (unipotentRadical k A).carrier.hom :=
          geometricallyConnected_spec_of_isAlgClosed (k := k) (A := A ⧸ unipotentRadicalIdeal k A)
        exact instGeometricallyConnectedBaseChange f (unipotentRadical k A).carrier
      · exact (hunip_baseChange (unipotentRadicalIdeal k A)).mp hRu.2.2.1
    have hIso : IsIso (unipotentRadical k A).carrier.hom := by
      have hcomm : pullback.fst (unipotentRadical k A).carrier.hom f ≫
          (unipotentRadical k A).carrier.hom =
          ((unipotentRadical k A).baseChange f).carrier.hom ≫ f :=
        pullback.condition
      have h1 : IsIso (pullback.fst (unipotentRadical k A).carrier.hom f ≫
          (unipotentRadical k A).carrier.hom) := by
        rw [hcomm]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIso_bc inferInstance
      exact IsIso.of_isIso_comp_left (pullback.fst (unipotentRadical k A).carrier.hom f) _
    exact (hiso_iff (unipotentRadicalIdeal k A)).mp hIso
  · intro hRu_ker
    have hSmoothG : Smooth ((Spec ↧A).asOver (Spec ↧k)).hom :=
      isSmooth_spec_of_isReduced_of_isAlgClosed (k := k) (A := A)
    refine ⟨inferInstanceAs (IsAffine (Spec ↧A)), hSmoothG, fun U hUnorm hUsmooth hUconn hUunip => ?_⟩
    let e_back := baseChangePairIso f g hgf hfg ((Spec ↧A).asOver (Spec ↧k))
    have : IsMonHom e_back.hom := isMonHom_baseChangePairIso f g hgf hfg ((Spec ↧A).asOver (Spec ↧k))
    have : IsMonHom e_back.inv := isMonHom_iso_inv e_back
    have : IsIso e_back.hom.left := (Over.forget _).map_isIso e_back.hom
    let H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
      { carrier := (U.baseChange g).carrier
        incl := (U.baseChange g).incl ≫ e_back.hom
        isMonHom := inferInstance
        isClosedImmersion := by rw [Over.comp_left]; infer_instance }
    have hH_norm : H.IsNormal := by
      have : (U.baseChange g).IsNormal := inferInstance
      refine ⟨fun T => ⟨fun x hx y => ?_⟩⟩
      obtain ⟨h, rfl⟩ := hx
      have hnorm_sub : ((U.baseChange g).pointsSubgroup T).Normal := inferInstance
      have hconj := hnorm_sub.conj_mem _ ⟨h, rfl⟩ (y ≫ e_back.inv)
      obtain ⟨h', hh'⟩ := hconj
      refine ⟨h', ?_⟩
      have hmap : ∀ a b : Points (baseChange g (geom k ((Spec ↧A).asOver (Spec ↧k)))) T,
          (a * b) ≫ e_back.hom = (a ≫ e_back.hom) * (b ≫ e_back.hom) :=
        fun a b => (homPoints e_back.hom T).map_mul a b
      have hinv : ∀ a : Points (baseChange g (geom k ((Spec ↧A).asOver (Spec ↧k)))) T,
          a⁻¹ ≫ e_back.hom = (a ≫ e_back.hom)⁻¹ :=
        fun a => (homPoints e_back.hom T).map_inv a
      have hcomp := congrArg (· ≫ e_back.hom) hh'
      rw [hmap, hmap, hinv] at hcomp
      have hy_back : (y ≫ e_back.inv) ≫ e_back.hom = y := by
        rw [Category.assoc, e_back.inv_hom_id, Category.comp_id]
      rw [hy_back] at hcomp
      exact hcomp
    obtain ⟨I, hIh, hHI, hIH⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv H
    let HI_sub := ClosedSubgroupScheme.ofHopfIdeal k A I
    let eHI : H.carrier ≅ HI_sub.carrier :=
      { hom := ClosedSubgroupScheme.factor hHI
        inv := ClosedSubgroupScheme.factor hIH
        hom_inv_id := by
          have : Mono H.incl.left := inferInstance
          ext1; apply (cancel_mono H.incl.left).mp
          simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
          have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl hIH)
          have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl hHI)
          rw [Over.comp_left] at h1 h2
          rw [h1, h2]
        inv_hom_id := by
          have : Mono HI_sub.incl.left := inferInstance
          ext1; apply (cancel_mono HI_sub.incl.left).mp
          simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
          have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl hHI)
          have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl hIH)
          rw [Over.comp_left] at h1 h2
          rw [h1, h2] }
    have : IsMonHom eHI.hom := inferInstance
    have : IsMonHom eHI.inv := inferInstance
    have : IsIso eHI.hom.left := Iso.isIso_hom ((Over.forget _).mapIso eHI)
    have : IsIso eHI.inv.left := Iso.isIso_inv ((Over.forget _).mapIso eHI)
    have hH_smooth : Smooth H.carrier.hom :=
      instSmoothBaseChange g U.carrier
    have hHI_smooth : Smooth HI_sub.carrier.hom := by
      have heq : HI_sub.carrier.hom = eHI.inv.left ≫ H.carrier.hom := by
        simp [Over.w]
      rw [heq]; infer_instance
    have : _root_.IsReduced (A ⧸ I) :=
      (isSmooth_spec_iff_isReduced_of_isAlgClosed (k := k) (A := A ⧸ I)).mp hHI_smooth
    have hH_gconn : GeometricallyConnected H.carrier.hom :=
      instGeometricallyConnectedBaseChange g U.carrier
    have hH_conn : ConnectedSpace H.carrier.left :=
      @GeometricallyConnected.connectedSpace_of_subsingleton _ _ H.carrier.hom hH_gconn _ _
    have hHI_conn : ConnectedSpace HI_sub.carrier.left := by
      have : ConnectedSpace ↑(Scheme.forgetToTop.obj ((Over.forget (Spec ↧k)).obj H.carrier)) := hH_conn
      let homeo := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso ((Over.forget _).mapIso eHI))
      exact homeo.surjective.connectedSpace homeo.continuous
    have hI_dom : IsDomain (A ⧸ I) :=
      (connectedSpace_spec_iff_isDomain k (A ⧸ I)).mp hHI_conn
    have hHI_norm : HI_sub.IsNormal := by
      refine ⟨fun T => ?_⟩
      have hsub_eq : HI_sub.pointsSubgroup T = H.pointsSubgroup T := by
        ext p
        constructor
        · rintro ⟨q, rfl⟩
          refine ⟨q ≫ eHI.inv, ?_⟩
          change (q ≫ eHI.inv) ≫ H.incl = q ≫ HI_sub.incl
          rw [Category.assoc, ClosedSubgroupScheme.factor_comp_incl hIH]
        · rintro ⟨q, rfl⟩
          refine ⟨q ≫ eHI.hom, ?_⟩
          change (q ≫ eHI.hom) ≫ HI_sub.incl = q ≫ H.incl
          rw [Category.assoc, ClosedSubgroupScheme.factor_comp_incl hHI]
      rw [hsub_eq]
      exact hH_norm.normal_points T
    have hHI_unip : IsUnipotent k HI_sub.carrier := by
      rw [hunip_baseChange I]
      let e_bc1 : (HI_sub.baseChange f).carrier ≅ (H.baseChange f).carrier :=
        (Over.pullback f).mapIso eHI.symm
      have : IsMonHom e_bc1.hom := instIsMonHomBaseChangeHom f eHI.inv
      let e_bc2 : (H.baseChange f).carrier ≅ U.carrier :=
        baseChangePairIso g f hfg hgf U.carrier
      have : IsMonHom e_bc2.hom := isMonHom_baseChangePairIso g f hfg hgf U.carrier
      have hcomp_mon : IsMonHom (e_bc1 ≪≫ e_bc2).hom := by
        change IsMonHom (e_bc1.hom ≫ e_bc2.hom)
        infer_instance
      exact (htransfer_iso (HI_sub.baseChange f).carrier U.carrier
        ⟨e_bc1 ≪≫ e_bc2, hcomp_mon⟩).mpr hUunip
    have hle_sub : ClosedSubgroupScheme.ofHopfIdeal k A I ≤ unipotentRadical k A :=
      (unipotentRadical_spec (k := k) (A := A)).2.2.2 I hI_dom hHI_norm hHI_unip
    have hle_Ru : unipotentRadicalIdeal k A ≤ I :=
      (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff (R := k) (A := A) I
        (unipotentRadicalIdeal k A)).mp hle_sub
    rw [hRu_ker] at hle_Ru
    have hle_ker : I ≤ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
      intro a ha
      change Coalgebra.counit (R := k) a = 0
      have h1 := LinearMap.congr_fun (Bialgebra.Quotient.mkBialgHom (R := k) I).counit_comp a
      change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) = Coalgebra.counit (R := k) a at h1
      rw [← h1, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hI_eq : I = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom :=
      le_antisymm hle_ker hle_Ru
    have hHI_iso : IsIso HI_sub.carrier.hom := (hiso_iff I).mpr hI_eq
    have hH_iso : IsIso H.carrier.hom := by
      have heq : H.carrier.hom = eHI.hom.left ≫ HI_sub.carrier.hom := by simp [Over.w]
      rw [heq]; infer_instance
    have hcomm : pullback.fst U.carrier.hom g ≫ U.carrier.hom =
        H.carrier.hom ≫ g := pullback.condition
    have h1 : IsIso (pullback.fst U.carrier.hom g ≫ U.carrier.hom) := by
      rw [hcomm]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hH_iso inferInstance
    exact IsIso.of_isIso_comp_left (pullback.fst U.carrier.hom g) _

end ReductiveCharacterization

end UnipotentRadical

end GroupScheme

end AlgebraicGeometry
