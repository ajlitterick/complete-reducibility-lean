import ReductiveReps.Weights.Equivariant
import ReductiveReps.Projection
import ReductiveReps.ScalarExtension

/-!
# A module of dimension four and its tensor square

Let `P` be a simple self-dual module of dimension `4` with four different weights, and let `B` be a simple module of dimension `5` with a nondegenerate form,
whose highest weight is that of the antisymmetric tensors in `P ⊗ P`. Then there is a nonzero homomorphism `P ⊗ B → P` (`exists_hom_of_antisymm`).
If `5 = 0` in `k`, it follows that `P ⊗ B` is not semisimple (`not_isSemisimple_tprod_of_antisymm`), since `P` is not a direct summand of `P ⊗ B`.

For `Sp_4` in characteristic `5` this applies to the natural module `P` and the natural module `B` of `SO_5`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals

namespace AlgebraicGeometry
namespace GroupScheme

section General

variable {k G P Q : Type*} [Field k] [Group G] [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q] {ρ : Representation k G P} {τ : Representation k G Q}

/-- A nonzero homomorphism from a semisimple module onto a simple module has a section. -/
theorem exists_section (hρ : NoSub ρ) (hτ : τ.IsSemisimpleRepresentation) (φ : Q →ₗ[k] P) (hφ : ∀ g v, φ (τ g v) = ρ g (φ v)) (h0 : φ ≠ 0) :
    ∃ i : P →ₗ[k] Q, (∀ g v, i (ρ g v) = τ g (i v)) ∧ φ ∘ₗ i = LinearMap.id := by
  have hs : LinearMap.range φ = ⊤ := (hρ _ (by rintro g _ ⟨x, rfl⟩; exact ⟨τ g x, hφ g x⟩)).resolve_left fun h => h0 (LinearMap.range_eq_bot.1 h)
  let K : Subrepresentation τ := ⟨LinearMap.ker φ, fun g v hv => by rw [LinearMap.mem_ker, hφ, LinearMap.mem_ker.1 hv, map_zero]⟩
  obtain ⟨N, hN⟩ := hτ.exists_isCompl K
  let ψ : N.toSubmodule →ₗ[k] P := φ ∘ₗ N.toSubmodule.subtype
  have hinf : ∀ v, φ v = 0 → v ∈ N.toSubmodule → v = 0 := fun v h1 h2 => by
    have h3 : v ∈ K ⊓ N := ⟨LinearMap.mem_ker.2 h1, h2⟩
    rw [hN.inf_eq_bot] at h3
    exact (Submodule.mem_bot k).1 h3
  have hψ : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_zero ψ).2 fun x hx => Subtype.ext (hinf _ hx x.2), fun p => ?_⟩
    obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.1 hs p
    have h3 : v ∈ K ⊔ N := by rw [hN.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h3
    exact ⟨⟨b, hb⟩, by rw [map_add, LinearMap.mem_ker.1 ha, zero_add]; rfl⟩
  let e := LinearEquiv.ofBijective ψ hψ
  refine ⟨N.toSubmodule.subtype ∘ₗ e.symm.toLinearMap, fun g v => ?_, LinearMap.ext fun v => e.apply_symm_apply v⟩
  obtain ⟨x, rfl⟩ := e.surjective v
  have h1 : ρ g (e x) = e ⟨τ g x, N.apply_mem_toSubmodule g x.2⟩ := (hφ g x).symm
  rw [h1]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.subtype_apply]

variable (ρ) in
/-- The antisymmetric tensors. -/
noncomputable def antisymm : Subrepresentation (ρ.tprod ρ) where
  toSubmodule := LinearMap.ker (LinearMap.id + (TensorProduct.comm k P P).toLinearMap)
  apply_mem_toSubmodule g v hv := by
    have h : ∀ v, TensorProduct.comm k P P (ρ.tprod ρ g v) = ρ.tprod ρ g (TensorProduct.comm k P P v) := fun v => by
      induction v using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [LinearMap.mem_ker] at hv ⊢
    change ρ.tprod ρ g v + TensorProduct.comm k P P (ρ.tprod ρ g v) = 0
    rw [h, ← map_add]
    exact (congrArg _ hv).trans (map_zero _)

theorem mem_antisymm {v : P ⊗[k] P} : v ∈ (antisymm ρ).toSubmodule ↔ v + TensorProduct.comm k P P v = 0 := Iff.rfl

theorem coord_antisymm {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι k P) {v : P ⊗[k] P} (hv : v ∈ (antisymm ρ).toSubmodule) (i j : ι) :
    (e.tensorProduct e).repr v (i, j) = -(e.tensorProduct e).repr v (j, i) := by
  have h : ∀ v, (e.tensorProduct e).repr (TensorProduct.comm k P P v) (i, j) = (e.tensorProduct e).repr v (j, i) := fun v => by
    induction v using TensorProduct.inductionOn with
    | tmul a b => rw [TensorProduct.comm_tmul, Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  have h1 := congrArg (fun x => (e.tensorProduct e).repr x (i, j)) (mem_antisymm.1 hv)
  simp only [map_add, Finsupp.add_apply, h, map_zero, Finsupp.zero_apply] at h1
  exact eq_neg_of_add_eq_zero_left h1

theorem finrank_antisymm_le (h2 : (2 : k) ≠ 0) (e : Module.Basis (Fin 4) k P) : Module.finrank k (antisymm ρ).toSubmodule ≤ 6 := by
  let s : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  let φ : (antisymm ρ).toSubmodule →ₗ[k] (Fin 6 → k) :=
    { toFun := fun v l => (e.tensorProduct e).repr v.1 (s l)
      map_add' := fun v w => by funext l; simp
      map_smul' := fun c v => by funext l; simp }
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun v hv => by
    have h1 : ∀ l, (e.tensorProduct e).repr v.1 (s l) = 0 := fun l => congrFun hv l
    have h3 := coord_antisymm e v.2
    have h4 : ∀ i, (e.tensorProduct e).repr v.1 (i, i) = 0 := fun i =>
      (mul_eq_zero.1 (by linear_combination h3 i i : (2 : k) * _ = 0)).resolve_left h2
    have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3; have a4 := h1 4; have a5 := h1 5
    refine Subtype.ext ((e.tensorProduct e).repr.injective (Finsupp.ext fun x => ?_))
    obtain ⟨i, j⟩ := x
    simp only [ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
    fin_cases i <;> fin_cases j <;> first | exact h4 _ | assumption | exact (h3 _ _).trans (neg_eq_zero.2 (by assumption))
  have h1 : Module.Finite k P := Module.Finite.of_basis e
  simpa using LinearMap.finrank_le_finrank_of_injective hφ

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
  {P B : Type*} [AddCommGroup P] [Module k P] [AddCommGroup B] [Module k B] [FiniteDimensional k P] [FiniteDimensional k B]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) P} {σ : Representation k (WithConv (A →ₐ[k] k)) B}

include hT in
/-- Vectors for different weights form a basis if there are enough of them. -/
theorem exists_weight_basis {n : ℕ} {ω : Fin n → CharLattice k I} (hω : ∀ i, wt I ρ (ω i) ≠ ⊥) (hinj : Function.Injective ω) (hn : Module.finrank k P = n) :
    ∃ e : Module.Basis (Fin n) k P, ∀ i, e i ∈ wt I ρ (ω i) := by
  choose v hv hv0 using fun i => (wt I ρ (ω i)).ne_bot_iff.1 (hω i)
  have h1 := ((iSupIndep_wt hT.isTorus (ρ := ρ)).comp hinj).linearIndependent _ hv hv0
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have : Subsingleton P := Module.finrank_zero_iff.1 hn
    exact ⟨Module.Basis.empty P, fun i => i.elim0⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    exact ⟨basisOfLinearIndependentOfCardEqFinrank h1 (by rw [Fintype.card_fin, hn]), fun i => by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact hv i⟩

include hT in
/-- The weights of the antisymmetric tensors are sums of two different weights. -/
theorem exists_ne_of_antisymm (h2 : (2 : k) ≠ 0) {n : ℕ} {ω : Fin n → CharLattice k I} (e : Module.Basis (Fin n) k P) (he : ∀ i, e i ∈ wt I ρ (ω i))
    {ν : CharLattice k I} {v : P ⊗[k] P} (hv : v ∈ (antisymm ρ).toSubmodule) (hvν : v ∈ wt I (ρ.tprod ρ) ν) (hv0 : v ≠ 0) : ∃ i j, i ≠ j ∧ ω i + ω j = ν := by
  obtain ⟨⟨i, j⟩, hij⟩ : ∃ x, (e.tensorProduct e).repr v x ≠ 0 := by
    by_contra! h
    exact hv0 ((e.tensorProduct e).repr.injective (Finsupp.ext fun x => by rw [h x]; simp))
  refine ⟨i, j, fun h => ?_, ?_⟩
  · subst h
    have h3 := coord_antisymm e hv i i
    exact hij ((mul_eq_zero.1 (by linear_combination h3 : (2 : k) * _ = 0)).resolve_left h2)
  · by_contra hne
    refine hne (torusVal_injective hT.isTorus (MonoidHom.ext fun t => ?_))
    -- compare the coordinates of `t v`
    have key' : (Finsupp.lapply (i, j)) ∘ₗ (e.tensorProduct e).repr.toLinearMap ∘ₗ ρ.tprod ρ t.1 =
        torusVal (ω i + ω j) t • ((Finsupp.lapply (i, j)) ∘ₗ (e.tensorProduct e).repr.toLinearMap) := by
      refine (e.tensorProduct e).ext fun x => ?_
      obtain ⟨a, b⟩ := x
      have h4 : e.tensorProduct e (a, b) ∈ wt I (ρ.tprod ρ) (ω a + ω b) := by
        rw [Module.Basis.tensorProduct_apply]; exact tmul_mem_wt (he a) (he b)
      change (e.tensorProduct e).repr (ρ.tprod ρ t.1 (e.tensorProduct e (a, b))) (i, j) = torusVal (ω i + ω j) t * (e.tensorProduct e).repr (e.tensorProduct e (a, b)) (i, j)
      rw [h4 t.1 (kills_torusPts t), ← torusVal_apply, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
      by_cases hab : (a, b) = (i, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; rfl
      · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hab), mul_zero, mul_zero]
    have key : ∀ w : P ⊗[k] P, (e.tensorProduct e).repr (ρ.tprod ρ t.1 w) (i, j) = torusVal (ω i + ω j) t * (e.tensorProduct e).repr w (i, j) :=
      fun w => LinearMap.congr_fun key' w
    have h5 := key v
    rw [hvν t.1 (kills_torusPts t), ← torusVal_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at h5
    exact (mul_right_cancel₀ hij h5).symm

/-- A subquotient in which the multiplicity of `μ` jumps. -/
theorem exists_covBy_mult {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {τ : Representation k (WithConv (A →ₐ[k] k)) V} (μ : CharLattice k I)
    {Y : Subrepresentation τ} (h : 0 < mult μ Y) : ∃ X Z : Subrepresentation τ, X ⋖ Z ∧ Z ≤ Y ∧ mult μ X < mult μ Z := by
  obtain ⟨Z, ⟨hZY, hZ⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Subrepresentation τ)) {Z | Z ≤ Y ∧ 0 < mult μ Z} ⟨Y, le_rfl, h⟩
  have hbot : mult μ (⊥ : Subrepresentation τ) = 0 := by
    have h1 : (⊥ : Subrepresentation τ).toSubmodule ⊓ wt I τ μ = ⊥ := bot_inf_eq _
    rw [mult, h1, finrank_bot]
  have hlt : ⊥ < Z := bot_lt_iff_ne_bot.2 fun h0 => by rw [h0, hbot] at hZ; exact lt_irrefl _ hZ
  obtain ⟨X, -, hX, hmax⟩ := exists_maximal_mem (P := fun X : Subrepresentation τ => X < Z) hlt
  refine ⟨X, Z, ⟨hX, fun W h1 h2 => h1.ne' (hmax W h1.le h2)⟩, hZY, ?_⟩
  have : ¬ 0 < mult μ X := fun h0 => hmin X ⟨hX.le.trans hZY, h0⟩ hX
  omega

variable (h2 : (2 : k) ≠ 0) {ω : Fin 4 → CharLattice k I} (hω : ∀ i, wt I ρ (ω i) ≠ ⊥) (hinj : Function.Injective ω) (hdP : Module.finrank k P = 4)
  (hdB : Module.finrank k B = 5) (hρ : IsRational ρ) (hσ : IsRational σ) (hP : NoSub ρ) (hB : NoSub σ) {y : CocharLattice k I}
  (hy : IsRegularCochar I hT.isTorus y) {g : LinearMap.BilinForm k P} (hg : ∀ x v w, g (ρ x v) (ρ x w) = g v w) (hgn : g.Nondegenerate)
  {f : LinearMap.BilinForm k B} (hf : ∀ x v w, f (σ x v) (σ x w) = f v w) (hfn : f.Nondegenerate)
  (htop : IsTop σ y (ω 0 + ω 1)) (hlt : ∀ i j, i ≠ j → ω i + ω j ≠ ω 0 + ω 1 → y (ω i + ω j) < y (ω 0 + ω 1))
include hred hT h2 hω hinj hdP hdB hρ hσ hP hB hy hg hgn hf hfn htop hlt

/-- There is a nonzero homomorphism `P ⊗ B → P`. -/
theorem exists_hom_of_antisymm : ∃ φ : P ⊗[k] B →ₗ[k] P, (∀ x v, φ (ρ.tprod σ x v) = ρ x (φ v)) ∧ φ ≠ 0 := by
  obtain ⟨e, he⟩ := exists_weight_basis hT hω hinj hdP
  have hgx : ∀ x v w, g (ρ x⁻¹ v) w = g v (ρ x w) := fun x v w => by
    rw [← hg x, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  -- the antisymmetric tensor `e 0 ⊗ e 1 - e 1 ⊗ e 0`
  have hm : 0 < mult (ω 0 + ω 1) (antisymm ρ) := by
    rw [mult, Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨e 0 ⊗ₜ e 1 - e 1 ⊗ₜ e 0, mem_antisymm.2 ?_, Submodule.sub_mem _ (tmul_mem_wt (he 0) (he 1)) ?_⟩, fun h => ?_⟩
    · rw [map_sub, TensorProduct.comm_tmul, TensorProduct.comm_tmul]; abel
    · rw [add_comm]; exact tmul_mem_wt (he 1) (he 0)
    · have h3 := congrArg (fun x : P ⊗[k] P => (e.tensorProduct e).repr x (0, 1)) (congrArg Subtype.val h)
      simp [Module.Basis.tensorProduct_repr_tmul_apply] at h3
  obtain ⟨X, Z, hXZ, hZ, hmXZ⟩ := exists_covBy_mult _ hm
  have hr := isRational_subquot (hρ.tprod hρ) X Z
  have hw : ∀ ν, wt I (subquotRep X Z) ν ≠ ⊥ ↔ mult ν X < mult ν Z := fun ν => by
    have := finrank_wt_subquot hT (hρ.tprod hρ) hXZ.le ν
    rw [Ne, ← Submodule.finrank_eq_zero (R := k)]; omega
  have ht : IsTop (subquotRep X Z) y (ω 0 + ω 1) := ⟨(hw _).2 hmXZ, fun ν hν hne => by
    have h3 := (hw ν).1 hν
    obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) h3 : 0 < Module.finrank k ↥(Z.toSubmodule ⊓ wt I (ρ.tprod ρ) ν))
    obtain ⟨i, j, hij, rfl⟩ := exists_ne_of_antisymm hT h2 e he (hZ v.2.1) v.2.2 fun h => hv0 (Subtype.ext h)
    exact hlt i j hij hne⟩
  obtain ⟨E, hE⟩ := exists_equiv_of_isTop hred hT hr hσ (simple_subquot hXZ) hB hy ht htop
  have hd := finrank_subquot hXZ.le
  rw [E.finrank_eq, hdB] at hd
  have hd' : Module.finrank k Z.toSubmodule ≤ Module.finrank k (antisymm ρ).toSubmodule := Submodule.finrank_mono hZ
  have h6 := finrank_antisymm_le (ρ := ρ) h2 e
  obtain ⟨b0, hb0⟩ : ∃ b : B, b ≠ 0 := by
    have : 0 < Module.finrank k B := by omega
    exact Module.finrank_pos_iff_exists_ne_zero.1 this
  rcases Nat.eq_zero_or_pos (Module.finrank k X.toSubmodule) with h0 | h0
  · -- `B` is isomorphic to `Z`
    have hX0 : X.toSubmodule = ⊥ := Submodule.finrank_eq_zero.1 h0
    let j : Z.toSubmodule →ₗ[k] B := E.toLinearMap ∘ₗ Submodule.mkQ _
    have hj : Function.Bijective j := by
      refine E.bijective.comp ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, Submodule.mkQ_surjective _⟩
      have h7 : (v : P ⊗[k] P) ∈ X.toSubmodule := mk_subquot_eq_zero.1 hv
      rw [hX0, Submodule.mem_bot] at h7
      exact Subtype.ext h7
    let J := LinearEquiv.ofBijective j hj
    have hJ : ∀ x (v : Z.toSubmodule), J ⟨ρ.tprod ρ x v, Z.apply_mem_toSubmodule x v.2⟩ = σ x (J v) := fun x v => hE x (Submodule.Quotient.mk v)
    -- `P ⊗ P → End P`
    let T : P ⊗[k] P →ₗ[k] P →ₗ[k] P := dualTensorHom k P P ∘ₗ TensorProduct.map g LinearMap.id
    have hT1 : ∀ p q r, T (p ⊗ₜ q) r = g p r • q := fun _ _ _ => rfl
    have hTinj : Function.Injective T := by
      have h7 : Function.Bijective g := by
        have h8 : Function.Injective g := (injective_iff_map_eq_zero g).2 fun v hv => hgn.1 v fun w => LinearMap.congr_fun hv w
        exact ⟨h8, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := k) (V := P)).symm).1 h8⟩
      refine (dualTensorHomEquiv k P P).injective.comp ?_
      exact (TensorProduct.congr (LinearEquiv.ofBijective g h7) (LinearEquiv.refl k P)).injective
    have hTeq : ∀ x v r, T (ρ.tprod ρ x v) (ρ x r) = ρ x (T v r) := fun x v r => by
      induction v using TensorProduct.inductionOn with
      | tmul a b =>
        change g (ρ x a) (ρ x r) • ρ x b = ρ x (g a r • b)
        rw [hg, map_smul]
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    let ψ : B →ₗ[k] P →ₗ[k] P := T ∘ₗ Z.toSubmodule.subtype ∘ₗ J.symm.toLinearMap
    refine ⟨TensorProduct.lift ψ.flip, fun x v => ?_, fun h => ?_⟩
    · induction v using TensorProduct.inductionOn with
      | tmul p b =>
        change T (J.symm (σ x b)) (ρ x p) = ρ x (T (J.symm b) p)
        obtain ⟨v, rfl⟩ := J.surjective b
        rw [← hJ, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        exact hTeq x v p
      | add a b ha hb => simp only [map_add, ha, hb]
    · have h7 : T (J.symm b0) = 0 := LinearMap.ext fun p => by
        have := LinearMap.congr_fun h (p ⊗ₜ b0); exact this
      have h8 : (J.symm b0 : P ⊗[k] P) = 0 := hTinj (h7.trans (map_zero T).symm)
      have h9 : J.symm b0 = 0 := Subtype.ext h8
      exact hb0 (J.symm.injective (h9.trans (map_zero _).symm))
  · -- `B` is a quotient of the antisymmetric tensors
    have hZe : Z.toSubmodule = (antisymm ρ).toSubmodule := Submodule.eq_of_le_of_finrank_le hZ (by omega)
    have hanti : ∀ v : P ⊗[k] P, v - TensorProduct.comm k P P v ∈ Z.toSubmodule := fun v => by
      rw [hZe, mem_antisymm, map_sub]
      have : TensorProduct.comm k P P (TensorProduct.comm k P P v) = v := by
        induction v using TensorProduct.inductionOn with
        | tmul a b => rfl
        | add a b ha hb => rw [map_add, map_add, ha, hb]
      rw [this]; abel
    have hcomm : ∀ x v, TensorProduct.comm k P P (ρ.tprod ρ x v) = ρ.tprod ρ x (TensorProduct.comm k P P v) := fun x v => by
      induction v using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    let q : P ⊗[k] P →ₗ[k] B := E.toLinearMap ∘ₗ Submodule.mkQ _ ∘ₗ
      (LinearMap.id - (TensorProduct.comm k P P).toLinearMap).codRestrict Z.toSubmodule hanti
    have hq : ∀ x v, q (ρ.tprod ρ x v) = σ x (q v) := fun x v => by
      refine Eq.trans ?_ (hE x (Submodule.Quotient.mk ⟨v - TensorProduct.comm k P P v, hanti v⟩))
      change E (Submodule.Quotient.mk ⟨_, _⟩) = E (Submodule.Quotient.mk ⟨_, _⟩)
      congr 2
      refine Subtype.ext ?_
      change ρ.tprod ρ x v - TensorProduct.comm k P P (ρ.tprod ρ x v) = ρ.tprod ρ x (v - TensorProduct.comm k P P v)
      rw [hcomm, map_sub]
    have hqs : Function.Surjective q := fun b => by
      obtain ⟨z, rfl⟩ := E.surjective b
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      refine ⟨(2 : k)⁻¹ • z, ?_⟩
      change E (Submodule.Quotient.mk ⟨_, _⟩) = _
      congr 2
      refine Subtype.ext ?_
      change (2 : k)⁻¹ • (z : P ⊗[k] P) - TensorProduct.comm k P P ((2 : k)⁻¹ • (z : P ⊗[k] P)) = z
      have h7 : TensorProduct.comm k P P (z : P ⊗[k] P) = -z := by
        have := mem_antisymm.1 (hZ z.2)
        exact eq_neg_of_add_eq_zero_right this
      rw [map_smul, h7, smul_neg, sub_neg_eq_add, ← two_smul k, smul_smul, mul_inv_cancel₀ h2, one_smul]
    -- the form `g` identifies `P` with its dual
    have h7 : Function.Bijective g.flip := by
      have h8 : Function.Injective g.flip := (injective_iff_map_eq_zero _).2 fun v hv => hgn.2 v fun w => LinearMap.congr_fun hv w
      exact ⟨h8, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := k) (V := P)).symm).1 h8⟩
    let D := LinearEquiv.ofBijective g.flip h7
    have hD : ∀ (l : Module.Dual k P) r, g r (D.symm l) = l r := fun l r => LinearMap.congr_fun (D.apply_symm_apply l) r
    let ψ : P →ₗ[k] B →ₗ[k] Module.Dual k P := LinearMap.mk₂ k (fun p b => (f.flip b) ∘ₗ q ∘ₗ TensorProduct.mk k P P p)
      (fun p p' b => LinearMap.ext fun r => by simp [TensorProduct.add_tmul]) (fun c p b => LinearMap.ext fun r => by
        change f (q ((c • p) ⊗ₜ r)) b = c * f (q (p ⊗ₜ r)) b
        rw [← TensorProduct.smul_tmul', map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun p b b' => LinearMap.ext fun r => by simp) (fun c p b => LinearMap.ext fun r => by simp)
    have hψ : ∀ p b r, ψ p b r = f (q (p ⊗ₜ r)) b := fun _ _ _ => rfl
    refine ⟨D.symm.toLinearMap ∘ₗ TensorProduct.lift ψ, fun x v => ?_, fun h => ?_⟩
    · induction v using TensorProduct.inductionOn with
      | tmul p b =>
        change D.symm (ψ (ρ x p) (σ x b)) = ρ x (D.symm (ψ p b))
        refine D.injective ?_
        rw [LinearEquiv.apply_symm_apply]
        refine LinearMap.ext fun r => ?_
        change _ = g r (ρ x (D.symm (ψ p b)))
        rw [← hgx, hD, hψ, hψ]
        have h8 : ρ x p ⊗ₜ[k] r = ρ.tprod ρ x (p ⊗ₜ ρ x⁻¹ r) := by
          change _ = ρ x p ⊗ₜ ρ x (ρ x⁻¹ r)
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
        rw [h8, hq, hf]
      | add a b ha hb => simp only [map_add, ha, hb]
    · have h8 : ∀ p b r, f (q (p ⊗ₜ r)) b = 0 := fun p b r => by
        have h9 : D.symm (ψ p b) = 0 := LinearMap.congr_fun h (p ⊗ₜ b)
        rw [← hψ, ← hD, h9, map_zero]
      have h10 : ∀ v b, f (q v) b = 0 := fun v b => by
        induction v using TensorProduct.inductionOn with
        | tmul p r => exact h8 p b r
        | add a c ha hc => rw [map_add, map_add, LinearMap.add_apply, ha, hc, add_zero]
      obtain ⟨v, rfl⟩ := hqs b0
      exact hb0 (hfn.1 _ (h10 v))

/-- If `5 = 0` in `k` then `P ⊗ B` is not semisimple. -/
theorem not_isSemisimple_tprod_of_antisymm (h5 : (5 : k) = 0) : ¬ (ρ.tprod σ).IsSemisimpleRepresentation := fun hss => by
  obtain ⟨φ, h1, h3⟩ := exists_hom_of_antisymm hred hT h2 hω hinj hdP hdB hρ hσ hP hB hy hg hgn hf hfn htop hlt
  obtain ⟨i, h4, h6⟩ := exists_section hP hss φ h1 h3
  refine not_summand_of_finrank_eq_zero hB (by rw [hdB]; exact_mod_cast h5) (by rw [hdP]; push_cast; intro h; exact h2 ((mul_self_eq_zero.1 (by linear_combination h : (2 : k) * 2 = 0)))) i φ h4 h1 h6

end GroupScheme
end AlgebraicGeometry
