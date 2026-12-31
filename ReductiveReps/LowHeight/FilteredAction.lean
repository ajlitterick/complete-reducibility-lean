import AlgGroups.LinearAlgebra.FilteredOperators.Basic
import ReductiveReps.LowHeight.Filtration

/-! # Filtered operators on successive weight spaces

The filtration by the sum of the positive coroots and the effect
of positive root subgroups on it.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]

variable {d : ℤ} {f : Module.End k W}
variable {A : Type u} [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "H" => serreHeight I hr hT b

noncomputable def layer (b : (reductiveRootDatum I hr hT).Base)
    (ρ : Representation k (WithConv (A →ₐ[k] k)) W) (r : ℤ) : Submodule k W :=
  ⨆ μ : {μ | r ≤ serreHeight I hr hT b μ}, wt I ρ μ.val

local notation "L" => layer b ρ

theorem wt_le_layer {r : ℤ} {μ : X} (h : r ≤ H μ) : wt I ρ μ ≤ L r :=
  le_iSup (fun ν : {ν | r ≤ H ν} => wt I ρ ν.val) ⟨μ,h⟩

theorem layer_antitone : Antitone (layer b ρ) := by
  intro r s h
  exact iSup_le fun μ => wt_le_layer (h.trans μ.2)

theorem layer_apply_eq_zero {ν : X} {r : ℤ} (h : H ν < r)
    {φ : W →ₗ[k] W} (hφ : ∀ μ ≠ ν, ∀ v ∈ wt I ρ μ, φ v = 0)
    {v : W} (hv : v ∈ L r) : φ v = 0 := by
  unfold layer at hv
  induction hv using Submodule.iSup_induction' with
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | mem μ v hv =>
    apply hφ μ.1 _ v hv
    intro he
    exact h.not_ge (he ▸ μ.property)

theorem root_raises {i : Φ} {N : ℕ} {U : ℕ → Module.End k W}
    (hu : IsRootOps hr hT ρ i.2 N U) (n : ℕ) :
    U n ∈ raises L (n * H i.1) := by
  intro r v hv
  unfold layer at hv
  induction hv using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem μ v hv =>
    apply wt_le_layer _ (hu.mem_wt hv n)
    rw [height_add,height_nsmul]
    exact add_le_add_left μ.property _

theorem root_difference {i : Φ} (hi : b.IsPos i)
    {N : ℕ} {U : ℕ → Module.End k W} (hu : IsRootOps hr hT ρ i.2 N U) (a : k) :
    ρ (rootPt I hr hT i.2 a) - 1 - a • U 1 ∈ raises L (H i.1 + 1) := by
  have hp := height_pos_root hi
  have he : ρ (rootPt I hr hT i.2 a) = (∑ n ∈ Finset.range N,
      a ^ (n+2) • U (n+2)) + a • U 1 + 1 := by
    apply LinearMap.ext
    intro v
    rw [(hu.mono (Nat.le_add_right N 2)).rep_apply,Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [hu.zero,pow_zero,one_smul,zero_add,pow_one,LinearMap.add_apply,
      LinearMap.sum_apply,LinearMap.smul_apply]
  rw [he,add_sub_cancel_right,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro n _
  apply Submodule.smul_mem
  have hl : H i.1 + 1 ≤ (↑(n+2 : ℕ) : ℤ) * H i.1 := by
    rw [Nat.cast_add,Nat.cast_ofNat,add_mul]
    have hm := mul_nonneg (Int.natCast_nonneg n) (show 0 ≤ H i.1 by omega)
    omega
  exact raises_mono layer_antitone hl (root_raises (i := i) hu (n+2))

theorem root_step {i : Φ} (hi : b.IsPos i)
    {N : ℕ} {U : ℕ → Module.End k W} (hu : IsRootOps hr hT ρ i.2 N U) (a : k) :
    ρ (rootPt I hr hT i.2 a) - 1 ∈ raises L (H i.1) := by
  have hu1 := root_raises (i := i) (b := b) hu 1
  rw [Nat.cast_one,one_mul] at hu1
  have hx : ρ (rootPt I hr hT i.2 a) - 1 - a • U 1 ∈ raises L (H i.1) :=
    raises_mono layer_antitone (by omega : H i.1 ≤ H i.1 + 1) (root_difference hi hu a)
  have hs := (raises L (H i.1)).add_mem hx ((raises L (H i.1)).smul_mem a hu1)
  rwa [sub_add_cancel] at hs

variable [FiniteDimensional k W] {p : ℕ}

theorem layer_top (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p) :
    L (1-p) = ⊤ := by
  apply top_unique
  rw [← iSup_wt_eq_top hT.isTorus hρ]
  apply iSup_le
  intro μ
  by_cases h : wt I ρ μ = ⊥
  · rw [h]; exact bot_le
  have h₁ := height_le (b := b) (-μ)
  rw [height_neg,maxHeight_neg] at h₁
  have := maxHeight_lt hb h
  exact wt_le_layer (by omega)

omit [FiniteDimensional k W] in
theorem layer_bot (hb : BelowSerreBound I hr hT b ρ p) : L p = ⊥ := by
  apply bot_unique
  refine iSup_le fun μ => ?_
  by_contra h
  exact (hb μ.1 (fun he => h he.le)).not_ge μ.property

theorem raises_eq_zero (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p)
    (hd : 2 * p ≤ d) (hf : f ∈ raises L d) : f = 0 := by
  apply LinearMap.ext
  intro v
  have hv := hf (1-p) v (by rw [layer_top hρ hb]; trivial)
  have hm : f v ∈ L p := layer_antitone (by omega : (p : ℤ) ≤ 1 - p + d) hv
  rwa [layer_bot hb,Submodule.mem_bot] at hm

theorem root_truncated (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p)
    {i : Φ} (hi : b.IsPos i) {N : ℕ} {U : ℕ → Module.End k W}
    (hu : IsRootOps hr hT ρ i.2 N U) {n : ℕ} (hn : p ≤ n) : U n = 0 := by
  apply raises_eq_zero hρ hb _ (root_raises (i := i) hu n)
  have := height_pos_root hi
  exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hn) (by decide : (0 : ℤ) ≤ 2)).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left this (by omega))

end AlgebraicGeometry.GroupScheme.LowHeight
