import AlgGroups.RootData.PositiveCorootHeight
import ReductiveReps.LowHeight.Definition
import ReductiveReps.SmallModules.Extensions

/-!
# The height of a dominant weight

Summing the positive parts over all coroots gives the height of the
dominant member of a Weyl orbit. This lets us change the base and
pass to root subsystems without requiring compatible choices of bases.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "D" => weylRootDatum I hr hT
local notation:max "H" μ:max => serreHeight I hr hT b μ

open Classical

/-- The height in the dominant chamber. -/
noncomputable def maxHeight (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hr : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (μ : CharLattice k I) : ℤ :=
  haveI := finite_rootSet_subtype I hT
  letI := Fintype.ofFinite (rootSet I hT.isTorus)
  ∑ i : rootSet I hT.isTorus, max 0 ((weylRootDatum I hr hT).coroot i.1 μ)

local notation:max "M" μ:max => maxHeight I hr hT μ

theorem height_le (μ : X) : H μ ≤ M μ := by
  unfold serreHeight maxHeight
  rw [Finset.sum_filter]
  exact Finset.sum_le_sum fun _ _ => by split <;> simp

theorem height_eq {μ : X} (h : Dominant b μ) : H μ = M μ := by
  unfold serreHeight maxHeight
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : b.IsPos i
  · rw [ite_eq_left hi,max_eq_right (coroot_nonneg_of_dominant h hi)]
  · have hn := coroot_nonneg_of_dominant h ((isPos_or_neg i).resolve_left hi)
    change 0 ≤ (D).coroot (-i.1) μ at hn
    rw [coroot_neg_apply i.2] at hn
    rw [ite_eq_right hi,max_eq_left (by omega)]

theorem maxHeight_smul (w : WeylGroup k I) (μ : X) : M (w • μ) = M μ := by
  have := finite_weylGroup I hT.isTorus
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  have := finite_rootSet_subtype I hT
  let := Fintype.ofFinite (rootSet I hT.isTorus)
  let f : Φ → Φ := fun i => ⟨w • i.1,(D).smul_mem w i.2⟩
  symm
  unfold maxHeight
  refine Finset.sum_bij (fun i _ => f i) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ e => Subtype.ext (smul_left_cancel w (congrArg Subtype.val e)))
    (fun i _ => ⟨⟨w⁻¹ • i.1,(D).smul_mem _ i.2⟩,Finset.mem_univ _,Subtype.ext (smul_inv_smul _ _)⟩)
    (fun i _ => ?_)
  change _ = max 0 ((D).coroot (w • i.1) (w • μ))
  rw [(D).coroot_smul_eq w i.2,inv_smul_smul]

theorem maxHeight_neg (μ : X) : M (-μ) = M μ := by
  have := finite_rootSet_subtype I hT
  let := Fintype.ofFinite (rootSet I hT.isTorus)
  let f : Φ → Φ := fun i => ⟨-i.1,neg_mem_rootSet I hr hT i.2⟩
  unfold maxHeight
  refine Finset.sum_bij (fun i _ => f i) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ e => Subtype.ext (neg_injective (congrArg Subtype.val e)))
    (fun i _ => ⟨f i,Finset.mem_univ _,Subtype.ext (neg_neg _)⟩) (fun i _ => ?_)
  change _ = max 0 ((D).coroot (-i.1) μ)
  rw [coroot_neg_apply i.2,map_neg]

variable {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {σ : Representation k (WithConv (A →ₐ[k] k)) W} {p : ℕ}

theorem maxHeight_lt (h : BelowSerreBound I hr hT b σ p) {μ : X} (hμ : wt I σ μ ≠ ⊥) :
    M μ < p := by
  obtain ⟨w,hw⟩ := exists_dominant_smul b μ
  rw [← maxHeight_smul w μ,← height_eq hw]
  exact h _ (wt_smul_ne_bot w hμ)

theorem change_base (h : BelowSerreBound I hr hT b σ p)
    (b' : (reductiveRootDatum I hr hT).Base) : BelowSerreBound I hr hT b' σ p :=
  fun μ hμ => (height_le μ).trans_lt (maxHeight_lt h hμ)

theorem height_add (μ ν : X) : H (μ + ν) = H μ + H ν := by
  simp [serreHeight,map_add,Finset.sum_add_distrib]

theorem height_sub (μ ν : X) : H (μ - ν) = H μ - H ν := by
  simp [serreHeight,map_sub,Finset.sum_sub_distrib]

theorem height_zsmul (n : ℤ) (μ : X) : H (n • μ) = n * H μ := by
  simp [serreHeight,map_zsmul,Finset.mul_sum]

theorem height_sum {ι : Type*} (s : Finset ι) (μ : ι → X) :
    H (∑ i ∈ s, μ i) = ∑ i ∈ s, H (μ i) := by
  simp only [serreHeight,map_sum]
  rw [Finset.sum_comm]

theorem height_simple {i : Φ} (hi : i ∈ b.support) : H i.val = 2 := by
  have := finite_rootSet_subtype I hT
  let := Fintype.ofFinite (rootSet I hT.isTorus)
  have := isReduced_reductiveRootDatum I hr hT
  exact (sum_positive_pairing b i).trans (by
    rw [b.height_one_of_mem_support hi,mul_one])

theorem height_cone {x : X} (hx : x ∈ posCone b) : 0 ≤ H x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [height_simple hi]
    norm_num
  | zero => simp
  | add x y _ _ hx hy => rw [height_add]; exact add_nonneg hx hy

omit [FiniteDimensional k W] in
theorem highest_bound {μ : X} (h : IsHighest b σ μ) (hμ : H μ < p) :
    BelowSerreBound I hr hT b σ p := by
  intro ν hν
  have hd := height_cone (h.sub_mem ν hν)
  rw [height_sub] at hd
  exact (sub_nonneg.mp hd).trans_lt hμ

end AlgebraicGeometry.GroupScheme.LowHeight
