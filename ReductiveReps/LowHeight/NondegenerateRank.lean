import AlgGroups.Structure.Subgroups.CorootSpan
import AlgGroups.Structure.Subgroups.ToralKernel
import ReductiveReps.LowHeight.HeightProperties

/-!
# Low height and the ranks of the simple factors

If the connected kernel is toral, every coroot pairs nontrivially
with some weight. Otherwise its torus would act trivially and the
associated root subgroup would meet the kernel nontrivially.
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


variable {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}

theorem exists_pairing_ne_zero (hρ : IsRational ρ)
    (hk : IsTorusIdeal k A (closureIdentityIdeal ρ.ker)) (i : Φ) :
    ∃ μ, wt I ρ μ ≠ ⊥ ∧ (D).coroot i.val μ ≠ 0 := by
  by_contra! hz
  obtain ⟨c,hc,he⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((D).coroot i.val)
  obtain ⟨s,hs⟩ := exists_units_zpow_ne_one_of_ne_zero (k := k) (n := 2) (by decide)
  let t := cocharEval (k := k) c s
  have ht : ρ t = 1 := by
    apply LinearMap.ext
    intro v
    change ρ t v = v
    have hv : v ∈ ⨆ μ, wt I ρ μ := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
    induction hv using Submodule.iSup_induction' with
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | mem μ v hv =>
      by_cases h : wt I ρ μ = ⊥
      · rw [h,Submodule.mem_bot] at hv
        rw [hv,map_zero]
      rw [hv _ (cocharEval_kills I c hc s),torusPtChar_cocharEval I c hc,he,
        hz μ h,zpow_zero,one_smul]
  have ht' : ρ t⁻¹ = 1 := by
    rw [← one_mul (ρ t⁻¹),← ht,← map_mul,mul_inv_cancel,map_one,ht]
  have hcomm := torusPt_commutator_rootPt I hr hT i.2 t (cocharEval_kills I c hc s) 1
  rw [torusPtChar_cocharEval I c hc,he,(D).coroot_self i.2,mul_one] at hcomm
  have hker : rootPt I hr hT i.2 ((s : k) ^ (2 : ℤ) - 1) ∈ ρ.ker := by
    rw [MonoidHom.mem_ker,← hcomm,map_mul,map_mul,map_mul,ht,ht',one_mul,mul_one,
      ← map_mul,mul_inv_cancel,map_one]
  have hu (r : k) : rootPt I hr hT i.2 r ∈ uniSubgroup k k c :=
    (killsIdeal_unipotent_iff k _).mp (fun a ha => killsIdeal_rootPt I hr hT i.2 r a
      (dynamicUnipotentIdeal_le_rootSubgroupIdeal I hr hT i.2 c hc
        (by rw [he,(D).coroot_self i.2]; norm_num) ha))
  have h1 := uni_kernel hk c (hu _) hker
  exact hs (sub_eq_zero.mp (rootPt_injective I hr hT i.2 (h1.trans (rootPt_zero I hr hT i.2).symm)))

/-- For a nondegenerate low-height module the characteristic is larger
than the rank of each simple factor. -/
theorem rank_bound_of_belowSerreBound {p : ℕ} (hρ : IsRational ρ)
    (hk : IsTorusIdeal k A (closureIdentityIdeal ρ.ker))
    (hp : BelowSerreBound I hr hT b ρ p) (C : GroupRootComponent I hr hT) :
    (simpleFactorType I hr hT b C).rank < p := by
  have := finite_rootSet_subtype I hT
  let := Fintype.ofFinite Φ
  obtain ⟨α,hα,rfl⟩ := rootCompOf_surjective C
  obtain ⟨μ,hμ,hne⟩ := exists_pairing_ne_zero (hr := hr) (hT := hT) hρ hk ⟨α,hα⟩
  have h := rank_le_sum_max (reductiveRootDatum I hr hT)
    ((reductiveRootDatum I hr hT).toLinearMap μ) b (i := ⟨α,hα⟩) hne
  rw [simpleFactorType_rootCompOf]
  exact Int.ofNat_lt.mp (h.trans_lt (maxHeight_lt hp hμ))

end AlgebraicGeometry.GroupScheme.LowHeight
