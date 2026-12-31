import AlgGroups.LinearAlgebra.FilteredOperators.Recovery
import ReductiveReps.HighestWeight.Restricted
import ReductiveReps.LowHeight.FilteredAction

/-! # Positive root subgroups in the weight filtration

A nontrivial root action is detected by a weight component of its
linear term. If the linear term vanishes, low height rules out all
higher divided powers, including those of degree at least p.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "H" => serreHeight I hr hT b
local notation "L" => layer b ρ

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem root_curve (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p)
    {i : Φ} (hi : b.IsPos i) {N : ℕ} {U : ℕ → Module.End k W}
    (hu : IsRootOps hr hT ρ i.2 N U) (P : Polynomial k)
    (hd : U 1 ≠ 0 → 2 * (P.natDegree : ℤ) ≤ H i.1) :
    RaisingCurve L fun t => ρ (rootPt I hr hT i.2 (P.eval t)) := by
  simp only [hu.rep]
  refine RaisingCurve.sum (Finset.range N) (fun n t => P.eval t ^ n • U n) (fun n _ => ?_)
  by_cases hz : U n = 0
  · simp only [hz,smul_zero]
    exact RaisingCurve.zero
  have hn : 2 * ((P^n).natDegree : ℤ) ≤ (n : ℤ) * H i.1 := by
    rw [Polynomial.natDegree_pow]
    by_cases h : n = 0
    · simp [h]
    have hl : n < p := lt_of_not_ge (fun hle => hz (root_truncated hρ hb hi hu hle))
    have h1 : U 1 ≠ 0 := by
      intro he
      refine hz (LinearMap.ext fun v => ?_)
      rw [← inv_smul_smul₀ (factorial_unit (k := k) hl) (U n v),← hu.pow_one,he,
        zero_pow h,LinearMap.zero_apply,smul_zero]
    push_cast
    rw [← mul_assoc,mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd h1) (Int.natCast_nonneg _)
  simpa only [Polynomial.eval_pow] using RaisingCurve.term (P^n) _
    (raises_mono layer_antitone hn (root_raises (i := i) (b := b) hu n))

theorem detect_weight (hρ : IsRational ρ) {f : Module.End k W} (hf : f ≠ 0)
    (hT : IsMaxTorusIdeal k A I) :
    ∃ μ, ∃ v ∈ wt I ρ μ, f v ≠ 0 := by
  by_contra! h
  refine hf (LinearMap.ext fun v => ?_)
  have hv : v ∈ ⨆ μ, wt I ρ μ := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,hx,hy,map_add]
  | mem μ v hv => exact h μ v hv

theorem root_factors (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p)
    {m : ℕ} (r : Fin m → Φ) (hi : ∀ i, b.IsPos (r i)) (hr' : Function.Injective r)
    {N : Fin m → ℕ} {U : Fin m → ℕ → Module.End k W}
    (hu : ∀ i, IsRootOps hr hT ρ (r i).2 (N i) (U i)) :
    Factors L (fun i a => ρ (rootPt I hr hT (r i).2 a)) (fun i => H (r i).1) (fun i => U i 1) := by
  refine ⟨layer_antitone,fun i => height_pos_root (hi i),fun _ => by rw [rootPt_zero,map_one],
    fun i => ?_,fun i => root_step (hi i) (hu i),fun i => root_difference (hi i) (hu i),
    fun i => root_curve hρ hb (hi i) (hu i),fun i hx => ?_⟩
  · simpa only [Nat.cast_one,one_mul] using root_raises (b := b) (i := r i) (hu i) 1
  obtain ⟨μ,v,hv,hxv⟩ := detect_weight hρ hx hT
  obtain ⟨π,_,hπ,hπ'⟩ := exists_wtProj hT hρ (μ + (r i).1)
  obtain ⟨z,hz⟩ : ∃ z : Module.Dual k W, z (U i 1 v) = 1 := by
    obtain ⟨z,hz⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k _).mp hxv)
    exact ⟨(z (U i 1 v))⁻¹ • z, by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hz]⟩
  let ℓ : Module.Dual k (Module.End k W) :=
    { toFun := fun f => z (π (f v))
      map_add' := fun f g => by simp
      map_smul' := fun a f => by simp }
  refine ⟨ℓ,fun j => ?_,fun f hf => ?_⟩
  · have hw : U j 1 v ∈ wt I ρ (μ + (r j).1) := by simpa using (hu j).mem_wt hv 1
    change z (π (U j 1 v)) = _
    split
    · subst j; rw [hπ _ hw,hz]
    · rw [hπ' _ _ _ hw,map_zero]
      intro he
      exact ‹i ≠ j› (hr' (Subtype.ext (add_left_cancel he.symm)))
  · change z (π (f v)) = _
    have hf' := raises_apply hf (H μ) (wt_le_layer (b := b) le_rfl hv)
    have hl : H (μ + (r i).1) < H μ + (H (r i).1+1) := by rw [height_add]; omega
    rw [layer_apply_eq_zero hl hπ' hf',map_zero]

end AlgebraicGeometry.GroupScheme.LowHeight
