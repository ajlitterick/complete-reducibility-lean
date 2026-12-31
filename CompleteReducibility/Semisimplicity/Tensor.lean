import ReductiveReps.SmallDimension.ExteriorHeight
import ReductiveReps.SmallDimension.Scalars
import ReductiveReps.SmallDimension.TensorInclusion
import CompleteReducibility.Semisimplicity.Linear
import CompleteReducibility.Semisimplicity.SerreForward

/-! # The tensor-product step of BHMR Theorem 1.3

For dimensions m,n ≥ 2, use the exterior square on GL(m+n).
Its height is at most 2(m+n−2) ≤ mn. Since p is prime and mn composite,
the condition mn ≤ p gives a strict inequality. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.BHMR

private theorem tensor_bound {m n p : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hd : m * n ≤ p) : m + n ≤ p ∧ 2 * (m+n) < p + 4 := by
  have hl : m * n < p := lt_of_le_of_ne hd fun h =>
    Nat.not_prime_of_mul_eq h (by omega) (by omega) hp
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
  constructor <;> nlinarith [Nat.zero_le (a*b)]

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {G V W : Type*} [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k G V} {σ : Representation k G W}

theorem tensor
    (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation)
    (hm : 2 ≤ Module.finrank k V) (hn : 0 < Module.finrank k W)
    (hd : Module.finrank k V * Module.finrank k W ≤ p) :
    (ρ.tprod σ).IsSemisimpleRepresentation := by
  by_cases hw : Module.finrank k W = 1
  · exact tensor_line hρ hw
  obtain ⟨h₁,h₂⟩ := tensor_bound (Fact.out : p.Prime) hm (by omega) hd
  rw [← Module.finrank_prod] at h₁ h₂
  let d := Module.finrank k (V × W)
  have hd' : 0 < d := by unfold d; rw [Module.finrank_prod]; omega
  let e := (Module.finBasis k (V × W)).equivFun
  obtain ⟨f,hf⟩ := realise (ρ.prod σ) e
  have hc := cr_realise (semisimple_prod hρ hσ) e f hf
  let T := glTorusIdeal k d
  have hr := glHopf_isReductive k d
  have hT := isMaxTorusIdeal_glTorus k d
  have := finite_rootSet_subtype T hT
  have := moduleFinite_charLattice T hT.isTorus
  have := isReduced_reductiveRootDatum T hr hT
  obtain ⟨b⟩ := nonempty_base_of_rootDatum (reductiveRootDatum T hr hT)
  have ha : IsRational (natural k d) := isRational_stdRep _
  have hs := (isRational_subRepOf (ha.tprod ha) (wedge _)).semisimple_restrict_of_belowSerreBound
    (wedge_bound hd' h₁ h₂ b) hc
  refine tensor_of_wedge (τ := (natural k d).comp f) e hf ?_
  refine hs.of_same_operators ?_ (fun g => ⟨⟨_,g,rfl⟩,rfl⟩)
  rintro ⟨_,g,rfl⟩
  exact ⟨g,rfl⟩

end AlgebraicGeometry.GroupScheme.BHMR
