import Papers.OnRelativeCompleteReducibility.Diagonal.DiagonalSubgroup
import AlgGroups.LinearAlgebra.Weights.WeightLattice

/-!
# Selecting a sufficient family of diagonal weights

Over any field a family tests all H iff it represents every maximal
proper allowed parabolic. Two-valued weights suffice iff the allowed weights have
no constraints beyond forced ties, up to scalar shifts and clearing
denominators. If it fails, a parabolic itself is a counterexample.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme
namespace «GL»

variable {k : Type u} [Field k] {n : ℕ}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))}
  {H P : Subgroup (Points (Spec[k] (GLHopf k (Fin n))) (baseSpec k))}

/-- Restrict the weight test for every H to those weights satisfying S. -/
def WeightTest (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n))))
    (S : (Fin n → ℤ) → Prop) : Prop :=
  ∀ H : Subgroup (Points (Spec[k] (GLHopf k (Fin n))) (baseSpec k)),
    IsRelativelyGCompletelyReducible k _ K H ↔
      ∀ w ∈ allowedWeights K, S w →
        H ≤ dynamicParabolic k _ (cocharOfWeights k w) →
        H ≤ dynamicLevi k _ (cocharOfWeights k w)

/-- Every proper allowed P(w) fails the full test, as witnessed by
a single transvection between distinct levels. -/
theorem not_relativeCR_parabolic_of_weights (hK : K ≤ diagonalTorus k n)
    {w : Fin n → ℤ} (hw : w ∈ allowedWeights K) {i j : Fin n} (hij : w i < w j) :
    ¬ IsRelativelyGCompletelyReducible k _ K (dynamicParabolic k _ (cocharOfWeights k w)) := by
  intro h
  have hle := (diagonalSubgroup_relativeCR_iff hK).mp h w hw le_rfl
  have hji := (ne_of_apply_ne w hij.ne).symm
  exact hij.ne' ((transvection_mem_levi_iff w hji (one_ne_zero (α := k))).mp
    (hle ((transvection_mem_parabolic_iff w hji one_ne_zero).mpr hij.le)))

/-- Maximise the parabolic subject to retaining one strict comparison.
The gap ratio argument makes it maximal even without that constraint. -/
theorem diagonalSubgroup_exists_maximal_of_lt (hK : K ≤ diagonalTorus k n)
    {w : Fin n → ℤ} (hw : w ∈ allowedWeights K) {i j : Fin n} (hij : w i < w j) :
    ∃ u ∈ allowedWeights K, weightOrder w ≤ weightOrder u ∧ u i < u j ∧
      IsMaximalRelativeRParabolic k _ K (dynamicParabolic k _ (cocharOfWeights k u)) := by
  obtain ⟨u, hu, hle, huij, hm⟩ := exists_maximal_weight_separating hw hij
  refine ⟨u, hu, hle, huij, ⟨(diagonalSubgroup_parabolic_iff hK).mpr ⟨u, hu, rfl⟩,
    fun he => huij.not_ge ((parabolic_eq_top_iff_weights _).mp he j i)⟩, ?_⟩
  rintro P ⟨hP, hne⟩ h
  obtain ⟨v, hv, rfl⟩ := (diagonalSubgroup_parabolic_iff hK).mp hP
  have hn := mt (parabolic_eq_top_iff_weights v).mpr hne
  push Not at hn
  obtain ⟨a, b, hab⟩ := hn
  exact (parabolic_le_iff_weights v u).mpr (weightOrder_le_iff.mp
    (hm v hv ⟨b, a, hab⟩ (weightOrder_le_iff.mpr ((parabolic_le_iff_weights u v).mp h))))

/-- Each maximal proper member is individually necessary, as witnessed
by taking H to be that member. They suffice over any field. -/
theorem weightTest_iff_maximal (hK : K ≤ diagonalTorus k n) {S : (Fin n → ℤ) → Prop} :
    WeightTest K S ↔
      ∀ P, IsMaximalRelativeRParabolic k _ K P →
        ∃ v ∈ allowedWeights K, S v ∧ P = dynamicParabolic k _ (cocharOfWeights k v) := by
  constructor
  · intro h P hP
    obtain ⟨w, hw, rfl⟩ := (diagonalSubgroup_parabolic_iff hK).mp hP.isRelativeRParabolic
    have hn := mt (parabolic_eq_top_iff_weights w).mpr hP.ne_top
    push Not at hn
    obtain ⟨j, i, hij⟩ := hn
    by_contra hmiss
    apply not_relativeCR_parabolic_of_weights hK hw hij
    apply (h _).mpr
    intro v hv ht hp
    by_cases htop : dynamicParabolic k _ (cocharOfWeights k v) = ⊤
    · have he := (parabolic_eq_top_iff_weights v).mp htop
      exact (le_levi_iff_support _ v).mpr fun a b _ => le_antisymm (he a b) (he b a)
    · have hrev := hP.le_of_ge
        ⟨(diagonalSubgroup_parabolic_iff hK).mpr ⟨v, hv, rfl⟩, htop⟩ hp
      exact (hmiss ⟨v, hv, ht, le_antisymm hp hrev⟩).elim
  · intro h H
    rw [diagonalSubgroup_relativeCR_iff hK]
    refine ⟨fun h' w hw _ => h' w hw, ?_⟩
    intro h' w hw hp
    rw [le_levi_iff_support]
    intro i j hij
    by_contra he
    have hlt := lt_of_le_of_ne ((le_parabolic_iff_reachable H w).mp hp i j (.single hij)) he
    obtain ⟨u, -, hle, huij, hm⟩ := diagonalSubgroup_exists_maximal_of_lt hK hw hlt
    obtain ⟨v, hv, ht, heq⟩ := h _ hm
    have hp' := hp.trans ((parabolic_le_iff_weights w u).mpr (weightOrder_le_iff.mp hle))
    have hvij := (le_levi_iff_support H v).mp (h' v hv ht (hp'.trans heq.le)) i j hij
    exact huij.not_ge ((parabolic_le_iff_weights v u).mp heq.ge j i hvij.ge)

/-- Testing all H with only two-valued weights. -/
def TwoWeightTest (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))) : Prop :=
  WeightTest K HasTwoValues

/-- Existence of some two-valued coarsening for each nonconstant
allowed weight characterises the validity of the shorter test. -/
theorem twoWeightTest_iff_coarsenings (hK : K ≤ diagonalTorus k n) :
    TwoWeightTest K ↔ AdmitsTwoValuedCoarsenings (allowedWeights K) := by
  rw [TwoWeightTest, weightTest_iff_maximal hK]
  constructor
  · rintro h w hw ⟨i, j, hij⟩
    obtain ⟨u, -, hle, -, hm⟩ := diagonalSubgroup_exists_maximal_of_lt hK hw hij
    obtain ⟨v, hv, ht, he⟩ := h _ hm
    exact ⟨v, hv, ht, hle.trans (weightOrder_le_iff.mpr ((parabolic_le_iff_weights u v).mp he.le))⟩
  · intro h P hP
    obtain ⟨w, hw, rfl⟩ := (diagonalSubgroup_parabolic_iff hK).mp hP.isRelativeRParabolic
    have hn := mt (parabolic_eq_top_iff_weights w).mpr hP.ne_top
    push Not at hn
    obtain ⟨j, i, hij⟩ := hn
    obtain ⟨v, hv, ht, hle⟩ := h w hw ⟨i, j, hij⟩
    obtain ⟨a, b, hab⟩ := ht.nonconstant
    have hp := (parabolic_le_iff_weights (R := k) w v).mpr (weightOrder_le_iff.mp hle)
    refine ⟨v, hv, ht, le_antisymm hp (hP.le_of_ge ⟨?_, ?_⟩ hp)⟩
    · exact (diagonalSubgroup_parabolic_iff hK).mpr ⟨v, hv, rfl⟩
    · exact fun he => hab.not_ge ((parabolic_eq_top_iff_weights _).mp he b a)

/-- Exact lattice criterion over an arbitrary field, allowing even
the zero-dimensional case and arbitrary closed diagonal subgroup schemes. -/
theorem twoWeightTest_iff (hK : K ≤ diagonalTorus k n) :
    TwoWeightTest K ↔ ∀ z : Fin n → ℤ,
      (∀ i j, (∀ v ∈ allowedWeights K, v i = v j) → z i = z j) →
        z ∈ weightsModScalars (allowedWeights K) :=
  (twoWeightTest_iff_coarsenings hK).trans admitsTwoValuedCoarsenings_iff

/-- Over an algebraically closed field the short test works precisely
when all maximal proper allowed members are maximal in the ambient family. -/
theorem twoWeightTest_iff_maximal_ambient [IsAlgClosed k] (hK : K ≤ diagonalTorus k n) :
    TwoWeightTest K ↔ ∀ P, IsMaximalRelativeRParabolic k _ K P →
      IsMaximalRelativeRParabolic k (GLHopf k (Fin n)) (ClosedSubgroupScheme.top _) P := by
  rw [TwoWeightTest, weightTest_iff_maximal hK]
  constructor
  · intro h P hP
    obtain ⟨v, -, ht, rfl⟩ := h P hP
    exact (maximal_iff_two_weights v).mpr ht
  · intro h P hP
    obtain ⟨v, hv, rfl⟩ := (diagonalSubgroup_parabolic_iff hK).mp hP.isRelativeRParabolic
    exact ⟨v, hv, (maximal_iff_two_weights v).mp (h _ hP), rfl⟩

end «GL»
end AlgebraicGeometry.GroupScheme
