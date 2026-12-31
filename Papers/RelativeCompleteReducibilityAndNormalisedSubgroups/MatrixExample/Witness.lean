import CompleteReducibility.ClassicalFormsCR
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Shear

/-! # The nonnormalising element in Example 4.10

Take a scalar t with t⁻¹ ≠ t. The displayed shear conjugates the
diagonal element to a matrix sending the opposite isotropic coordinate
vector to a vector of nonzero quadratic value. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open «GL» Orth

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
local notation:max "A" => GLHopf k n
local notation:max "e" i:max => Pi.single i (1 : k)
local notation:max "pts" I:max => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.ofHopfIdeal k A I) (baseSpec k)

private theorem exists_inv_ne (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ t : kˣ, (t : k)⁻¹ ≠ t := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,1,-1} : Finset k)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
  refine ⟨Units.mk0 t ht.1,fun he => ?_⟩
  change t⁻¹ = t at he
  have h1 : t * t = 1 := by simpa only [he] using inv_mul_cancel₀ ht.1
  exact (mul_self_eq_one_iff.mp h1).elim ht.2.1 ht.2.2

omit [IsAlgClosed k] in
theorem mem_orthogonal_point (I : Ideal A) [I.IsHopfIdeal k] (g : Matrix.GeneralLinearGroup n k) :
    ofMatrix k g ∈ pts I ↔ KillsIdeal k A I (GLHopf.glPoint g) := by
  rw [← mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal]
  rfl

/-- A witness in the diagonal torus together with the first-row matrix h. -/
theorem shear_not_normalising
    (I : Ideal A) [I.IsHopfIdeal k] {a b : n} (hab : a ≠ b)
    (hc : CocharFactorsThrough I (cocharOfWeights k (flagWeight a b)))
    (q : QuadraticForm k (n → k))
    (hq : ∀ r s : k, q (r • e a + s • e b) = r * s)
    (ho : ∀ g, KillsIdeal k A I (GLHopf.glPoint g) → g ∈ oGroup k n q) :
    ∃ (t : kˣ) (D : Matrix.GeneralLinearGroup n k),
      (t : k)⁻¹ ≠ t ∧ D.val = Matrix.diagonal (fun i => (t : k) ^ flagWeight a b i) ∧
      ofMatrix k D ∈ pts I ∧
      ofMatrix k (shear k a) * ofMatrix k D * (ofMatrix k (shear k a))⁻¹ ∉ pts I := by
  obtain ⟨t,ht⟩ := exists_inv_ne k
  let d := cocharEval (cocharOfWeights k (flagWeight a b)) t
  let D := GLHopf.pointsEquiv k k n d
  have hd : D.val = Matrix.diagonal (fun i => (t : k) ^ flagWeight a b i) :=
    FormsCR.pm_cocharEval (flagWeight a b) t
  refine ⟨t,D,ht,hd,?_,?_⟩
  · rw [mem_orthogonal_point,show GLHopf.glPoint D = d from glPoint_pointsEquiv d]
    exact (cocharFactorsThrough_iff_forall_cocharEval _ _).mp hc t
  rw [← map_inv,← map_mul,← map_mul,mem_orthogonal_point]
  intro hg
  have he := (mem_oGroup_iff q _).mp (ho _ hg) (e b)
  rw [conj_column hab t D hd,hq,show q (e b) = 0 by simpa using hq 0 1] at he
  exact mul_ne_zero (sub_ne_zero.mpr ht) (inv_ne_zero t.ne_zero) he

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
