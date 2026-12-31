import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.Lie.LimitGrade
import AlgGroups.Structure.SimpleFactors.ProjectionFixed

/-! # Successive corrections in positive weight spaces

On a grade of the cocharacter filtration the contracting group acts as
the identity. At the first affected grade a product of corrections thus
adds their effects. Matching all positive grades gives conjugacy.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
namespace LieCorrection

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {c : Cocharacter k (Spec[k] A)}
local notation "L" => PointDerivation k A
local notation "G" => WithConv (A →ₐ[k] k)
local notation:max "U" c:max => uniSubgroup k k c
local notation:max "P" c:max => pdWeightProj c

/-- A correction with specified first term E in degree i. -/
def Step (c : Cocharacter k (Spec[k] A)) (D : L) (i : ℤ) (u : G) (E : L) : Prop :=
  u ∈ U c ∧ ∀ j ≤ i, P c j (Ad u D - D) = if j = i then E else 0

variable {D E F : PointDerivation k A} {i : ℤ} {u v : WithConv (A →ₐ[k] k)}

theorem step_one (c : Cocharacter k (Spec[k] A)) (D : L) (i : ℤ) : Step c D i 1 0 := by
  refine ⟨one_mem _,fun j _ => ?_⟩
  rw [map_one,one_apply_eq_self,sub_self,map_zero,ite_self]

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]

theorem Step.project (hu : u ∈ U c) (hv : Step c D i v E) (j : ℤ) (hj : j ≤ i) :
    P c j (Ad (u * v) D - D) = (if j = i then E else 0) + P c j (Ad u D - D) := by
  have he : Ad (u * v) D - D = Ad u (Ad v D - D) + (Ad u D - D) := by
    rw [Ad_mul_apply',map_sub]
    abel
  rw [he,map_add,on_grade c (uniSubgroup_le_parSubgroup c k hu) j _ ?_,
    LinearlyReductiveExtension.limitMapPoints_uni c hu,map_one,one_apply_eq_self,hv.2 j hj]
  intro a ha
  rw [hv.2 _ (ha.le.trans hj),ite_eq_right (ha.trans_le hj).ne]

theorem Step.mul (hu : Step c D i u E) (hv : Step c D i v F) : Step c D i (u*v) (E+F) := by
  refine ⟨mul_mem hu.1 hv.1,fun j hj => ?_⟩
  rw [hv.project hu.1 j hj,hu.2 _ hj]
  split <;> simp [add_comm]

theorem step_prod {m : ℕ} (a : Fin m → G) (x : Fin m → L)
    (h : ∀ j, Step c D i (a j) (x j)) :
    Step c D i (List.ofFn a).prod (∑ j, x j) := by
  induction m with
  | zero => simp only [List.ofFn_zero,List.prod_nil,Finset.univ_eq_empty,Finset.sum_empty]; exact step_one _ _ _
  | succ m ih =>
    rw [List.ofFn_succ,List.prod_cons,Fin.sum_univ_succ]
    exact (h 0).mul (ih (fun j => a j.succ) (fun j => x j.succ) (fun j => h j.succ))

/-- Lift a vector with positive weights by correcting each weight in order. -/
theorem exists_conj (hstep : ∀ i : ℤ, 0 < i → ∀ F ∈ dynWeightSpace c i,
      ∃ v, Step c D i v F)
    (hE : ∀ j ≤ 0, P c j E = 0) : ∃ u ∈ U c, Ad u D = D + E := by
  have aux (n : ℕ) : ∃ u ∈ U c, ∀ j ≤ (n : ℤ), P c j (Ad u D - D) = P c j E := by
    induction n with
    | zero =>
      refine ⟨1,one_mem _,fun j hj => ?_⟩
      rw [map_one,one_apply_eq_self,sub_self,map_zero,hE _ (by omega)]
    | succ n ih =>
      obtain ⟨u,hu,h⟩ := ih
      let i : ℤ := n + 1
      obtain ⟨v,hv⟩ := hstep i (by omega) (P c i (E - (Ad u D - D)))
        ((mem_dynWeightSpace_iff _ _ _).mpr (by rw [pdWeightProj_comp,ite_eq_left rfl]))
      refine ⟨u*v,mul_mem hu hv.1,fun j hj => ?_⟩
      rw [hv.project hu j (by omega)]
      split
      · subst j; rw [map_sub,sub_add_cancel]
      · rw [zero_add,h _ (by omega)]
  obtain ⟨S,hS⟩ := exists_finset_pdWeightProj_eq_zero c
  obtain ⟨n,hn⟩ := S.finite_toSet.bddAbove
  obtain ⟨u,hu,h⟩ := aux n.toNat
  refine ⟨u,hu,sub_eq_iff_eq_add'.mp (sub_eq_zero.mp
    (eq_zero_of_forall_pdWeightProj_eq_zero c ?_))⟩
  intro i
  by_cases hi : i ∈ S
  · have : i ≤ n := hn hi
    rw [map_sub,h i (by omega),sub_self]
  exact hS _ i hi

end LieCorrection
end AlgebraicGeometry.GroupScheme
