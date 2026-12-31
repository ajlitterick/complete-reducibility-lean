import AlgGroups.Structure.Tori.RegularMatrix.Averaging
import AlgGroups.Structure.Tori.RegularMatrix.Direction

/-! # Curves in the union of conjugates of the torus fixed subspace -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup Polynomial
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {n : Type} [Fintype n] [DecidableEq n] (m : GLHopf k n →ₐc[k] A)
  (I : Ideal A) [I.IsHopfIdeal k]
local notation "M" => ptMatrix m
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "Mat" => Matrix n n k
local notation "V" => killSubgroup (k := k) I

def Path (D Y : Mat) : Prop :=
  ∃ Z : Matrix n n k[X], Z.map (evalRingHom 0) = Y ∧
    ∀ s : k, ∃ (g : Pt) (B : Mat), B ∈ fixed m V ∧ D + s • Z.map (evalRingHom s) = act m g B

theorem path_fixed {D Y : Mat} (hd : D ∈ fixed m V) (hy : Y ∈ fixed m V) :
    Path m I D Y := by
  have h (s : k) : (Y.map C).map (evalRingHom s) = Y := by
    ext i j
    exact eval_C
  exact ⟨Y.map C,h 0,fun s => ⟨1,_,(fixed m V).add_mem hd ((fixed m V).smul_mem s hy),
    by rw [act_one,h]⟩⟩

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)]
  (hr : IsReductive k (Spec[k] A)) (ht : IsMaxTorusIdeal k A I)
  (f : CharLattice k I → k)
local notation "D₀" => direction m I ht f
local notation "L" => rootSet I ht.isTorus

private theorem add_root {α : CharLattice k I} (hα : α ∈ L)
    {c : k} (hc : ∀ x, f (x + α) = f x + c) (hc' : c ≠ 0)
    {Y : Mat} (hy : Path m I D₀ Y) (r : k) :
    Path m I D₀ (Y + r • tangent m (rootDer I hr ht hα)) := by
  obtain ⟨Z,hz,h⟩ := hy
  let U := rootPt I hr ht hα
  let R := tangent m (rootDer I hr ht hα)
  let a := -r/c
  let Uₚ (b : k) := Matrix.of fun i j => (rootPoly m I hr ht hα i j).comp (C b * X)
  have he (b s : k) : (Uₚ b).map (evalRingHom s) = M (U (b*s)) := by
    ext i j
    change eval s ((rootPoly m I hr ht hα i j).comp (C b * X)) = _
    rw [eval_comp,eval_mul,eval_C,eval_X,rootPoly_eval]
  let Q := Uₚ a * Z * Uₚ (-a) + (r • R).map C
  have hq (s : k) : Q.map (evalRingHom s) =
      act m (U (a*s)) (Z.map (evalRingHom s)) + r • R := by
    have hi : U (-a*s) = (U (a*s))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one,← rootPt_add,neg_mul,neg_add_cancel,rootPt_zero]
    have hC : ((r • R).map C).map (evalRingHom s) = r • R := by ext; exact eval_C
    dsimp only [Q]
    rw [Matrix.map_add,Matrix.map_mul,Matrix.map_mul,he,he,hi,act_apply,hC]
    exact map_add _
  refine ⟨Q,by rw [hq,hz,mul_zero,show U 0 = 1 from rootPt_zero _ _ _ _,act_one],fun s => ?_⟩
  obtain ⟨g,B,hB,hg⟩ := h s
  refine ⟨U (a*s) * g,B,hB,?_⟩
  have ha : c * (a*s) = -(s*r) := by dsimp [a]; field_simp
  rw [hq,act_mul,← hg,map_add,map_smul,direction_conj_root m I hr ht f hα hc,ha,
    neg_smul,sub_neg_eq_add,smul_add,smul_smul]
  exact (add_assoc _ _ _).symm.trans (add_right_comm _ _ _)

include hr in
theorem all_paths (c : L → k) (hc : ∀ α x, f (x + α.val) = f x + c α)
    (hn : ∀ α, c α ≠ 0) {W : Mat} (hw : W ∈ space m) : Path m I D₀ W := by
  classical
  obtain ⟨Y,hy,x,rfl⟩ := fixed_plus_tangent m I ht.isTorus hw
  obtain ⟨S,hS⟩ := exists_finset_torusWeightProj_eq_zero I ht.isTorus
  rw [← torusWeightProj_sum I ht.isTorus hS x,map_sum]
  clear hS hw
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    rw [Finset.sum_empty,add_zero]
    exact path_fixed m I (direction_mem m I hr ht f c hc) hy
  | @insert α S hα ih =>
    rw [Finset.sum_insert hα]
    let y := torusWeightProj I ht.isTorus α x
    have h := torusWeightProj_mem_pdWeightSpace I ht.isTorus α x
    by_cases hz : α = 0
    · subst α
      have hm : tangent m y ∈ fixed m V := by
        refine ⟨tangent_mem m _,fun g hg => ?_⟩
        rw [← tangent_ad,Ad_of_mem_pdWeightSpace I ht.isTorus g
          ((mem_killSubgroup_iff _ _).mp hg) h]
        change tangent m ((_ : Multiplicative (CharLattice k I) →* k) 1 • _) = _
        rw [map_one,one_smul]
      rw [← add_assoc]
      exact ih _ ((fixed m V).add_mem hy hm)
    by_cases hb : pdWeightSpace I ht.isTorus α = ⊥
    · rw [hb,Submodule.mem_bot] at h
      rw [h,map_zero,zero_add]
      exact ih _ hy
    have ha : α ∈ L := ⟨hz,hb⟩
    rw [pdWeightSpace_eq_span_rootDer I hr ht ha] at h
    obtain ⟨r,hr'⟩ := Submodule.mem_span_singleton.mp h
    rw [← hr',map_smul,add_comm (r • _),← add_assoc]
    exact add_root m I hr ht f ha (hc ⟨α,ha⟩) (hn ⟨α,ha⟩) (ih _ hy) r

end AlgebraicGeometry.GroupScheme.StableTorus
