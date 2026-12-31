import AlgGroups.Structure.Classical.Linear

/-! # SL₂ and its diagonal torus in the checks of §§2 and 4 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "T" => slTorusIdeal k 1
local notation "D" => killSubgroup (k := k) T
local notation "q" => Bialgebra.Quotient.mkBialgHom (R := k) S

/-- The matrix of a geometric point of SL₂. -/
noncomputable def mat : Pt →* Matrix.GeneralLinearGroup (Fin 2) k :=
  (GLHopf.pointsEquiv k k (Fin 2)).toMonoidHom.comp (kPointsPullHom q)

omit [IsAlgClosed k] in
theorem mat_injective : Function.Injective (mat (k := k)) :=
  (GLHopf.pointsEquiv k k (Fin 2)).injective.comp (kPointsPullHom_mk_injective S)

omit [IsAlgClosed k] in
theorem exists_point (g : Matrix.GeneralLinearGroup (Fin 2) k) (hg : g.val.det = 1) :
    ∃ x : Pt, mat x = g := by
  obtain ⟨x,hx⟩ := exists_kPointsPullHom_mk_eq S
    (killsIdeal_matrixGroupIdeal_of_mem ((mem_slGroup_iff k g).mpr hg))
  exact ⟨x,by rw [mat,MonoidHom.comp_apply,hx,MulEquiv.coe_toMonoidHom,
    GLHopf.pointsEquiv_glPoint]⟩

omit [IsAlgClosed k] in
theorem mat_mem (x : Pt) : mat x ∈ slGroup k (Fin 2) := by
  apply mem_slGroup_of_kills k (slIdeal_le_slGroupIdeal k _)
  rw [mat,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,glPoint_pointsEquiv]
  exact killsIdeal_kPointsPullHom_mk S x

theorem diagonal (x : Pt) : x ∈ D ↔ (mat x).val 0 1 = 0 ∧ (mat x).val 1 0 = 0 := by
  have he : GLHopf.glPoint (mat x) = kPointsPullHom q x := glPoint_pointsEquiv _
  rw [mem_killSubgroup_iff,slTorusIdeal,killsIdeal_map_mk_iff,← he]
  constructor
  · intro h
    exact ⟨eq_zero_of_killsIdeal_wtTorusIdeal h (by decide),
      eq_zero_of_killsIdeal_wtTorusIdeal h (by decide)⟩
  · rintro ⟨h,h'⟩
    apply (isLinearSplit_sl k 1).torus_of_diagonal _ (mat_mem x)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h | exact h' | exact (hij rfl).elim

omit [IsAlgClosed k] in
theorem upper_transvection (t : k) :
    ∃ g : Pt, (mat g).val = !![1,t;0,1] ∧ (mat g⁻¹).val = !![1,-t;0,1] := by
  let h : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨g,hg⟩ := exists_point (transvectionGL h t) (det_transvectionGL h t)
  refine ⟨g,?_,?_⟩
  · rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transvectionGL,Matrix.transvection]
  · rw [map_inv,hg]
    change Matrix.transvection (0 : Fin 2) 1 (-t) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
