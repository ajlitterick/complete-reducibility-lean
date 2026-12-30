import Papers.OnRelativeCompleteReducibility.G2.Roots.MaxTorus

/-! # Tangent equations for the null columns -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]

noncomputable def column (k : Type u) [Field k] (j : Fin 7) : V (GLHopf k (Fin 7)) :=
  fun i => glX k (Fin 7) i j

lemma column_quad (j : Fin 7) (hj : j ≠ 3) : q (column k j) ∈ formIdeal k := by
  rw [formIdeal,matrixGroupIdeal,mem_vanishingIdeal_iff]
  rintro _ ⟨g,hg,rfl⟩
  change Preserves (act (ofMatrix k g)) at hg
  have hp := hg.quad (axis k j)
  rw [act_matrix,axis,Matrix.mulVec_single_one] at hp
  have he : q (Pi.single j (1 : k)) = 0 := by
    fin_cases j <;> first | exact (hj rfl).elim | simp [q]
  rw [he] at hp
  change (GLHopf.glPoint g).ofConv (q (column k j)) = 0
  have hx (i : Fin 7) : (GLHopf.glPoint g).ofConv (column k j i) =
      (g : Matrix (Fin 7) (Fin 7) k) i j := by
    rw [column,← pointsEquiv_apply_entry,GLHopf.pointsEquiv_glPoint]
  simpa only [q,map_add,map_pow,map_mul,hx,Matrix.col_apply] using hp

lemma lie_column {X : Matrix (Fin 7) (Fin 7) k} (h : InLieOf (formIdeal k) X)
    (j : Fin 7) (hj : j ≠ 3) : B (axis k j) (X.col j) = 0 := by
  have he := h _ (column_quad j hj)
  have hd (i : Fin 7) : PointDerivation.glOfMatrix X (column k j i) = X i j := by
    exact congrFun (congrFun (PointDerivation.glToMatrix_glOfMatrix X) i) j
  have hc (i : Fin 7) : Coalgebra.counit (R := k) (column k j i) = axis k j i := by
    rw [axis_apply]
    exact counit_map_glX (BialgHom.id k (GLHopf k (Fin 7))) i j
  simp only [q,pow_two,map_add,PointDerivation.apply_mul,hc,hd] at he
  simp only [B,Matrix.col_apply]
  linear_combination he

/-- The doubled short weights cannot occur, including in characteristic two. -/
lemma lie_anti_diagonal {X : Matrix (Fin 7) (Fin 7) k} (h : InLieOf (formIdeal k) X)
    (j : Fin 7) (hj : j ≠ 3) : X j.rev j = 0 := by
  have he := lie_column h j hj
  fin_cases j <;> first | exact (hj rfl).elim | simpa [B,Fin.rev] using he

end SplitG2
