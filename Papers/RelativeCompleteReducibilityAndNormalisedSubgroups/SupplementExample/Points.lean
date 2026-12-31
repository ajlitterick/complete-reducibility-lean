import AlgGroups.Structure.Classical.Linear

/-! # The SL₃ factor of the extension in Remark 3.2

Work with the reduced coordinate algebra used by the classification of the
classical groups. We need its matrix description also over the reduced
algebras of the charts and of their products.
-/

open AlgebraicGeometry WithConv
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

abbrev SL (R : Type u) [CommRing R] := Matrix.SpecialLinearGroup (Fin 3) R

noncomputable abbrev Coord (k : Type u) [Field k] :=
  GLHopf k (Fin 3) ⧸ slGroupIdeal k (Fin 3)

variable {k R S : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

noncomputable def matrix (x : Coord k →ₐ[k] R) : SL R :=
  SLHopf.pointsEquiv k R (Fin 3) (toConv (x.comp (Ideal.Quotient.factorₐ k
    (slIdeal_le_slGroupIdeal k (Fin 3)))))

theorem matrix_entry (x : Coord k →ₐ[k] R) (i j : Fin 3) :
    (matrix x).val i j = x (Ideal.Quotient.mk _ (glX k (Fin 3) i j)) := rfl

theorem matrix_inj : Function.Injective (matrix (k := k) (R := R)) := by
  intro x y h
  apply Ideal.Quotient.algHom_ext
  apply glHopf_algHom_ext
  intro i j
  exact congrArg (fun m : SL R => m.val i j) h

theorem matrix_map (f : R →ₐ[k] S) (x : Coord k →ₐ[k] R) :
    matrix (f.comp x) = Matrix.SpecialLinearGroup.map f.toRingHom (matrix x) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rfl

variable [IsAlgClosed k] [Algebra.FiniteType k R] [_root_.IsReduced R]

theorem matrix_surj : Function.Surjective (matrix (k := k) (R := R)) := by
  intro m
  let f := ((GLHopf.pointsEquiv k R (Fin 3)).symm (Matrix.SpecialLinearGroup.toGL m)).ofConv
  have hf : ∀ i j, f (glX k (Fin 3) i j) = m.val i j := by
    intro i j
    exact congrArg (fun g : Matrix.GeneralLinearGroup (Fin 3) R => g.val i j)
      ((GLHopf.pointsEquiv k R (Fin 3)).apply_symm_apply (Matrix.SpecialLinearGroup.toGL m))
  have hz : ∀ a ∈ slGroupIdeal k (Fin 3), f a = 0 := by
    intro a ha
    apply IsNilpotent.eq_zero
    apply isNilpotent_of_forall_algHom_eq_zero (k := k)
    intro v
    let g := GLHopf.pointsEquiv k k (Fin 3) (toConv (v.comp f))
    have h : g.val = (Matrix.SpecialLinearGroup.map v.toRingHom m).val := by
      ext i j
      exact congrArg v (hf i j)
    have hg : g ∈ slGroup k (Fin 3) := (mem_slGroup_iff k _).mpr (by
      rw [h]
      exact (Matrix.SpecialLinearGroup.map v.toRingHom m).property)
    have := killsIdeal_matrixGroupIdeal_of_mem hg a ha
    rw [show GLHopf.glPoint g = toConv (v.comp f) from glPoint_pointsEquiv _] at this
    exact this
  exact ⟨Ideal.Quotient.liftₐ _ f hz, Matrix.SpecialLinearGroup.ext _ _ hf⟩

noncomputable def read : (Coord k →ₐ[k] R) ≃ SL R :=
  Equiv.ofBijective matrix ⟨matrix_inj,matrix_surj⟩

noncomputable def sPoint (m : SL R) : Coord k →ₐ[k] R := read.symm m

theorem matrix_sPoint (m : SL R) : matrix (sPoint (k := k) m) = m :=
  read.apply_symm_apply m

theorem sPoint_natural [Algebra.FiniteType k S] [_root_.IsReduced S] (f : R →ₐ[k] S) (m : SL R) :
    f.comp (sPoint m) = sPoint (Matrix.SpecialLinearGroup.map f.toRingHom m) :=
  matrix_inj (by rw [matrix_map,matrix_sPoint,matrix_sPoint])

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
