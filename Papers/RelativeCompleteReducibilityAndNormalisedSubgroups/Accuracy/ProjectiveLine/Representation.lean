import AlgGroups.Structure.Borel.ConjugateUnion

/-! # Translation of the projective line in Remark 2.3

The additive group acts by the transvections (x,y) ↦ (x+t y,y).
The rational two-dimensional action gives a projective transformation
over each test ring. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj Matrix TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy.ProjectiveLine

variable {k : Type u} [Field k]
local notation "V" => Fin 2 → k
local notation "Pt" => WithConv (GaHopf k →ₐ[k] k)

private noncomputable def shift : (Fin 2 → k) →ₗ[k] (Fin 2 → k) where
  toFun v := ![v 1,0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' t v := by ext i; fin_cases i <;> simp

private theorem sq_shift (v : V) : shift (shift v) = 0 := by
  ext i
  fin_cases i <;> rfl

private noncomputable def coact :
    (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] GaHopf k :=
  (TensorProduct.mk k (Fin 2 → k) (GaHopf k)).flip 1 +
    ((TensorProduct.mk k (Fin 2 → k) (GaHopf k)).flip (GaHopf.X k)) ∘ₗ shift

private theorem coact_apply (v : V) :
    coact v = v ⊗ₜ[k] (1 : GaHopf k) + shift v ⊗ₜ[k] GaHopf.X k := rfl

variable (k) in
/-- The two-dimensional translation representation as a comodule. -/
noncomputable def translation : Comodule k (GaHopf k) (Fin 2 → k) where
  coact := coact
  coassoc := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,coact_apply,map_add,
      LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,sq_shift,TensorProduct.zero_tmul,
      add_zero,TensorProduct.add_tmul,TensorProduct.assoc_tmul,GaHopf.comul_X,
      TensorProduct.tmul_add,Bialgebra.comul_one,Algebra.TensorProduct.one_def,add_assoc]
  counit := by
    apply LinearMap.ext
    intro v
    simp [coact_apply,TensorProduct.rid_tmul]

private theorem translation_apply (g : Pt) (v : V) :
    (translation k).toAutHom g v = v + g.ofConv (GaHopf.X k) • shift v := by
  change (translation k).evalEnd g.ofConv v = _
  simp [Comodule.evalEnd,translation,coact_apply,TensorProduct.rid_tmul]

variable (k) in
/-- The additive group is unipotent, as seen in its faithful representation. -/
theorem ga_unipotent [IsAlgClosed k] : IsUnipotent k (Ga k) := by
  have : Algebra.FiniteType k (GaHopf k) := by
    change Algebra.FiniteType k (Polynomial k)
    infer_instance
  have : IsDomain (GaHopf k) := by
    change IsDomain (Polynomial k)
    infer_instance
  have hi : Function.Injective (translation k).toAutHom := by
    intro x y h
    apply WithConv.ofConv_injective
    apply GaHopf.algHom_ext
    have he := congrArg (fun e : V ≃ₗ[k] (Fin 2 → k) => e ![0,1] 0) h
    change (translation k).toAutHom x ![0,1] 0 = (translation k).toAutHom y ![0,1] 0 at he
    simpa [translation_apply,shift] using he
  apply isUnipotent_iff_forall_isUnipotentPoint.mpr
  intro x
  apply (isUnipotentPoint_iff_of_faithful _ hi _).mpr
  refine ⟨2,?_⟩
  rw [sq]
  apply LinearMap.ext
  intro v
  simp [translation_apply,sq_shift]

/-- The point [0:1] moves to [t:1] under the group element t. -/
theorem moves_origin (g : Pt) :
    (translation k).toAutHom g ![0,1] = ![g.ofConv (GaHopf.X k),1] := by
  ext i
  fin_cases i <;> simp [translation_apply,shift]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy.ProjectiveLine
