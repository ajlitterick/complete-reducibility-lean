import AlgGroups.Structure.Lie.Separability.GeneralLinear
import AlgGroups.Structure.Lie.Separability.SplitDifferential
import ReductiveReps.Separability.TraceModule
import ReductiveReps.Weights.Linearise

/-! # Nondegenerate trace forms and smooth centralisers

The trace pairing identifies the Lie algebra with its dual. Restricting
the trace pairing on endomorphisms to the image of the differential
therefore gives an equivariant projection back to the Lie algebra. -/

open AlgebraicGeometry WithConv
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] [_root_.IsReduced B]
local notation:max "P" S:max => WithConv (S →ₐ[k] k)
local notation:max "L" S:max => PointDerivation k S
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable {n : ℕ}

section Differential

variable (f : B →ₐc[k] A)
  {ρ : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k)}
  {σ : Representation k (WithConv (B →ₐ[k] k)) (Fin n → k)}
  (hρ : IsRational ρ) (hσ : IsRational σ)

private theorem trace_pull (h : ∀ g, ρ g = σ (pull f g)) (x y : L A) :
    hσ.traceForm (PointDerivation.map f x) (PointDerivation.map f y) =
      hρ.traceForm x y := by
  have eq (d : L A) : hσ.lie (PointDerivation.map f d) = hρ.lie d := by
    apply LinearMap.ext
    intro v
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff k]
    intro t
    rw [map_sub,sub_eq_zero,hσ.lie_apply,hρ.lie_apply,hσ.dual_act,hρ.dual_act]
    have e : f (hσ.mcoeff t v) = hρ.mcoeff t v := by
      apply eq_of_forall_point (k := k)
      intro g
      change (pull f g).ofConv (hσ.mcoeff t v) = _
      rw [hσ.mcoeff_apply,hρ.mcoeff_apply,h]
    exact congrArg d e
  rw [hσ.traceForm_apply,eq,eq,hρ.traceForm_apply]

private theorem retract_of_trace (h : ∀ g, ρ g = σ (pull f g)) (hnd : hρ.traceForm.Nondegenerate)
    (hσ : IsRational σ) :
    ∃ r : L B →ₗ[k] L A, Function.LeftInverse r (PointDerivation.map f) ∧
      ∀ g : P A, ∀ x : L B, r (Ad (pull f g) x) = Ad g (r x) := by
  let T := hσ.traceForm.compl₁₂ LinearMap.id (PointDerivation.map f)
  let r := (hρ.traceForm.toDual hnd).symm.toLinearMap.comp T
  have hr (x : L B) (y : L A) :
      hρ.traceForm (r x) y = hσ.traceForm x (PointDerivation.map f y) :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) (T x) y
  have extB {x y : L A} (he : ∀ z, hρ.traceForm x z = hρ.traceForm y z) : x = y :=
    (hρ.traceForm.toDual hnd).injective (LinearMap.ext he)
  refine ⟨r,fun x => extB fun y => (hr _ y).trans (trace_pull f hρ hσ h x y),?_⟩
  intro g x
  apply extB
  intro z
  obtain ⟨y,rfl⟩ := (Ad g).surjective z
  rw [hr,hρ.traceForm_Ad,hr,PointDerivation.map_Ad]
  exact hσ.traceForm_Ad (pull f g) x _

end Differential

theorem separable_of_trace (h : HasTraceModule k A) (H : Subgroup (P A)) :
    IsSeparablePts H := by
  obtain ⟨m,ρ,hρ,hnd⟩ := h
  let M := GLHopf k (Fin m)
  obtain ⟨f,hf⟩ := exists_glHopf hρ (Pi.basisFun k (Fin m))
  simp only [Pi.basisFun_equivFun,LinearEquiv.refl_apply] at hf
  let σ := stdRep (BialgHom.id k M)
  have he : ∀ g, ρ g = σ (pull f g) := by
    intro g
    apply LinearMap.ext
    intro v
    funext i
    rw [hf,stdRep_apply]
    change _ = stdRep (BialgHom.id k M) (pull f g) v i
    rw [stdRep_apply]
    rfl
  obtain ⟨r,hr,heq⟩ := retract_of_trace f hρ he hnd (isRational_stdRep _)
  have := centraliser_smooth_of_retract f H r hr heq (gl_centraliser_smooth _)
  have hrad : (centraliserPtsIdeal H).IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).mpr (isReduced_of_formallySmooth (k := k))
  rw [IsSeparablePts,hrad.radical,pointDerivationKill_centraliserPtsIdeal]

end AlgebraicGeometry.GroupScheme
