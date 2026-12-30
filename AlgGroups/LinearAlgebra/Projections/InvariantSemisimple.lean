import AlgGroups.LinearAlgebra.Projections.PreservingAlgebra
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Invariant subspaces and semisimplicity of an algebra of operators -/

namespace Submodule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {B : Subalgebra R (Module.End R V)} {U W : Submodule R V}

/-- Invariance is exactly the condition for lifting an R-submodule to a B-submodule. -/
def InvariantFor.asSubmodule (h : InvariantFor B U) : Submodule B V where
  carrier := U
  add_mem' := U.add_mem
  zero_mem' := U.zero_mem
  smul_mem' b _ hx := h b.val b.property _ hx

lemma InvariantFor.restrict (h : InvariantFor B U) :
    h.asSubmodule.restrictScalars R = U := rfl

lemma invariantFor_restrict (X : Submodule B V) :
    InvariantFor B (X.restrictScalars R) :=
  fun a ha _ hx => X.smul_mem ⟨a,ha⟩ hx

lemma InvariantFor.inf (h : InvariantFor B U) (g : InvariantFor B W) :
    InvariantFor B (U ⊓ W) :=
  fun a ha x hx => ⟨h a ha x hx.1,g a ha x hx.2⟩

lemma InvariantFor.sup (h : InvariantFor B U) (g : InvariantFor B W) :
    InvariantFor B (U ⊔ W) := by
  intro a ha x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp hx
  rw [map_add]
  exact add_mem_sup (h _ ha v hv) (g _ ha w hw)

theorem semisimpleModule_iff_invariant :
    IsSemisimpleModule B V ↔ ∀ U : Submodule R V, InvariantFor B U →
      ∃ W, IsCompl U W ∧ InvariantFor B W := by
  rw [isSemisimpleModule_iff,complementedLattice_iff]
  constructor
  · intro h U hu
    obtain ⟨W,hW⟩ := h hu.asSubmodule
    exact ⟨W.restrictScalars R,(isCompl_restrictScalars_iff R (s := hu.asSubmodule) (t := W)).mpr hW,invariantFor_restrict W⟩
  intro h U
  obtain ⟨W,hc,hw⟩ := h _ (invariantFor_restrict U)
  exact ⟨hw.asSubmodule,(isCompl_restrictScalars_iff R (s := U) (t := hw.asSubmodule)).mp hc⟩

/-- The evaluation representation embeds B in a finite power of V.
Neither a field nor a free module is required. -/
theorem semisimpleRing_iff_natural [Module.Finite R V] :
    IsSemisimpleRing B ↔ IsSemisimpleModule B V := by
  refine ⟨fun _ => inferInstance,fun h => ?_⟩
  obtain ⟨m,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := V)
  let f : B →ₗ[B] (Fin m → V) :=
    { toFun := fun a i => a.val (v i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact IsSemisimpleModule.of_injective f (fun _ _ he =>
    Subtype.ext (LinearMap.ext_on_range hv (congrFun he)))

theorem semisimpleRing_iff_invariant [Module.Finite R V] :
    IsSemisimpleRing B ↔ ∀ U : Submodule R V, InvariantFor B U →
      ∃ W, IsCompl U W ∧ InvariantFor B W :=
  semisimpleRing_iff_natural.trans semisimpleModule_iff_invariant

end Submodule
