import AlgGroups.LinearAlgebra.Projections.SplittingFamily
import AlgGroups.LinearAlgebra.Projections.ProjectionPairs
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Endomorphisms preserving an arbitrary family of submodules -/

namespace Submodule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

def preservingAlgebra (F : Set (Submodule R V)) : Subalgebra R (Module.End R V) where
  carrier := {a | ∀ Y ∈ F, ∀ x ∈ Y, a x ∈ Y}
  algebraMap_mem' r := fun Y _ _ hx => Y.smul_mem r hx
  add_mem' ha hb := fun Y hy x hx => Y.add_mem (ha Y hy x hx) (hb Y hy x hx)
  mul_mem' ha hb := fun Y hy x hx => ha Y hy _ (hb Y hy x hx)

lemma projection_mem_preservingAlgebra (h : IsCompl U W) :
    U.projection W h ∈ preservingAlgebra F ↔ SplitsAcross F U W := by
  exact forall_congr' fun _ => forall_congr' fun _ => projection_preserves_iff h

lemma retractsIn_preservingAlgebra_iff :
    U.RetractsIn (preservingAlgebra F) ↔ ∃ W, IsCompl U W ∧ SplitsAcross F U W := by
  simp only [RetractsIn,SetLike.mem_coe,projection_mem_preservingAlgebra,exists_prop]

lemma retractsIn_preservingAlgebra_of_chain {k E : Type*} [Field k]
    [AddCommGroup E] [Module k E] {A : Set (Submodule k E)}
    (X : Submodule k E) (hf : A.Finite) (hc : IsChain (· ≤ ·) A) :
    X.RetractsIn (preservingAlgebra A) :=
  retractsIn_preservingAlgebra_iff.mpr (exists_complement_splitting X hf hc)

variable {S : Set (Module.End R V)}

/-- Direct summands in the category of modules equipped with a
prescribed family of operators. -/
def InvariantFor (S : Set (Module.End R V)) (U : Submodule R V) : Prop :=
  ∀ a ∈ S, ∀ x ∈ U, a x ∈ U

lemma projection_mem_centralizer (h : IsCompl U W) :
    U.projection W h ∈ Subalgebra.centralizer R S ↔ InvariantFor S U ∧ InvariantFor S W := by
  simp only [Subalgebra.mem_centralizer_iff,projection_commute_iff,forall_and,InvariantFor]

lemma retractsIn_centralizer_iff :
    U.RetractsIn (Subalgebra.centralizer R S) ↔
      InvariantFor S U ∧ ∃ W, IsCompl U W ∧ InvariantFor S W := by
  simp only [RetractsIn,SetLike.mem_coe,projection_mem_centralizer,exists_prop]
  constructor
  · rintro ⟨W,h,hu,hw⟩
    exact ⟨hu,W,h,hw⟩
  rintro ⟨hu,W,h,hw⟩
  exact ⟨W,h,hu,hw⟩

end Submodule
