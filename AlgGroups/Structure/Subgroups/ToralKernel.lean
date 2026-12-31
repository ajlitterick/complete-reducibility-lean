import AlgGroups.Structure.FixedPoints.CentraliserE
import AlgGroups.Structure.Radical.ImageReductive

/-! # Contracting elements of a normal subgroup with toral identity component

Following a contracting element along the cocharacter to the identity
places it in the toral identity component. The element is then both
semisimple and unipotent, hence trivial. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

/-- If the identity component of the closure of a normal subgroup is a torus,
the subgroup meets every U(c) trivially. -/
theorem uni_kernel {Γ : Subgroup (Pt A)} [hn : Γ.Normal]
    (hT : IsTorusIdeal k A (closureIdentityIdeal Γ))
    (c : Cocharacter k (Spec[k] A)) {u : Pt A} (hu : u ∈ uniSubgroup k k c) (hk : u ∈ Γ) :
    u = 1 := by
  let f := (orbitHom k k c u).ofConv
  let P := RingHom.ker f.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hev (t : kˣ) (a) : laurentEvalT k t (f a) =
      (cocharEval c t * u * (cocharEval c t)⁻¹).ofConv a := by
    rw [← convPost_laurentEvalT_orbitHom c t u,convPost_ofConv_apply]
  have hP : vanishingIdeal k A Γ ≤ P := by
    intro a ha
    change f a = 0
    apply eq_zero_of_forall_laurentEvalT_eq_zero
    intro t
    rw [hev]
    exact ha _ (hn.conj_mem u hk _)
  have h1 : KillsIdeal k A P (1 : Pt A) := by
    intro a ha
    have h := orbitHom_coeff k k c u a 0
    rw [show f a = 0 from ha,((mem_uniSubgroup_iff k k c u).mp hu).2 a] at h
    exact h.symm
  refine eq_one_of_isSemisimplePoint_of_isUnipotentPoint
    (isSemisimplePoint_of_killsIdeal_isTorus _ hT.isTorus ?_)
    (isUnipotentPoint_of_mem_uniSubgroup c hu)
  intro a ha
  have h := hev 1 a
  rw [show f a = 0 from closureIdentityIdeal_le Γ P hP h1 ha,map_zero,
    cocharEval_one,inv_one,one_mul,mul_one] at h
  exact h.symm

end AlgebraicGeometry.GroupScheme
