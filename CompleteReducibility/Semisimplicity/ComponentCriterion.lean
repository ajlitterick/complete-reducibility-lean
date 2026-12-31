import AlgGroups.Structure.Kempf.RationalPullback
import ReductiveReps.ComponentAveraging
import ReductiveReps.Weights.Linearise
import CompleteReducibility.CharZeroCR
import CompleteReducibility.SerreRankBound.Classical.SmallModules

/-! # Semisimplicity on the identity component and averaging

Semisimplicity on a reductive identity component followed by averaging.
These are the characteristic-zero and small-dimension inputs to §4.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    {W : Type*} [AddCommGroup W] [Module k W]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
variable {ρ : Representation k (WithConv (A →ₐ[k] k)) W}

variable [Algebra.FiniteType k A] [FiniteDimensional k W]

/-- Weyl's theorem in terms of rational representations on the group of points. -/
theorem IsRational.semisimple_charZero [CharZero k] [IsDomain A]
    (hρ : IsRational ρ) (hr : IsReductive k (Spec[k] A)) :
    ρ.IsSemisimpleRepresentation := by
  refine ⟨fun E => ?_⟩
  obtain ⟨N,hN,hc⟩ := (hasComplements_of_charZero k A hr).exists_isCompl hρ
    E.toSubmodule fun g v hv => E.apply_mem_toSubmodule g hv
  refine ⟨⟨N,fun g v hv => hN g v hv⟩,?_⟩
  rw [isCompl_iff,disjoint_iff,codisjoint_iff] at hc ⊢
  exact ⟨Subrepresentation.toSubmodule_injective hc.1,Subrepresentation.toSubmodule_injective hc.2⟩

/-- Jantzen's theorem in the same form, with no choice of basis in the statement. -/
theorem IsRational.semisimple_small [IsDomain A] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hρ : IsRational ρ) (hr : IsReductive k (Spec[k] A)) (hw : Module.finrank k W ≤ p) :
    ρ.IsSemisimpleRepresentation := by
  let b := Module.finBasis k W
  obtain ⟨f,hf⟩ := exists_glHopf hρ b
  have h := (stdComodule f).isSemisimpleRepresentation_of_finrank_le p hr (by simpa using hw)
  exact h.of_injective b.equivFun.toLinearMap b.equivFun.injective fun g v => (hf g v).symm

variable {Y : Subgroup (WithConv (A →ₐ[k] k))}

omit [FiniteDimensional k W] in
/-- Pass from the connected component to the whole group by averaging. -/
theorem semisimple_of_component (hY : IsZariskiClosedPoints Y)
    (hi : ((V (closureIdentityIdeal Y)).relIndex Y : k) ≠ 0)
    (h : Representation.IsSemisimpleRepresentation (ρ.comp (inc (closureIdentityIdeal Y)))) :
    (ρ.restrict Y).IsSemisimpleRepresentation := by
  let J := closureIdentityIdeal Y
  have eq : (inc J).range = V J := by
    rw [MonoidHom.range_eq_map, map_top_pull_mk_eq_killSubgroup]
  refine Representation.isSemisimpleRepresentation_restrict_of_relIndex_ne_zero
    (fun _ hx => mem_of_mem_killSubgroup_closureIdentityIdeal hY hx) hi
    (h.of_same_operators ?_ ?_)
  · exact fun g => ⟨⟨inc J g,eq.le ⟨g,rfl⟩⟩,rfl⟩
  · intro g
    obtain ⟨x,hx⟩ := eq.ge g.2
    exact ⟨x,congrArg ρ hx⟩

/-- The forward characteristic-zero part of Serre's semisimplicity criterion. -/
theorem IsRational.semisimple_restrict_charZero [CharZero k] (hρ : IsRational ρ)
    (hr : IsReductive k (Spec[k] A)) (hY : IsZariskiClosedPoints Y)
    (hc : IsGCompletelyReducible k A (Y.map (ev A).toMonoidHom)) :
    (ρ.restrict Y).IsSemisimpleRepresentation := by
  have : IsDomain (A ⧸ closureIdentityIdeal Y) := isDomain_closureIdentityIdeal Y
  refine semisimple_of_component hY ?_ ((hρ.comp_pull _).semisimple_charZero
    (isReductive_closureIdentity_of_isGCompletelyReducible hr hc))
  have hy : V (vanishingIdeal k A Y) = Y :=
    le_antisymm (fun x hx => hY x ((mem_killSubgroup_iff _ x).1 hx)) (le_killSubgroup_vanishingIdeal Y)
  have hi := relIndex_closureIdentity_ne_zero Y
  rw [hy] at hi
  exact Nat.cast_ne_zero.2 hi

end AlgebraicGeometry.GroupScheme
