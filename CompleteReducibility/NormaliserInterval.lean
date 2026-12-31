import AlgGroups.Structure.SimpleFactors.ProjectionReductive
import AlgGroups.Structure.Subgroups.ClosedImages
import CompleteReducibility.DisconnectedKempf
import CompleteReducibility.NormaliserProduct

/-! # The interval between a subgroup and its normaliser

The absolute normaliser interval used in GLR Theorem 4.8(2).
The upper endpoint may be disconnected.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)

/-- Absolute normaliser interval. The connected normaliser lies in Y, so
Y is reductive and contains the connected centraliser. Apply the normaliser
product theorem to the whole group Y acting on itself. -/
theorem isGCompletelyReducible_of_normaliser_interval
    (hG : IsReductive k (Spec[k] A)) {X Y : Subgroup (Pt A)}
    (hX : IsGCompletelyReducible k A (X.map (ev A).toMonoidHom))
    (hY : IsZariskiClosedPoints Y) (hXY : X ≤ Y)
    (hl : V (closureIdentityIdeal (normalizer (X : Set (Pt A)))) ≤ Y)
    (hu : Y ≤ normalizer (X : Set (Pt A))) :
    IsGCompletelyReducible k A (Y.map (ev A).toMonoidHom) := by
  let J := closureIdentityIdeal (normalizer (X : Set (Pt A)))
  let I := vanishingIdeal k A Y
  have hIJ : I ≤ J := by
    rw [← vanishingIdeal_killSubgroup (k := k) J]
    exact fun _ ha _ hx => ha _ (hl hx)
  have hr : IsReductive k (Spec[k] (A ⧸ I)) := by
    refine isReductive_quotient_of_forall_isPrime_le hIJ ?_ (isReductive_normaliserIdentity hG hX)
    intro P _ _ hP
    exact closureIdentityIdeal_le _ P
      (le_trans (fun _ ha _ hx => ha _ (hu hx)) hP) (killsIdeal_one P)
  have hc : I ≤ centraliserIdentityIdeal k A (X : Set (Pt A)) := by
    rw [centraliserIdentityIdeal_eq_closureIdentityIdeal]
    exact hIJ.trans (closureIdentityIdeal_anti (centralizer_le_normalizer _))
  have hi : (pull (mkH I)).range = Y := by
    refine Eq.trans ?_ (killSubgroup_vanishingIdeal_eq hY)
    exact SetLike.ext fun y => ⟨by
      rintro ⟨x,rfl⟩
      exact (mem_killSubgroup_iff I _).mpr (killsIdeal_kPointsPullHom_mk I x),
      fun hy => exists_kPointsPullHom_mk_eq I ((mem_killSubgroup_iff I _).mp hy)⟩
  have hh := isGCompletelyReducible_sup_of_normaliser I hG hr X hX hc
    (fun m x hx => (mem_normalizer_iff.mp (hu (hi.le ⟨m,rfl⟩)) x).mp hx) ⊤ (by
      rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr
        (show Function.Surjective (ev (A ⧸ I)).toMonoidHom from Spec.mapMulEquiv.surjective)]
      exact isGCompletelyReducible_top _ _)
  rwa [Subgroup.map_top,hi,sup_eq_right.mpr hXY] at hh

end AlgebraicGeometry.GroupScheme
