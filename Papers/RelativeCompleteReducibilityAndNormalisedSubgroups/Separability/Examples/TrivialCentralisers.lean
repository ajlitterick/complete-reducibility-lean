import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.FixedLine

/-! # Nonseparability in the ambient group and in the subgroup itself -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "L" J:max => pointDerivationKill (k := k) J
local notation:max "inc" J:max => kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)

theorem not_separable (H : Subgroup (Pt B))
    (hc : centralizer (H : Set (Pt B)) = ⊥) {V : Submodule k (PointDerivation k B)}
    (hd : Module.finrank k V = 1) (hf : V ≤ lieFixed H) : ¬ IsSeparablePts H := by
  intro h
  rw [IsSeparablePts,radical_centraliserPtsIdeal_eq_vanishingIdeal,hc,
    lie_finite _ (by simp)] at h
  rw [← h] at hf
  rw [bot_unique hf,finrank_bot] at hd
  exact Nat.zero_ne_one hd

variable (J : Ideal B) [J.IsHopfIdeal k] (H : Subgroup (WithConv (B →ₐ[k] k)))
  (he : (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)).range = H) (hc : centralizer (H : Set (WithConv (B →ₐ[k] k))) = ⊥)
  (hf : pointDerivationKill (k := k) J ≤ lieFixed H)

omit [IsAlgClosed k] [Algebra.FiniteType k B] in
include he hc in
theorem centre_trivial : center (Pt (B ⧸ J)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have hz : inc J x ∈ centralizer (H : Set (Pt B)) := by
    rw [← he]
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y,rfl⟩
    rw [← map_mul,← map_mul,mem_center_iff.mp hx]
  rw [hc,mem_bot,← map_one (inc J)] at hz
  exact mem_bot.mpr (kPointsPullHom_mk_injective J hz)

include he hf in
theorem fixes_self [_root_.IsReduced (B ⧸ J)] : lieFixed (⊤ : Subgroup (Pt (B ⧸ J))) = ⊤ := by
  apply top_unique
  intro x _ g _
  apply subgroupLieMap_injective J
  rw [subgroupLieMap_Ad]
  exact hf ((range_subgroupLieMap (k := k) J).le ⟨x,rfl⟩) _ (he.le ⟨g,rfl⟩)

theorem not_separable_self (hz : center (Pt (B ⧸ J)) = ⊥)
    (hd : Module.finrank k (PointDerivation k (B ⧸ J)) = 1)
    (ht : lieFixed (⊤ : Subgroup (Pt (B ⧸ J))) = ⊤) : ¬ IsSeparablePts (⊤ : Subgroup (Pt (B ⧸ J))) := by
  apply not_separable _ _ (V := ⊤) _ ht.ge
  · rw [coe_top,centralizer_univ,hz]
  · rw [finrank_top,hd]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo
