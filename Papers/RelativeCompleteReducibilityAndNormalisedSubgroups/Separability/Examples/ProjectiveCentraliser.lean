import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.TorusDimension
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.TrivialCentralisers

/-! # The centre and Lie algebra in Remarks 5.2 and 5.3 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

variable {k B : Type u} [Field k] [IsAlgClosed k] [CharP k 2] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] [IsDomain B]
variable {q : B →ₐc[k] GLHopf k (Fin 2)} (hq : IsCentreQuotient q)
local notation "I" => pushIdeal (k := k) (B := B) q (glTorusIdeal k 2)
local notation "N" => normaliserPoints k I
local notation "J" => vanishingIdeal k B N
local notation "π" => kPointsPullHom (k := k) q
local notation "Pt" => WithConv (B →ₐ[k] k)
local notation "L" => pointDerivationKill (k := k) J

include hq

omit [CharP k 2] in
theorem maximal : IsMaxTorusIdeal k B I :=
  hq.isMaxTorusIdeal_pushIdeal (glHopf_isReductive k 2) _ (isMaxTorusIdeal_glTorus k 2)

theorem centralizer_bot : centralizer (N : Set Pt) = ⊥ :=
  centralizer_normaliser_eq_bot (hq.isReductive (glHopf_isReductive k 2)) I (maximal hq)
    (swap_mem hq) (fun _ hx => inverts hq hx)

omit [CharP k 2] in
theorem lie_line : Module.finrank k L = 1 := by
  rw [lie_normaliser_eq_torus (hq.isReductive (glHopf_isReductive k 2)) I (maximal hq)]
  exact line_dim I (torus_dim hq)

theorem lie_trivial : L ≤ lieFixed N := by
  rw [lie_normaliser_eq_torus (hq.isReductive (glHopf_isReductive k 2)) I (maximal hq)]
  exact normaliser_fixes I (maximal hq) (torus_dim hq) (swap_mem hq)
    (by rw [← map_mul,swap_sq,map_one]) (fun _ hx => two_cosets hq hx)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo
