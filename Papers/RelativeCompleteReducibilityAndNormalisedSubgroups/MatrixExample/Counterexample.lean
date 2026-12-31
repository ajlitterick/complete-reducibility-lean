import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Flag
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Normaliser

/-! # The line stabiliser and its radical in Example 4.10 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open FlagParabolics «GL» Orth

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
local notation:max "A" => GLHopf k n
local notation:max "SOₛ" I:max => ClosedSubgroupScheme.ofHopfIdeal k A I
local notation:max "X" I:max => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A (SOₛ I)) (baseSpec k)
local notation:max "U" a:max => unipotentRadicalOfPoints (stabiliser k a)

/-- All assertions of Example 4.10. Coordinates `a` and `b` are opposite
isotropic vectors. The line and perpendicular, both parabolic subgroups,
and the radical are specified in the natural representation. -/
structure Example410 (I : Ideal A) [I.IsHopfIdeal k] (q : QuadraticForm k (n → k))
    (a b : n) : Prop where
  actor_reductive : IsReductive k (Spec[k] (A ⧸ I))
  actor_connected : (SOₛ I).identityComponent k A = SOₛ I
  singular : ∀ u ∈ line k a, q u = 0
  perpendicular : ∀ v, v ∈ levelGE k (flagWeight a b) 0 ↔
    ∀ u ∈ line k a, QuadraticMap.polar q u v = 0
  line_parabolic : stabiliser k a = flagStab {line k a}
  connected : IsConnectedClosedPoints ((stabiliser k a).comap
      (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)
  irreducible : IsRelativelyGIrreducible k A (SOₛ I) (stabiliser k a)
  completely_reducible : IsRelativelyGCompletelyReducible k A (SOₛ I) (stabiliser k a)
  radical : ∀ g : Matrix.GeneralLinearGroup n k, ofMatrix k g ∈ U a ↔
    ∀ i j, i ≠ a ∨ j = a → g.val i j = if i = j then 1 else 0
  normal : U a ≤ stabiliser k a ∧ ∀ g ∈ stabiliser k a, ∀ h ∈ U a, g * h * g⁻¹ ∈ U a
  flag_parabolic : flagParabolic k a b = flagStab {line k a,levelGE k (flagWeight a b) 0}
  factors : CocharFactorsThrough I (cocharOfWeights k (flagWeight a b))
  radical_le : U a ≤ unipotentRadicalOfPoints (flagParabolic k a b)
  radical_not_cr : ¬ IsRelativelyGCompletelyReducible k A (SOₛ I) (U a)
  shear_mem : ofMatrix k (shear k a) ∈ U a
  diagonal : ∃ (t : kˣ) (D : Matrix.GeneralLinearGroup n k),
    (t : k)⁻¹ ≠ t ∧ D.val = Matrix.diagonal (fun i => (t : k) ^ flagWeight a b i) ∧
    ofMatrix k D ∈ (SOₛ I).pointsSubgroup (baseSpec k) ∧
    ofMatrix k (shear k a) * ofMatrix k D * (ofMatrix k (shear k a))⁻¹ ∉
      (SOₛ I).pointsSubgroup (baseSpec k)
  radical_not_normalising : ¬ U a ≤ normalizer (X I)
  not_normalising : ¬ stabiliser k a ≤ normalizer (X I)
  radical_not_centralising : ¬ U a ≤ centralizer (X I)

theorem example_of_orthogonal (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hI : IsReductive k (Spec[k] (A ⧸ I))) {a b : n} (hab : a ≠ b)
    (hr : IsRelativelyGIrreducible k A (SOₛ I) (stabiliser k a))
    (hc : CocharFactorsThrough I (cocharOfWeights k (flagWeight a b)))
    (q : QuadraticForm k (n → k))
    (hq : ∀ r s : k, q (r • Pi.single a (1 : k) + s • Pi.single b (1 : k)) = r * s)
    (ho : ∀ g, KillsIdeal k A I (GLHopf.glPoint g) → g ∈ oGroup k n q)
    (hs : ∀ u ∈ line k a, q u = 0)
    (hp : ∀ v, v ∈ levelGE k (flagWeight a b) 0 ↔
      ∀ u ∈ line k a, QuadraticMap.polar q u v = 0) : Example410 I q a b := by
  obtain ⟨t,D,ht,hd,hD,hx⟩ := shear_not_normalising I hab hc q hq ho
  obtain ⟨hu,hh,hz⟩ := not_normalising I a hD hx
  exact ⟨hI,identityComponent_eq_of_domain I,hs,hp,line_stabiliser a,stabiliser_connected a,hr,
    hr.isRelativelyGCompletelyReducible,mem_radical_iff a,radical_normal a,flag_eq a b,hc,
    radical_flag a b,not_cr_of_contracting I _ hc _ (radical_flag a b)
      (shear_mem_radical a) (shear_point_ne_one hab),shear_mem_radical a,
    ⟨t,D,ht,hd,hD,hx⟩,hu,hh,hz⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
