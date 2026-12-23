/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Transporter.Lift
import AlgGroups.Structure.Radical.ReductiveDecomposition
import AlgGroups.Structure.Subgroups.SubgroupClass

/-!
# Lifting fixed tangent vectors of top weight, for `J` connected reductive

A closed connected subgroup `J ≤ G(k)` whose coordinate ring `A ⧸ I(J)` is reductive satisfies
`J.IsDivisibleAbelianMulPerfect p` (`J = Z · ⁅J, J⁆` with `Z = Z(J)°(k)` commutative and divisible,
`⁅J, J⁆` perfect), by `reductive_points_structure` transported along `kPointsPullHom`. Hence the
hypothesis of `mem_lieCentraliserRed_of_top_weight` can be replaced by "`J` connected reductive".

## Main results

* `isDivisibleAbelianMulPerfect_of_isReductive`.
* `mem_lieCentraliserRed_of_top_weight_of_isReductive`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped commutatorElement

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A closed connected reductive subgroup `J ≤ G(k)` satisfies `J = Z · ⁅J, J⁆` with `Z` commutative
and divisible and `⁅J, J⁆` perfect. -/
theorem isDivisibleAbelianMulPerfect_of_isReductive {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (J : Subgroup (WithConv (A →ₐ[k] k)))
    (hJ : IsConnectedClosedPoints J)
    (hred : IsReductive k (Spec[k] (A ⧸ vanishingIdeal k A J)))
    {p : ℕ} (hp : p ≠ 0) : J.IsDivisibleAbelianMulPerfect p := by
  set I := vanishingIdeal k A J with hI
  have : I.IsPrime := hJ.2
  have : IsDomain (A ⧸ I) := Ideal.Quotient.isDomain I
  have : Algebra.FiniteType k (A ⧸ I) := inferInstance
  obtain ⟨hcomm, hdiv, hsup, hperf⟩ := reductive_points_structure hred
  set π := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) with hπ
  have hrange : π.range = J := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      exact hJ.1 _ (killsIdeal_kPointsPullHom_mk I x)
    · intro hg
      obtain ⟨x, hx⟩ := exists_kPointsPullHom_mk_eq I (g := g) fun a ha =>
        ha g hg
      exact ⟨x, hx⟩
  have hJtop : (⊤ : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k))).map π = J :=
    (MonoidHom.range_eq_map π).symm.trans hrange
  have hJJ : ⁅J, J⁆ = (derivedPoints k (A ⧸ I)).map π := by
    rw [derivedPoints, Subgroup.map_commutator, hJtop]
  refine ⟨(radicalPoints k (A ⧸ I)).map π, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Subgroup.map_mono le_top).trans hJtop.le
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, (hcomm x hx y hy).eq]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hwx⟩ := hdiv x hx p hp
    exact ⟨π w, ⟨w, hw, rfl⟩, by rw [← map_pow, hwx]⟩
  · intro g hg
    obtain ⟨x, rfl⟩ : g ∈ π.range := hrange.symm ▸ hg
    obtain ⟨z, hz, d, hd, hzd⟩ := exists_radical_mul_derived hred x
    refine ⟨π z, ⟨z, hz, rfl⟩, π d, ?_, ?_⟩
    · rw [hJJ]; exact ⟨d, hd, rfl⟩
    · rw [← map_mul, hzd]
  · rw [hJJ, ← Subgroup.map_commutator, hperf]

open CommutingCocharacters in
/-- **Lifting fixed tangent vectors of top weight, `J` connected reductive.** Let `char k = p > 0`, let `H = Spec (A ⧸ I)` be a reduced
closed subgroup through which `λ` factors, and let `J ≤ L_λ(k) ∩ H(k)` be a closed connected
reductive subgroup. Let `v ∈ Lie(U_H(λ))^J` have `λ`-weight `s > 0`. If `Lie H` has no `λ`-weight
`js` with `j > p` and the weight `ps` has multiplicity at most `1` (`dim V_h = 1`, `h = ps`), then
`v ∈ Lie(C_G(J)_red)`. -/
theorem mem_lieCentraliserRed_of_top_weight_of_isReductive {A : Type u} [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A] (p : ℕ) [CharP k p] (hp : 0 < p) (I : Ideal A)
    [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)]
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (J : Subgroup (WithConv (A →ₐ[k] k))) (hJ : J ≤ leviSubgroup k k c)
    (hJI : ∀ g ∈ J, ∀ a ∈ I, g.ofConv a = 0) (hJc : IsConnectedClosedPoints J)
    (hJred : IsReductive k (Spec[k] (A ⧸ vanishingIdeal k A J))) (s : ℕ)
    (hs : 0 < s) {v : PointDerivation k A}
    (hv : v ∈ lieFixed J ⊓ pointDerivationKill (k := k) (I ⊔ dynamicUnipotentIdeal k A c) ⊓ dynWeightSpace c s)
    (hgap : ∀ j : ℕ, p < j →
      dynWeightSpace c ((j * s : ℕ) : ℤ) ⊓ pointDerivationKill (k := k) I = ⊥)
    (hrank : Module.rank k
      ↥(dynWeightSpace c ((p * s : ℕ) : ℤ) ⊓ pointDerivationKill (k := k) I) ≤ 1) :
    v ∈ lieCentraliserRed J :=
  mem_lieCentraliserRed_of_top_weight c p hp I hc J hJ hJI
    (isDivisibleAbelianMulPerfect_of_isReductive J hJc hJred hp.ne') s hs hv hgap hrank

end AlgebraicGeometry.GroupScheme
