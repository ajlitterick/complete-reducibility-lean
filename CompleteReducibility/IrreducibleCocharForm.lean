import CompleteReducibility.CitedIrreducible
import AlgGroups.Structure.UnipotentRadicalRelative

/-!
# Irreducibility in a closed subgroup, in cocharacter form

Let `G = Spec A` and `L = Spec (A ⧸ J)` a closed subgroup. `IsGIrreducible k (A ⧸ J) K'` speaks
about cocharacters of `L`; the projection lemmas of `SimpleFactors/ProjectionFixed.lean`
(`projectionImage_irreducible_of_irreducible`, `connectedProjection_irreducible_of_irreducible`)
want the same condition phrased with cocharacters of `G` valued in `L(k)`:
for every cocharacter `c` of `G` with `c(k^×) ⊆ L(k)`, `K ≤ P_G(c)` implies `L(k) ≤ P_G(c)`.

* `le_parSubgroup_of_isGIrreducible_comap`: the conversion, for any Hopf ideal `J` and any
  `K ≤ G(k)` (via `P_L(c|_L) = P_G(c) ∩ L`, `mem_dynamicParabolic_iff_pull`).
* `le_parSubgroup_of_irreducibleInCentralizerOfMaxTorus`: combined with the cited
  `IrreducibleInCentralizerOfMaxTorus` (BMR 2005, Corollary 3.5): for `J` `G`-cr and `S` a maximal
  torus of `C_G(J)°`, `J` is irreducible for cocharacters valued in `L_S(k) = C_G(S)(k)`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- **`L`-irreducibility in cocharacter form.** If the part of `K ≤ G(k)` lying in the closed
subgroup `L = Spec (A ⧸ J)` is `L`-irreducible, then for every cocharacter `c` of `G` with values in
`L(k)`, `K ≤ P_G(c)` implies `L(k) ≤ P_G(c)`. -/
theorem le_parSubgroup_of_isGIrreducible_comap [Algebra.FiniteType k A] (J : Ideal A) [J.IsHopfIdeal k]
    (K : Subgroup (WithConv (A →ₐ[k] k)))
    (hirr : IsGIrreducible k (A ⧸ J)
      ((K.comap (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J))).map
        (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).toMonoidHom))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcL : ∀ lam : kˣ, cocharEval (k := k) c lam ∈ killSubgroup (k := k) J)
    (hK : K ≤ parSubgroup k k c) : killSubgroup (k := k) J ≤ parSubgroup k k c := by
  have hc : CocharFactorsThrough J c :=
    (cocharFactorsThrough_iff_forall_cocharEval J c).mpr fun lam =>
      (mem_killSubgroup_iff J _).mp (hcL lam)
  have htop := hirr (cocharRestrict J c hc) (by
    rintro _ ⟨x, hx, rfl⟩
    refine (mem_dynamicParabolic_iff_pull J c hc x).mp ?_
    rw [← killsIdeal_parabolic_iff_mem, killsIdeal_parabolic_iff]
    exact hK hx)
  intro g hg
  obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq J ((mem_killSubgroup_iff J g).mp hg)
  have hx := (mem_dynamicParabolic_iff_pull J c hc x).mpr (htop ▸ Subgroup.mem_top _)
  rw [← killsIdeal_parabolic_iff_mem, killsIdeal_parabolic_iff] at hx
  exact hx

attribute [local instance] finiteType_quotient

/-- **`J` is `L_S`-irreducible (cocharacter form).** Assume the cited
`IrreducibleInCentralizerOfMaxTorus` (BMR 2005, Corollary 3.5). Let `G = Spec A` be connected
reductive, `J = killSubgroup K` a `G`-cr closed subgroup, `S = Spec (A ⧸ I_S)` a maximal torus of
`C_G(J)°` and `L_S(k) = C_G(S)(k)`. Then for every cocharacter `c` of `G` with values in `L_S(k)`,
`J ≤ P_G(c)` implies `L_S(k) ≤ P_G(c)`: the `hirr` hypothesis of
`projectionImage_irreducible_of_irreducible` / `connectedProjection_irreducible_of_irreducible`. -/
theorem le_parSubgroup_of_irreducibleInCentralizerOfMaxTorus [Algebra.FiniteType k A] [IsDomain A]
    (hcit : IrreducibleInCentralizerOfMaxTorus k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (K : Ideal A) [K.IsHopfIdeal k]
    (I : Ideal (A ⧸ centralizerIdentityIdeal k A
      (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k)))))
    (hI : IsMaxTorusIdeal k (A ⧸ centralizerIdentityIdeal k A
      (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k)))) I)
    (I_S : Ideal A) [I_S.IsHopfIdeal k] (hIS : I.comap (Ideal.Quotient.mk _) = I_S)
    (hcr : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcL : ∀ lam : kˣ, cocharEval (k := k) c lam ∈
      killSubgroup (k := k) (centralizerIdeal k A I_S))
    (hK : killSubgroup (k := k) K ≤ parSubgroup k k c) :
    killSubgroup (k := k) (centralizerIdeal k A I_S) ≤ parSubgroup k k c :=
  le_parSubgroup_of_isGIrreducible_comap (centralizerIdeal k A I_S) (killSubgroup (k := k) K)
    ((hcit hred K I hI I_S hIS).mp hcr) c hcL hK

end GroupScheme
end AlgebraicGeometry
