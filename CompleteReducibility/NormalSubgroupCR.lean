/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Closure
import CompleteReducibility.CitedResults
import CompleteReducibility.AdjoinCentralisingTorus
import AlgGroups.Structure.Radical.CentreDerived
import AlgGroups.Structure.Subgroups.SubgroupClass
import AlgGroups.Structure.CentreQuotient.Basic

/-!
# Complete reducibility, Zariski closures and normal subgroups

Let `G = Spec A` over an algebraically closed field `k`.

* `isGCompletelyReducible_map_iff_closure` in `CompleteReducibility.Closure` compares
  `G`-complete reducibility of an abstract subgroup `J ≤ G(k)` with that of its Zariski
  closure `killSubgroup (vanishingIdeal J)`. The public lemma assumes A of finite type.
* `killSubgroup_vanishingIdeal_map_pull`: the closure of a subgroup of a closed subgroup `N`, taken in `G` or in `N`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Closure

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- An element normalising `X ≤ G(k)` normalises its Zariski closure. -/
lemma mem_normaliserPoints_vanishingIdeal {X : Subgroup (WithConv (A →ₐ[k] k))}
    {g : WithConv (A →ₐ[k] k)} (hg : ∀ x ∈ X, g * x * g⁻¹ ∈ X ∧ g⁻¹ * x * g ∈ X) :
    g ∈ normaliserPoints k (vanishingIdeal k A X) := by
  refine (mem_normaliserPoints_iff _ g).mpr fun h hh => ⟨?_, ?_⟩
  · exact CentreQuotient.killsIdeal_vanishingIdeal_conj _ g (fun x hx => (hg x hx).1) h hh
  · have := CentreQuotient.killsIdeal_vanishingIdeal_conj _ g⁻¹
      (fun x hx => by simpa only [inv_inv] using (hg x hx).2) h hh
    simpa only [inv_inv] using this

end Closure

section Normal

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  (I : Ideal A) [I.IsHopfIdeal k]

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- The Zariski closure in `G(k)` of `pull Y`, for `Y ≤ H(k)` and `H = Spec (A ⧸ I)` closed, is
`pull` of the Zariski closure of `Y` in `H(k)`. -/
lemma killSubgroup_vanishingIdeal_map_pull (Y : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k))) :
    killSubgroup (k := k) (vanishingIdeal k A (Y.map pull)) =
      (killSubgroup (k := k) (vanishingIdeal k (A ⧸ I) Y)).map pull := by
  ext g
  rw [mem_killSubgroup_iff, vanishingIdeal_map_pull]
  constructor
  · intro hg
    have hgI : KillsIdeal k A I g := fun a ha => hg a (by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _)
    obtain ⟨g₀, rfl⟩ := exists_kPointsPullHom_mk_eq I hgI
    refine ⟨g₀, (mem_killSubgroup_iff _ _).mpr fun b hb => ?_, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hg a hb
  · rintro ⟨g₀, hg₀, rfl⟩ a ha
    exact (mem_killSubgroup_iff _ g₀).mp hg₀ _ ha

end Normal

end GroupScheme
end AlgebraicGeometry
