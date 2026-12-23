/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.CitedResults
import CompleteReducibility.AdjoinCentralisingTorus
import AlgGroups.Structure.Radical.CentreDerived
import AlgGroups.Structure.Subgroups.SubgroupClass

/-!
# Complete reducibility, Zariski closures and normal subgroups

Let `G = Spec A` over an algebraically closed field `k`.

* `isGCompletelyReducible_map_iff_closure`: an abstract subgroup `J ≤ G(k)` is `G`-completely
  reducible iff its Zariski closure `killSubgroup (vanishingIdeal J)` is (R-parabolic and R-Levi
  subgroups are closed). No hypothesis on `G`.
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

/-- **`G`-complete reducibility passes to and from the Zariski closure.** An abstract subgroup
`J ≤ G(k)` is `G`-completely reducible iff its Zariski closure `killSubgroup (vanishingIdeal J)` is.
(BMR, *Complete reducibility in algebraic groups*, Remark 4.1.2; proved here directly.) -/
theorem isGCompletelyReducible_map_iff_closure (J : Subgroup (WithConv (A →ₐ[k] k))) :
    IsGCompletelyReducible k A (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A ((killSubgroup (k := k) (vanishingIdeal k A J)).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  constructor
  · intro hJ c hc
    obtain ⟨L, ⟨c', hP, hL⟩, hJL⟩ :=
      hJ c ((Subgroup.map_mono (le_killSubgroup_vanishingIdeal J)).trans hc)
    refine ⟨L, ⟨c', hP, hL⟩, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    subst hL
    exact (killsIdeal_levi_iff_mem c' h).mp (killsIdeal_of_mem_killSubgroup_vanishingIdeal
      (fun j hj => (killsIdeal_levi_iff_mem c' j).mpr (hJL ⟨j, hj, rfl⟩)) hh)
  · intro hcl c hc
    have hc' : (killSubgroup (k := k) (vanishingIdeal k A J)).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom ≤ dynamicParabolic k A c := by
      rintro _ ⟨h, hh, rfl⟩
      exact (killsIdeal_parabolic_iff_mem c h).mp (killsIdeal_of_mem_killSubgroup_vanishingIdeal
        (fun j hj => (killsIdeal_parabolic_iff_mem c j).mpr (hc ⟨j, hj, rfl⟩)) hh)
    obtain ⟨L, hL, hle⟩ := hcl c hc'
    exact ⟨L, hL, (Subgroup.map_mono (le_killSubgroup_vanishingIdeal J)).trans hle⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- If `g` normalises `X ≤ G(k)`, then `g` maps the Zariski closure of `X` into itself. -/
lemma killsIdeal_vanishingIdeal_conj {X : Subgroup (WithConv (A →ₐ[k] k))}
    {g : WithConv (A →ₐ[k] k)} (hg : ∀ x ∈ X, g * x * g⁻¹ ∈ X) {h : WithConv (A →ₐ[k] k)}
    (hh : KillsIdeal k A (vanishingIdeal k A X) h) :
    KillsIdeal k A (vanishingIdeal k A X) (g * h * g⁻¹) := by
  intro a ha
  rw [← ofConv_conjAlgEquiv_apply]
  refine hh _ (fun x hx => ?_)
  rw [ofConv_conjAlgEquiv_apply]
  exact ha _ (hg x hx)

/-- An element normalising `X ≤ G(k)` normalises its Zariski closure. -/
lemma mem_normaliserPoints_vanishingIdeal {X : Subgroup (WithConv (A →ₐ[k] k))}
    {g : WithConv (A →ₐ[k] k)} (hg : ∀ x ∈ X, g * x * g⁻¹ ∈ X ∧ g⁻¹ * x * g ∈ X) :
    g ∈ normaliserPoints k (vanishingIdeal k A X) := by
  refine (mem_normaliserPoints_iff _ g).mpr fun h hh => ⟨?_, ?_⟩
  · exact killsIdeal_vanishingIdeal_conj (fun x hx => (hg x hx).1) hh
  · have := killsIdeal_vanishingIdeal_conj (g := g⁻¹)
      (fun x hx => by simpa only [inv_inv] using (hg x hx).2) hh
    simpa only [inv_inv] using this

/-- If `Γ ≤ killSubgroup I` then the Zariski closure of `Γ` lies in `killSubgroup I`. -/
lemma killSubgroup_vanishingIdeal_le {Γ : Subgroup (WithConv (A →ₐ[k] k))} {I : Ideal A}
    [I.IsHopfIdeal k] (hΓ : Γ ≤ killSubgroup (k := k) I) :
    killSubgroup (k := k) (vanishingIdeal k A Γ) ≤ killSubgroup (k := k) I := fun h hh =>
  (mem_killSubgroup_iff _ h).mpr (killsIdeal_of_mem_killSubgroup_vanishingIdeal
    (fun j hj => (mem_killSubgroup_iff _ j).mp (hΓ hj)) hh)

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
