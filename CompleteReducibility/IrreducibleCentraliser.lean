/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.DisconnectedKempf
import CompleteReducibility.CitedIrreducible

/-!
# Completely reducible subgroups are irreducible in a Levi subgroup

Let `G = Spec A` be connected reductive over `k = k̄`, `X ≤ G(k)` a subgroup and `S` a maximal torus of `C_G(X)°`. Then `X` is `G`-completely reducible
iff it is `C_G(S)`-irreducible (Bate–Martin–Röhrle, Invent. Math. 161 (2005), Corollary 3.5).

* `isGIrreducible_centraliser_maxTorus_iff`: the equivalence, for an abstract subgroup `X`.
* `irreducibleInCentraliserOfMaxTorus`: the named proposition `IrreducibleInCentraliserOfMaxTorus k A` holds.

Proof. `L = C_G(S)` is a Levi subgroup, so `X` is `G`-completely reducible iff it is `L`-completely reducible. If this holds and `X ≤ P_d(L)`, then `X`
centralises a `U_d(L)`-conjugate `e` of `d`. As `e` centralises `S` and `X`, it has values in `S`, so it is central in `L` and `P_d(L) = P_e(L) = L`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

private lemma cr_levi_iff_of_eq (hred : IsReductive k (Spec[k] A)) (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k (Spec[k] A)) (hJ : J = dynamicLeviIdeal k A c) (Y : Subgroup (WithConv ((A ⧸ J) →ₐ[k] k))) :
    IsReductive k (Spec[k] (A ⧸ J)) ∧
      (IsGCompletelyReducible k (A ⧸ J) (Y.map (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).toMonoidHom) ↔
        IsGCompletelyReducible k A
          ((Y.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J))).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) := by
  subst hJ
  exact ⟨isReductive_dynamicLevi_of_isReductive hred c, isGCompletelyReducible_levi_iff_disc c hred Y⟩

/-- **`G`-completely reducible means irreducible in `C_G(S)`** (Bate–Martin–Röhrle, Invent. Math. 161 (2005), Corollary 3.5). Let `G = Spec A` be connected
reductive, `X ≤ G(k)` a subgroup, and `S = Spec (A ⧸ I_S)` a maximal torus of `C_G(X)°`. Then `X` is `G`-completely reducible iff it is
`C_G(S)`-irreducible. -/
theorem isGIrreducible_centraliser_maxTorus_iff [IsDomain A] (hred : IsReductive k (Spec[k] A))
    (X : Subgroup (WithConv (A →ₐ[k] k))) {I : Ideal (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))}
    (hS : IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))) I)
    (I_S : Ideal A) [I_S.IsHopfIdeal k] (hIS : I.comap (Ideal.Quotient.mk _) = I_S) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGIrreducible k (A ⧸ centraliserIdeal k A I_S)
        ((X.comap (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (centraliserIdeal k A I_S)))).map
          (Spec.mapMulEquiv (R := k) (S := A ⧸ centraliserIdeal k A I_S) (T := k)).toMonoidHom) := by
  subst hIS
  set I_S := I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))) with hISdef
  have hT := hS.isTorusIdeal_comap_centraliserIdentity X
  have _ := hT.isDomain
  obtain ⟨c, -, hc⟩ := hS.exists_cochar_centraliserIdeal_eq_dynamicLeviIdeal X
  set J := centraliserIdeal k A I_S with hJ
  set Y := X.comap (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)) with hYdef
  obtain ⟨hLred, hcr⟩ := cr_levi_iff_of_eq hred J c hc Y
  have hXJ : ∀ x ∈ X, KillsIdeal k A J x := fun x hx => by
    rw [hJ, killsIdeal_centraliserIdeal_kPoints_iff k A]
    intro h hh
    rw [(commute_of_killsIdeal_comap_centraliserIdentity X hh hx).eq, mul_inv_cancel_right]
  have hY : Y.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)) = X :=
    Subgroup.map_comap_eq_self fun x hx => exists_kPointsPullHom_mk_eq J (hXJ x hx)
  rw [hY] at hcr
  rw [← hcr]
  refine ⟨fun hX d₀ hd₀ => ?_, isGCompletelyReducible_of_isGIrreducible k _⟩
  have hd₁ : Y ≤ parSubgroup k k d₀ := fun y hy => (mem_dynamicParabolic_mapMulEquiv_iff k _ d₀ y).1 (hd₀ ⟨y, hy, rfl⟩)
  obtain ⟨u, hu, huY⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hLred d₀ hd₁ hX
  set e₀ := cocharConj u d₀ with he₀
  have hYe : Y ≤ leviSubgroup k k e₀ := fun y hy => (mem_leviSubgroup_conj_iff u y d₀).2 (huY y hy)
  obtain ⟨e, he, hee⟩ : ∃ e he, cocharRestrict J e he = e₀ :=
    ⟨_, _, cocharRestrict_cocharOfQuotient J e₀ (cocharFactorsThrough_cocharOfQuotient_self J e₀)⟩
  have hev : ∀ t, kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) (cocharEval (k := k) e₀ t) = cocharEval (k := k) e t := by
    intro t
    rw [← hee]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change laurentEvalT k t (cocharAlg k (cocharRestrict J e he) (Ideal.Quotient.mk J a)) = laurentEvalT k t (cocharAlg k e a)
    rw [cocharAlg_cocharRestrict]
  -- `e` has values in `S`
  have heS : CocharFactorsThrough I_S e := by
    refine cocharFactorsThrough_maxTorus_centraliserIdentity X hS e (fun t x hx => ?_) (le_of_forall_killsIdeal (k := k) _ _ fun s hs => ?_)
    · obtain ⟨y, hy, rfl⟩ : x ∈ Y.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)) := hY ▸ hx
      have := (mem_leviSubgroup_iff_commute e₀ y).1 (hYe hy) t
      rw [← hev, Commute, SemiconjBy, ← map_mul, ← map_mul, this]
    · rw [killsIdeal_dynamicLeviIdeal_iff_commute]
      intro t
      have h1 := (cocharFactorsThrough_iff_forall_cocharEval J e).1 he t
      rw [hJ, killsIdeal_centraliserIdeal_kPoints_iff k A] at h1
      have h2 := h1 s hs
      exact mul_inv_eq_iff_eq_mul.1 h2
  -- so `e₀` is central in `C_G(S)`
  have hcent : ∀ y : WithConv ((A ⧸ J) →ₐ[k] k), y ∈ leviSubgroup k k e₀ := fun y => by
    rw [mem_leviSubgroup_iff_commute]
    intro t
    apply kPointsPullHom_mk_injective J
    rw [map_mul, map_mul, hev]
    have h1 := (killsIdeal_centraliserIdeal_kPoints_iff k A _ _).1 (killsIdeal_kPointsPullHom_mk J y)
    exact (mul_inv_eq_iff_eq_mul.1 (h1 _ ((cocharFactorsThrough_iff_forall_cocharEval I_S e).1 heS t))).symm
  rw [eq_top_iff]
  intro y _
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).surjective y
  rw [mem_dynamicParabolic_mapMulEquiv_iff, ← WeightFiltration.parSubgroup_cocharConj_of_mem (mem_parSubgroup_of_mem_uniSubgroup hu)]
  exact leviSubgroup_le_parSubgroup e₀ k (hcent y)

variable (k A) in
/-- **The proposition `IrreducibleInCentraliserOfMaxTorus k A` holds** (Bate–Martin–Röhrle, Invent. Math. 161 (2005), Corollary 3.5, (ii) ⇔ (iii)). -/
theorem irreducibleInCentraliserOfMaxTorus [IsDomain A] : IrreducibleInCentraliserOfMaxTorus k A := fun hred K _ _ hI I_S _ hIS =>
  isGIrreducible_centraliser_maxTorus_iff hred (killSubgroup (k := k) K) hI I_S hIS

end GroupScheme
end AlgebraicGeometry
