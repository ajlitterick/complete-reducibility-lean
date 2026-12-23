/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Kempf.CentraliserTorus
import AlgGroups.Structure.Lie.SubtorusWeights

/-!
# A maximal torus of `C_G(J)°` containing `S_λ`, its centraliser, and its weight spaces

Let `k` be algebraically closed, `G = Spec A` a connected reductive group over `k`, `X ≤ G(k)` a
subgroup, `C = C_G(X)°` (the library's `centraliserIdentityIdeal k A X`), and `λ` a cocharacter of
`G` centralising `X`. This file proves:

* there is a maximal torus `S` of `C` with `S_λ = λ(k*) ≤ S`, i.e. `λ ∈ Y(S)`;
* `X` centralises `S`, so `X ≤ L_S = C_G(S)`;
* `L_S` is connected reductive and is a Levi subgroup `L_G(c')` for a cocharacter `c' ∈ Y(S)`;
* `S` is maximal among tori of `G` centralising `X`, and every cocharacter of `G` with image
  central in `L_S` factors through `S` (the cocharacter form of `Z(L_S)° = S`);
* the weight spaces `Lie(G)_χ` of `S` are stable under `Ad g` for every `g ∈ C_G(S)(k)`, in
  particular under `Ad x` for `x ∈ X`. (That `Lie(Q_λ)` is the sum of the `Lie(G)_χ` with
  `⟨χ, λ⟩ > 0` is `pointDerivationKill_dynamicUnipotentIdeal_eq_iSup`, valid for any torus.)

## Conventions

* `S = Spec ((A ⧸ IC) ⧸ I)` with `IsMaxTorusIdeal k (A ⧸ IC) I`, `IC = centraliserIdentityIdeal`;
  its ideal in `A` is `I.comap (Ideal.Quotient.mk IC)`.
* `X ≤ L_λ` is `∀ λ, ∀ x ∈ X, Commute x (γ λ)` (or `X ≤ leviSubgroup k k c`).
* `C_G(S) = Spec (A ⧸ centraliserIdeal k A I_S)`; `g ∈ C_G(S)(k)` is
  `KillsIdeal k A (centraliserIdeal k A I_S) g`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-! ### A maximal torus of `C_G(X)°` through a given cocharacter -/

section MaxTorus

variable [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
/-- A subgroup of the dynamic Levi `L_c(k)` commutes with every `c(λ)`. -/
lemma commute_cocharEval_of_le_leviSubgroup {X : Subgroup (WithConv (A →ₐ[k] k))}
    {c : Cocharacter k (Spec[k] A)} (hX : X ≤ leviSubgroup k k c) :
    ∀ lam : kˣ, ∀ x ∈ X, Commute x (cocharEval (k := k) c lam) := fun lam x hx =>
  ((killsIdeal_dynamicLeviIdeal_iff_commute c x).mp
    ((killsIdeal_levi_iff k x).mpr (hX hx)) lam).symm

/-- **A maximal torus of `C = C_G(X)°` containing `S_λ`.** If the cocharacter `c` centralises `X`,
then `C` has a maximal torus `S` through which `c` factors. -/
theorem exists_isMaxTorusIdeal_centraliserIdentity_cocharFactorsThrough [IsDomain A]
    (X : Subgroup (WithConv (A →ₐ[k] k))) (c : Cocharacter k (Spec[k] A))
    (hX : ∀ lam : kˣ, ∀ x ∈ X, Commute x (cocharEval (k := k) c lam)) :
    ∃ I : Ideal (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))),
      IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))) I ∧
      CocharFactorsThrough
        (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
          (X : Set (WithConv (A →ₐ[k] k)))))) c := by
  set IC := centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))
  have hc : CocharFactorsThrough IC c := cocharFactorsThrough_of_forall_isDomain X c hX IC
    (centraliserIdentityIdeal_le_of_centraliserPtsIdeal_le X)
  have hle : IC ≤ cocharImageIdeal k c := hc
  have hK := (isTorusIdeal_cocharImageIdeal (k := k) c).map_mk IC hle
  have _ := hK.isHopfIdeal
  have _ := hK.isDomain
  obtain ⟨I, _, _, hIT, hIle, hmax⟩ := exists_maximalTorus_le (k := k) (A := A ⧸ IC) _ hK.isTorus
  refine ⟨I, (isMaxTorusIdeal_iff I).mpr ⟨hIT, hmax⟩, ?_⟩
  change I.comap (Ideal.Quotient.mk IC) ≤ cocharImageIdeal k c
  calc I.comap (Ideal.Quotient.mk IC)
      ≤ ((cocharImageIdeal k c).map (Ideal.Quotient.mk IC)).comap (Ideal.Quotient.mk IC) :=
        Ideal.comap_mono hIle
    _ = cocharImageIdeal k c := comap_map_mk_of_le hle

variable (X : Subgroup (WithConv (A →ₐ[k] k)))
variable {I : Ideal (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))}

/-- The ideal in `A` of a torus of `C_G(X)°` is a torus ideal. -/
lemma IsMaxTorusIdeal.isTorusIdeal_comap_centraliserIdentity
    (hS : IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))) I) :
    IsTorusIdeal k A
      (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))))) :=
  hS.toIsTorusIdeal.comap_mk _

private lemma centraliserIdentityIdeal_le_comap :
    centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))) ≤
      I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))) :=
  fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact I.zero_mem

/-- **`X` centralises `S`**: every point of `S ≤ C_G(X)°` commutes with every element of `X`. -/
lemma commute_of_killsIdeal_comap_centraliserIdentity {s : WithConv (A →ₐ[k] k)}
    (hs : KillsIdeal k A
      (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))))
      s) {x : WithConv (A →ₐ[k] k)} (hx : x ∈ X) : Commute x s := by
  have h := mem_centraliser_of_killsIdeal_centraliserIdentityIdeal
    (fun a ha => hs a (centraliserIdentityIdeal_le_comap X ha))
  exact (Subgroup.mem_centralizer_iff.mp h) x hx

/-- **`X ≤ L_S = C_G(S)`.** -/
private lemma killsIdeal_centraliserIdeal_comap_centraliserIdentity
    (hS : IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))) I)
    {x : WithConv (A →ₐ[k] k)} (hx : x ∈ X) :
    KillsIdeal k A (centraliserIdeal k A
      (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
        (X : Set (WithConv (A →ₐ[k] k))))))) x := by
  have hT := hS.isTorusIdeal_comap_centraliserIdentity X
  have _ := hT.isDomain
  rw [killsIdeal_centraliserIdeal_kPoints_iff k A]
  intro h hh
  rw [(commute_of_killsIdeal_comap_centraliserIdentity X hh hx).eq, mul_inv_cancel_right]

/-- **Maximality of `S` among tori centralising `X`.** -/
theorem IsMaxTorusIdeal.eq_of_le_of_centralises
    (hS : IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))) I)
    {I' : Ideal A} (hI' : IsTorusIdeal k A I')
    (hle : I' ≤ I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
      (X : Set (WithConv (A →ₐ[k] k))))))
    (hX : ∀ s, KillsIdeal k A I' s → ∀ x ∈ X, Commute x s) :
    I' = I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
      (X : Set (WithConv (A →ₐ[k] k))))) := by
  set IC := centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))
  have _ := hI'.isHopfIdeal
  have _ := hI'.isDomain
  have _ : I'.IsPrime := (Ideal.Quotient.isDomain_iff_prime I').mp inferInstance
  have hIC : IC ≤ I' := centraliserIdentityIdeal_le k A _ I' fun g hg =>
    Subgroup.mem_centralizer_iff.mpr fun x hx => (hX g hg x hx).eq
  have h1 := hS.eq_of_le _ (hI'.map_mk IC hIC) (Ideal.map_le_iff_le_comap.mpr hle)
  rw [← h1, comap_map_mk_of_le hIC]

/-- **A cocharacter with image central in `C_G(S)` factors through `S`** (the cocharacter form of
`Z(L_S)° = S`). -/
theorem IsMaxTorusIdeal.cocharFactorsThrough_of_central
    (hS : IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))) I)
    (γ : Cocharacter k (Spec[k] A))
    (hγ : ∀ lam : kˣ, ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A (centraliserIdeal k A (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
        (X : Set (WithConv (A →ₐ[k] k))))))) g → Commute g (cocharEval (k := k) γ lam)) :
    CocharFactorsThrough (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
      (X : Set (WithConv (A →ₐ[k] k)))))) γ := by
  set IC := centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))
  have hT := hS.isTorusIdeal_comap_centraliserIdentity X
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  refine cocharFactorsThrough_maxTorus_centraliserIdentity X hS γ
    (fun lam x hx => hγ lam x (killsIdeal_centraliserIdeal_comap_centraliserIdentity X hS hx))
    (le_of_forall_killsIdeal (k := k) _ _ fun s hs => ?_)
  rw [killsIdeal_dynamicLeviIdeal_iff_commute]
  intro lam
  refine (hγ lam s ?_).eq.symm
  rw [killsIdeal_centraliserIdeal_kPoints_iff k A]
  intro h hh
  rw [mul_comm_of_killsIdeal_isTorus _ hT.isTorus hs hh, mul_inv_cancel_right]

/-- **`L_S = C_G(S)` is a Levi subgroup `L_G(c')` with `c' ∈ Y(S)`.** -/
theorem IsMaxTorusIdeal.exists_cochar_centraliserIdeal_eq_dynamicLeviIdeal
    (hS : IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))) I) :
    ∃ c' : Cocharacter k (Spec[k] A),
      CocharFactorsThrough (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
        (X : Set (WithConv (A →ₐ[k] k)))))) c' ∧
      centraliserIdeal k A (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
        (X : Set (WithConv (A →ₐ[k] k)))))) = dynamicLeviIdeal k A c' := by
  have hT := hS.isTorusIdeal_comap_centraliserIdentity X
  have _ := hT.isHopfIdeal
  obtain ⟨c', hc'⟩ := exists_cochar_centraliser_isTorus_eq_dynamicLevi _ hT.isTorus
  refine ⟨c', hS.cocharFactorsThrough_of_central X c' fun lam g hg => ?_, hc'⟩
  rw [hc', killsIdeal_dynamicLeviIdeal_iff_commute] at hg
  exact (hg lam).symm

/-- **A maximal torus of `C_G(X)°` containing a cocharacter.** Let `G = Spec A` be connected reductive,
`X ≤ G(k)`, `C = C_G(X)°`, and `c` a cocharacter centralising `X`. There is a maximal torus
`S = Spec (A ⧸ I_S)` of `C` (`I_S = I.comap (mk IC)`) such that:
1. `c ∈ Y(S)`;
2. `X` centralises `S`, i.e. `X ≤ L_S(k)` where `L_S = C_G(S)`;
3. `L_S` is connected reductive, and `L_S = L_G(c')` for some `c' ∈ Y(S)`;
4. `S` is maximal among tori of `G` centralising `X`;
5. every cocharacter of `G` with image central in `L_S` lies in `Y(S)`. -/
theorem exists_maxTorus_centraliserIdentity_levi [IsDomain A]
    (hred : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A))
    (hX : ∀ lam : kˣ, ∀ x ∈ X, Commute x (cocharEval (k := k) c lam)) :
    ∃ I : Ideal (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))),
      IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))) I ∧
      IsTorusIdeal k A (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
        (X : Set (WithConv (A →ₐ[k] k)))))) ∧
      CocharFactorsThrough (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
        (X : Set (WithConv (A →ₐ[k] k)))))) c ∧
      (∀ s, KillsIdeal k A (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
        (X : Set (WithConv (A →ₐ[k] k)))))) s → ∀ x ∈ X, Commute x s) ∧
      (∀ x ∈ X, KillsIdeal k A (centraliserIdeal k A (I.comap (Ideal.Quotient.mk
        (centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))))) x) ∧
      IsDomain (A ⧸ centraliserIdeal k A (I.comap (Ideal.Quotient.mk
        (centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))))) ∧
      IsReductive k (Spec[k] (A ⧸ centraliserIdeal k A (I.comap (Ideal.Quotient.mk
        (centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))))))) ∧
      (∃ c' : Cocharacter k (Spec[k] A),
        CocharFactorsThrough (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
          (X : Set (WithConv (A →ₐ[k] k)))))) c' ∧
        centraliserIdeal k A (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
          (X : Set (WithConv (A →ₐ[k] k)))))) = dynamicLeviIdeal k A c') ∧
      (∀ I' : Ideal A, IsTorusIdeal k A I' →
        I' ≤ I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
          (X : Set (WithConv (A →ₐ[k] k))))) →
        (∀ s, KillsIdeal k A I' s → ∀ x ∈ X, Commute x s) →
        I' = I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
          (X : Set (WithConv (A →ₐ[k] k)))))) ∧
      (∀ γ : Cocharacter k (Spec[k] A),
        (∀ lam : kˣ, ∀ g : WithConv (A →ₐ[k] k),
          KillsIdeal k A (centraliserIdeal k A (I.comap (Ideal.Quotient.mk
            (centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))))) g →
          Commute g (cocharEval (k := k) γ lam)) →
        CocharFactorsThrough (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
          (X : Set (WithConv (A →ₐ[k] k)))))) γ) := by
  obtain ⟨I, hS, hc⟩ := exists_isMaxTorusIdeal_centraliserIdentity_cocharFactorsThrough X c hX
  have hT := hS.isTorusIdeal_comap_centraliserIdentity X
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨hdom, hred'⟩ := isReductive_centraliser_of_isTorus hred _ hT.isTorus
  exact ⟨I, hS, hT, hc, fun s hs x hx => commute_of_killsIdeal_comap_centraliserIdentity X hs hx,
    fun x hx => killsIdeal_centraliserIdeal_comap_centraliserIdentity X hS hx, hdom, hred',
    hS.exists_cochar_centraliserIdeal_eq_dynamicLeviIdeal X,
    fun I' hI' hle hX' => hS.eq_of_le_of_centralises X hI' hle hX',
    fun γ hγ => hS.cocharFactorsThrough_of_central X γ hγ⟩

/-- **The weight spaces of `S` are `X`-stable.** For `S` a maximal
torus of `C_G(X)°`, `x ∈ X` and `χ ∈ X(S)`, `Ad x` preserves `Lie(G)_χ`. -/
theorem IsMaxTorusIdeal.Ad_mem_pdWeightSpace_of_mem
    (hS : IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))) I)
    [(I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
      (X : Set (WithConv (A →ₐ[k] k)))))).IsHopfIdeal k]
    (hT : IsTorus k (Spec[k] (A ⧸ I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
      (X : Set (WithConv (A →ₐ[k] k))))))))
    {x : WithConv (A →ₐ[k] k)} (hx : x ∈ X)
    {χ : CharLattice k (I.comap (Ideal.Quotient.mk (centraliserIdentityIdeal k A
      (X : Set (WithConv (A →ₐ[k] k))))))} {D : PointDerivation k A}
    (hD : D ∈ pdWeightSpace _ hT χ) : Ad x D ∈ pdWeightSpace _ hT χ :=
  Ad_mem_pdWeightSpace _ hT (killsIdeal_centraliserIdeal_comap_centraliserIdentity X hS hx) hD

end MaxTorus

end GroupScheme
end AlgebraicGeometry
