/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Weyl.WeylForm

/-!
# The Weyl-invariant form on the cocharacters of a subtorus

Let `G = Spec A` be a connected reductive group over `k = k̄`, `T = Spec (A ⧸ I)` a maximal torus
and `S = Spec (A ⧸ I_S)` a subtorus of `T` (`I ≤ I_S`).  Let `g ∈ G(k)` normalise `S`.  Then
conjugation by `g` on the cocharacters of `S` is induced by a single element of `N_G(T)(k)`:
write `g = ℓ⁻¹ n` with `ℓ ∈ C_G(S)(k)`, which is possible because `C_G(S)` is connected and
contains `T`, so that `T` and `g⁻¹ T g` are conjugate in `C_G(S)` (Frattini argument).

* `exists_weyl_smul_cocharLatticeOf_of_comap_conj_eq`: there is `n ∈ N_G(T)(k)` with
  `[g c g⁻¹] = [n] • [c]` in `Y(T)` for all cocharacters `c` through `S`;
* `weylInvariantForm_cocharLatticeOf_cocharConj`: the `W(G)`-invariant form `weylInvariantForm`
  on `Y(T) ⊗ ℚ` satisfies `B([g c g⁻¹], [g d g⁻¹]) = B([c], [d])` for cocharacters `c, d` of `S`.
  In particular the restriction of `B` to `Y(S)` is invariant under `N_K(S)` for every closed
  subgroup `K` with maximal torus `S`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

section SubtorusForm

variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (IS : Ideal A) [IS.IsHopfIdeal k] [IsDomain (A ⧸ IS)]

-- Keep the named binder hcS in the conclusion for compatibility.
set_option linter.unusedVariables false in
/-- **Conjugation on the cocharacters of a subtorus is Weyl conjugation.** -/
theorem exists_weyl_smul_cocharLatticeOf_of_comap_conj_eq (hT : IsMaxTorusIdeal k A I)
    (hS : IsTorus k (Spec[k] (A ⧸ IS))) (hIS : I ≤ IS)
    (g : WithConv (A →ₐ[k] k)) (hg : Ideal.comap (conjAlgEquiv g).toRingHom IS = IS) :
    ∃ n : normaliserPoints k I, ∀ (c : Cocharacter k (Spec[k] A))
      (hc : CocharFactorsThrough I c) (hcS : CocharFactorsThrough IS c)
      (hc' : CocharFactorsThrough I (cocharConj g c)),
      cocharLatticeOf I (cocharConj g c) hc' = (QuotientGroup.mk n : WeylGroup k I) •
        cocharLatticeOf I c hc := by
  set L := centraliserIdeal k A IS with hL
  have _ : IsDomain (A ⧸ L) := isDomain_centraliser_of_isTorus IS hS
  have hLle : L ≤ I := by
    refine le_of_forall_killsIdeal (k := k) L I fun x hx => ?_
    rw [hL, killsIdeal_centraliserIdeal_kPoints_iff]
    intro h hh
    have hhI : KillsIdeal k A I h := fun a ha => hh a (hIS ha)
    have hcomm := mul_comm_of_killsIdeal_isTorus I hT.isTorus hx hhI
    calc x * h * x⁻¹ = h * x * x⁻¹ := by rw [hcomm]
      _ = h := by group
  have hcomap : Ideal.comap (conjAlgEquiv g).toRingHom L = L := by
    rw [hL, comap_conj_centraliserIdeal, hg]
  obtain ⟨b, hb, hn⟩ := exists_killsIdeal_mul_mem_normaliserPoints I hT L hLle g
    (by rw [hcomap]; exact hLle)
  rw [hcomap, hL, killsIdeal_centraliserIdeal_kPoints_iff] at hb
  refine ⟨⟨b * g, hn⟩, fun c hc hcS hc' => ?_⟩
  have hc'S : CocharFactorsThrough IS (cocharConj g c) := by
    have := (cocharFactorsThrough_cocharConj_iff g IS c).2 hcS
    rwa [hg] at this
  have hev := (cocharFactorsThrough_iff_forall_cocharEval IS (cocharConj g c)).mp hc'S
  obtain ⟨hσ, hσeq⟩ := exists_cocharConj_cocharLatticeOf I hT ⟨b * g, hn⟩ c hc
  obtain ⟨hσ', hσ'eq⟩ := BMR.cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval I
    (cocharConj g c) (cocharConj g c) (cocharConj (b * g) c) hc' hc' 0 fun t => by
      rw [pow_zero, one_mul, cocharEval_cocharConj]
      have h1 := hb _ (hev t)
      have e : b * g * cocharEval (k := k) c t * (b * g)⁻¹ =
          b * (g * cocharEval (k := k) c t * g⁻¹) * b⁻¹ := by group
      rw [e, ← cocharEval_cocharConj, h1]
  rw [zero_smul, zero_add] at hσ'eq
  rw [← hσ'eq]
  exact hσeq

/-- **The Weyl-invariant form on `Y(T)` restricted to `Y(S)` is invariant under `N_G(S)(k)`.**
For cocharacters `c, d` of the subtorus `S ≤ T` and `g ∈ G(k)` normalising `S`,
`B([g c g⁻¹], [g d g⁻¹]) = B([c], [d])`, where `B = weylInvariantForm hT`. -/
theorem weylInvariantForm_cocharLatticeOf_cocharConj (hT : IsMaxTorusIdeal k A I)
    (hS : IsTorus k (Spec[k] (A ⧸ IS))) (hIS : I ≤ IS)
    (g : WithConv (A →ₐ[k] k)) (hg : Ideal.comap (conjAlgEquiv g).toRingHom IS = IS)
    (c d : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough I c) (hcS : CocharFactorsThrough IS c)
    (hc' : CocharFactorsThrough I (cocharConj g c))
    (hd : CocharFactorsThrough I d) (hdS : CocharFactorsThrough IS d)
    (hd' : CocharFactorsThrough I (cocharConj g d)) :
    weylInvariantForm hT (cocharToRat (cocharLatticeOf I (cocharConj g c) hc'))
        (cocharToRat (cocharLatticeOf I (cocharConj g d) hd')) =
      weylInvariantForm hT (cocharToRat (cocharLatticeOf I c hc))
        (cocharToRat (cocharLatticeOf I d hd)) := by
  obtain ⟨n, hn⟩ := exists_weyl_smul_cocharLatticeOf_of_comap_conj_eq IS hT hS hIS g hg
  rw [hn c hc hcS hc', hn d hd hdS hd', weylInvariantForm_cocharToRat_smul]

end SubtorusForm

end GroupScheme
end AlgebraicGeometry
