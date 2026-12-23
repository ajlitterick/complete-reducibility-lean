/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.FixedPoints.CentraliserE

/-!
# Elements contracted to `1` inside a centraliser lie in its identity component

Let `G = Spec A` be an affine group of finite type over an algebraically closed field `k`, let
`S ⊆ G(k)`, and let `λ` be a cocharacter of `G` whose image centralises `S`. If `u ∈ U_λ(k)`
centralises `S`, then `u ∈ C_G(S)°(k)`.

The argument: the orbit map `t ↦ λ(t) u λ(t)⁻¹` extends to a morphism `𝔸¹ → G` sending `0` to `1`.
Its values at `t ∈ kˣ` lie in `C_G(S)`, so its image (an irreducible closed set through `1`) lies
in `C_G(S)°`, and its value at `t = 1` is `u`. In ring terms, the kernel `P` of the comorphism
`A → k[t, t⁻¹]` of the orbit map is a prime ideal containing the ideal of `C_G(S)` and vanishing
at `1`, so it contains the ideal of `C_G(S)°` (`comap_identityComponentIdeal_le`), and `u` kills
`P`.

## Main results

* `killsIdeal_centraliserIdentityIdeal_of_mem_uniSubgroup`: `U_λ(k) ∩ C_G(S)(k) ⊆ C_G(S)°(k)`
  when the image of `λ` centralises `S`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **Contraction to `1` inside a centraliser lands in the identity component.** Let `S ⊆ G(k)`
and let `λ` be a cocharacter of `G` with `λ(t)` centralising `S` for every `t ∈ kˣ`. If
`u ∈ U_λ(k)` centralises `S`, then `u` is a `k`-point of `C_G(S)°`. -/
theorem killsIdeal_centraliserIdentityIdeal_of_mem_uniSubgroup (S : Set (WithConv (A →ₐ[k] k)))
    (c : Cocharacter k (Spec[k] A))
    (hc : ∀ lam : kˣ, cocharEval (k := k) c lam ∈ Subgroup.centralizer S)
    {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c) (huS : u ∈ Subgroup.centralizer S) :
    KillsIdeal k A (centraliserIdentityIdeal k A S) u := by
  set φ : A →ₐ[k] GmHopf k := (orbitHom k k c u).ofConv
  set P : Ideal A := RingHom.ker φ.toRingHom
  have _ : IsDomain (GmHopf k) := inferInstance
  have hP : P.IsPrime := RingHom.ker_isPrime _
  -- evaluating the orbit at `t = lam` gives `c(lam) u c(lam)⁻¹`
  have hev : ∀ (lam : kˣ) (a : A), laurentEvalT (k := k) k lam (φ a) =
      (cocharEval (k := k) c lam * u * (cocharEval (k := k) c lam)⁻¹).ofConv a := fun lam a => by
    rw [← convPost_laurentEvalT_orbitHom c lam u, convPost_ofConv_apply]
  -- `P` contains the ideal of `C_G(S)`
  have hIP : centraliserSetIdeal k A S ≤ P := by
    intro a ha
    change φ a = 0
    refine eq_zero_of_forall_laurentEvalT_eq_zero _ fun lam => ?_
    rw [hev]
    have hmem : cocharEval (k := k) c lam * u * (cocharEval (k := k) c lam)⁻¹ ∈
        Subgroup.centralizer S :=
      mul_mem (mul_mem (hc lam) huS) (inv_mem (hc lam))
    exact (killsIdeal_centraliserSetIdeal_kPoints_iff k A S _).mpr hmem a ha
  -- `P` vanishes at `1`: the constant coefficient of the orbit of `u ∈ U_λ` is `ε`
  have h1 : KillsIdeal k A P (1 : WithConv (A →ₐ[k] k)) := by
    intro a ha
    have ha' : φ a = 0 := ha
    have h0 := orbitHom_coeff k k c u a 0
    rw [ha', ((mem_uniSubgroup_iff k k c u).mp hu).2 a] at h0
    exact h0.symm
  -- `u` kills `P`: the orbit at `t = 1` is `u`
  have hu1 : KillsIdeal k A P u := by
    intro a ha
    have ha' : φ a = 0 := ha
    have h := hev 1 a
    rw [ha', map_zero, cocharEval_one, inv_one, one_mul, mul_one] at h
    exact h.symm
  exact fun a ha => hu1 a (comap_identityComponentIdeal_le (centraliserSetIdeal k A S) P hIP h1 ha)

end GroupScheme
end AlgebraicGeometry
