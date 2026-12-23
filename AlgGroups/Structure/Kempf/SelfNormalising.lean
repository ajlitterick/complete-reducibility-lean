/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.FixedPoints.InvariantEigenReps

/-!
# Parabolic subgroups are self-normalising

Let `k` be an algebraically closed field and `G = Spec A` a connected reductive group over `k`
(`A` a Hopf algebra which is a domain of finite type). For every cocharacter `c` of `G`, the
parabolic subgroup `P_G(c)` is its own normaliser on `k`-points: if `g ∈ G(k)` satisfies
`g P_G(c)(k) g⁻¹ = P_G(c)(k)`, then `g ∈ P_G(c)(k)`.

The proof follows A. Borel, *Linear Algebraic Groups* (2nd ed., GTM 126, Springer, 1991),
Theorem 11.16. `P_G(c)` contains a Borel subgroup `B` (`P_G(ν)` for a regular `ν` in a maximal
torus of `L_G(c)` refining `c`). If `g` normalises `P_G(c)`, then `g B g⁻¹` is a second Borel
subgroup of `G` inside `P_G(c)`; both are Borel subgroups of the connected group `P_G(c)`, hence
conjugate by some `p ∈ P_G(c)(k)`. Then `g⁻¹ p` normalises `B`, so lies in `B` since Borel
subgroups are self-normalising, and `g ∈ P_G(c)(k)` follows.

## Main results

* `isBorelIdeal_map_mk_of_le`: a Borel subgroup of `G` inside a closed subgroup `H` is a Borel
  subgroup of `H`.
* `exists_isBorelIdeal_dynamicParabolicIdeal_le`: `P_G(c)` contains a Borel subgroup.
* `killsIdeal_dynamicParabolicIdeal_of_normalises`: `N_G(P_G(c))(k) = P_G(c)(k)`.
* `killsIdeal_dynamicParabolicIdeal_of_cocharConj_eq`: if `P_G(g c g⁻¹) = P_G(c)`, then
  `g ∈ P_G(c)(k)`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section BorelInSubgroup

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- **A Borel subgroup of `G` inside a closed subgroup `H` is a Borel subgroup of `H`.** If
`H = Spec (A ⧸ I)` and the Borel subgroup `B = Spec (A ⧸ J)` of `G` satisfies `I ≤ J`, then the
image of `J` in `A ⧸ I` is a Borel ideal. -/
theorem isBorelIdeal_map_mk_of_le (I : Ideal A) [I.IsHopfIdeal k] {J : Ideal A}
    (hJ : IsBorelIdeal k A J) (hIJ : I ≤ J) :
    IsBorelIdeal k (A ⧸ I) (Ideal.map (Ideal.Quotient.mk I) J) := by
  obtain ⟨hJh, hJd, hJs, hJmin⟩ := hJ
  obtain ⟨hMh, e, _⟩ := map_mk_hopfIdeal_properties (k := k) I J hIJ
  refine ⟨hMh, Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom
    e.toAlgEquiv.injective, isSolvable_of_bialgEquiv e hJs, ?_⟩
  intro K _ _ hKs hKle
  obtain ⟨hQh, eQ, _⟩ := comap_mk_hopfIdeal_properties (k := k) I K
  have _ : IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk I) K) :=
    Function.Injective.isDomain eQ.toAlgEquiv.toRingEquiv.toRingHom eQ.toAlgEquiv.injective
  have hQle : Ideal.comap (Ideal.Quotient.mk I) K ≤ J := by
    have h := Ideal.comap_mono (f := Ideal.Quotient.mk I) hKle
    rwa [comap_map_mk_of_le hIJ] at h
  have hQ := hJmin _ (isSolvable_of_bialgEquiv eQ hKs) hQle
  refine le_antisymm hKle ?_
  rw [← hQ, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

end BorelInSubgroup

section Parabolic

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **`P_G(c)` contains a Borel subgroup.** For `G` connected reductive and any cocharacter `c`,
there is a Borel subgroup `B ⊆ P_G(c)`: take a maximal torus `T ⊆ L_G(c)` and a regular `y₁ ∈ Y(T)`;
for `N` large, `B = P_G(ν)` with `ν` of class `N • c + y₁` works. -/
theorem exists_isBorelIdeal_dynamicParabolicIdeal_le
    (hred : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) :
    ∃ I_B : Ideal A, IsBorelIdeal k A I_B ∧ dynamicParabolicIdeal k A c ≤ I_B := by
  obtain ⟨I_T, hT, hle⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le (k := k) c
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have hc := cocharFactorsThrough_of_dynamicLeviIdeal_le c hT hle
  obtain ⟨y₁, hy₁⟩ := exists_isRegularCochar I_T hT.isTorus
  obtain ⟨N, hN⟩ := exists_nat_forall_isRegularCochar_smul_add I_T hT.isTorus
    (cocharLatticeOf I_T c hc) y₁ hy₁
  obtain ⟨hreg, hsign⟩ := hN N le_rfl
  obtain ⟨ν, hν, hνy⟩ := exists_cocharLatticeOf_eq I_T hT.isTorus
    (N • cocharLatticeOf I_T c hc + y₁)
  refine ⟨_, isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I_T hred hT ν hν
    (hνy ▸ hreg), ?_⟩
  rw [dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I_T hT.isTorus c ν hc hν]
  intro α hα h0
  by_contra hneg
  have h1 := (hsign α hα).2.1 (lt_of_not_ge hneg)
  rw [hνy] at h0
  exact absurd h0 (not_le.mpr h1)

/-- **Parabolic subgroups are self-normalising** (Borel, *Linear Algebraic Groups*, 2nd ed.,
GTM 126, 1991, Theorem 11.16). Let `G = Spec A` be connected reductive over `k = k̄` and `c` a
cocharacter of `G`. If `g ∈ G(k)` normalises `P_G(c)(k)`, then `g ∈ P_G(c)(k)`. -/
theorem killsIdeal_dynamicParabolicIdeal_of_normalises
    (hred : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) (g : WithConv (A →ₐ[k] k))
    (hg : ∀ x, KillsIdeal k A (dynamicParabolicIdeal k A c) (g * x * g⁻¹) ↔
      KillsIdeal k A (dynamicParabolicIdeal k A c) x) :
    KillsIdeal k A (dynamicParabolicIdeal k A c) g := by
  set P := dynamicParabolicIdeal k A c with hPdef
  have _ : IsDomain (A ⧸ P) := isDomain_dynamicParabolic c
  have _ : Algebra.FiniteType k (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) Ideal.Quotient.mk_surjective
  have hmemP : ∀ x, KillsIdeal k A P x ↔ x ∈ killSubgroup (k := k) P :=
    fun x => (mem_killSubgroup_iff P x).symm
  obtain ⟨I_B, hB, hPB⟩ := exists_isBorelIdeal_dynamicParabolicIdeal_le hred c
  obtain ⟨_, _, _, _⟩ := id hB
  have hB' := isBorelIdeal_conj hB g
  obtain ⟨_, _, _, hk, _, _⟩ := conj_hopfIdeal_properties g I_B
  -- `g B g⁻¹ ⊆ P`
  have hPB' : P ≤ Ideal.comap (conjAlgEquiv g).toRingHom I_B :=
    le_of_forall_killsIdeal (k := k) _ _ fun x hx => by
      have h1 : KillsIdeal k A P (g⁻¹ * x * g) := fun a ha => (hk x).mp hx a (hPB ha)
      have h2 := (hg _).mpr h1
      rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at h2
  -- `B` and `g B g⁻¹` are Borel subgroups of `P`, hence `P`-conjugate
  have hM := isBorelIdeal_map_mk_of_le P hB hPB
  have hM' := isBorelIdeal_map_mk_of_le P hB' hPB'
  obtain ⟨_, _, _, _⟩ := id hM
  obtain ⟨q, hq⟩ := borelIdeals_conjugate hM hM'
  obtain ⟨_, _, _, hqk, _, _⟩ := conj_hopfIdeal_properties q
    (Ideal.map (Ideal.Quotient.mk P) I_B)
  have hp : KillsIdeal k A P (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom P) q) :=
    killsIdeal_kPointsPullHom_mk P q
  generalize hpdef : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom P) q = p at hp
  have key : ∀ x, KillsIdeal k A P x →
      (KillsIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom I_B) x ↔
        KillsIdeal k A I_B (p⁻¹ * x * p)) := by
    intro x hx
    obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq P hx
    rw [← killsIdeal_map_mk_iff P _ x', ← hq, hqk, killsIdeal_map_mk_iff, map_mul, map_mul,
      map_inv, hpdef]
  have hconj : ∀ x, KillsIdeal k A I_B (g⁻¹ * x * g) ↔ KillsIdeal k A I_B (p⁻¹ * x * p) := by
    intro x
    by_cases hx : KillsIdeal k A P x
    · rw [← hk x]; exact key x hx
    · refine ⟨fun h => absurd (fun a ha => (hk x).mpr h a (hPB' ha)) hx, fun h => ?_⟩
      have h1 : KillsIdeal k A P (p⁻¹ * x * p) := fun a ha => h a (hPB ha)
      rw [hmemP] at h1 hp
      have h2 := mul_mem (mul_mem hp h1) (inv_mem hp)
      rw [show p * (p⁻¹ * x * p) * p⁻¹ = x by group, ← hmemP] at h2
      exact absurd h2 hx
  -- `g⁻¹ p` normalises `B`, hence lies in `B ⊆ P`
  have hnorm : ∀ y, KillsIdeal k A I_B ((g⁻¹ * p) * y * (g⁻¹ * p)⁻¹) ↔ KillsIdeal k A I_B y := by
    intro y
    have h := hconj (p * y * p⁻¹)
    rwa [show g⁻¹ * (p * y * p⁻¹) * g = (g⁻¹ * p) * y * (g⁻¹ * p)⁻¹ by group,
      show p⁻¹ * (p * y * p⁻¹) * p = y by group] at h
  have hh := killsIdeal_borel_of_normalises
    (fixedRegularCocharProperty_of_regularCocharProperty (regularCochar hred)) hB _ hnorm
  have hhP : KillsIdeal k A P (g⁻¹ * p) := fun a ha => hh a (hPB ha)
  rw [hmemP] at hhP hp ⊢
  have h3 := inv_mem (mul_mem hhP (inv_mem hp))
  rwa [show (g⁻¹ * p * p⁻¹)⁻¹ = g by group] at h3

/-- **Corollary.** For `G` connected reductive, a cocharacter `c` and `g ∈ G(k)`: if
`P_G(g c g⁻¹) = P_G(c)`, then `g ∈ P_G(c)(k)` (Borel, *Linear Algebraic Groups*, 11.16). -/
theorem killsIdeal_dynamicParabolicIdeal_of_cocharConj_eq
    (hred : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) (g : WithConv (A →ₐ[k] k))
    (h : dynamicParabolicIdeal k A (cocharConj g c) = dynamicParabolicIdeal k A c) :
    KillsIdeal k A (dynamicParabolicIdeal k A c) g := by
  refine killsIdeal_dynamicParabolicIdeal_of_normalises hred c g fun x => ?_
  rw [← h, killsIdeal_dynamicParabolicIdeal_cocharConj_iff,
    show g⁻¹ * (g * x * g⁻¹) * g = x by group, h]

end Parabolic

end GroupScheme
end AlgebraicGeometry
