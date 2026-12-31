/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Subgroups.ClosedPoints
import AlgGroups.Structure.Subgroups.SubgroupClass
import AlgGroups.Structure.Cited.CitedMalleTesterman
import AlgGroups.Structure.FixedPoints.CentraliserContraction

/-!
# Semisimple elements and the index of the identity component

* `killsIdeal_identityComponentIdeal_of_pow`: for `p = char k > 0`, a semisimple `s ∈ G(k)` with `s^p ∈ G°` lies in `G°`. For a function `b` with
  `b = 1` on `G°` and `b = 0` off `G°`, right translation `ρ_s` satisfies a squarefree polynomial on the span of the translates of `b`
  (semisimplicity) and `(X - 1)^p = X^p - 1` (as `s^p ∈ G°`), so `ρ_s b = b` and `b(s) = 1`.
* `not_dvd_index_identityComponent`: for any `G = Spec B` of finite type over `k = k̄` of characteristic `p > 0` whose unipotent points lie in `G°`,
  `p ∤ [G(k) : G°(k)]`. Each coset of `G°` is represented by a semisimple element (`g = g_s g_u`, `g_u ∈ G°`), so this follows from the previous result
  and Cauchy's theorem. It is the part of Malle–Testerman, Theorem 2.5, needed for `CompleteReducibility.UnipotentCentraliser`.
-/

open CategoryTheory AlgebraicGeometry WithConv Polynomial
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Component

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

/-- A function `b` on `G = Spec B` equal to `1` on `G°(k)` and to `0` on the other points: take
`1 = a + b` with `a` in the minimal prime `p₀` of `G°` and `b` in the product of the other minimal
primes (distinct minimal primes are comaximal). -/
lemma exists_indicator_identityComponent :
    ∃ b : B, ∀ x : WithConv (B →ₐ[k] k),
      (KillsIdeal k B (identityComponentIdeal k B) x → x.ofConv b = 1) ∧
      (¬ KillsIdeal k B (identityComponentIdeal k B) x → x.ofConv b = 0) := by
  classical
  have _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hfin : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
  set p₀ := identityComponentIdeal k B
  set S := hfin.toFinset.erase p₀
  have hcop : IsCoprime p₀ (∏ p ∈ S, p) := IsCoprime.prod_right fun p hp =>
    minimalPrimes_pairwise_isCoprime k B (identityComponentIdeal_mem_minimalPrimes k B)
      (hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp).symm
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.1 hcop
  refine ⟨b, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h := congrArg x.ofConv hab
    rwa [map_add, map_one, hx a ha, zero_add] at h
  · obtain ⟨p, ⟨hp, hple⟩, -⟩ := existsUnique_minimalPrime_le_ker k B x
    have hne : p ≠ p₀ := by
      rintro rfl
      exact hx fun c hc => (RingHom.mem_ker).1 (hple hc)
    have hbp : b ∈ p :=
      (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 hp⟩)))
        hb
    exact (RingHom.mem_ker).1 (hple hbp)

omit [IsAlgClosed k] [Algebra.FiniteType k B] in
private lemma pow_funLeft_apply (s : WithConv (B →ₐ[k] k)) (n : ℕ)
    (φ : WithConv (B →ₐ[k] k) → k) (x : WithConv (B →ₐ[k] k)) :
    ((LinearMap.funLeft k k (· * s)) ^ n) φ x = φ (x * s ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.funLeft_apply, ih, pow_succ', mul_assoc]

/-- **A semisimple element whose `p`-th power lies in `G°` lies in `G°`** (`p = char k > 0`). -/
theorem killsIdeal_identityComponentIdeal_of_pow (hp : ringChar k ≠ 0)
    {s : WithConv (B →ₐ[k] k)} (hs : IsSemisimplePoint s)
    (hsp : KillsIdeal k B (identityComponentIdeal k B) (s ^ ringChar k)) :
    KillsIdeal k B (identityComponentIdeal k B) s := by
  classical
  set p := ringChar k
  set p₀ := identityComponentIdeal k B
  have hpr : p.Prime := CharP.char_prime_of_ne_zero k hp
  have _ : Fact p.Prime := ⟨hpr⟩
  have _ : CharP k p := ringChar.charP k
  obtain ⟨b, hb⟩ := exists_indicator_identityComponent (k := k) (B := B)
  have hb1 := fun x => (hb x).1
  have hb0 := fun x => (hb x).2
  -- functions on `G(k)`, right translation by `s`, and evaluation
  set ρ : Module.End k (WithConv (B →ₐ[k] k) → k) := LinearMap.funLeft k k (· * s)
  obtain ⟨W, hWfin, hbW⟩ := (regularComodule k B).exists_fg_subcomodule_mem b
  set f : Module.End k W.toSubmodule := (W.toComodule.toAutHom s).toLinearMap
  set ev : W.toSubmodule →ₗ[k] (WithConv (B →ₐ[k] k) → k) :=
    LinearMap.pi (fun x => x.ofConv.toLinearMap) ∘ₗ W.toSubmodule.subtype
  have hint : ev ∘ₗ f = ρ ∘ₗ ev := by
    ext w x
    change x.ofConv ((W.toComodule.toAutHom s w : W.toSubmodule) : B) = (x * s).ofConv w.1
    rw [regularSubcomodule_toAutHom_apply, ← comp_rightTransAlgHom x s]
    rfl
  have hpoly : ∀ P : k[X], ev ∘ₗ aeval f P = aeval ρ P ∘ₗ ev := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hP, hQ]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
        LinearMap.comp_smul, LinearMap.smul_comp]
      congr 1
      exact (Module.End.commute_pow_left_of_commute hint.symm n).symm
  set φ₀ := ev ⟨b, hbW⟩
  -- the minimal polynomial of `f` (squarefree) kills `φ₀`
  set M := minpoly k f
  have hsq : Squarefree M :=
    ((isSemisimplePoint_iff_forall_subcomodule s).1 hs W).minpoly_squarefree
  have hM : aeval ρ M φ₀ = 0 := by
    have h0 : aeval f M = 0 := minpoly.aeval k f
    have h := LinearMap.congr_fun (hpoly M) ⟨b, hbW⟩
    rw [h0, LinearMap.comp_zero, LinearMap.zero_apply, LinearMap.comp_apply] at h
    exact h.symm
  -- `(X - 1)^p` kills `φ₀`, as `s^p ∈ G°`
  have hφ : ∀ x, φ₀ x = x.ofConv b := fun x => rfl
  have hQ : aeval ρ ((X - C (1 : k)) ^ p) φ₀ = 0 := by
    rw [sub_pow_char, ← C_pow, one_pow, map_sub, aeval_X_pow, aeval_C, map_one,
      LinearMap.sub_apply, sub_eq_zero]
    funext x
    rw [pow_funLeft_apply, one_apply_eq_self, hφ, hφ]
    have hiff : KillsIdeal k B p₀ (x * s ^ p) ↔ KillsIdeal k B p₀ x := by
      simp only [← mem_killSubgroup_iff] at hsp ⊢
      exact ⟨fun h => by simpa using mul_mem h (inv_mem hsp), fun h => mul_mem h hsp⟩
    by_cases hx : KillsIdeal k B p₀ x
    · rw [hb1 _ hx, hb1 _ (hiff.2 hx)]
    · rw [hb0 _ hx, hb0 _ (mt hiff.1 hx)]
  -- so does their gcd, which divides `X - 1`
  set g := EuclideanDomain.gcd M ((X - C (1 : k)) ^ p)
  have hg : aeval ρ g φ₀ = 0 := by
    have hab : g = M * EuclideanDomain.gcdA M ((X - C (1 : k)) ^ p) +
        (X - C (1 : k)) ^ p * EuclideanDomain.gcdB M ((X - C (1 : k)) ^ p) :=
      EuclideanDomain.gcd_eq_gcd_ab _ _
    rw [hab, map_add, LinearMap.add_apply, mul_comm M, mul_comm _ (EuclideanDomain.gcdB _ _),
      map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hM, hQ, map_zero, map_zero,
      add_zero]
  have hgdvd : g ∣ X - C (1 : k) := by
    have hprime : Prime (X - C (1 : k)) := prime_X_sub_C 1
    obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hprime p).1 (EuclideanDomain.gcd_dvd_right _ _)
    have hsqg : Squarefree g := hsq.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
    have hi1 : i ≤ 1 := by
      by_contra h
      have hdvd : (X - C (1 : k)) * (X - C (1 : k)) ∣ g := by
        rw [← pow_two]
        exact (pow_dvd_pow _ (by omega)).trans hassoc.symm.dvd
      exact hprime.not_isUnit (hsqg _ hdvd)
    exact hassoc.dvd.trans ((pow_dvd_pow _ hi1).trans (pow_one _).dvd)
  obtain ⟨h, hh⟩ := hgdvd
  have hfix : aeval ρ (X - C (1 : k)) φ₀ = 0 := by
    rw [hh, mul_comm, map_mul, mul_apply_eq_comp, hg, map_zero]
  rw [map_sub, aeval_X, aeval_C, map_one, LinearMap.sub_apply, sub_eq_zero] at hfix
  have h1 := congr_fun hfix 1
  rw [one_apply_eq_self, LinearMap.funLeft_apply, one_mul, hφ, hφ,
    hb1 1 (fun a ha => (mem_killSubgroup_iff _ _).1 (one_mem _) a ha)] at h1
  by_contra hns
  rw [hb0 s hns] at h1
  exact zero_ne_one h1

/-- `G°(k)` is normal in `G(k)`. -/
instance normal_killSubgroup_identityComponentIdeal :
    (killSubgroup (k := k) (identityComponentIdeal k B)).Normal := by
  refine ⟨fun n hn g => (mem_killSubgroup_iff _ _).2 fun a ha => ?_⟩
  have ha' : conjAlgEquiv g a ∈ identityComponentIdeal k B := by
    rw [← comap_conjAlgEquiv_identityComponentIdeal (k := k) (A := B) g] at ha
    exact ha
  have h := (mem_killSubgroup_iff _ _).1 hn _ ha'
  rwa [ofConv_conjAlgEquiv_apply] at h

/-- **The index of `G°` is prime to `p`** if every unipotent point of `G` lies in `G°`
(`p = char k > 0`). Every coset of `G°` has a semisimple representative, whose order modulo `G°` is
prime to `p` (`killsIdeal_identityComponentIdeal_of_pow`); conclude by Cauchy's theorem. -/
theorem not_dvd_index_identityComponent (hp : ringChar k ≠ 0)
    (hU : ∀ y : WithConv (B →ₐ[k] k), IsUnipotentPoint y →
      KillsIdeal k B (identityComponentIdeal k B) y) :
    ¬ ringChar k ∣ (killSubgroup (k := k) (identityComponentIdeal k B)).index := by
  set p := ringChar k
  set N := killSubgroup (k := k) (identityComponentIdeal k B)
  have _ : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k hp⟩
  intro hdvd
  have _ : N.FiniteIndex := ⟨index_killSubgroup_identityComponentIdeal_ne_zero⟩
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := WithConv (B →ₐ[k] k) ⧸ N) p hdvd
  induction q using QuotientGroup.induction_on with
  | H x =>
    have hxp : x ^ p ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq, pow_orderOf_eq_one]
    have hxN : x ∉ N := by
      intro hx
      rw [(QuotientGroup.eq_one_iff x).2 hx, orderOf_one] at hq
      exact (Fact.out : p.Prime).one_lt.ne hq
    set s := jordanSemisimple x
    set v := jordanUnipotent x
    have hx : x = s * v := jordan_mul x
    have hv : v ∈ N := (mem_killSubgroup_iff _ _).2 (hU v (isUnipotentPoint_jordanUnipotent x))
    have hsp : s ^ p ∈ N := by
      have he : s ^ p = x ^ p * (v ^ p)⁻¹ := by
        rw [hx, (jordan_commute x).mul_pow, mul_inv_cancel_right]
      rw [he]
      exact mul_mem hxp (inv_mem (pow_mem hv p))
    have hsN : s ∈ N := (mem_killSubgroup_iff _ _).2
      (killsIdeal_identityComponentIdeal_of_pow hp (isSemisimplePoint_jordanSemisimple x)
        ((mem_killSubgroup_iff _ _).1 hsp))
    exact hxN (hx ▸ mul_mem hsN hv)

end Component

end GroupScheme
end AlgebraicGeometry
