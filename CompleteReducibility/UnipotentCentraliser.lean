import CompleteReducibility.DoubleCentraliser
import CompleteReducibility.NormalSubgroupCR
import AlgGroups.Structure.CitedMalleTesterman
import AlgGroups.Structure.CentralizerContraction
import AlgGroups.Structure.SemisimpleAut

/-!
# Unipotent elements and the component group of `C_G(H)`

Let `G = Spec A` be a connected reductive group over `k = k̄` of characteristic `p ≥ 0`, and let `H`
be a `G`-completely reducible subgroup of `G(k)`. Then
every unipotent element of `C_G(H)` lies in `C_G(H)°`, and if `p > 0` then `p ∤ [C_G(H) : C_G(H)°]`.
Proved here from the cited Malle–Testerman Theorems 6.10 (`MalleTestermanBorelCover`) and 17.10
(`MalleTestermanBorelTits`); the Jordan decomposition (Malle–Testerman Theorem 2.5) is in the
library.

## Main results

* `killsIdeal_centralizerIdentityIdeal_of_isUnipotentPoint`: a unipotent `u ∈ C_G(H)` lies in
  `C_G(H)°`. Proof: `u` lies in a Borel subgroup `B` (6.10), so the closure `U` of
  `⟨u⟩` is a closed subgroup of `B_u`, hence unipotent; `H` normalises `U`, so Borel–Tits (17.10)
  gives `λ` with `U ≤ U_λ` and `H ≤ P_λ`; as `H` is `G`-cr we may take `H ≤ L_λ`, so `λ` centralises
  `H` and `u ∈ U_λ ∩ C_G(H) ⊆ C_G(H)°` (`killsIdeal_centralizerIdentityIdeal_of_mem_uniSubgroup`).
* `not_dvd_index_identityComponent`: for any `G = Spec B` of finite type over `k = k̄` of
  characteristic `p > 0` whose unipotent points lie in `G°`, `p ∤ [G(k) : G°(k)]`. Each coset of
  `G°` is represented by a semisimple element (`g = g_s g_u`, `g_u ∈ G°`). A semisimple `s` with
  `s^p ∈ G°` lies in `G°`: for a function `b` with `b = 1` on `G°` and `b = 0` off `G°`, right
  translation `ρ_s` satisfies a squarefree polynomial on the span of the translates of `b`
  (semisimplicity) and `(X - 1)^p = X^p - 1` (as `s^p ∈ G°`), so `ρ_s b = b` and `b(s) = 1`. This is
  the consequence of Malle–Testerman 2.5 needed here ("the image of a semisimple element in
  the component group has order prime to `p`"), followed by Cauchy's theorem.
* `unipotent_mem_centralizerIdentity_and_not_dvd_relIndex`: both statements together.
* `not_dvd_relIndex_doubleCentralizer`: `p ∤ [D : D°]` for `D = C_G(C_G(H))`.
-/

open CategoryTheory AlgebraicGeometry WithConv Polynomial
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Semisimple elements and the identity component -/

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

/-! ### Unipotent elements of `C_G(H)` and the index of `C_G(H)°` -/

section UnipotentIndex

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private lemma killsIdeal_comap_conj_iff' (g x : WithConv (A →ₐ[k] k)) (I : Ideal A) :
    KillsIdeal k A (I.comap (conjAlgEquiv g).toRingHom) x ↔ KillsIdeal k A I (g⁻¹ * x * g) := by
  constructor
  · intro h b hb
    have h' := h (conjAlgEquiv g⁻¹ b) (by
      change conjAlgEquiv g (conjAlgEquiv g⁻¹ b) ∈ I
      rwa [conjAlgEquiv_conjAlgEquiv_inv])
    rwa [ofConv_conjAlgEquiv_apply, inv_inv] at h'
  · intro h a ha
    have h' : (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) = 0 := h _ ha
    rw [ofConv_conjAlgEquiv_apply] at h'
    have he : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rwa [he] at h'

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private lemma mem_uniSubgroup_cocharConj_iff' (g x : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ uniSubgroup k k (cocharConj g c) ↔ g⁻¹ * x * g ∈ uniSubgroup k k c := by
  rw [← killsIdeal_unipotent_iff, dynamicUnipotentIdeal_cocharConj, killsIdeal_comap_conj_iff',
    killsIdeal_unipotent_iff]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private lemma mem_leviSubgroup_cocharConj_iff'' (g x : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ leviSubgroup k k (cocharConj g c) ↔ g⁻¹ * x * g ∈ leviSubgroup k k c := by
  rw [← killsIdeal_levi_iff, dynamicLeviIdeal_cocharConj', killsIdeal_comap_conj_iff',
    killsIdeal_levi_iff]

omit [Algebra.FiniteType k A] in
/-- Unipotence of a point of a closed subgroup `Spec (A ⧸ I)` may be checked in `G`. -/
private lemma isUnipotentPoint_of_kPointsPullHom_mk (I : Ideal A) [I.IsHopfIdeal k]
    {z : WithConv ((A ⧸ I) →ₐ[k] k)}
    (hz : IsUnipotentPoint (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) z)) :
    IsUnipotentPoint z := by
  apply kPointsPullHom_mk_injective I
  have h := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) I) z).2
  change kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) z =
    jordanUnipotent (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) z) at hz
  rw [hz]
  exact h

variable [IsDomain A]

/-- **Unipotent elements of `C_G(H)` lie in `C_G(H)°`**, from the cited
Malle–Testerman Theorems 6.10 and 17.10. Here `G = Spec A` is connected reductive and `H ≤ G(k)` is
`G`-completely reducible. -/
theorem killsIdeal_centralizerIdentityIdeal_of_isUnipotentPoint
    (hBC : MalleTestermanBorelCover k A) (hBT : MalleTestermanBorelTits k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {H : Subgroup (WithConv (A →ₐ[k] k))}
    (hH : IsGCompletelyReducible k A
      (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    {u : WithConv (A →ₐ[k] k)} (huH : u ∈ Subgroup.centralizer (H : Set (WithConv (A →ₐ[k] k))))
    (hu : IsUnipotentPoint u) :
    KillsIdeal k A (centralizerIdentityIdeal k A (H : Set (WithConv (A →ₐ[k] k)))) u := by
  classical
  -- `u` lies in a Borel subgroup `B` (Malle–Testerman 6.10)
  obtain ⟨I₀, hB₀, -⟩ := exists_borelIdeal_and_conjugate_le (k := k) (A := A)
  obtain ⟨x, hx⟩ := hBC I₀ hB₀ u
  set I_B : Ideal A := I₀.comap (conjAlgEquiv x⁻¹).toRingHom
  have hkB : ∀ y, KillsIdeal k A I_B y ↔ KillsIdeal k A I₀ (x * y * x⁻¹) := fun y => by
    rw [killsIdeal_comap_conj_iff', inv_inv]
  have hBB : IsBorelIdeal k A I_B := hB₀.comap_bialgEquiv (conjBialgEquiv x⁻¹)
  obtain ⟨_, _, hBs, -⟩ := id hBB
  have huB : KillsIdeal k A I_B u := (hkB u).2 hx
  -- the unipotent points of `B` form a closed subgroup `B_u = Spec (A ⧸ I_u)`
  obtain ⟨_, -, hUk, -⟩ := unipotentPartIdeal_properties_of_solvable (k := k) (A := A ⧸ I_B) hBs
  set I_u : Ideal A := (unipotentPartIdeal k (A ⧸ I_B)).comap (Ideal.Quotient.mk I_B)
  have _ : I_u.IsHopfIdeal k := isHopfIdeal_comap_mk (k := k) I_B _
  have hBu : I_B ≤ I_u := fun a ha => Ideal.mem_comap.2 (by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact Ideal.zero_mem _)
  have hu_unip : ∀ y, KillsIdeal k A I_u y → IsUnipotentPoint y := by
    intro y hy
    obtain ⟨z, rfl⟩ := exists_kPointsPullHom_mk_eq I_B (fun a ha => hy a (hBu ha))
    exact isUnipotentPoint_kPointsPullHom _
      ((hUk z).1 ((killsIdeal_comap_mk_iff_pull I_B _ z).1 hy))
  have huu : KillsIdeal k A I_u u := by
    obtain ⟨z, rfl⟩ := exists_kPointsPullHom_mk_eq I_B huB
    exact (killsIdeal_comap_mk_iff_pull I_B _ z).2
      ((hUk z).2 (isUnipotentPoint_of_kPointsPullHom_mk I_B hu))
  -- `U` = closure of `⟨u⟩`: closed, unipotent, in `B`, normalised by `H`
  set Γ := Subgroup.zpowers u
  set J := vanishingIdeal k A Γ
  have hΓ : Γ ≤ killSubgroup (k := k) I_u :=
    Subgroup.zpowers_le.2 ((mem_killSubgroup_iff _ u).2 huu)
  have hJu : ∀ y, KillsIdeal k A J y → KillsIdeal k A I_u y := fun y hy =>
    (mem_killSubgroup_iff _ y).1
      (killSubgroup_vanishingIdeal_le hΓ ((mem_killSubgroup_iff _ y).2 hy))
  have huJ : KillsIdeal k A J u :=
    (mem_killSubgroup_iff _ u).1 (le_killSubgroup_vanishingIdeal Γ (Subgroup.mem_zpowers u))
  have hconj : ∀ g : WithConv (A →ₐ[k] k), Commute g u → ∀ y, KillsIdeal k A J y →
      KillsIdeal k A J (g * y * g⁻¹) := by
    intro g hg y hy
    have hΓg : ∀ z ∈ Γ, g * z * g⁻¹ ∈ Γ := by
      intro z hz
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      have he : g * u ^ n * g⁻¹ = u ^ n := by
        rw [(hg.zpow_right n).eq, mul_inv_cancel_right]
      rw [he]
      exact hz
    exact killsIdeal_vanishingIdeal_conj hΓg hy
  have hHN : ∀ h ∈ H, ∀ y, KillsIdeal k A J y →
      KillsIdeal k A J (h * y * h⁻¹) ∧ KillsIdeal k A J (h⁻¹ * y * h) := by
    intro h hh y hy
    have hc : Commute h u := Subgroup.mem_centralizer_iff.1 huH h hh
    refine ⟨hconj h hc y hy, ?_⟩
    have h2 := hconj h⁻¹ hc.inv_left y hy
    rwa [inv_inv] at h2
  -- Borel–Tits (Malle–Testerman 17.10)
  obtain ⟨c, hcU, hcN⟩ := hBT hred J inferInstance (fun y hy => hu_unip y (hJu y hy))
    ⟨I_B, hBB, fun y hy a ha => hJu y hy a (hBu ha)⟩
  have hHP : H ≤ parSubgroup k k c := fun h hh => hcN h (hHN h hh)
  have huc : u ∈ uniSubgroup k k c := hcU u huJ
  -- `H` is `G`-cr: conjugate `c` by `v ∈ U_c` to get `H ≤ L_d`
  obtain ⟨v, hv, hvx⟩ := exists_uniSubgroup_conj_eq_limitMapPoints c hred hHP hH
  set d := cocharConj v⁻¹ c
  have hHL : H ≤ leviSubgroup k k d := fun y hy => by
    rw [mem_leviSubgroup_cocharConj_iff'', inv_inv, ← hvx y hy]
    exact limitMapPoints_mem_leviSubgroup c _
  have hud : u ∈ uniSubgroup k k d := by
    rw [mem_uniSubgroup_cocharConj_iff', inv_inv]
    exact mul_mem (mul_mem hv huc) (inv_mem hv)
  have hcom := commute_cocharEval_of_le_leviSubgroup hHL
  exact killsIdeal_centralizerIdentityIdeal_of_mem_uniSubgroup (H : Set (WithConv (A →ₐ[k] k))) d
    (fun lam => Subgroup.mem_centralizer_iff.2 fun y hy => (hcom lam y hy).eq) hud huH

/-- **The index of `C_G(H)°` in `C_G(H)` is prime to `p`**, for
`G = Spec A` connected reductive and `H ≤ G(k)` `G`-completely reducible, `p = char k > 0`. -/
theorem not_dvd_relIndex_centralizerIdentity
    (hBC : MalleTestermanBorelCover k A) (hBT : MalleTestermanBorelTits k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {H : Subgroup (WithConv (A →ₐ[k] k))}
    (hH : IsGCompletelyReducible k A
      (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (hp : ringChar k ≠ 0) :
    ¬ ringChar k ∣ (killSubgroup (k := k) (centralizerIdentityIdeal k A
        (H : Set (WithConv (A →ₐ[k] k))))).relIndex
      (Subgroup.centralizer (H : Set (WithConv (A →ₐ[k] k)))) := by
  set S := (H : Set (WithConv (A →ₐ[k] k)))
  set I := centralizerSetIdeal k A S
  rw [relIndex_centralizerIdentity_eq_index]
  refine not_dvd_index_identityComponent (B := A ⧸ I) hp fun y hy => ?_
  set pull := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
  have hyC : pull y ∈ Subgroup.centralizer S := by
    rw [← killSubgroup_centralizerSetIdeal, mem_killSubgroup_iff]
    intro a ha
    change y.ofConv (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  exact (killsIdeal_comap_mk_iff_pull I _ y).1
    (killsIdeal_centralizerIdentityIdeal_of_isUnipotentPoint hBC hBT hred hH hyC
      (isUnipotentPoint_kPointsPullHom _ hy))

/-- **Unipotent elements of `C_G(H)` and the index of `C_G(H)°`.** Let `G = Spec A` be connected reductive and
`H = killSubgroup K` a closed `G`-completely reducible subgroup. Then every unipotent element of
`C_G(H)` lies in `C_G(H)°`, and if `p > 0` then `p ∤ [C_G(H) : C_G(H)°]`. Modulo the cited
Malle–Testerman Theorems 6.10 and 17.10. -/
theorem unipotent_mem_centralizerIdentity_and_not_dvd_relIndex
    (hBC : MalleTestermanBorelCover k A) (hBT : MalleTestermanBorelTits k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (K : Ideal A) [K.IsHopfIdeal k]
    (hH : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    (∀ g ∈ Subgroup.centralizer (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))),
        IsUnipotentPoint g →
        g ∈ killSubgroup (k := k)
          (centralizerIdentityIdeal k A (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))))) ∧
      (ringChar k ≠ 0 →
        ¬ ringChar k ∣ (killSubgroup (k := k) (centralizerIdentityIdeal k A
            (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))))).relIndex
          (Subgroup.centralizer (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))))) :=
  ⟨fun _ hg hgu => (mem_killSubgroup_iff _ _).2
      (killsIdeal_centralizerIdentityIdeal_of_isUnipotentPoint hBC hBT hred hH hg hgu),
    not_dvd_relIndex_centralizerIdentity hBC hBT hred hH⟩

/-! ### The index of the double centraliser -/

/-- **`p ∤ [D : D°]`** for the double centraliser `D = C_G(C_G(H))` of a closed `G`-cr subgroup `H`: Lemma 6.1 applied to `C_G(H)`, which is `G`-cr by the cited
`CentralizerGCROfGCR`. -/
theorem not_dvd_relIndex_doubleCentralizer (hCent : CentralizerGCROfGCR k A)
    (hBC : MalleTestermanBorelCover k A) (hBT : MalleTestermanBorelTits k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (K : Ideal A) [K.IsHopfIdeal k]
    (hH : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    ringChar k ≠ 0 →
      ¬ ringChar k ∣ (killSubgroup (k := k) (centralizerIdentityIdeal k A
          (Subgroup.centralizer (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))) :
            Set (WithConv (A →ₐ[k] k))))).relIndex
        (Subgroup.centralizer (Subgroup.centralizer
          (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))) : Set (WithConv (A →ₐ[k] k)))) := by
  have h1 := hCent hred K hH
  set S := (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k)))
  rw [← killSubgroup_centralizerSetIdeal S] at h1 ⊢
  exact not_dvd_relIndex_centralizerIdentity hBC hBT hred h1

/-- `[D : D°]` is a unit in `k`: finite, and prime to `p` if `p > 0`. -/
theorem cast_relIndex_doubleCentralizer_ne_zero (hCent : CentralizerGCROfGCR k A)
    (hBC : MalleTestermanBorelCover k A) (hBT : MalleTestermanBorelTits k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (K : Ideal A) [K.IsHopfIdeal k]
    (hH : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    (((killSubgroup (k := k) (centralizerIdentityIdeal k A
          (Subgroup.centralizer (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))) :
            Set (WithConv (A →ₐ[k] k))))).relIndex
        (Subgroup.centralizer (Subgroup.centralizer
          (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))) :
            Set (WithConv (A →ₐ[k] k)))) : ℕ) : k) ≠ 0 := by
  rw [Ne, ringChar.spec]
  by_cases hp : ringChar k = 0
  · rw [hp, zero_dvd_iff]
    exact relIndex_centralizerIdentity_ne_zero _
  · exact not_dvd_relIndex_doubleCentralizer hCent hBC hBT hred K hH hp

end UnipotentIndex

end GroupScheme
end AlgebraicGeometry
