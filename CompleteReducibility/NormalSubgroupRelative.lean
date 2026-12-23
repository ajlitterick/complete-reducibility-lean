import AlgGroups.Structure.Disconnected.TorusData
import CompleteReducibility.CitedResults
import CompleteReducibility.CommutingReductive
import CompleteReducibility.CommutingProducts
import CompleteReducibility.LeviCR
import AlgGroups.Structure.Isogeny.Cocharacters

/-!
# Complete reducibility relative to a normal subgroup

Let `G = Spec A` be a reductive group over `k = k̄` and `N` a closed normal subgroup; both may be disconnected. A subgroup `X ≤ N(k)` is
`G`-completely reducible iff it is `N`-completely reducible (Bate–Martin–Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew.
Math. 621 (2008), Proposition 2.8). It is proved here with nothing assumed.

* `isGCompletelyReducible_map_pull_iff_of_isReductive_of_normal`: the equivalence, for abstract subgroups `X`.
* `gcrIffNormalSubgroupCR`: the named proposition `GCRIffNormalSubgroupCR k A` holds.
* `isGCompletelyReducible_map_pull_of_cochar_normalizes`: `N`-cr implies `G`-cr whenever `N` is reductive and normalised by all cocharacters of `G`.
* `exists_centralizing_mul_cochar_of_normalizes`: if a cocharacter `c` normalises a reductive group `N`, then a multiple of `c` is the product of a
  cocharacter centralising `N` and a cocharacter of `N`.
* `isReductive_vanishingIdeal_sup_cocharImage`: in that situation `N c(𝔾ₘ)` is closed and reductive.
* `isReductive_quotient_of_normal`: a reduced closed normal subgroup of a reductive group is reductive.

Proof. Let `X ≤ N` with `X ≤ P_c`. In `H = N c(𝔾ₘ)` choose a maximal torus `T` containing the image of `c`, and let `z` be the sum of the conjugates
of `c` under the Weyl group `W = N_H(T)/C_H(T)`. Then `z` is central in `H`, and `|W| c - z` has values in `[H, H] ≤ N`, so it is a cocharacter `d` of
`N` with `P_d ∩ N = P_c ∩ N` and `L_d ∩ N = L_c ∩ N`. Hence an element of `N` which conjugates `X` into `L_d` also conjugates it into `L_c`.
Conversely, if `c` is a cocharacter of `N` and `u ∈ U_c` conjugates `X` into `L_c`, then `u⁻¹ c(t) u c(t)⁻¹ ∈ N`, and its limit as `t → 0` is `u⁻¹`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-! ### Maximal tori and their normalisers -/

/-- In a connected reductive group, a cocharacter of a maximal torus `T` centralised by `N_G(T)` is central. -/
private lemma commute_of_forall_normalizer_commute [IsDomain A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ)
    (h : ∀ n ∈ normalizerPoints k I, ∀ lam : kˣ, Commute n (cocharEval (k := k) γ lam))
    (g : WithConv (A →ₐ[k] k)) (lam : kˣ) : Commute g (cocharEval (k := k) γ lam) := by
  have h0 : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I γ hγ α = 0 := by
    intro α hα
    obtain ⟨s, -, -, -, -, hs, -⟩ := exists_weyl_reflection I hred hT α hα
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective s
    have h1 := (mk_smul_cocharLatticeOf_eq_iff I hT.isTorus γ hγ n).mpr
      ((killsIdeal_dynamicLeviIdeal_iff_commute γ n.1).mpr fun t => (h n.1 n.2 t).eq.symm)
    have h2 := hs (cocharLatticeOf I γ hγ)
    rw [h1] at h2
    omega
  have e : dynamicLeviIdeal k A γ = dynamicLeviIdeal k A (trivialCocharacter k _) := by
    refine (dynamicLeviIdeal_eq_dynamicLeviIdeal_iff I hT.isTorus _ _ hγ
      (cocharFactorsThrough_trivialCocharacter I)).mpr fun α hα => ?_
    rw [cocharLatticeOf_trivialCocharacter]
    exact ⟨fun _ => rfl, fun _ => h0 α hα⟩
  rw [dynamicLeviIdeal_trivial] at e
  have hg : KillsIdeal k A (dynamicLeviIdeal k A γ) g := by
    rw [e]
    intro a ha
    rw [(Submodule.mem_bot A).mp ha, map_zero]
  exact ((killsIdeal_dynamicLeviIdeal_iff_commute γ g).mp hg lam).symm

/-- The same for a connected reductive closed subgroup `L = Spec (A ⧸ K)` of `G` containing the maximal torus `T`
of `G`: if `N_L(T)` centralises `γ ∈ Y(T)`, then `L` does. -/
private lemma commute_of_forall_normalizer_commute_subgroup
    (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)]
    (hred : IsReductive k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k)))
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hKI : K ≤ I)
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ)
    (h : ∀ n ∈ normalizerPoints k I, KillsIdeal k A K n →
      ∀ lam : kˣ, Commute n (cocharEval (k := k) γ lam))
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A K g) (lam : kˣ) :
    Commute g (cocharEval (k := k) γ lam) := by
  have hγK : CocharFactorsThrough K γ := fun a ha => hγ a (hKI ha)
  have hT' := hT.map_mk K hKI
  have _ := hT'.isHopfIdeal
  have _ := hT'.isDomain
  have hγ' : CocharFactorsThrough (k := k) (A := A ⧸ K) (I.map (Ideal.Quotient.mk K))
      (cocharRestrict K γ hγK) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    rw [cocharAlg_cocharRestrict]
    exact hγ a ha
  obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq K hg
  have hN : ∀ n ∈ normalizerPoints k (I.map (Ideal.Quotient.mk K)), ∀ t : kˣ,
      n * cocharEval (k := k) (cocharRestrict K γ hγK) t =
        cocharEval (k := k) (cocharRestrict K γ hγK) t * n := by
    intro n hn t
    apply kPointsPullHom_mk_injective K
    rw [map_mul, map_mul, kPointsPullHom_cocharEval_cocharRestrict]
    refine (h _ ?_ (killsIdeal_kPointsPullHom_mk K n) t).eq
    rw [mem_normalizerPoints_iff] at hn ⊢
    intro y hy
    obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq K (fun a ha => hy a (hKI ha))
    have h2 := hn y ((killsIdeal_map_mk_iff K I y).mpr hy)
    rw [killsIdeal_map_mk_iff, killsIdeal_map_mk_iff] at h2
    simpa only [map_mul, map_inv] using h2
  have h1 := congrArg (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K))
    (commute_of_forall_normalizer_commute hred hT' (cocharRestrict K γ hγK) hγ' hN x lam).eq
  rw [map_mul, map_mul, kPointsPullHom_cocharEval_cocharRestrict] at h1
  exact h1

/-- Frattini argument: if `x` normalises the connected subgroup `L = Spec (A ⧸ K) ≥ T`, then `q x ∈ N_G(T)`
for some `q ∈ L(k)`. -/
private lemma exists_mul_mem_normalizerPoints [_root_.IsReduced A]
    (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)]
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hKI : K ≤ I)
    (x : WithConv (A →ₐ[k] k)) (hx : ∀ y, KillsIdeal k A K y → KillsIdeal k A K (x * y * x⁻¹)) :
    ∃ q, KillsIdeal k A K q ∧ q * x ∈ normalizerPoints k I := by
  obtain ⟨_, _, _, hk, _, _⟩ := conj_hopfIdeal_properties x I
  have hT' := hT.conj x
  have hK' : K ≤ Ideal.comap (conjAlgEquiv x).toRingHom I := by
    refine le_of_forall_killsIdeal (k := k) _ _ fun y hy => ?_
    have h1 := hx _ fun a ha => (hk y).mp hy a (hKI ha)
    have e : x * (x⁻¹ * y * x) * x⁻¹ = y := by group
    rwa [e] at h1
  obtain ⟨q, hq, h1, h2⟩ := BMR.exists_conj_of_isMaxTorusIdeal K hT hT' hKI hK'
  refine ⟨q, hq, (mem_normalizerPoints_iff I _).mpr fun h hh => ⟨?_, ?_⟩⟩
  · have h3 := h1 (x * h * x⁻¹) ((hk _).mpr (by
      have e : x⁻¹ * (x * h * x⁻¹) * x = h := by group
      rwa [e]))
    have e : q * x * h * (q * x)⁻¹ = q * (x * h * x⁻¹) * q⁻¹ := by group
    rwa [e]
  · have h3 := (hk _).mp (h2 h hh)
    have e : (q * x)⁻¹ * h * (q * x) = x⁻¹ * (q⁻¹ * h * q) * x := by group
    rwa [e]

/-- The `k`-points of the image of a cocharacter `c` are the points `c(t)`, `t ∈ kˣ`. -/
theorem exists_cocharEval_eq_of_mem_cocharImageIdeal (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {s : WithConv (A →ₐ[k] k)}
    (hs : s ∈ killSubgroup (k := k) (cocharImageIdeal k c)) : ∃ t : kˣ, cocharEval (k := k) c t = s := by
  have hs' : KillsIdeal k A (RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom) s := by
    intro a ha
    refine (mem_killSubgroup_iff _ _).mp hs a ((mem_cocharImageIdeal c a).mpr ?_)
    rw [← cocharBialgHom_toAlgHom]
    exact ha
  obtain ⟨p, rfl⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker (cocharBialgHom c) hs'
  have hu : p.ofConv (LaurentPolynomial.T 1) * p.ofConv (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]; simp
  let t : kˣ := ⟨p.ofConv (LaurentPolynomial.T 1), p.ofConv (LaurentPolynomial.T (-1)), hu, by rw [mul_comm]; exact hu⟩
  have hpt : laurentEvalT (k := k) k t = p.ofConv := by
    apply AddMonoidAlgebra.algHom_ext'
    · apply MonoidHom.ext_mint
      change laurentEvalT (k := k) k t (AddMonoidAlgebra.single 1 1) = p.ofConv (AddMonoidAlgebra.single 1 1)
      rw [laurentEvalT_single, zpow_one, smul_eq_mul, mul_one]
      rfl
    · exact Subsingleton.elim _ _
  refine ⟨t, ?_⟩
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rw [cocharEval_apply, hpt, ← cocharBialgHom_toAlgHom]
  rfl

/-- Every cocharacter of `H`, possibly disconnected, factors through a maximal torus of `H`. -/
theorem exists_isMaxTorusIdeal_cocharFactorsThrough (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ I : Ideal A, IsMaxTorusIdeal k A I ∧ CocharFactorsThrough I c := by
  set J := identityComponentIdeal k A with hJ
  have hc0 : CocharFactorsThrough J c := cocharFactorsThrough_identityComponentIdeal' c
  have hK := isTorusIdeal_cocharImageIdeal (k := k) (cocharRestrict J c hc0)
  have _ := hK.isHopfIdeal
  have _ := hK.isDomain
  obtain ⟨I, _, _, hIT, hIle, hmax⟩ := exists_maximalTorus_le (k := k) (A := A ⧸ J) _ hK.isTorus
  have hI : IsMaxTorusIdeal k (A ⧸ J) I := (isMaxTorusIdeal_iff I).mpr ⟨hIT, hmax⟩
  have hc : CocharFactorsThrough (I.comap (Ideal.Quotient.mk J)) c := by
    intro a ha
    rw [← cocharAlg_cocharRestrict J c hc0 a]
    exact hIle ha
  exact ⟨I.comap (Ideal.Quotient.mk J), hI.comap_identityComponentIdeal, hc⟩

/-! ### Averaging a cocharacter over the Weyl group -/

private lemma smul_sum_smul_eq {W Y : Type*} [Group W] [Fintype W] [AddCommGroup Y] [DistribMulAction W Y] (w : W) (y : Y) :
    w • ∑ v : W, v • y = ∑ v : W, v • y := by
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun v => smul_smul w v y

/-- If `N` contains all commutators and `[e] = ∑ w ∈ s, ([c] - w • [c])` in `Y(T)`, then `e` has values in `N`. -/
private lemma cocharEval_mem_of_sum_sub_smul [_root_.IsReduced A] (N : Subgroup (WithConv (A →ₐ[k] k)))
    (hN : ∀ x y : WithConv (A →ₐ[k] k), x * y * x⁻¹ * y⁻¹ ∈ N) {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) (s : Finset (WeylGroup k I)) :
    ∀ (e : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (he : CocharFactorsThrough I e),
      cocharLatticeOf I e he = ∑ w ∈ s, (cocharLatticeOf I c hc - w • cocharLatticeOf I c hc) → ∀ t : kˣ, cocharEval (k := k) e t ∈ N := by
  classical
  set y := cocharLatticeOf I c hc with hy
  induction s using Finset.induction_on with
  | empty =>
    intro e he h t
    have h1 := cocharEval_zpow_eq_mul I hT.isTorus he he he 1 1 (fun x => by simp [h]) t
    have h2 : cocharEval (k := k) e t = 1 := by simpa using h1
    rw [h2]; exact one_mem N
  | insert w s hw ih =>
    intro e he h t
    rw [Finset.sum_insert hw] at h
    obtain ⟨e₁, he₁, h₁⟩ := exists_cocharLatticeOf_eq I hT.isTorus (∑ w ∈ s, (y - w • y))
    obtain ⟨e₂, he₂, h₂⟩ := exists_cocharLatticeOf_eq I hT.isTorus (y - w • y)
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective w
    obtain ⟨e₃, he₃, h₃⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((QuotientGroup.mk m : WeylGroup k I) • y)
    have h4 := cocharEval_eq_conj_of_cocharLatticeOf_eq_smul I hT.isTorus m c e₃ hc he₃ h₃ t
    have h5 : cocharEval (k := k) e t = cocharEval (k := k) e₂ t * cocharEval (k := k) e₁ t := by
      simpa using cocharEval_zpow_eq_mul I hT.isTorus he he₂ he₁ 1 1 (fun x => by rw [h, h₁, h₂]; simp) t
    have h6 : cocharEval (k := k) c t = cocharEval (k := k) e₂ t * cocharEval (k := k) e₃ t := by
      simpa using cocharEval_zpow_eq_mul I hT.isTorus hc he₂ he₃ 1 1 (fun x => by rw [h₂, h₃]; simp [hy]) t
    have h7 : cocharEval (k := k) e₂ t = cocharEval (k := k) c t * m.1 * (cocharEval (k := k) c t)⁻¹ * m.1⁻¹ := by
      rw [eq_mul_inv_of_mul_eq h6.symm, h4]; group
    rw [h5, h7]
    exact mul_mem (hN _ _) (ih e₁ he₁ h₁ t)

/-- **A multiple of a cocharacter is a central cocharacter times one with values in `N`.** Let `H` be reductive, possibly disconnected, let
`N ≤ H(k)` contain all commutators, and let `c` be a cocharacter of `H`. Then `c(tⁿ) = e(t) = z(t) d(t)` for some `n ≥ 1`, a cocharacter `z` centralised
by `H(k)`, and a cocharacter `d` with values in `N`. Take a maximal torus `T` containing the image of `c`, let `n` be the order of the Weyl group
`W = N_H(T)/C_H(T)`, and let `z` be the sum of the `W`-conjugates of `c`. -/
theorem exists_central_mul_cochar_of_commutator_mem [_root_.IsReduced A] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (N : Subgroup (WithConv (A →ₐ[k] k))) (hN : ∀ x y : WithConv (A →ₐ[k] k), x * y * x⁻¹ * y⁻¹ ∈ N)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ (n : ℕ) (e z d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))), 0 < n ∧ IsCocharPow e c n ∧ (∀ g t, Commute g (cocharEval (k := k) z t)) ∧
      (∀ t, cocharEval (k := k) d t ∈ N) ∧ ∀ t, cocharEval (k := k) e t = cocharEval (k := k) z t * cocharEval (k := k) d t := by
  classical
  obtain ⟨I, hT, hc⟩ := exists_isMaxTorusIdeal_cocharFactorsThrough c
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have _ : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  let _ := Fintype.ofFinite (WeylGroup k I)
  set y := cocharLatticeOf I c hc with hy
  obtain ⟨z, hz, hzl⟩ := exists_cocharLatticeOf_eq I hT.isTorus (∑ w : WeylGroup k I, w • y)
  obtain ⟨d, hd, hdl⟩ := exists_cocharLatticeOf_eq I hT.isTorus (∑ w : WeylGroup k I, (y - w • y))
  -- `z` is centralised by `N_H(T)`
  have hzN : ∀ n ∈ normalizerPoints k I, ∀ t : kˣ, Commute n (cocharEval (k := k) z t) := by
    intro n hn t
    refine ((killsIdeal_dynamicLeviIdeal_iff_commute z n).mp ((mk_smul_cocharLatticeOf_eq_iff I hT.isTorus z hz ⟨n, hn⟩).mp ?_) t).symm
    rw [hzl]
    exact smul_sum_smul_eq _ _
  -- hence by `H`
  set J₀ := identityComponentIdeal k A with hJ₀
  have hIprime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hT.isDomain
  have hJI : J₀ ≤ I := identityComponentIdeal_le_of_isPrime I
  have hz0 : ∀ g, KillsIdeal k A J₀ g → ∀ t : kˣ, Commute g (cocharEval (k := k) z t) := fun g hg t =>
    commute_of_forall_normalizer_commute_subgroup J₀ (isReductive_quotient_identityComponentIdeal hred) hT hJI z hz
      (fun n hn _ => hzN n hn) hg t
  have hzc : ∀ g t, Commute g (cocharEval (k := k) z t) := by
    intro g t
    obtain ⟨q, hq, hqg⟩ := exists_mul_mem_normalizerPoints J₀ hT hJI g fun y hy => killsIdeal_identityComponentIdeal_conj g hy
    have h2 := (hz0 q hq t).inv_left.mul_left (hzN _ hqg t)
    rwa [inv_mul_cancel_left] at h2
  have hdN := cocharEval_mem_of_sum_sub_smul N hN hT c hc
  obtain ⟨e, he, hel⟩ := exists_cocharLatticeOf_eq I hT.isTorus (Fintype.card (WeylGroup k I) • y)
  refine ⟨Fintype.card (WeylGroup k I), e, z, d, Fintype.card_pos,
    isCocharPow_of_cocharLatticeOf I hT.isTorus he hc _ fun x => by rw [hel]; simp [hy], hzc, hdN Finset.univ d hd hdl, fun t => ?_⟩
  have h := cocharEval_zpow_eq_mul I hT.isTorus he hz hd 1 1 (fun x => by
    rw [hel, hzl, hdl, Finset.sum_sub_distrib]; simp [hy]) t
  simpa using h

/-! ### The group `N c(𝔾ₘ)` -/

/-- **A reduced closed subgroup `K` normalised by a reductive closed subgroup `J ≥ K` is reductive.** Neither group need be connected
(for connected ones see `isReductive_of_normalised`). -/
theorem isReductive_of_forall_conj_mem [_root_.IsReduced A] (J K : Ideal A) [J.IsHopfIdeal k] [K.IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ J)] [_root_.IsReduced (A ⧸ K)] (hJK : J ≤ K) (hJ : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)))
    (hnorm : ∀ h ∈ killSubgroup (k := k) J, ∀ x ∈ killSubgroup (k := k) K, h * x * h⁻¹ ∈ killSubgroup (k := k) K) :
    IsReductive k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k)) := by
  set R := unipotentRadicalIdealOf (k := k) K with hR
  have hRdom : IsDomain (A ⧸ R) := isDomain_quotient_unipotentRadicalIdealOf K
  have hN : ∀ h x : WithConv (A →ₐ[k] k), KillsIdeal k A J h → KillsIdeal k A R x → KillsIdeal k A R (h * x * h⁻¹) := by
    intro h x hh hx
    have hval : ∀ (y : WithConv (A →ₐ[k] k)) (a : A), y.ofConv (conjAlgEquiv h a) = (h * y * h⁻¹).ofConv a := fun y a =>
      AlgHom.congr_fun (comp_conjAlgEquiv y h) a
    have hle : K ≤ Ideal.comap (conjAlgEquiv h).toRingHom K := by
      intro a ha
      have h1 : conjAlgEquiv h a ∈ vanishingIdeal k A (killSubgroup (k := k) K) :=
        (mem_vanishingIdeal_iff k A _ _).mpr fun y hy => by
          rw [hval]
          exact (mem_killSubgroup_iff K _).mp (hnorm h ((mem_killSubgroup_iff J h).mpr hh) y hy) a ha
      rw [vanishingIdeal_killSubgroup] at h1
      exact h1
    have hge : Ideal.comap (conjAlgEquiv h).toRingHom K ≤ K := by
      intro a ha
      have h1 : a ∈ vanishingIdeal k A (killSubgroup (k := k) K) :=
        (mem_vanishingIdeal_iff k A _ _).mpr fun y hy => by
          have h2 := hnorm h⁻¹ (inv_mem ((mem_killSubgroup_iff J h).mpr hh)) y hy
          have h3 := (mem_killSubgroup_iff K _).mp h2 _ (show conjAlgEquiv h a ∈ K from ha)
          rw [hval] at h3
          have e : h * (h⁻¹ * y * h⁻¹⁻¹) * h⁻¹ = y := by group
          rwa [e] at h3
      rwa [vanishingIdeal_killSubgroup] at h1
    have heq : Ideal.comap (conjAlgEquiv h).toRingHom K = K := le_antisymm hge hle
    have hi : (Ideal.comap (conjAlgEquiv h).toRingHom K).IsHopfIdeal k := by rw [heq]; infer_instance
    have hrd : _root_.IsReduced (A ⧸ Ideal.comap (conjAlgEquiv h).toRingHom K) := by rw [heq]; infer_instance
    have hc := unipotentRadicalIdealOf_comap_conjAlgEquiv (k := k) h K
    rw [unipotentRadicalIdealOf_congr (k := k) heq] at hc
    intro a ha
    rw [← hval]
    exact hx _ (hc.le ha)
  have hle := unipotentRadicalIdealOf_le (hJK.trans (le_unipotentRadicalIdealOf K))
    (isUnipotent_unipotentRadicalIdealOf (k := k) K) hN
  rw [(isReductive_iff_unipotentRadicalIdealOf_eq (k := k) J).mp hJ] at hle
  exact (isReductive_iff_unipotentRadicalIdealOf_eq (k := k) K).mpr
    (le_antisymm (fun a ha => killsIdeal_one (k := k) R a ha) hle)

/-- The subgroup generated by two connected closed subgroups is closed; the ambient group may be disconnected. -/
theorem isZariskiClosedPoints_sup_of_isDomain (K₁ K₂ : Ideal A) [K₁.IsHopfIdeal k] [K₂.IsHopfIdeal k]
    [IsDomain (A ⧸ K₁)] [IsDomain (A ⧸ K₂)] : IsZariskiClosedPoints (killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂) := by
  set J := identityComponentIdeal k A with hJ
  have hle : ∀ (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)], J ≤ K := fun K _ _ => by
    have : K.IsPrime := (Ideal.Quotient.isDomain_iff_prime K).mp inferInstance
    exact identityComponentIdeal_le_of_isPrime K
  have hH : ∀ (K : Ideal A) [K.IsHopfIdeal k], (K.map (Ideal.Quotient.mk J)).IsHopfIdeal k := fun K _ => isHopfIdeal_map_mk J K
  have key : ∀ (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)], (killSubgroup (k := k) (K.map (Ideal.Quotient.mk J))).map
      (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)) = killSubgroup (k := k) K := by
    intro K _ _
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_killSubgroup_iff _ _).mpr ((killsIdeal_map_mk_iff J K x).mp ((mem_killSubgroup_iff _ _).mp hx))
    · intro hg
      have hg' := (mem_killSubgroup_iff _ _).mp hg
      obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq J fun a ha => hg' a (hle K ha)
      exact ⟨x, (mem_killSubgroup_iff _ _).mpr ((killsIdeal_map_mk_iff J K x).mpr hg'), rfl⟩
  have hdom : ∀ (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)], IsDomain ((A ⧸ J) ⧸ K.map (Ideal.Quotient.mk J)) := by
    intro K _ _
    have hp : K.IsPrime := (Ideal.Quotient.isDomain_iff_prime K).mp inferInstance
    exact (Ideal.Quotient.isDomain_iff_prime _).mpr
      (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hle K))
  have _ := hdom K₁
  have _ := hdom K₂
  obtain ⟨-, hcl⟩ := isDomain_vanishingIdeal_sup (k := k) (K₁.map (Ideal.Quotient.mk J)) (K₂.map (Ideal.Quotient.mk J))
  rw [← key K₁, ← key K₂, ← Subgroup.map_sup]
  intro g hg
  have hgJ : KillsIdeal k A J g := fun a ha => hg a fun x hx => by
    obtain ⟨x, -, rfl⟩ := hx
    exact killsIdeal_kPointsPullHom_mk J x a ha
  obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq J hgJ
  refine ⟨x, hcl x fun b hb => ?_, rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine hg a ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hb y hy

section Extend

variable (K : Ideal A) [K.IsHopfIdeal k] [_root_.IsReduced (A ⧸ K)] (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

omit [_root_.IsReduced (A ⧸ K)] in
/-- If every `c(t)` normalises `N`, then so does every point of the image of `c`. -/
private lemma conj_mem_of_killsIdeal_cocharImageIdeal
    (hc : ∀ t : kˣ, ∀ x ∈ killSubgroup (k := k) K, cocharEval (k := k) c t * x * (cocharEval (k := k) c t)⁻¹ ∈ killSubgroup (k := k) K)
    {s x : WithConv (A →ₐ[k] k)} (hs : s ∈ killSubgroup (k := k) (cocharImageIdeal k c)) (hx : x ∈ killSubgroup (k := k) K) :
    s * x * s⁻¹ ∈ killSubgroup (k := k) K := by
  obtain ⟨t, rfl⟩ := exists_cocharEval_eq_of_mem_cocharImageIdeal c hs
  exact hc t x hx

/-- **`N c(𝔾ₘ)` is closed and reductive, with commutators in `N`,** if `N = Spec (A ⧸ K)` is reductive and normalised by the cocharacter `c`. -/
theorem isReductive_vanishingIdeal_sup_cocharImage [_root_.IsReduced A] (hN : IsReductive k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k)))
    (hc : ∀ t : kˣ, ∀ x ∈ killSubgroup (k := k) K, cocharEval (k := k) c t * x * (cocharEval (k := k) c t)⁻¹ ∈ killSubgroup (k := k) K) :
    IsReductive k ((Spec ↧(A ⧸ vanishingIdeal k A (killSubgroup (k := k) K ⊔ killSubgroup (k := k) (cocharImageIdeal k c)))).asOver (Spec ↧k)) ∧
      IsZariskiClosedPoints (killSubgroup (k := k) K ⊔ killSubgroup (k := k) (cocharImageIdeal k c)) ∧
      ∀ x ∈ killSubgroup (k := k) K ⊔ killSubgroup (k := k) (cocharImageIdeal k c),
        ∀ y ∈ killSubgroup (k := k) K ⊔ killSubgroup (k := k) (cocharImageIdeal k c), x * y * x⁻¹ * y⁻¹ ∈ killSubgroup (k := k) K := by
  classical
  set N := killSubgroup (k := k) K with hNdef
  set T := killSubgroup (k := k) (cocharImageIdeal k c) with hTdef
  set M := N ⊔ T with hM
  have hTN : ∀ s ∈ T, ∀ x ∈ N, s * x * s⁻¹ ∈ N := fun s hs x hx => conj_mem_of_killsIdeal_cocharImageIdeal K c hc hs hx
  have hTss : ∀ s ∈ T, IsSemisimplePoint s := fun s hs => by
    obtain ⟨t, rfl⟩ := exists_cocharEval_eq_of_mem_cocharImageIdeal c hs
    exact isSemisimplePoint_cocharEval c t
  have hTc : ∀ s ∈ T, ∀ s' ∈ T, Commute s s' := fun s hs s' hs' => by
    obtain ⟨t, rfl⟩ := exists_cocharEval_eq_of_mem_cocharImageIdeal c hs
    obtain ⟨t', rfl⟩ := exists_cocharEval_eq_of_mem_cocharImageIdeal c hs'
    change _ * _ = _ * _
    rw [← cocharEval_mul, ← cocharEval_mul, mul_comm]
  -- every element of `M` is `n s`
  have hMform : ∀ m ∈ M, ∃ n ∈ N, ∃ s ∈ T, m = n * s := by
    let S : Subgroup (WithConv (A →ₐ[k] k)) :=
      { carrier := {m | ∃ n ∈ N, ∃ s ∈ T, m = n * s}
        one_mem' := ⟨1, one_mem N, 1, one_mem T, (one_mul 1).symm⟩
        mul_mem' := by
          rintro _ _ ⟨n, hn, s, hs, rfl⟩ ⟨n', hn', s', hs', rfl⟩
          exact ⟨n * (s * n' * s⁻¹), mul_mem hn (hTN s hs n' hn'), s * s', mul_mem hs hs', by group⟩
        inv_mem' := by
          rintro _ ⟨n, hn, s, hs, rfl⟩
          exact ⟨s⁻¹ * n⁻¹ * s⁻¹⁻¹, hTN _ (inv_mem hs) _ (inv_mem hn), s⁻¹, inv_mem hs, by group⟩ }
    have hS : M ≤ S := sup_le (fun n hn => ⟨n, hn, 1, one_mem T, (mul_one n).symm⟩) fun s hs => ⟨1, one_mem N, s, hs, (one_mul s).symm⟩
    exact fun m hm => hS hm
  have hMN : ∀ m ∈ M, ∀ x ∈ N, m * x * m⁻¹ ∈ N := by
    intro m hm x hx
    obtain ⟨n, hn, s, hs, rfl⟩ := hMform m hm
    have e : n * s * x * (n * s)⁻¹ = n * (s * x * s⁻¹) * n⁻¹ := by group
    rw [e]
    exact mul_mem (mul_mem hn (hTN s hs x hx)) (inv_mem hn)
  -- the identity component `N₀` of `N`
  set K₀ := closureIdentityIdeal N with hK₀
  have hK₀dom : IsDomain (A ⧸ K₀) := isDomain_closureIdentityIdeal N
  have hKK₀ : K ≤ K₀ := (vanishingIdeal_killSubgroup (k := k) K).ge.trans (vanishingIdeal_le_closureIdentityIdeal N)
  have hN₀N : killSubgroup (k := k) K₀ ≤ N := fun x hx => (mem_killSubgroup_iff _ _).mpr fun a ha =>
    (mem_killSubgroup_iff _ _).mp hx a (hKK₀ ha)
  have hN₀conj : ∀ m ∈ M, ∀ x ∈ killSubgroup (k := k) K₀, m * x * m⁻¹ ∈ killSubgroup (k := k) K₀ := fun m hm x hx =>
    conj_mem_killSubgroup_closureIdentityIdeal (hMN m hm) hx
  have hN₀red : IsReductive k ((Spec ↧(A ⧸ K₀)).asOver (Spec ↧k)) :=
    isReductive_of_forall_conj_mem K K₀ hKK₀ hN fun h hh => hN₀conj h (Subgroup.mem_sup_left hh)
  have hidx : (killSubgroup (k := k) K₀).relIndex N ≠ 0 := by
    have h := relIndex_closureIdentity_ne_zero N
    have heq : killSubgroup (k := k) (vanishingIdeal k A N) = N :=
      le_antisymm (fun x hx => (mem_killSubgroup_iff _ _).mpr (killsIdeal_of_mem_killSubgroup_vanishingIdeal
        (fun g hg => (mem_killSubgroup_iff K g).mp hg) hx)) (le_killSubgroup_vanishingIdeal N)
    rwa [heq] at h
  -- `M` is closed
  have hMcl : IsZariskiClosedPoints M := by
    set P := killSubgroup (k := k) K₀ ⊔ T with hP
    have hPM : P ≤ M := sup_le_sup_right hN₀N T
    have hPcl : IsZariskiClosedPoints P := isZariskiClosedPoints_sup_of_isDomain K₀ (cocharImageIdeal k c)
    have hPeq : killSubgroup (k := k) (vanishingIdeal k A P) = P :=
      le_antisymm (fun x hx => hPcl x ((mem_killSubgroup_iff _ _).mp hx)) (le_killSubgroup_vanishingIdeal P)
    have hidxP : P.relIndex M ≠ 0 := by
      have : ((killSubgroup (k := k) K₀).subgroupOf N).FiniteIndex := ⟨hidx⟩
      let φ : N ⧸ (killSubgroup (k := k) K₀).subgroupOf N → M ⧸ P.subgroupOf M :=
        Quotient.lift (fun n => QuotientGroup.mk (⟨n.1, Subgroup.mem_sup_left n.2⟩ : M)) fun a b hab => by
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
          have h := QuotientGroup.leftRel_apply.mp hab
          exact Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.mp h)
      have hφ : Function.Surjective φ := by
        intro q
        obtain ⟨⟨m, hm⟩, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨n, hn, s, hs, rfl⟩ := hMform m hm
        refine ⟨QuotientGroup.mk ⟨n, hn⟩, ?_⟩
        change (QuotientGroup.mk _ : M ⧸ P.subgroupOf M) = QuotientGroup.mk _
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        change n⁻¹ * (n * s) ∈ P
        rw [inv_mul_cancel_left]
        exact Subgroup.mem_sup_right hs
      have : Finite (M ⧸ P.subgroupOf M) := Finite.of_surjective φ hφ
      exact (P.subgroupOf M).index_ne_zero_of_finite
    intro x hx
    have h := killSubgroup_vanishingIdeal_le_of_relIndex_ne_zero (H := M) (vanishingIdeal k A P) (by rw [hPeq]; exact hPM)
      (by rw [hPeq]; exact hidxP)
    exact h ((mem_killSubgroup_iff _ _).mpr hx)
  -- commutators of `M` lie in `N`
  have hcomm : ∀ s ∈ T, ∀ m ∈ M, s * m * s⁻¹ * m⁻¹ ∈ N := by
    intro s hs m hm
    obtain ⟨n, hn, s', hs', rfl⟩ := hMform m hm
    have e : s * (n * s') * s⁻¹ * (n * s')⁻¹ = (s * n * s⁻¹) * (s * s' * s⁻¹ * s'⁻¹) * n⁻¹ := by group
    rw [e, (hTc s hs s' hs').eq, mul_inv_cancel_right, mul_inv_cancel, mul_one]
    exact mul_mem (hTN s hs n hn) (inv_mem hn)
  have hcommM : ∀ x ∈ M, ∀ y ∈ M, x * y * x⁻¹ * y⁻¹ ∈ N := by
    intro x hx y hy
    obtain ⟨n, hn, s, hs, rfl⟩ := hMform x hx
    have e : n * s * y * (n * s)⁻¹ * y⁻¹ = n * (s * y * s⁻¹ * y⁻¹) * (y * n⁻¹ * y⁻¹) := by group
    rw [e]
    exact mul_mem (mul_mem hn (hcomm s hs y hy)) (hMN y hy _ (inv_mem hn))
  refine ⟨?_, hMcl, hcommM⟩
  -- the unipotent radical `R` of `M`
  set K_M := vanishingIdeal k A M with hK_M
  set R := unipotentRadicalIdealOf (k := k) K_M
  have hRdom : IsDomain (A ⧸ R) := isDomain_quotient_unipotentRadicalIdealOf K_M
  have hU := isUnipotent_unipotentRadicalIdealOf (k := k) K_M
  have hRM : ∀ g ∈ killSubgroup (k := k) R, g ∈ M := fun g hg =>
    hMcl g fun a ha => (mem_killSubgroup_iff _ _).mp hg a (le_unipotentRadicalIdealOf K_M ha)
  have hRconj : ∀ h ∈ M, ∀ v ∈ killSubgroup (k := k) R, h * v * h⁻¹ ∈ killSubgroup (k := k) R := fun h hh v hv =>
    (mem_killSubgroup_iff _ _).mpr (killsIdeal_unipotentRadicalIdealOf_conj K_M
      (fun a ha => (mem_vanishingIdeal_iff k A _ a).mp ha h hh) ((mem_killSubgroup_iff _ _).mp hv))
  have hRN₀ : ∀ x ∈ killSubgroup (k := k) K₀, ∀ v ∈ killSubgroup (k := k) R, Commute x v := fun x hx v hv =>
    commute_of_isReductive_of_isUnipotent K₀ R hN₀red hU (fun x hx => hRconj x (Subgroup.mem_sup_left (hN₀N hx)))
      (fun v hv => hN₀conj v (hRM v hv)) hx hv
  -- `F = N ∩ R` is finite
  set F := N ⊓ killSubgroup (k := k) R with hF
  have hbot : killSubgroup (k := k) (closureIdentityIdeal F) = ⊥ := by
    refine eq_bot_iff.mpr fun g hg => ?_
    have hg' := (mem_killSubgroup_iff _ _).mp hg
    have hgR : g ∈ killSubgroup (k := k) R := (mem_killSubgroup_iff _ _).mpr fun a ha =>
      hg' a (vanishingIdeal_le_closureIdentityIdeal F ((mem_vanishingIdeal_iff k A F a).mpr fun x hx => (mem_killSubgroup_iff _ _).mp hx.2 a ha))
    have hgN₀ : g ∈ killSubgroup (k := k) K₀ := by
      refine (mem_killSubgroup_iff _ _).mpr fun a ha => hg' a ?_
      have hp : (closureIdentityIdeal F).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_closureIdentityIdeal F)
      refine closureIdentityIdeal_le N _ (fun b hb => vanishingIdeal_le_closureIdentityIdeal F ?_) (killsIdeal_one _) ha
      exact (mem_vanishingIdeal_iff k A F b).mpr fun x hx => (mem_vanishingIdeal_iff k A N b).mp hb x hx.1
    have hs := isSemisimplePoint_of_central K₀ hN₀red hgN₀ fun y hy => (hRN₀ y hy g hgR).symm
    exact Subgroup.mem_bot.mpr
      (eq_one_of_isSemisimplePoint_of_isUnipotentPoint hs (isUnipotentPoint_of_killsIdeal hU ((mem_killSubgroup_iff _ _).mp hgR)))
  have hFfin : (F : Set (WithConv (A →ₐ[k] k))).Finite := by
    have hidxF := relIndex_closureIdentity_ne_zero F
    rw [hbot, Subgroup.relIndex_bot_left] at hidxF
    have : Finite (killSubgroup (k := k) (vanishingIdeal k A F)) := Nat.finite_of_card_ne_zero hidxF
    exact (Set.toFinite (killSubgroup (k := k) (vanishingIdeal k A F) : Set _)).subset (le_killSubgroup_vanishingIdeal F)
  have hRprime : R.IsPrime := (Ideal.Quotient.isDomain_iff_prime R).mp hRdom
  have hle' : ∀ v ∈ killSubgroup (k := k) R, v ∈ killSubgroup (k := k) (closureIdentityIdeal (killSubgroup (k := k) R)) := fun v hv =>
    (mem_killSubgroup_iff _ _).mpr fun a ha => (mem_killSubgroup_iff _ _).mp hv a
      (closureIdentityIdeal_le _ R (vanishingIdeal_killSubgroup (k := k) R).le (killsIdeal_one R) ha)
  have hRT : ∀ s ∈ T, ∀ v ∈ killSubgroup (k := k) R, Commute s v := fun s hs v hv =>
    commute_of_mem_killSubgroup_closureIdentityIdeal (Γ := T) (Δ := killSubgroup (k := k) R) hFfin
      (fun a ha b hb => Subgroup.mem_inf.mpr ⟨hcomm a ha b (hRM b hb),
        mul_mem (hRconj a (Subgroup.mem_sup_right ha) b hb) (inv_mem hb)⟩) hs (hle' v hv)
  -- so `R ≤ N` by the Jordan decomposition, and `R` is finite
  have hRN : ∀ v ∈ killSubgroup (k := k) R, v ∈ N := by
    intro v hv
    obtain ⟨n, hn, s, hs, e⟩ := hMform v (hRM v hv)
    have h1 : n = s⁻¹ * v := by
      rw [((hRT s hs v hv).inv_left).eq, e, mul_inv_cancel_right]
    have h2 := (jordan_unique (hTss s⁻¹ (inv_mem hs)) (isUnipotentPoint_of_killsIdeal hU ((mem_killSubgroup_iff _ _).mp hv))
      (hRT s hs v hv).inv_left h1).2
    rw [h2]
    exact (mem_killSubgroup_iff _ _).mpr (jordan_mem_ofHopfIdeal K ((mem_killSubgroup_iff _ _).mp hn)).2
  have hone : ∀ v ∈ killSubgroup (k := k) R, v = 1 := by
    intro v hv
    have hRF : killSubgroup (k := k) R = F := (inf_eq_right.mpr hRN).symm
    have h := hle' v hv
    rw [hRF, hbot] at h
    exact Subgroup.mem_bot.mp h
  refine (isReductive_iff_unipotentRadicalIdealOf_eq (k := k) K_M).mpr (le_antisymm (fun a ha => killsIdeal_one R a ha) fun a ha => ?_)
  have key : a ∈ vanishingIdeal k A (killSubgroup (k := k) R) := (mem_vanishingIdeal_iff k A _ a).mpr fun g hg => by
    rw [hone g hg]
    exact ha
  rwa [vanishingIdeal_killSubgroup (k := k) R] at key

end Extend

/-! ### Decomposing a cocharacter which normalises `N` -/

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- `(π ∘ c)(t) = π(c(t))`. -/
private lemma cocharEval_cocharPush {B : Type u} [CommRing B] [HopfAlgebra k B] (f : B →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (t : kˣ) : cocharEval (k := k) (cocharPush f c) t = kPointsPullHom (k := k) f (cocharEval c t) := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
  change laurentEvalT k t (cocharAlg k (cocharPush f c) b) = laurentEvalT k t (cocharAlg k c (f b))
  rw [cocharAlg_cocharPush]

/-- **Decomposition of a cocharacter normalising a reductive subgroup.** Let `N = Spec (A ⧸ K)` be a reductive closed subgroup of `G = Spec A`,
possibly disconnected, normalised by the cocharacter `c` of `G`. Then `c(tⁿ) = e(t) = z(t) d(t)` for some `n ≥ 1` and cocharacters `e`, `z`, `d`,
where `z` centralises `N` and `d` is a cocharacter of `N`. -/
theorem exists_centralizing_mul_cochar_of_normalizes [_root_.IsReduced A] (K : Ideal A) [K.IsHopfIdeal k] [_root_.IsReduced (A ⧸ K)]
    (hN : IsReductive k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k))) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : ∀ t : kˣ, ∀ x ∈ killSubgroup (k := k) K, cocharEval (k := k) c t * x * (cocharEval (k := k) c t)⁻¹ ∈ killSubgroup (k := k) K) :
    ∃ (n : ℕ) (e z d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))), 0 < n ∧ IsCocharPow e c n ∧
      (∀ x ∈ killSubgroup (k := k) K, ∀ t, Commute x (cocharEval (k := k) z t)) ∧
      (∀ t, cocharEval (k := k) d t ∈ killSubgroup (k := k) K) ∧ ∀ t, cocharEval (k := k) e t = cocharEval (k := k) z t * cocharEval (k := k) d t := by
  obtain ⟨hMred, hMcl, hcomm⟩ := isReductive_vanishingIdeal_sup_cocharImage K c hN hc
  set M := killSubgroup (k := k) K ⊔ killSubgroup (k := k) (cocharImageIdeal k c) with hM
  set K_M := vanishingIdeal k A M with hK_M
  have hkill : ∀ x ∈ M, KillsIdeal k A K_M x := fun x hx a ha => (mem_vanishingIdeal_iff k A _ a).mp ha x hx
  have hcM : CocharFactorsThrough K_M c := (cocharFactorsThrough_iff_forall_cocharEval K_M c).mpr fun t =>
    hkill _ (Subgroup.mem_sup_right ((mem_killSubgroup_iff _ _).mpr (killsIdeal_cocharImageIdeal_cocharEval c t)))
  set π := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K_M) with hπ
  have hπM : ∀ x, π x ∈ M := fun x => hMcl _ (killsIdeal_kPointsPullHom_mk K_M x)
  obtain ⟨n, e, z, d, hn, he, hz, hd, hed⟩ := exists_central_mul_cochar_of_commutator_mem hMred ((killSubgroup (k := k) K).comap π)
    (fun x y => by
      rw [Subgroup.mem_comap, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact hcomm _ (hπM x) _ (hπM y)) (cocharRestrict K_M c hcM)
  refine ⟨n, cocharPush (Bialgebra.Quotient.mkBialgHom (R := k) K_M) e, cocharPush (Bialgebra.Quotient.mkBialgHom (R := k) K_M) z,
    cocharPush (Bialgebra.Quotient.mkBialgHom (R := k) K_M) d, hn, fun t => ?_, fun x hx t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [cocharEval_cocharPush, he t, kPointsPullHom_cocharEval_cocharRestrict]
  · obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq K_M (hkill x (Subgroup.mem_sup_left hx))
    rw [cocharEval_cocharPush]
    exact (hz x t).map _
  · rw [cocharEval_cocharPush]
    exact hd t
  · rw [cocharEval_cocharPush, cocharEval_cocharPush, cocharEval_cocharPush, hed, map_mul]

/-! ### Complete reducibility relative to a normal subgroup -/

omit [Algebra.FiniteType k A] in
/-- If `e(t) = z(t) d(t)` and `x` centralises `z`, then `x` has the same orbit maps for `e` and `d`. -/
private lemma orbitHom_eq_of_commute {e z d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (h : ∀ t, cocharEval (k := k) e t = cocharEval (k := k) z t * cocharEval (k := k) d t)
    {x : WithConv (A →ₐ[k] k)} (hx : ∀ t, Commute x (cocharEval (k := k) z t))
    (hzd : ∀ t, Commute (cocharEval (k := k) z t) (cocharEval (k := k) d t)) : orbitHom k k e x = orbitHom k k d x := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_laurentEvalT_eq_zero
  intro t
  have h1 : cocharEval (k := k) e t * x * (cocharEval (k := k) e t)⁻¹ = cocharEval (k := k) d t * x * (cocharEval (k := k) d t)⁻¹ := by
    rw [h, (hzd t).eq, mul_inv_rev]
    calc _ = cocharEval (k := k) d t * (cocharEval (k := k) z t * x) * (cocharEval (k := k) z t)⁻¹ * (cocharEval (k := k) d t)⁻¹ := by group
      _ = _ := by rw [← (hx t).eq]; group
  rw [← convPost_laurentEvalT_orbitHom, ← convPost_laurentEvalT_orbitHom] at h1
  have h2 := congrArg (fun y : WithConv (A →ₐ[k] k) => y.ofConv a) h1
  simp only [convPost_ofConv_apply] at h2
  rw [map_sub, h2, sub_self]

section Normal

variable (K : Ideal A) [K.IsHopfIdeal k]

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K)

/-- **`N`-completely reducible subgroups are `G`-completely reducible** for `N = Spec (A ⧸ K)` a reductive closed subgroup of `G = Spec A` which is
normalised by every cocharacter of `G`, for example a normal subgroup. Here `G` and `N` may be disconnected and `X ≤ N(k)` is any abstract subgroup. -/
theorem isGCompletelyReducible_map_pull_of_cochar_normalizes [_root_.IsReduced A] [_root_.IsReduced (A ⧸ K)]
    (hN : IsReductive k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k)))
    (hc : ∀ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (t : kˣ), ∀ x ∈ killSubgroup (k := k) K,
      cocharEval (k := k) c t * x * (cocharEval (k := k) c t)⁻¹ ∈ killSubgroup (k := k) K) (X : Subgroup (WithConv ((A ⧸ K) →ₐ[k] k)))
    (hX : IsGCompletelyReducible k (A ⧸ K) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ K) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A ((X.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_forall_conj fun c hXc => ?_
  obtain ⟨n, e, z, d, hn, he, hz, hd, hed⟩ := exists_centralizing_mul_cochar_of_normalizes K hN c (hc c)
  have horb : ∀ x ∈ killSubgroup (k := k) K, orbitHom k k e x = orbitHom k k d x := fun x hx =>
    orbitHom_eq_of_commute hed (hz x hx) fun t => (hz _ (hd t) t).symm
  have hXN : ∀ x ∈ X.map pull, x ∈ killSubgroup (k := k) K := by
    rintro _ ⟨x, -, rfl⟩
    exact (mem_killSubgroup_iff _ _).mpr (killsIdeal_kPointsPullHom_mk K x)
  have hpar : ∀ x ∈ killSubgroup (k := k) K, x ∈ parSubgroup k k d ↔ x ∈ parSubgroup k k c := fun x hx => by
    rw [← he.mem_parSubgroup_iff hn, mem_parSubgroup_iff, mem_parSubgroup_iff]
    simp only [← orbitHom_coeff, horb x hx]
  have hlev : ∀ x ∈ killSubgroup (k := k) K, x ∈ leviSubgroup k k d ↔ x ∈ leviSubgroup k k c := fun x hx => by
    rw [← he.leviSubgroup_eq hn, mem_leviSubgroup_iff, mem_leviSubgroup_iff]
    simp only [← orbitHom_coeff, horb x hx]
  obtain ⟨u, huK, hu, huX⟩ := exists_conj_le_leviSubgroup_of_quotient K hN X hX d
    ((cocharFactorsThrough_iff_forall_cocharEval K d).mpr fun t => (mem_killSubgroup_iff _ _).mp (hd t))
    fun x hx => (hpar x (hXN x hx)).mpr (hXc hx)
  have huN : u ∈ killSubgroup (k := k) K := (mem_killSubgroup_iff _ _).mpr huK
  have huP : u ∈ parSubgroup k k c := (hpar u huN).mp
    ((killsIdeal_parabolic_iff k _).mp (killsIdeal_parabolic_of_unipotent d ((killsIdeal_unipotent_iff k _).mpr hu)))
  -- replace `u` by its `U_c`-component
  obtain ⟨l, v, hl, hv, hlv⟩ := exists_levi_mul_unipotent c ((killsIdeal_parabolic_iff k _).mpr (inv_mem huP))
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hv
  refine ⟨v⁻¹, inv_mem hv, fun x hx => ?_⟩
  have h1 : u⁻¹ * x * u ∈ leviSubgroup k k c :=
    (hlev _ (mul_mem (mul_mem (inv_mem huN) (hXN x hx)) huN)).mp (huX x hx)
  have h2 := mul_mem (mul_mem (inv_mem hl) h1) hl
  have h3 : u = (l * v)⁻¹ := by rw [← hlv, inv_inv]
  rw [h3] at h2
  rwa [show l⁻¹ * ((l * v)⁻¹⁻¹ * x * (l * v)⁻¹) * l = v⁻¹⁻¹ * x * v⁻¹ by group] at h2

omit [Algebra.FiniteType k A] in
/-- **`G`-completely reducible subgroups of a normal subgroup `N` are `N`-completely reducible.** Here `G = Spec A` is reductive and
`N = Spec (A ⧸ K)` is a closed normal subgroup scheme on `k`-points; `X ≤ N(k)` is any abstract subgroup. -/
theorem isGCompletelyReducible_of_map_pull_of_normal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hK : ∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K, g * n * g⁻¹ ∈ killSubgroup (k := k) K)
    (X : Subgroup (WithConv ((A ⧸ K) →ₐ[k] k)))
    (hX : IsGCompletelyReducible k A ((X.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k (A ⧸ K) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ K) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_quotient_of_forall_conj_le_leviSubgroup K X fun c hc hXc => ?_
  obtain ⟨u, hu, huX⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hXc hX
  -- `u⁻¹ c(t) u c(t)⁻¹ ∈ N`, and the limit as `t → 0` is `u⁻¹`
  have huK : KillsIdeal k A K u⁻¹ := by
    have key : ∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A (K.map (leftTransAlgHom u⁻¹)) y ↔ KillsIdeal k A K (u⁻¹ * y) := by
      intro y
      have hy : ∀ a, y.ofConv (leftTransAlgHom u⁻¹ a) = (u⁻¹ * y).ofConv a := fun a => AlgHom.congr_fun (comp_leftTransAlgHom y u⁻¹) a
      refine ⟨fun h a ha => by rw [← hy]; exact h _ (Ideal.mem_map_of_mem _ ha), fun h => ?_⟩
      have hle : K.map (leftTransAlgHom u⁻¹) ≤ RingHom.ker y.ofConv.toRingHom := Ideal.map_le_iff_le_comap.mpr fun a ha => by
        rw [Ideal.mem_comap, RingHom.mem_ker]
        exact (hy a).trans (h a ha)
      exact fun a ha => RingHom.mem_ker.mp (hle ha)
    have h1 := BMR.killsIdeal_limit_of_conj c (K.map (leftTransAlgHom u⁻¹)) (g := u) (ℓ := 1)
      (fun a => (((mem_uniSubgroup_iff k k c u).mp hu).2 a).symm) fun t => by
        rw [key]
        have hct : cocharEval (k := k) c t ∈ killSubgroup (k := k) K :=
          (mem_killSubgroup_iff _ _).mpr ((cocharFactorsThrough_iff_forall_cocharEval K c).mp hc t)
        have e : u⁻¹ * (cocharEval (k := k) c t * u * (cocharEval (k := k) c t)⁻¹) =
            (u⁻¹ * cocharEval (k := k) c t * u⁻¹⁻¹) * (cocharEval (k := k) c t)⁻¹ := by group
        rw [e, ← mem_killSubgroup_iff]
        exact mul_mem (hK _ _ hct) (inv_mem hct)
    rwa [key, mul_one] at h1
  refine ⟨u⁻¹, (CommutingCocharacters.killsIdeal_sup_iff _ _ _).mpr ⟨huK, (killsIdeal_unipotent_iff k _).mpr (inv_mem hu)⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa using huX x hx

/-- A reduced closed normal subgroup of a reductive group is reductive. Neither group need be connected. -/
theorem isReductive_quotient_of_normal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) [_root_.IsReduced (A ⧸ K)]
    (hK : ∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K, g * n * g⁻¹ ∈ killSubgroup (k := k) K) :
    IsReductive k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k)) := by
  have _ := isReduced_of_isReductive hred
  have _ : (⊥ : Ideal A).IsHopfIdeal k := by
    convert isHopfIdeal_ker_bialgHom (BialgHom.id k A); ext x; simp
  let e : (A ⧸ (⊥ : Ideal A)) ≃ₐc[k] A := quotBialgEquivOfSurjective ⊥ (BialgHom.id k A) Function.surjective_id fun a => (Submodule.mem_bot A).symm
  have _ : _root_.IsReduced (A ⧸ (⊥ : Ideal A)) := isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  exact isReductive_of_forall_conj_mem ⊥ K bot_le (isReductive_of_bialgEquiv e hred) fun h _ => hK h

/-- **Complete reducibility relative to a normal subgroup** (Bate–Martin–Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew.
Math. 621 (2008), Proposition 2.8). Let `G = Spec A` be reductive and `N = Spec (A ⧸ K)` a reduced closed normal subgroup; `G` and `N` may be
disconnected. A subgroup `X ≤ N(k)` is `G`-completely reducible iff it is `N`-completely reducible. -/
theorem isGCompletelyReducible_map_pull_iff_of_isReductive_of_normal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) [_root_.IsReduced (A ⧸ K)]
    (hK : ∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K, g * n * g⁻¹ ∈ killSubgroup (k := k) K)
    (X : Subgroup (WithConv ((A ⧸ K) →ₐ[k] k))) :
    IsGCompletelyReducible k A ((X.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k (A ⧸ K) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ K) (T := k)).toMonoidHom) := by
  have _ := isReduced_of_isReductive hred
  exact ⟨isGCompletelyReducible_of_map_pull_of_normal K hred hK X,
    isGCompletelyReducible_map_pull_of_cochar_normalizes K (isReductive_quotient_of_normal K hred hK) (fun c t => hK _) X⟩

end Normal

variable (k A) in
/-- The named proposition `GCRIffNormalSubgroupCR k A` holds, so it can always be discharged. -/
theorem gcrIffNormalSubgroupCR : GCRIffNormalSubgroupCR k A := fun hred K _ _ hK K' _ =>
  isGCompletelyReducible_map_pull_iff_of_isReductive_of_normal K hred hK (killSubgroup (k := k) K')

end GroupScheme
end AlgebraicGeometry
