/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.WeylDatum
import AlgGroups.Structure.Kempf.CentraliserMaxTorus
import AlgGroups.Structure.Weyl.WeylLength

/-!
# Maximal tori `S ≤ T` of `C_G(J)°` and `G`, `G` possibly disconnected

Let `G = Spec A` be reductive, possibly disconnected, and let `J ≤ L_c(k)` be a subgroup.

* `exists_torusData`: there are a maximal torus `S` of `C_G(J)°` through which `c` factors and a maximal
  torus `T ≥ S` of `G` with `Y(T)^Γ = Y(S)`, where `Γ ≤ N_G(T)/C_G(T)` is the group of elements acting
  trivially on `X(S)` (`FixedFactors`).

* `fixedFactors_of_isMaxTorusIdeal`: `Y(T)^Γ = Y(S)` holds for every maximal torus `T ≥ S`, if every cocharacter centralising `J` and `S` factors
  through `S`.
* `exists_isMaxTorusIdeal_le_of_isTorusIdeal_disc`: a torus of `G` lies in a maximal torus.

Proof that `Y(T)^Γ = Y(S)`. Let `L = C_{G°}(S)`, connected reductive and normalised by `J`, and let
`γ ∈ Y(T)` be fixed by `Γ`. An element of `N_G(T)` centralising `S` has its class in `Γ`, so centralises `γ`
(`commute_cocharEval_of_fixer`). Applied to `N_L(T)`, this gives that `γ` is central in `L`, since
a reflection `s_α` of `(L, T)` fixes `γ` only if `⟨α, γ⟩ = 0` (`commute_of_forall_normaliser_commute`). By conjugacy of
maximal tori, `J ≤ L (N_G(T) ∩ C_G(S))`, so `J` centralises `γ`. Thus `γ` centralises `J` and `S`, and
it factors through `S` by maximality of `S`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-! ### Cocharacters fixed by the Weyl group of a connected reductive group -/

/-- In a connected reductive group, a cocharacter of a maximal torus `T` centralised by `N_G(T)` is central. -/
lemma commute_of_forall_normaliser_commute [IsDomain A]
    (hred : IsReductive k (Spec[k] A))
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough I γ)
    (h : ∀ n ∈ normaliserPoints k I, ∀ lam : kˣ, Commute n (cocharEval (k := k) γ lam))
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
lemma commute_of_forall_normaliser_commute_subgroup
    (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)]
    (hred : IsReductive k (Spec[k] (A ⧸ K)))
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hKI : K ≤ I)
    (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough I γ)
    (h : ∀ n ∈ normaliserPoints k I, KillsIdeal k A K n →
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
  have hN : ∀ n ∈ normaliserPoints k (I.map (Ideal.Quotient.mk K)), ∀ t : kˣ,
      n * cocharEval (k := k) (cocharRestrict K γ hγK) t =
        cocharEval (k := k) (cocharRestrict K γ hγK) t * n := by
    intro n hn t
    apply kPointsPullHom_mk_injective K
    rw [map_mul, map_mul, kPointsPullHom_cocharEval_cocharRestrict]
    refine (h _ ?_ (killsIdeal_kPointsPullHom_mk K n) t).eq
    rw [mem_normaliserPoints_iff] at hn ⊢
    intro y hy
    obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq K (fun a ha => hy a (hKI ha))
    have h2 := hn y ((killsIdeal_map_mk_iff K I y).mpr hy)
    rw [killsIdeal_map_mk_iff, killsIdeal_map_mk_iff] at h2
    simpa only [map_mul, map_inv] using h2
  have h1 := congrArg (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K))
    (commute_of_forall_normaliser_commute hred hT' (cocharRestrict K γ hγK) hγ' hN x lam).eq
  rw [map_mul, map_mul, kPointsPullHom_cocharEval_cocharRestrict] at h1
  exact h1

/-! ### Elements of `N_G(T)` centralising `S` -/

/-- The class in `W = N_G(T)/C_G(T)` of an element of `N_G(T)` centralising `S ≤ T` acts trivially on `X(S)`. -/
private lemma mk_mem_fixer_of_centralises [_root_.IsReduced A]
    {I_T I_S : Ideal A} [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)] (hle : I_T ≤ I_S) (n : normaliserPoints k I_T)
    (hn : ∀ s, KillsIdeal k A I_S s → Commute n.1 s) :
    (QuotientGroup.mk n : WeylGroup k I_T) ∈ fixer (WeylGroup k I_T) (subtorusRes k I_T I_S hle) := by
  intro x
  apply Additive.toMul.injective
  apply GroupLike.val_injective
  rw [subtorusRes_val, subtorusRes_val]
  change subtorusQuot k I_T I_S hle (quotConj I_T n⁻¹ x.toMul.val) = _
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.toMul.val
  rw [← ha, quotConj_mk, subtorusQuot_mk, subtorusQuot_mk, Ideal.Quotient.eq]
  refine le_of_forall_killsIdeal (k := k) (Ideal.span {conjAlgEquiv (n⁻¹).1 a - a}) I_S
    (fun s hs => ?_) (Ideal.subset_span rfl)
  intro b hb
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have h1 : s.ofConv (conjAlgEquiv (n⁻¹).1 a) = ((n⁻¹).1 * s * ((n⁻¹).1)⁻¹).ofConv a :=
    AlgHom.congr_fun (comp_conjAlgEquiv s (n⁻¹).1) a
  have h2 : (n⁻¹).1 * s * ((n⁻¹).1)⁻¹ = s := by
    change (n.1)⁻¹ * s * ((n.1)⁻¹)⁻¹ = s
    rw [((hn s hs).inv_left).eq, mul_inv_cancel_right]
  rw [map_mul, map_sub, h1, h2, sub_self, mul_zero]

/-- If the class of `γ` in `Y(T)` is fixed by `Γ` (the elements of `W` trivial on `X(S)`), then every element of
`N_G(T)` centralising `S` centralises `γ`. -/
private lemma commute_cocharEval_of_fixer [_root_.IsReduced A]
    {I_T I_S : Ideal A} [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)] (hT : IsTorus k (Spec[k] (A ⧸ I_T)))
    (hle : I_T ≤ I_S)
    (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough I_T γ)
    (hfix : ∀ w ∈ fixer (WeylGroup k I_T) (subtorusRes k I_T I_S hle), ∀ x,
      cocharLatticeOf I_T γ hγ (w • x) = cocharLatticeOf I_T γ hγ x)
    {n : WithConv (A →ₐ[k] k)} (hnN : n ∈ normaliserPoints k I_T)
    (hn : ∀ s, KillsIdeal k A I_S s → Commute n s) (lam : kˣ) :
    Commute n (cocharEval (k := k) γ lam) := by
  have h1 : (QuotientGroup.mk ⟨n, hnN⟩ : WeylGroup k I_T) • cocharLatticeOf I_T γ hγ =
      cocharLatticeOf I_T γ hγ := by
    refine AddMonoidHom.ext fun x => ?_
    rw [weylGroup_smul_cocharLattice_apply]
    exact hfix _ (mk_mem_fixer_of_centralises hle (⟨n, hnN⟩⁻¹ : normaliserPoints k I_T)
      fun s hs => (hn s hs).inv_left) x
  exact ((killsIdeal_dynamicLeviIdeal_iff_commute γ n).mp
    ((mk_smul_cocharLatticeOf_eq_iff I_T hT γ hγ ⟨n, hnN⟩).mp h1) lam).symm

/-! ### The connected centraliser of a torus in a disconnected group -/

/-- For a torus `S` of `G`, the group `L = C_{G°}(S)` is connected reductive; as an ideal of `A`. -/
private lemma exists_connected_centraliser_torus [_root_.IsReduced A]
    (hred : IsReductive k (Spec[k] A)) {I_S : Ideal A} (hS : IsTorusIdeal k A I_S) :
    ∃ (K : Ideal A) (_ : K.IsHopfIdeal k), IsDomain (A ⧸ K) ∧
      IsReductive k (Spec[k] (A ⧸ K)) ∧
      ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A K g ↔ KillsIdeal k A (identityComponentIdeal k A) g ∧
        ∀ s, KillsIdeal k A I_S s → Commute g s := by
  set J₀ := identityComponentIdeal k A with hJ₀
  have _ := hS.isHopfIdeal
  have _ := hS.isDomain
  have hprime : I_S.IsPrime := (Ideal.Quotient.isDomain_iff_prime I_S).mp hS.isDomain
  have hJS : J₀ ≤ I_S := identityComponentIdeal_le_of_isPrime I_S
  have hS' := hS.map_mk J₀ hJS
  have _ := hS'.isHopfIdeal
  have _ := hS'.isDomain
  obtain ⟨hdom, hredL⟩ := isReductive_centraliser_of_isTorus (k := k) (A := A ⧸ J₀)
    (isReductive_quotient_identityComponentIdeal hred) (I_S.map (Ideal.Quotient.mk J₀)) hS'.isTorus
  set C := centraliserIdeal k (A ⧸ J₀) (I_S.map (Ideal.Quotient.mk J₀)) with hC
  have hH := isHopfIdeal_comap_mk (k := k) J₀ C
  let e := quotComapBialgEquiv (k := k) J₀ C
  have hJK : J₀ ≤ C.comap (Ideal.Quotient.mk J₀) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact C.zero_mem
  have hpull : ∀ x : WithConv ((A ⧸ J₀) →ₐ[k] k),
      KillsIdeal k A (C.comap (Ideal.Quotient.mk J₀))
        (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J₀) x) ↔
      KillsIdeal k (A ⧸ J₀) C x := fun x => by
    constructor
    · intro h b hb
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact h a hb
    · exact fun h a ha => h _ ha
  have hdomK : IsDomain (A ⧸ C.comap (Ideal.Quotient.mk J₀)) :=
    Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  refine ⟨C.comap (Ideal.Quotient.mk J₀), hH, hdomK, isReductive_of_bialgEquiv e hredL,
    fun g => ⟨fun hg => ?_, fun ⟨hg0, hg⟩ => ?_⟩⟩
  · have hg0 : KillsIdeal k A J₀ g := fun a ha => hg a (hJK ha)
    refine ⟨hg0, fun s hs => ?_⟩
    obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq J₀ hg0
    obtain ⟨t, rfl⟩ := exists_kPointsPullHom_mk_eq J₀ (fun a ha => hs a (hJS ha))
    have h1 := (killsIdeal_centraliserIdeal_kPoints_iff k (A ⧸ J₀) _ x).mp ((hpull x).mp hg) t
      ((killsIdeal_map_mk_iff J₀ I_S t).mpr hs)
    have h2 := congrArg (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J₀))
      (mul_inv_eq_iff_eq_mul.mp h1)
    rw [map_mul, map_mul] at h2
    exact h2
  · obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq J₀ hg0
    refine (hpull x).mpr ((killsIdeal_centraliserIdeal_kPoints_iff k (A ⧸ J₀) _ x).mpr fun t ht => ?_)
    have h1 : x * t = t * x := by
      apply kPointsPullHom_mk_injective J₀
      rw [map_mul, map_mul]
      exact (hg _ ((killsIdeal_map_mk_iff J₀ I_S t).mp ht)).eq
    exact mul_inv_eq_iff_eq_mul.mpr h1

/-- Every torus of `G` lies in a maximal torus of `G` (`G` possibly disconnected). -/
theorem exists_isMaxTorusIdeal_le_of_isTorusIdeal_disc {I_S : Ideal A} (hS : IsTorusIdeal k A I_S) :
    ∃ I_T : Ideal A, IsMaxTorusIdeal k A I_T ∧ I_T ≤ I_S := by
  set J₀ := identityComponentIdeal k A with hJ₀
  have _ := hS.isHopfIdeal
  have _ := hS.isDomain
  have hprime : I_S.IsPrime := (Ideal.Quotient.isDomain_iff_prime I_S).mp hS.isDomain
  have hJS : J₀ ≤ I_S := identityComponentIdeal_le_of_isPrime I_S
  have hS' := hS.map_mk J₀ hJS
  have _ := hS'.isHopfIdeal
  have _ := hS'.isDomain
  obtain ⟨I, _, _, hIT, hIle, hmax⟩ := exists_maximalTorus_le (k := k) (A := A ⧸ J₀) _ hS'.isTorus
  refine ⟨I.comap (Ideal.Quotient.mk J₀),
    IsMaxTorusIdeal.comap_identityComponentIdeal ((isMaxTorusIdeal_iff I).mpr ⟨hIT, hmax⟩), ?_⟩
  calc I.comap (Ideal.Quotient.mk J₀)
      ≤ (I_S.map (Ideal.Quotient.mk J₀)).comap (Ideal.Quotient.mk J₀) := Ideal.comap_mono hIle
    _ = I_S := comap_map_mk_of_le hJS

/-- Frattini argument: if `x` normalises the connected subgroup `L = Spec (A ⧸ K) ≥ T`, then `q x ∈ N_G(T)`
for some `q ∈ L(k)`. -/
lemma exists_mul_mem_normaliserPoints [_root_.IsReduced A]
    (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)]
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hKI : K ≤ I)
    (x : WithConv (A →ₐ[k] k)) (hx : ∀ y, KillsIdeal k A K y → KillsIdeal k A K (x * y * x⁻¹)) :
    ∃ q, KillsIdeal k A K q ∧ q * x ∈ normaliserPoints k I := by
  obtain ⟨_, _, _, hk, _, _⟩ := conj_hopfIdeal_properties x I
  have hT' := hT.conj x
  have hK' : K ≤ Ideal.comap (conjAlgEquiv x).toRingHom I := by
    refine le_of_forall_killsIdeal (k := k) _ _ fun y hy => ?_
    have h1 := hx _ fun a ha => (hk y).mp hy a (hKI ha)
    have e : x * (x⁻¹ * y * x) * x⁻¹ = y := by group
    rwa [e] at h1
  obtain ⟨q, hq, h1, h2⟩ := BMR.exists_conj_of_isMaxTorusIdeal K hT hT' hKI hK'
  refine ⟨q, hq, (mem_normaliserPoints_iff I _).mpr fun h hh => ⟨?_, ?_⟩⟩
  · have h3 := h1 (x * h * x⁻¹) ((hk _).mpr (by
      have e : x⁻¹ * (x * h * x⁻¹) * x = h := by group
      rwa [e]))
    have e : q * x * h * (q * x)⁻¹ = q * (x * h * x⁻¹) * q⁻¹ := by group
    rwa [e]
  · have h3 := (hk _).mp (h2 h hh)
    have e : (q * x)⁻¹ * h * (q * x) = x⁻¹ * (q⁻¹ * h * q) * x := by group
    rwa [e]

/-! ### The torus data -/

variable [_root_.IsReduced A]

/-- **`Y(T)^Γ = Y(S)` for every maximal torus `T ≥ S`.** -/
theorem fixedFactors_of_isMaxTorusIdeal (hred : IsReductive k (Spec[k] A)) (J : Subgroup (WithConv (A →ₐ[k] k)))
    {I_S : Ideal A} (hS : IsTorusIdeal k A I_S) [I_S.IsHopfIdeal k] (hJS : ∀ s, KillsIdeal k A I_S s → ∀ x ∈ J, Commute x s)
    (hfac : ∀ γ : Cocharacter k (Spec[k] A), (∀ lam : kˣ, ∀ x ∈ J, Commute x (cocharEval (k := k) γ lam)) →
      dynamicLeviIdeal k A γ ≤ I_S → CocharFactorsThrough I_S γ)
    {I_T : Ideal A} [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)] (hT : IsMaxTorusIdeal k A I_T) (hle : I_T ≤ I_S) :
    FixedFactors (WeylGroup k I_T) (subtorusRes k I_T I_S hle) := by
  intro y hy
  have _ := hS.isDomain
  obtain ⟨K, _, _, hredK, hKiff⟩ := exists_connected_centraliser_torus hred hS
  have hTprime : I_T.IsPrime := (Ideal.Quotient.isDomain_iff_prime I_T).mp hT.isDomain
  have hKT : K ≤ I_T := le_of_forall_killsIdeal (k := k) _ _ fun g hg => (hKiff g).mpr
    ⟨fun a ha => hg a (identityComponentIdeal_le_of_isPrime I_T ha),
      fun s hs => mul_comm_of_killsIdeal_isTorus I_T hT.isTorus hg fun a ha => hs a (hle ha)⟩
  obtain ⟨γ, hγ, rfl⟩ := exists_cocharLatticeOf_eq I_T hT.isTorus y
  have hN : ∀ n ∈ normaliserPoints k I_T, (∀ s, KillsIdeal k A I_S s → Commute n s) →
      ∀ lam : kˣ, Commute n (cocharEval (k := k) γ lam) := fun n hn hns lam =>
    commute_cocharEval_of_fixer hT.isTorus hle γ hγ hy hn hns lam
  -- `γ` is central in `L`
  have hL : ∀ g, KillsIdeal k A K g → ∀ lam : kˣ, Commute g (cocharEval (k := k) γ lam) :=
    fun g hg lam => commute_of_forall_normaliser_commute_subgroup K hredK hT hKT γ hγ
      (fun n hn hnK => hN n hn ((hKiff n).mp hnK).2) hg lam
  -- `J` centralises `γ`
  have hJγ : ∀ lam : kˣ, ∀ x ∈ J, Commute x (cocharEval (k := k) γ lam) := by
    intro lam x hx
    obtain ⟨q, hq, hqx⟩ := exists_mul_mem_normaliserPoints K hT hKT x fun y hy =>
      (hKiff _).mpr ⟨killsIdeal_identityComponentIdeal_conj x ((hKiff y).mp hy).1, fun s hs =>
        ((hJS s hs x hx).mul_left (((hKiff y).mp hy).2 s hs)).mul_left (hJS s hs x hx).inv_left⟩
    have h1 := hN _ hqx (fun s hs => (((hKiff q).mp hq).2 s hs).mul_left (hJS s hs x hx)) lam
    have h2 := (hL q hq lam).inv_left.mul_left h1
    rwa [inv_mul_cancel_left] at h2
  have hγS : CocharFactorsThrough I_S γ := hfac γ hJγ
    ((dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hγ).trans hle)
  exact ⟨cocharLatticeOf I_S γ hγS, cocharLatticeOf_subtorusRes I_T I_S hle γ hγS⟩

/-- **The tori `S ≤ T`.** Let `G` be reductive, possibly disconnected, and `J ≤ L_c(k)`. There are a maximal torus
`S` of `C_G(J)°` through which `c` factors, and a maximal torus `T ≥ S` of `G`; `J` centralises `S`, and
`Y(T)^Γ = Y(S)` for `Γ` the group of elements of `N_G(T)/C_G(T)` acting trivially on `X(S)`. -/
theorem exists_torusData (hred : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) (J : Subgroup (WithConv (A →ₐ[k] k)))
    (hJ : J ≤ leviSubgroup k k c) :
    ∃ (I : Ideal (A ⧸ centraliserIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k)))))
      (I_S I_T : Ideal A) (_ : I_S.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_S)) (_ : I_T.IsHopfIdeal k)
      (_ : IsDomain (A ⧸ I_T)) (_ : IsTorus k (Spec[k] (A ⧸ I_S)))
      (_ : IsMaxTorusIdeal k A I_T) (hle : I_T ≤ I_S),
      IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k)))) I ∧
      I.comap (Ideal.Quotient.mk _) = I_S ∧ CocharFactorsThrough I_S c ∧
      (∀ x ∈ J, KillsIdeal k A (centraliserIdeal k A I_S) x) ∧
      FixedFactors (WeylGroup k I_T) (subtorusRes k I_T I_S hle) := by
  -- the maximal torus `S` of `C_G(J)°` through `c`
  have hJc := commute_cocharEval_of_le_leviSubgroup hJ
  set IC := centraliserIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k))) with hIC
  have hcIC : CocharFactorsThrough IC c := cocharFactorsThrough_of_forall_isDomain J c hJc IC
    (centraliserIdentityIdeal_le_of_centraliserPtsIdeal_le J)
  have hK := isTorusIdeal_cocharImageIdeal (k := k) (cocharRestrict IC c hcIC)
  have _ := hK.isHopfIdeal
  have _ := hK.isDomain
  obtain ⟨I, _, _, hIT, hIle, hmax⟩ := exists_maximalTorus_le (k := k) (A := A ⧸ IC) _ hK.isTorus
  have hI : IsMaxTorusIdeal k (A ⧸ IC) I := (isMaxTorusIdeal_iff I).mpr ⟨hIT, hmax⟩
  have hc : CocharFactorsThrough (I.comap (Ideal.Quotient.mk IC)) c := by
    intro a ha
    rw [← cocharAlg_cocharRestrict IC c hcIC a]
    exact hIle ha
  have hS := hI.isTorusIdeal_comap_centraliserIdentity J
  have hJS : ∀ s, KillsIdeal k A (I.comap (Ideal.Quotient.mk IC)) s → ∀ x ∈ J, Commute x s :=
    fun s hs x hx => commute_of_killsIdeal_comap_centraliserIdentity J hs hx
  have hfac := fun γ h1 h2 => cocharFactorsThrough_maxTorus_centraliserIdentity J hI γ h1 h2
  generalize hSI : I.comap (Ideal.Quotient.mk IC) = I_S at hc hS hJS hfac
  have _ := hS.isHopfIdeal
  have _ := hS.isDomain
  -- the maximal torus `T ≥ S` of `G`
  obtain ⟨I_T, hT, hle⟩ := exists_isMaxTorusIdeal_le_of_isTorusIdeal_disc hS
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  refine ⟨I, I_S, I_T, inferInstance, inferInstance, inferInstance, inferInstance, hS.isTorus, hT, hle,
    hI, hSI, hc, fun x hx => ?_,
    fixedFactors_of_isMaxTorusIdeal hred J hS hJS hfac hT hle⟩
  rw [killsIdeal_centraliserIdeal_kPoints_iff k A]
  intro s hs
  rw [(hJS s hs x hx).eq, mul_inv_cancel_right]

end GroupScheme
end AlgebraicGeometry
