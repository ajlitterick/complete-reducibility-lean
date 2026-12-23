/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.FixedPoints.TwistedCover
import AlgGroups.Structure.Borel.NilpotentH1
import AlgGroups.Structure.Tori.TorusCent
import AlgGroups.Structure.RootDatum.Roots

/-!
# Fixed points of semisimple automorphisms of reductive groups

Let `k` be an algebraically closed field, `G = Spec A` a connected reductive group over `k`
(`A` a commutative Hopf algebra which is a domain of finite type), and `σ : A →ₐc[k] A` a
bialgebra endomorphism with `σ ^ n = id` for some `n ≥ 1` with `(n : k) ≠ 0`. Write `σ^*` for the
induced automorphism `g ↦ g ∘ σ` of `G(k)` (`pointsPullHom σ k`).

## Definitions

* `fixedPoints σ`: the subgroup `G(k)^σ` of `G(k)`.
* `fixedPointsIdeal σ`: the vanishing ideal of `G(k)^σ`, a radical Hopf ideal; `Spec` of the
  quotient is the reduced fixed-point subgroup `G^σ`.
* `fixedIdentityIdeal σ`: the ideal of the identity component `H = (G^σ)°`, a prime Hopf ideal.
* `fixedRadicalIdeal σ`: the ideal in `A` of the unipotent radical `R_u(H)`.

## Results

* `isReductive_fixedIdentity_of_opposite`: if `c` is a cocharacter of `G` such that `L_G(c)` is a
  torus and every `k`-point of `R_u(H)` lies in `P_G(c)(k) ∩ P_G(-c)(k)`, then `H` is reductive.
* `exists_unipotent_conj_maxTorus_in_borel`: maximal tori of `G` in a Borel subgroup `B` are
  conjugate under unipotent elements of `B(k)`.
* `exists_stable_maxTorus_in_stable_borel`: a `σ`-stable Borel subgroup contains a `σ`-stable
  maximal torus (`G` reductive).
* `killsIdeal_maxTorus_of_normalises`, `killsIdeal_borel_of_normalises`: `N_G(B) ∩ N_G(T) = T` and
  `N_G(B) = B` on `k`-points.
* `exists_stable_borel`: there is a `σ`-stable Borel subgroup.
* `isReductive_fixedPoints_identityComponent`: `H = (G^σ)°` is connected reductive.
* `isReductive_centraliser_identityComponent_of_pow_eq_one`: the case of conjugation by an element
  of finite order prime to the characteristic.

## Intermediate properties

The last five results take the following properties as hypotheses. For connected reductive `G` the first always holds, and
the second holds for `σ` as above, of finite order prime to the characteristic; this is proved in later files.

* `FixedRegularCocharProperty k A` (used by all five): a Borel subgroup `B ⊇ T` stable under an
  automorphism `τ` of finite order on `T` is `P_G(c)` for a `τ`-fixed cocharacter `c` with
  `L_G(c) = T`, and `P_G(-c)` is a Borel subgroup. It follows from `RegularCocharProperty k A`
  (the case `τ = id`), which is `regularCochar` in `AlgGroups.Structure.Borel.Regular`.
* `FixedRadicalInStableBorels k σ` (used by the two reductivity theorems): `R_u(H)` lies in every
  `σ`-stable Borel subgroup of `G`. This is `fixedRadicalInStableBorels` in
  `AlgGroups.Structure.FixedPoints.InvariantEigenReps`. It is false for some `σ` of order `p = char k`; see its docstring.

The reductivity theorem without these hypotheses is
`isReductive_fixedPoints_identityComponent_of_isReductive` in `AlgGroups.Structure.FixedPoints.InvariantEigenReps`.

The strategy follows R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math.
Soc. 80 (1968), §§7–9, and R. W. Richardson, *On orbits of algebraic groups and Lie groups*,
Bull. Austral. Math. Soc. 25 (1982), 1–28, and *Conjugacy classes of n-tuples in Lie algebras and
algebraic groups*, Duke Math. J. 57 (1988), 1–35.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### The fixed-point subgroup and its identity component -/

section FixedPoints

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- The subgroup `G(k)^σ` of `k`-points fixed by `σ^* : g ↦ g ∘ σ`. -/
noncomputable def fixedPoints (σ : A →ₐc[k] A) : Subgroup (WithConv (A →ₐ[k] k)) :=
  MonoidHom.eqLocus (pointsPullHom σ k) (MonoidHom.id _)

omit [IsAlgClosed k] in
lemma mem_fixedPoints_iff (σ : A →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) :
    g ∈ fixedPoints σ ↔ pointsPullHom σ k g = g := Iff.rfl

omit [IsAlgClosed k] in
/-- The ideal of the reduced fixed-point subgroup `G^σ`: the functions vanishing on `G(k)^σ`. -/
noncomputable def fixedPointsIdeal (σ : A →ₐc[k] A) : Ideal A :=
  vanishingIdeal k A (fixedPoints σ)

omit [IsAlgClosed k] in
instance isHopfIdeal_fixedPointsIdeal (σ : A →ₐc[k] A) : (fixedPointsIdeal σ).IsHopfIdeal k :=
  isHopfIdeal_vanishingIdeal k A _

omit [IsAlgClosed k] in
instance isReduced_fixedPointsIdeal (σ : A →ₐc[k] A) :
    _root_.IsReduced (A ⧸ fixedPointsIdeal σ) :=
  isReduced_quotient_vanishingIdeal k A _

omit [IsAlgClosed k] in
/-- The `k`-points of `G^σ` are exactly the `σ^*`-fixed `k`-points of `G`. -/
lemma killsIdeal_fixedPointsIdeal_iff (σ : A →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (fixedPointsIdeal σ) g ↔ pointsPullHom σ k g = g := by
  constructor
  · intro h
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    have hmem : σ a - a ∈ fixedPointsIdeal σ := by
      intro x hx
      have hx' := AlgHom.congr_fun (congrArg WithConv.ofConv ((mem_fixedPoints_iff σ x).mp hx)) a
      rw [pointsPullHom_ofConv_apply] at hx'
      rw [map_sub, hx', sub_self]
    have := h _ hmem
    rw [map_sub, sub_eq_zero] at this
    rw [pointsPullHom_ofConv_apply]; exact this
  · intro h a ha
    exact ha g ((mem_fixedPoints_iff σ g).mpr h)

variable [Algebra.FiniteType k A]

/-- The ideal of the identity component `H = (G^σ)°` of the fixed-point subgroup. -/
noncomputable def fixedIdentityIdeal (σ : A →ₐc[k] A) : Ideal A :=
  Ideal.comap (Ideal.Quotient.mk (fixedPointsIdeal σ))
    (identityComponentIdeal k (A ⧸ fixedPointsIdeal σ))

instance isHopfIdeal_fixedIdentityIdeal (σ : A →ₐc[k] A) :
    (fixedIdentityIdeal σ).IsHopfIdeal k :=
  isHopfIdeal_comap_mk (k := k) _ _

instance isPrime_fixedIdentityIdeal (σ : A →ₐc[k] A) : (fixedIdentityIdeal σ).IsPrime :=
  Ideal.comap_isPrime _ _

instance isDomain_fixedIdentityIdeal (σ : A →ₐc[k] A) : IsDomain (A ⧸ fixedIdentityIdeal σ) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr inferInstance

lemma fixedPointsIdeal_le_fixedIdentityIdeal (σ : A →ₐc[k] A) :
    fixedPointsIdeal σ ≤ fixedIdentityIdeal σ := by
  intro a ha
  change Ideal.Quotient.mk (fixedPointsIdeal σ) a ∈
    identityComponentIdeal k (A ⧸ fixedPointsIdeal σ)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact zero_mem _

/-- Every `k`-point of `H = (G^σ)°` is fixed by `σ^*`. -/
lemma pointsPullHom_eq_of_killsIdeal_fixedIdentityIdeal (σ : A →ₐc[k] A) {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A (fixedIdentityIdeal σ) g) : pointsPullHom σ k g = g :=
  (killsIdeal_fixedPointsIdeal_iff σ g).mp fun a ha =>
    hg a (fixedPointsIdeal_le_fixedIdentityIdeal σ ha)

/-- The ideal in `A` of the unipotent radical `R_u(H)` of `H = (G^σ)°`. -/
noncomputable def fixedRadicalIdeal (σ : A →ₐc[k] A) : Ideal A :=
  Ideal.comap (Ideal.Quotient.mk (fixedIdentityIdeal σ))
    (unipotentRadicalIdeal k (A ⧸ fixedIdentityIdeal σ))

end FixedPoints

/-! ### Reductivity from a pair of opposite parabolic subgroups -/

section Opposite

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- `P_G(c)(k) ∩ P_G(-c)(k) = L_G(c)(k)`. -/
lemma mem_leviSubgroup_of_mem_parSubgroup_of_neg (c : Cocharacter k (Spec[k] A))
    {g : WithConv (A →ₐ[k] k)} (h1 : g ∈ parSubgroup k k c) (h2 : g ∈ parSubgroup k k c.neg) :
    g ∈ leviSubgroup k k c := by
  rw [mem_parSubgroup_iff] at h1 h2
  rw [mem_leviSubgroup_iff]
  intro a n hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact h1 a n hlt
  · have := h2 a (-n) (by omega)
    rwa [dynCoeff_neg, neg_neg] at this

/-- **Reductivity criterion for `(G^σ)°`.** Let `c` be a cocharacter of `G = Spec A` such that
`L_G(c)` is a torus. If every `k`-point of the unipotent radical of `H = (G^σ)°` lies in both
`P_G(c)(k)` and `P_G(-c)(k)`, then `H` is reductive. -/
theorem isReductive_fixedIdentity_of_opposite [Algebra.FiniteType k A] (σ : A →ₐc[k] A)
    (c : Cocharacter k (Spec[k] A))
    [(dynamicLeviIdeal k A c).IsHopfIdeal k]
    (hT : IsTorus k (Spec[k] (A ⧸ dynamicLeviIdeal k A c)))
    (hU : ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A (fixedRadicalIdeal σ) u →
      u ∈ parSubgroup k k c ∧ u ∈ parSubgroup k k c.neg) :
    IsReductive k (Spec[k] (A ⧸ fixedIdentityIdeal σ)) := by
  rw [isReductive_iff_unipotentRadical_trivial]
  obtain ⟨hV_dom, _, hV_unip, _⟩ := unipotentRadical_spec (k := k) (A := A ⧸ fixedIdentityIdeal σ)
  have hV_unip' : IsUnipotent k (Spec[k] ((A ⧸ fixedIdentityIdeal σ) ⧸
      unipotentRadicalIdeal k (A ⧸ fixedIdentityIdeal σ))) := hV_unip
  have hU_hopf : (fixedRadicalIdeal σ).IsHopfIdeal k := isHopfIdeal_comap_mk (k := k) _ _
  let eU : (A ⧸ fixedRadicalIdeal σ) ≃ₐc[k] ((A ⧸ fixedIdentityIdeal σ) ⧸
      unipotentRadicalIdeal k (A ⧸ fixedIdentityIdeal σ)) := quotComapBialgEquiv _ _
  have hU_dom : IsDomain (A ⧸ fixedRadicalIdeal σ) :=
    Function.Injective.isDomain eU.toAlgEquiv.toRingEquiv.toRingHom eU.toAlgEquiv.injective
  have hU_unip : IsUnipotent k (Spec[k] (A ⧸ fixedRadicalIdeal σ)) := by
    have : IsClosedImmersion (ofBialgHom eU.symm.toBialgHom).left :=
      isClosedImmersion_ofBialgHom_of_surjective _ eU.symm.surjective
    exact isUnipotent_of_closedImmersion (ofBialgHom eU.symm.toBialgHom) hV_unip'
  have hone : ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A (fixedRadicalIdeal σ) u → u = 1 := by
    intro u hu
    obtain ⟨h1, h2⟩ := hU u hu
    have hL : KillsIdeal k A (dynamicLeviIdeal k A c) u :=
      (killsIdeal_levi_iff (R := k) (A := A) (c := c) k u).mpr (mem_leviSubgroup_of_mem_parSubgroup_of_neg c h1 h2)
    have hss := isSemisimplePoint_of_killsIdeal_isTorus _ hT hL
    obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq (fixedRadicalIdeal σ) hu
    have hx : IsUnipotentPoint x := isUnipotent_iff_forall_isUnipotentPoint.mp hU_unip x
    exact eq_one_of_isSemisimplePoint_of_isUnipotentPoint hss
      (isUnipotentPoint_kPointsPullHom _ hx)
  have htriv : fixedRadicalIdeal σ = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
    apply le_antisymm
    · intro a ha
      have h1 : KillsIdeal k A (fixedRadicalIdeal σ) (1 : WithConv (A →ₐ[k] k)) :=
        (mem_killSubgroup_iff _ _).mp (one_mem _)
      exact h1 a ha
    · refine le_of_forall_killsIdeal (k := k) _ _ fun u hu a ha => ?_
      rw [hone u hu]
      exact ha
  apply le_antisymm
  · intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by rw [← htriv]; exact hz
    exact ha
  · intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ fixedRadicalIdeal σ := by rw [htriv]; exact hz
    exact ha

end Opposite

/-! ### Transport of closed subgroups along bialgebra automorphisms -/

section Transport

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- The preimage of a Hopf ideal `I` under a bialgebra automorphism `e` is a Hopf ideal with
quotient isomorphic to `A ⧸ I`. -/
lemma comap_bialgEquiv_spec (e : A ≃ₐc[k] A) (I : Ideal A) [I.IsHopfIdeal k] :
    ∃ (_ : (Ideal.comap (e : A →+* A) I).IsHopfIdeal k), Nonempty ((A ⧸ Ideal.comap (e : A →+* A) I) ≃ₐc[k] (A ⧸ I)) := by
  let φ : A →ₐc[k] (A ⧸ I) := (Bialgebra.Quotient.mkBialgHom I).comp e.toBialgHom
  have hker : RingHom.ker φ.toAlgHom.toRingHom = Ideal.comap (e : A →+* A) I := by
    ext a; exact Ideal.Quotient.eq_zero_iff_mem
  have hhopf : (Ideal.comap (e : A →+* A) I).IsHopfIdeal k := hker ▸ isHopfIdeal_ker_bialgHom φ
  exact ⟨hhopf,
    ⟨quotBialgEquivOfKerEq φ (Ideal.Quotient.mk_surjective.comp e.surjective) _ hker⟩⟩

omit [IsAlgClosed k] in
lemma comap_symm_comap_bialgEquiv (e : A ≃ₐc[k] A) (I : Ideal A) :
    Ideal.comap (e.symm : A →+* A) (Ideal.comap (e : A →+* A) I) = I := by
  ext a; change e (e.symm a) ∈ I ↔ a ∈ I; rw [e.apply_symm_apply]

omit [IsAlgClosed k] in
lemma comap_comap_symm_bialgEquiv (e : A ≃ₐc[k] A) (I : Ideal A) :
    Ideal.comap (e : A →+* A) (Ideal.comap (e.symm : A →+* A) I) = I := by
  ext a; change e.symm (e a) ∈ I ↔ a ∈ I; rw [e.symm_apply_apply]

omit [IsAlgClosed k] in
/-- The `k`-points of `e⁻¹(I)` are those `x` with `x ∘ e⁻¹` a `k`-point of `Spec (A ⧸ I)`. -/
lemma killsIdeal_comap_bialgEquiv_iff (e : A ≃ₐc[k] A) (I : Ideal A)
    (x : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (Ideal.comap (e : A →+* A) I) x ↔
      KillsIdeal k A I (pointsPullHom e.symm.toBialgHom k x) := by
  constructor
  · intro h a ha
    exact h _ (by change e (e.symm a) ∈ I; rwa [e.apply_symm_apply])
  · intro h a ha
    have h1 : x.ofConv (e.symm (e a)) = 0 := h _ ha
    rwa [e.symm_apply_apply] at h1

lemma IsTorusIdeal.comap_bialgEquiv {I : Ideal A} (hI : IsTorusIdeal k A I) (e : A ≃ₐc[k] A) :
    IsTorusIdeal k A (Ideal.comap (e : A →+* A) I) := by
  have _ := hI.isHopfIdeal
  have _ := hI.isDomain
  obtain ⟨h1, ⟨eq⟩⟩ := comap_bialgEquiv_spec e I
  exact ⟨h1, Function.Injective.isDomain eq.toAlgEquiv.toRingEquiv.toRingHom
    eq.toAlgEquiv.injective, isTorus_of_bialgEquiv eq hI.isTorus⟩

lemma IsMaxTorusIdeal.comap_bialgEquiv {I : Ideal A} (hI : IsMaxTorusIdeal k A I)
    (e : A ≃ₐc[k] A) : IsMaxTorusIdeal k A (Ideal.comap (e : A →+* A) I) := by
  refine ⟨hI.toIsTorusIdeal.comap_bialgEquiv e, fun J hJ hle => ?_⟩
  have h1 : Ideal.comap (e.symm : A →+* A) J ≤ I := by
    rw [← comap_symm_comap_bialgEquiv e I]
    exact Ideal.comap_mono hle
  have h2 := hI.eq_of_le _ (hJ.comap_bialgEquiv e.symm) h1
  rw [← comap_comap_symm_bialgEquiv e J, h2]

omit [IsAlgClosed k] in
lemma IsBorelIdeal.comap_bialgEquiv {I : Ideal A} (hI : IsBorelIdeal k A I) (e : A ≃ₐc[k] A) :
    IsBorelIdeal k A (Ideal.comap (e : A →+* A) I) := by
  obtain ⟨hh, hd, hs, hmax⟩ := hI
  obtain ⟨h1, ⟨eq⟩⟩ := comap_bialgEquiv_spec e I
  refine ⟨h1, Function.Injective.isDomain eq.toAlgEquiv.toRingEquiv.toRingHom
    eq.toAlgEquiv.injective, isSolvable_of_bialgEquiv eq hs, ?_⟩
  intro J _ _ hJs hle
  obtain ⟨h2, ⟨eq2⟩⟩ := comap_bialgEquiv_spec e.symm J
  have _ : IsDomain (A ⧸ Ideal.comap (e.symm : A →+* A) J) :=
    Function.Injective.isDomain eq2.toAlgEquiv.toRingEquiv.toRingHom eq2.toAlgEquiv.injective
  have h3 := hmax (Ideal.comap (e.symm : A →+* A) J) (isSolvable_of_bialgEquiv eq2 hJs)
    (by rw [← comap_symm_comap_bialgEquiv e I]; exact Ideal.comap_mono hle)
  rw [← comap_comap_symm_bialgEquiv e J, h3]

end Transport

/-! ### Maximal tori in a Borel subgroup -/

section ToriInBorel

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [IsDomain A] in
/-- **Maximal tori of `G` in a Borel subgroup `B` are conjugate under `B_u(k)`.** If `T`, `T'` are
maximal tori of `G` contained in the Borel subgroup `B`, there is a unipotent `b ∈ B(k)` with
`T = b T' b⁻¹`. -/
theorem exists_unipotent_conj_maxTorus_in_borel {I_B I_T I_T' : Ideal A}
    (hB : IsBorelIdeal k A I_B) (hT : IsMaxTorusIdeal k A I_T) (hT' : IsMaxTorusIdeal k A I_T')
    (hBT : I_B ≤ I_T) (hBT' : I_B ≤ I_T') :
    ∃ b : WithConv (A →ₐ[k] k), KillsIdeal k A I_B b ∧ IsUnipotentPoint b ∧
      ∀ x, KillsIdeal k A I_T x ↔ KillsIdeal k A I_T' (b⁻¹ * x * b) := by
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  have hM1 := hT.map_mk I_B hBT
  have hM2 := hT'.map_mk I_B hBT'
  have _ := hM1.isHopfIdeal
  have _ := hM1.isDomain
  have _ := hM2.isHopfIdeal
  have _ := hM2.isDomain
  obtain ⟨u, hu_unip, hu⟩ := maximalTori_conjugate_in_solvable_of_maximal hB_solv _ hM1 _ hM2
  obtain ⟨_, _, _, huk, _, _⟩ := conj_hopfIdeal_properties u
    (Ideal.map (Ideal.Quotient.mk I_B) I_T')
  have hb : KillsIdeal k A I_B
      (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) u) :=
    killsIdeal_kPointsPullHom_mk I_B u
  have hbu : IsUnipotentPoint (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) u) :=
    isUnipotentPoint_kPointsPullHom _ hu_unip
  generalize hbdef : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) u = b at hb hbu
  have hmem : ∀ x, KillsIdeal k A I_B x ↔ x ∈ killSubgroup (k := k) I_B :=
    fun x => (mem_killSubgroup_iff I_B x).symm
  have key : ∀ x, KillsIdeal k A I_B x →
      (KillsIdeal k A I_T x ↔ KillsIdeal k A I_T' (b⁻¹ * x * b)) := by
    intro x hx
    obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq I_B hx
    rw [← killsIdeal_map_mk_iff I_B I_T x', ← hu, huk, killsIdeal_map_mk_iff, map_mul, map_mul,
      map_inv, hbdef]
  refine ⟨b, hb, hbu, fun x => ⟨fun hx => (key x (fun a ha => hx a (hBT ha))).mp hx, fun hx => ?_⟩⟩
  have h1 : KillsIdeal k A I_B (b⁻¹ * x * b) := fun a ha => hx a (hBT' ha)
  have h2 : KillsIdeal k A I_B x := by
    rw [hmem] at h1 hb ⊢
    have h3 := mul_mem (mul_mem hb h1) (inv_mem hb)
    have e : b * (b⁻¹ * x * b) * b⁻¹ = x := by group
    rwa [e] at h3
  exact (key x h2).mpr hx

end ToriInBorel

/-! ### A stable maximal torus in a stable Borel subgroup -/

section StableTorus

open NilpotentH1

/-- A group homomorphism `s` of `G` preserving the range of an injective homomorphism
`inc : U → G` restricts to an endomorphism of `U`. -/
lemma exists_restrict_of_injective {U G : Type*} [Group U] [Group G] (inc : U →* G)
    (hinc : Function.Injective inc) (s : G →* G) (hs : ∀ u, s (inc u) ∈ inc.range) :
    ∃ σ : U →* U, ∀ u, inc (σ u) = s (inc u) := by
  refine ⟨(MonoidHom.ofInjective hinc).symm.toMonoidHom.comp ((s.comp inc).codRestrict inc.range hs),
    fun u => ?_⟩
  have h := (MonoidHom.ofInjective hinc).apply_symm_apply ((s.comp inc).codRestrict inc.range hs u)
  exact congrArg Subtype.val h

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [IsDomain A] in
/-- **The unipotent part of a stable connected solvable subgroup.** Let `e` be an automorphism of `G` with `eⁿ = 1`, `n` invertible in `k`, which preserves the
connected solvable subgroup `B`. The unipotent elements of `B(k)` are the image of an injective homomorphism `U → G(k)` from a nilpotent group on which `x ↦ xⁿ` is
bijective, and `e` restricts to an endomorphism `σ` of `U` with `σⁿ = 1`. -/
lemma exists_unipotentPart_restrict (e : A ≃ₐc[k] A) {n : ℕ} (hnk : (n : k) ≠ 0)
    (hen : ∀ g : WithConv (A →ₐ[k] k), (pointsPullHom e.toBialgHom k)^[n] g = g)
    {I_B : Ideal A} [I_B.IsHopfIdeal k] [IsDomain (A ⧸ I_B)]
    (hB_solv : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k)))
    (hσB : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B (pointsPullHom e.toBialgHom k g) ↔ KillsIdeal k A I_B g) :
    ∃ (U : Type u) (_ : Group U) (_ : Group.IsNilpotent U) (inc : U →* WithConv (A →ₐ[k] k)) (σ : U →* U), Function.Injective inc ∧
      (∀ u, KillsIdeal k A I_B (inc u)) ∧ (∀ u, IsUnipotentPoint (inc u)) ∧
      (∀ x, KillsIdeal k A I_B x → IsUnipotentPoint x → x ∈ inc.range) ∧ (Function.Bijective fun x : U => x ^ n) ∧
      (∀ u, inc (σ u) = pointsPullHom e.toBialgHom k (inc u)) ∧ ∀ u, σ^[n] u = u := by
  set s : WithConv (A →ₐ[k] k) →* WithConv (A →ₐ[k] k) := pointsPullHom e.toBialgHom k with hs
  obtain ⟨hU_hopf, hU_red, hU_k, _, _, _, _⟩ :=
    unipotentPartIdeal_properties_of_solvable (k := k) (A := A ⧸ I_B) hB_solv
  have hU_unip := isUnipotent_unipotentPartIdeal_of_solvable (k := k) (A := A ⧸ I_B) hB_solv
  obtain ⟨hU_nil, hU_pow⟩ := isNilpotent_and_pow_bijective_kPoints_quotient
    (unipotentPartIdeal k (A ⧸ I_B)) hU_unip hnk
  let p₁ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I_B)
  let p₂ := kPointsPullHom (k := k)
    (Bialgebra.Quotient.mkBialgHom (R := k) (unipotentPartIdeal k (A ⧸ I_B)))
  let inc : WithConv (((A ⧸ I_B) ⧸ unipotentPartIdeal k (A ⧸ I_B)) →ₐ[k] k) →*
      WithConv (A →ₐ[k] k) := p₁.comp p₂
  have hinc : Function.Injective inc :=
    (kPointsPullHom_mk_injective I_B).comp (kPointsPullHom_mk_injective _)
  have hincB : ∀ u, KillsIdeal k A I_B (inc u) := fun u => killsIdeal_kPointsPullHom_mk I_B _
  have hincu : ∀ u, IsUnipotentPoint (inc u) := fun u =>
    isUnipotentPoint_kPointsPullHom _ ((hU_k _).mp (killsIdeal_kPointsPullHom_mk _ u))
  have hrange : ∀ x, KillsIdeal k A I_B x → IsUnipotentPoint x → x ∈ inc.range := by
    intro x hx hxu
    obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq I_B hx
    have hx'u : IsUnipotentPoint x' :=
      isUnipotentPoint_of_kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) I_B)
        Ideal.Quotient.mk_surjective hxu
    obtain ⟨x'', rfl⟩ := exists_kPointsPullHom_mk_eq _ ((hU_k x').mpr hx'u)
    exact ⟨x'', rfl⟩
  obtain ⟨σ, hσ⟩ := exists_restrict_of_injective inc hinc s fun u =>
    hrange _ ((hσB _).mpr (hincB u)) (isUnipotentPoint_kPointsPullHom e.toBialgHom (hincu u))
  have hσiter : ∀ (j : ℕ) u, inc (σ^[j] u) = s^[j] (inc u) := by
    intro j
    induction j with
    | zero => intro u; rfl
    | succ j ih => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hσ, ih]
  have hσn : ∀ u, σ^[n] u = u := fun u => hinc (by rw [hσiter, hen])
  exact ⟨_, inferInstance, hU_nil, inc, σ, hinc, hincB, hincu, hrange, hU_pow, hσ, hσn⟩

/-- **A stable maximal torus in a stable Borel subgroup** (Steinberg 1968, 7.5–7.6). Let `G` be
connected reductive, `e` a bialgebra automorphism of `A` with `(e^*)ⁿ = id` on `G(k)`, where
`(n : k) ≠ 0`, and `B` a Borel subgroup with `e^*(B(k)) = B(k)`. Then `B` contains a maximal torus
`T` of `G` with `e^*(T(k)) = T(k)`. -/
theorem exists_stable_maxTorus_in_stable_borel
    (hred : IsReductive k (Spec[k] A))
    (e : A ≃ₐc[k] A) {n : ℕ} (hn : 0 < n) (hnk : (n : k) ≠ 0)
    (hen : ∀ g : WithConv (A →ₐ[k] k), (pointsPullHom e.toBialgHom k)^[n] g = g)
    {I_B : Ideal A} (hB : IsBorelIdeal k A I_B)
    (hσB : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B (pointsPullHom e.toBialgHom k g) ↔ KillsIdeal k A I_B g) :
    ∃ I_T : Ideal A, IsMaxTorusIdeal k A I_T ∧ I_B ≤ I_T ∧
      ∀ g : WithConv (A →ₐ[k] k),
        KillsIdeal k A I_T (pointsPullHom e.toBialgHom k g) ↔ KillsIdeal k A I_T g := by
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  set s : WithConv (A →ₐ[k] k) →* WithConv (A →ₐ[k] k) := pointsPullHom e.toBialgHom k with hs
  set s' : WithConv (A →ₐ[k] k) →* WithConv (A →ₐ[k] k) := pointsPullHom e.symm.toBialgHom k
    with hs'
  have hss' : ∀ x, s (s' x) = x := fun x => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change x.ofConv (e.symm (e a)) = x.ofConv a
    rw [e.symm_apply_apply]
  have hs's : ∀ x, s' (s x) = x := fun x => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change x.ofConv (e (e.symm a)) = x.ofConv a
    rw [e.apply_symm_apply]
  have hmemB : ∀ x, KillsIdeal k A I_B x ↔ x ∈ killSubgroup (k := k) I_B :=
    fun x => (mem_killSubgroup_iff I_B x).symm
  -- a maximal torus `T₀` of `G` in `B`
  obtain ⟨I_T₀, hT₀, hBT₀⟩ : ∃ I_T₀ : Ideal A, IsMaxTorusIdeal k A I_T₀ ∧ I_B ≤ I_T₀ := by
    obtain ⟨I₁, hI₁⟩ := exists_isMaxTorusIdeal (k := k) A
    have _ := hI₁.isHopfIdeal
    have _ := hI₁.isDomain
    obtain ⟨I_B₁, hB₁, hle₁⟩ := exists_borelIdeal_le_of_solvable (k := k) I₁
      (torus_solvable I₁ hI₁.isTorus)
    obtain ⟨g, rfl⟩ := borelIdeals_conjugate hB₁ hB
    exact ⟨_, hI₁.conj g, Ideal.comap_mono hle₁⟩
  have _ := hT₀.isHopfIdeal
  have _ := hT₀.isDomain
  -- its image `T₁` under `s`
  have hT₁ := hT₀.comap_bialgEquiv e
  have _ := hT₁.isHopfIdeal
  have _ := hT₁.isDomain
  have hT₁k : ∀ x, KillsIdeal k A (Ideal.comap (e : A →+* A) I_T₀) x ↔ KillsIdeal k A I_T₀ (s' x) :=
    fun x => killsIdeal_comap_bialgEquiv_iff e I_T₀ x
  have hBT₁ : I_B ≤ Ideal.comap (e : A →+* A) I_T₀ :=
    le_of_forall_killsIdeal (k := k) _ _ fun x hx => by
      have h1 : KillsIdeal k A I_B (s' x) := fun a ha => (hT₁k x).mp hx a (hBT₀ ha)
      have h2 := (hσB (s' x)).mpr h1
      rwa [hss'] at h2
  obtain ⟨b, hbB, hbu, hb⟩ := exists_unipotent_conj_maxTorus_in_borel hB hT₀ hT₁ hBT₀ hBT₁
  -- `φ x = b s(x) b⁻¹` preserves `T₀`
  have hφ : ∀ x, KillsIdeal k A I_T₀ (b * s x * b⁻¹) ↔ KillsIdeal k A I_T₀ x := by
    intro x
    rw [hb, hT₁k]
    have e1 : b⁻¹ * (b * s x * b⁻¹) * b = s x := by group
    rw [e1, hs's]
  obtain ⟨U, _, _, inc, σ, hinc, hincB, hincu, hrange, hU_pow, hσ, hσn⟩ := exists_unipotentPart_restrict e hnk hen hB_solv hσB
  replace hσ : ∀ u, inc (σ u) = s (inc u) := hσ
  obtain ⟨u₀, rfl⟩ := hrange b hbB hbu
  -- the norm of `b` normalises `T₀`
  have hnrm_conj : ∀ (j : ℕ) x, KillsIdeal k A I_T₀
      (twistedNorm s (inc u₀) j * s^[j] x * (twistedNorm s (inc u₀) j)⁻¹) ↔ KillsIdeal k A I_T₀ x := by
    intro j
    induction j with
    | zero => intro x; simp [twistedNorm]
    | succ j ih =>
      intro x
      rw [← ih x, ← hφ (twistedNorm s (inc u₀) j * s^[j] x * (twistedNorm s (inc u₀) j)⁻¹)]
      have e1 : twistedNorm s (inc u₀) (j + 1) * s^[j + 1] x * (twistedNorm s (inc u₀) (j + 1))⁻¹ =
          inc u₀ * s (twistedNorm s (inc u₀) j * s^[j] x * (twistedNorm s (inc u₀) j)⁻¹) * (inc u₀)⁻¹ := by
        rw [twistedNorm, Function.iterate_succ_apply']
        simp only [map_mul, map_inv]
        group
      rw [e1]
  have hN : inc (twistedNorm σ u₀ n) = twistedNorm s (inc u₀) n := twistedNorm_map inc σ s hσ u₀ n
  have hnrm1 : twistedNorm σ u₀ n = 1 := by
    apply hinc
    rw [map_one, hN]
    have hc : ∀ t, KillsIdeal k A I_T₀ t → twistedNorm s (inc u₀) n * t * (twistedNorm s (inc u₀) n)⁻¹ = t :=
      fun t ht => conj_eq_self_of_killsIdeal_solvable_of_normalises I_T₀ hT₀.isTorus I_B hB_solv
        hBT₀ (hN ▸ hincB _) (fun t ht => by
          have h := (hnrm_conj n t).mpr ht
          rwa [hen] at h) ht
    have hT : KillsIdeal k A I_T₀ (twistedNorm s (inc u₀) n) :=
      (centraliser_maximalTorus_kPoints_eq_self hred I_T₀ hT₀ _).mp
        fun t ht => by
          have h := hc t ht
          calc twistedNorm s (inc u₀) n * t = (twistedNorm s (inc u₀) n * t * (twistedNorm s (inc u₀) n)⁻¹) * twistedNorm s (inc u₀) n := by
                group
            _ = t * twistedNorm s (inc u₀) n := by rw [h]
    exact eq_one_of_isSemisimplePoint_of_isUnipotentPoint
      (isSemisimplePoint_of_killsIdeal_isTorus I_T₀ hT₀.isTorus hT) (hN ▸ hincu _)
  obtain ⟨w, hw⟩ := exists_eq_inv_mul_of_twistedNorm_eq_one hn _ hU_pow σ hσn u₀ hnrm1
  -- the torus `v⁻¹ T₀ v` with `v = (inc w)⁻¹` is stable
  have hbv : inc u₀ * s (inc w)⁻¹ = (inc w)⁻¹ := by
    rw [hw, map_mul, map_inv, hσ, map_inv]; group
  have hT := hT₀.conj (inc w)
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨_, _, _, hTk, _, _⟩ := conj_hopfIdeal_properties (inc w) I_T₀
  refine ⟨_, hT, ?_, fun g => ?_⟩
  · refine le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_
    have h1 : KillsIdeal k A I_B ((inc w)⁻¹ * x * inc w) := fun a ha => (hTk x).mp hx a (hBT₀ ha)
    have hwB := hincB w
    rw [hmemB] at h1 hwB ⊢
    have h3 := mul_mem (mul_mem hwB h1) (inv_mem hwB)
    have e1 : inc w * ((inc w)⁻¹ * x * inc w) * (inc w)⁻¹ = x := by group
    rwa [e1] at h3
  · rw [hTk, hTk, ← hφ ((inc w)⁻¹ * g * inc w)]
    have e1 : inc u₀ * s ((inc w)⁻¹ * g * inc w) * (inc u₀)⁻¹ = (inc w)⁻¹ * s g * inc w := by
      have h2 : s ((inc w)⁻¹ * g * inc w) = s (inc w)⁻¹ * s g * (s (inc w)⁻¹)⁻¹ := by
        simp only [map_mul, map_inv, inv_inv]
      rw [h2]
      calc inc u₀ * (s (inc w)⁻¹ * s g * (s (inc w)⁻¹)⁻¹) * (inc u₀)⁻¹
          = (inc u₀ * s (inc w)⁻¹) * s g * (inc u₀ * s (inc w)⁻¹)⁻¹ := by group
        _ = (inc w)⁻¹ * s g * inc w := by rw [hbv, inv_inv]
    rw [e1]

end StableTorus

/-! ### Intermediate properties -/

section Hypotheses

variable (k) (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- **Regular cocharacters.** For every maximal torus `T` and Borel subgroup
`B ⊇ T` of `G = Spec A` there is a cocharacter `c` with `B = P_G(c)` and `T = L_G(c)`, and then
`P_G(-c)` is a Borel subgroup. (For `G` connected reductive this is the theorem
`regularCochar`.) -/
def RegularCocharProperty : Prop :=
  ∀ I_T I_B : Ideal A, IsMaxTorusIdeal k A I_T → IsBorelIdeal k A I_B → I_B ≤ I_T →
    ∃ c : Cocharacter k (Spec[k] A),
      I_B = dynamicParabolicIdeal k A c ∧ I_T = dynamicLeviIdeal k A c ∧
        IsBorelIdeal k A (dynamicParabolicIdeal k A c.neg)

/-- **Fixed regular cocharacters.** As `RegularCocharProperty`, but if a
bialgebra automorphism `τ` of `A` stabilises `B(k)` and `T(k)` and some power `(τ^*)ᵐ`, `m ≥ 1`, is
trivial on `T(k)`, then `c` can be chosen with `c ∘ τ = c`. (This follows from
`RegularCocharProperty` by replacing `c` with the sum of its `m` translates under `τ`: the weights
of `T` on `Lie B_u` are those positive on `c`, and `τ` permutes them.) -/
def FixedRegularCocharProperty : Prop :=
  ∀ I_T I_B : Ideal A, IsMaxTorusIdeal k A I_T → IsBorelIdeal k A I_B → I_B ≤ I_T →
    ∀ (τ : A ≃ₐc[k] A) (m : ℕ), 0 < m →
      (∀ g : WithConv (A →ₐ[k] k),
        KillsIdeal k A I_B (pointsPullHom τ.toBialgHom k g) ↔ KillsIdeal k A I_B g) →
      (∀ g : WithConv (A →ₐ[k] k),
        KillsIdeal k A I_T (pointsPullHom τ.toBialgHom k g) ↔ KillsIdeal k A I_T g) →
      (∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t →
        (pointsPullHom τ.toBialgHom k)^[m] t = t) →
      ∃ c : Cocharacter k (Spec[k] A),
        (cocharAlg k c).comp τ.toBialgHom.toAlgHom = cocharAlg k c ∧
        I_B = dynamicParabolicIdeal k A c ∧ I_T = dynamicLeviIdeal k A c ∧
          IsBorelIdeal k A (dynamicParabolicIdeal k A c.neg)

/-- The unipotent radical of `H = (G^σ)°` lies in every `σ`-stable Borel subgroup of `G`
(Steinberg 1968, §8). For `G` connected reductive and `σ` an automorphism with `σ ^ n = id`, `(n : k) ≠ 0`, this is the theorem
`fixedRadicalInStableBorels`.

The condition on `σ` is **not** part of this definition, and it cannot be dropped: let `G = SL₃`, `char k = p` and let `σ` be conjugation by
`u = 1 + E₁₃`, of order `p`. Then `(G^σ)°` is the group of upper triangular matrices with equal first and third diagonal entries, so
its unipotent radical is the group `U` of all upper unitriangular matrices. The Borel subgroup fixing the flag `⟨e₂⟩ ⊂ ⟨e₁, e₂⟩` contains `u`, so
it is `σ`-stable, but it does not contain `U`. -/
def FixedRadicalInStableBorels {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (σ : A →ₐc[k] A) : Prop :=
  ∀ I_B : Ideal A, IsBorelIdeal k A I_B →
    (∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B (pointsPullHom σ k g) ↔ KillsIdeal k A I_B g) →
    ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A (fixedRadicalIdeal σ) u → KillsIdeal k A I_B u

end Hypotheses

/-! ### Group-theoretic lemmas on twisted iterates -/

section Iterates

open NilpotentH1

lemma iterate_twist_twistedNorm {G : Type*} [Group G] (s : G →* G) (y : G) (f : G → G)
    (hf : ∀ x, f x = y * s x * y⁻¹) (j : ℕ) (x : G) :
    f^[j] x = twistedNorm s y j * s^[j] x * (twistedNorm s y j)⁻¹ := by
  induction j with
  | zero => simp [twistedNorm]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, hf, twistedNorm, Function.iterate_succ_apply']
    simp only [map_mul, map_inv]
    group

lemma iterate_conj {G : Type*} [Group G] (y : G) (f : G → G)
    (hf : ∀ x, f x = y * x * y⁻¹) (j : ℕ) (x : G) :
    f^[j] x = y ^ j * x * (y ^ j)⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, hf, pow_succ']
    group

lemma iterate_iff {G : Type*} (f : G → G) (P : G → Prop) (h : ∀ x, P (f x) ↔ P x) (j : ℕ)
    (x : G) : P (f^[j] x) ↔ P x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', h, ih]

lemma iff_of_forward_of_iterate {G : Type*} (f : G → G) (P : G → Prop) (h : ∀ x, P x → P (f x))
    {n : ℕ} (hn : 0 < n) (hf : ∀ x, f^[n] x = x) (x : G) : P (f x) ↔ P x := by
  refine ⟨fun hx => ?_, h x⟩
  have h1 : ∀ (j : ℕ) (z : G), P z → P (f^[j] z) := by
    intro j
    induction j with
    | zero => exact fun z hz => hz
    | succ j ih => exact fun z hz => by rw [Function.iterate_succ_apply']; exact h _ (ih z hz)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h2 := h1 m (f x) hx
  rwa [← Function.iterate_succ_apply, hf] at h2

end Iterates

/-! ### Bialgebra automorphisms of finite order and inner automorphisms -/

section Automorphisms

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
lemma pointsPullHom_iterate (σ : A →ₐc[k] A) (j : ℕ) (g : WithConv (A →ₐ[k] k)) (a : A) :
    ((pointsPullHom σ k)^[j] g).ofConv a = g.ofConv (σ^[j] a) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, pointsPullHom_ofConv_apply, ← Function.iterate_succ_apply' σ]

omit [IsAlgClosed k] in
/-- A bialgebra endomorphism of finite order is an automorphism. -/
lemma exists_bialgEquiv_of_iterate (σ : A →ₐc[k] A) {n : ℕ} (hn : 0 < n)
    (hσ : ∀ a, σ^[n] a = a) : ∃ e : A ≃ₐc[k] A, e.toBialgHom = σ := by
  refine ⟨{ __ := σ
            invFun := σ^[n - 1]
            left_inv := fun a => ?_
            right_inv := fun a => ?_ }, rfl⟩
  · have h := hσ a
    rw [← Nat.sub_add_cancel hn, Function.iterate_succ_apply] at h
    exact h
  · have h := hσ a
    rw [← Nat.sub_add_cancel hn, Function.iterate_succ_apply'] at h
    exact h

variable [IsDomain A] [Algebra.FiniteType k A]

omit [IsDomain A] in
lemma pointsPullHom_conjBialgEquiv [_root_.IsReduced A] (y x : WithConv (A →ₐ[k] k)) :
    pointsPullHom (conjBialgEquiv y).toBialgHom k x = y * x * y⁻¹ := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  exact AlgHom.congr_fun (comp_conjAlgEquiv x y) a

omit [IsDomain A] in
lemma pointsPullHom_conjBialgEquiv_trans [_root_.IsReduced A] (y : WithConv (A →ₐ[k] k))
    (e : A ≃ₐc[k] A) (x : WithConv (A →ₐ[k] k)) :
    pointsPullHom ((conjBialgEquiv y).trans e).toBialgHom k x =
      y * pointsPullHom e.toBialgHom k x * y⁻¹ := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  exact AlgHom.congr_fun (comp_conjAlgEquiv (pointsPullHom e.toBialgHom k x) y) a

/-- **`N_G(B) ∩ N_G(T) = T` on `k`-points**, for a maximal torus `T` in a Borel subgroup `B`,
assuming `FixedRegularCocharProperty`. -/
theorem killsIdeal_maxTorus_of_normalises (hF : FixedRegularCocharProperty k A)
    {I_T I_B : Ideal A} (hT : IsMaxTorusIdeal k A I_T) (hB : IsBorelIdeal k A I_B)
    (hle : I_B ≤ I_T) (y : WithConv (A →ₐ[k] k))
    (hyB : ∀ g, KillsIdeal k A I_B (y * g * y⁻¹) ↔ KillsIdeal k A I_B g)
    (hyT : ∀ g, KillsIdeal k A I_T (y * g * y⁻¹) ↔ KillsIdeal k A I_T g) :
    KillsIdeal k A I_T y := by
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have hyN : y ∈ normaliserPoints k I_T := by
    rw [mem_normaliserPoints_iff]
    intro h hh
    refine ⟨(hyT h).mpr hh, ?_⟩
    rw [← hyT (y⁻¹ * h * y)]
    have e1 : y * (y⁻¹ * h * y) * y⁻¹ = h := by group
    rwa [e1]
  have _ : Finite (WeylGroup k I_T) := finite_weylGroup I_T hT.isTorus
  have hm : 0 < Nat.card (WeylGroup k I_T) := Nat.card_pos
  have hpow : y ^ Nat.card (WeylGroup k I_T) ∈ centraliserPoints k I_T := by
    have h1 : (QuotientGroup.mk (⟨y, hyN⟩ : normaliserPoints k I_T) : WeylGroup k I_T) ^
        Nat.card (WeylGroup k I_T) = 1 := pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
    simpa using h1
  rw [mem_centraliserPoints_iff] at hpow
  obtain ⟨c, hc, -, hTc, -⟩ := hF I_T I_B hT hB hle (conjBialgEquiv y) _ hm
    (fun g => by rw [pointsPullHom_conjBialgEquiv]; exact hyB g)
    (fun g => by rw [pointsPullHom_conjBialgEquiv]; exact hyT g)
    (fun t ht => by
      rw [iterate_conj y _ (pointsPullHom_conjBialgEquiv y)]
      exact hpow t ht)
  rw [hTc, killsIdeal_dynamicLeviIdeal_iff_commute]
  intro lam
  have h1 : (cocharEval (k := k) c lam).ofConv.comp (conjAlgEquiv y).toAlgHom =
      (cocharEval (k := k) c lam).ofConv := by
    change ((laurentEvalT (k := k) k lam).comp (cocharAlg k c)).comp _ =
      (laurentEvalT (k := k) k lam).comp (cocharAlg k c)
    rw [AlgHom.comp_assoc]
    exact congrArg _ hc
  rw [comp_conjAlgEquiv] at h1
  have h2 : y * cocharEval (k := k) c lam * y⁻¹ = cocharEval (k := k) c lam :=
    WithConv.ofConv_injective h1
  calc cocharEval (k := k) c lam * y = (y * cocharEval (k := k) c lam * y⁻¹) * y := by rw [h2]
    _ = y * cocharEval (k := k) c lam := by group

end Automorphisms

/-! ### Averaging a regular cocharacter over a finite cyclic group of automorphisms -/

section Averaging

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- The cocharacter `c ∘ τ^*` of `G`, for a bialgebra endomorphism `τ` of `A`. -/
noncomputable def cocharTwist (c : Cocharacter k (Spec[k] A))
    (τ : A →ₐc[k] A) : Cocharacter k (Spec[k] A) :=
  ⟨hopfSpecHom k (CommHopfAlgCat.ofHom ((cocharBialgHom c).comp τ))⟩

omit [IsAlgClosed k] in
lemma cocharAlg_cocharTwist (c : Cocharacter k (Spec[k] A))
    (τ : A →ₐc[k] A) (a : A) : cocharAlg k (cocharTwist c τ) a = cocharAlg k c (τ a) := by
  have h1 : cocharAlg k (cocharTwist c τ) = ((cocharBialgHom c).comp τ).toAlgHom := by
    apply WithConv.toConv_injective
    apply (Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)).injective
    rw [mapMulEquiv_cocharAlg]
    ext1; rfl
  rw [h1]
  exact AlgHom.congr_fun (cocharBialgHom_toAlgHom c) (τ a)

omit [IsAlgClosed k] in
lemma orbitHom_pointsPullHom_of_comp (τ : A →ₐc[k] A)
    (c c' : Cocharacter k (Spec[k] A))
    (hcc : ∀ a, cocharAlg k c' a = cocharAlg k c (τ a))
    (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)) :
    orbitHom k T c' (pointsPullHom τ T g) = pointsPullHom τ (GmHopf T) (orbitHom k T c g) := by
  have h1 : pointsPullHom τ (GmHopf T) (cocharT k T c) = cocharT k T c' := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change (laurentMap k (Algebra.ofId k T)) (cocharAlg k c (τ a)) =
      (laurentMap k (Algebra.ofId k T)) (cocharAlg k c' a)
    rw [hcc]
  dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv, h1, convPost_pointsPullHom]

omit [IsAlgClosed k] in
lemma pointsPullHom_mem_parSubgroup_of_comp (τ : A →ₐc[k] A)
    (c c' : Cocharacter k (Spec[k] A))
    (hcc : ∀ a, cocharAlg k c' a = cocharAlg k c (τ a))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k c) :
    pointsPullHom τ k g ∈ parSubgroup k k c' := by
  obtain ⟨ψ, hψ⟩ := hg
  refine ⟨pointsPullHom τ _ ψ, ?_⟩
  rw [orbitHom_pointsPullHom_of_comp τ c c' hcc, ← hψ, convPost_pointsPullHom]

omit [IsAlgClosed k] in
lemma pointsPullHom_mem_leviSubgroup_of_comp (τ : A →ₐc[k] A)
    (c c' : Cocharacter k (Spec[k] A))
    (hcc : ∀ a, cocharAlg k c' a = cocharAlg k c (τ a))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) :
    pointsPullHom τ k g ∈ leviSubgroup k k c' := by
  change orbitHom k k c' (pointsPullHom τ k g) = convPost k A (laurentConst k k) (pointsPullHom τ k g)
  rw [orbitHom_pointsPullHom_of_comp τ c c' hcc,
    show orbitHom k k c g = convPost k A (laurentConst k k) g from hg, convPost_pointsPullHom]

omit [IsAlgClosed k] in
lemma single_one_injective {a b : ℤ}
    (h : (AddMonoidAlgebra.single a (1 : k) : GmHopf k) = AddMonoidAlgebra.single b (1 : k)) :
    a = b := by
  by_contra hne
  have h1 := congrArg (fun f : GmHopf k => f.coeff a) h
  simp only [AddMonoidAlgebra.coeff_single] at h1
  simp [hne] at h1

/-- Sums of integers with a common sign have that sign. -/
lemma int_sum_sign {m : ℕ} (hm : 0 < m) (f : ℕ → ℤ) (z : ℤ) (h1 : ∀ i, 0 ≤ f i ↔ 0 ≤ z)
    (h2 : ∀ i, f i = 0 ↔ z = 0) :
    (0 ≤ ∑ i ∈ Finset.range m, f i ↔ 0 ≤ z) ∧ (∑ i ∈ Finset.range m, f i = 0 ↔ z = 0) ∧
      (0 ≤ -∑ i ∈ Finset.range m, f i ↔ 0 ≤ -z) := by
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have h3 : ∑ i ∈ Finset.range m, f i < 0 := Finset.sum_neg (fun i _ => by
      have := h1 i; omega) hne
    omega
  · have h3 : ∑ i ∈ Finset.range m, f i = 0 := Finset.sum_eq_zero fun i _ => (h2 i).mpr hz
    omega
  · have h3 : 0 < ∑ i ∈ Finset.range m, f i := Finset.sum_pos (fun i _ => by
      have := h1 i; have := h2 i; omega) hne
    omega

variable [IsDomain A] [Algebra.FiniteType k A]

/-- If `B = P_G(c)` and `T = L_G(c)` are stable under the automorphism `τ`, then also
`B = P_G(c ∘ τ^*)` and `T = L_G(c ∘ τ^*)`. -/
lemma parabolic_levi_cocharTwist (τ : A ≃ₐc[k] A) {I_B I_T : Ideal A}
    [_root_.IsReduced (A ⧸ I_B)] [_root_.IsReduced (A ⧸ I_T)]
    (hsB : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B (pointsPullHom τ.toBialgHom k g) ↔ KillsIdeal k A I_B g)
    (hsT : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_T (pointsPullHom τ.toBialgHom k g) ↔ KillsIdeal k A I_T g)
    (c : Cocharacter k (Spec[k] A))
    (hP : I_B = dynamicParabolicIdeal k A c) (hL : I_T = dynamicLeviIdeal k A c) :
    I_B = dynamicParabolicIdeal k A (cocharTwist c τ.toBialgHom) ∧
      I_T = dynamicLeviIdeal k A (cocharTwist c τ.toBialgHom) := by
  have hss' : ∀ x : WithConv (A →ₐ[k] k),
      pointsPullHom τ.toBialgHom k (pointsPullHom τ.symm.toBialgHom k x) = x := fun x => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change x.ofConv (τ.symm (τ a)) = x.ofConv a
    rw [τ.symm_apply_apply]
  have h1 : ∀ a, cocharAlg k (cocharTwist c τ.toBialgHom) a = cocharAlg k c (τ a) :=
    cocharAlg_cocharTwist c _
  have h2 : ∀ a, cocharAlg k c a =
      cocharAlg k (cocharTwist c τ.toBialgHom) (τ.symm.toBialgHom a) := fun a => by
    rw [h1]; change _ = cocharAlg k c (τ (τ.symm a)); rw [τ.apply_symm_apply]
  have _ := isDomain_dynamicParabolic (k := k) (cocharTwist c τ.toBialgHom)
  have _ := isDomain_dynamicLevi (k := k) (cocharTwist c τ.toBialgHom)
  constructor
  · apply le_antisymm
    · refine le_of_forall_killsIdeal (k := k) _ _ fun g hg => ?_
      rw [killsIdeal_parabolic_iff] at hg
      have h3 := pointsPullHom_mem_parSubgroup_of_comp τ.symm.toBialgHom _ c h2 hg
      rw [← killsIdeal_parabolic_iff, ← hP] at h3
      have h4 := (hsB _).mpr h3
      rwa [hss'] at h4
    · refine le_of_forall_killsIdeal (k := k) _ _ fun g hg => ?_
      have h3 : KillsIdeal k A I_B (pointsPullHom τ.symm.toBialgHom k g) :=
        (hsB _).mp (by rwa [hss'])
      rw [hP, killsIdeal_parabolic_iff] at h3
      have h4 := pointsPullHom_mem_parSubgroup_of_comp τ.toBialgHom c _ h1 h3
      rw [hss'] at h4
      exact (killsIdeal_parabolic_iff (R := k) (A := A) k g).mpr h4
  · apply le_antisymm
    · refine le_of_forall_killsIdeal (k := k) _ _ fun g hg => ?_
      rw [killsIdeal_levi_iff] at hg
      have h3 := pointsPullHom_mem_leviSubgroup_of_comp τ.symm.toBialgHom _ c h2 hg
      rw [← killsIdeal_levi_iff, ← hL] at h3
      have h4 := (hsT _).mpr h3
      rwa [hss'] at h4
    · refine le_of_forall_killsIdeal (k := k) _ _ fun g hg => ?_
      have h3 : KillsIdeal k A I_T (pointsPullHom τ.symm.toBialgHom k g) :=
        (hsT _).mp (by rwa [hss'])
      rw [hL, killsIdeal_levi_iff] at h3
      have h4 := pointsPullHom_mem_leviSubgroup_of_comp τ.toBialgHom c _ h1 h3
      rw [hss'] at h4
      exact (killsIdeal_levi_iff (R := k) (A := A) k g).mpr h4


omit [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] in
lemma cocharLatticeOf_congr (I : Ideal A) [I.IsHopfIdeal k]
    {c c' : Cocharacter k (Spec[k] A)} (h : c = c')
    (hc : CocharFactorsThrough I c) (hc' : CocharFactorsThrough I c') :
    cocharLatticeOf I c hc = cocharLatticeOf I c' hc' := by
  subst h; rfl

omit [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] in
lemma cocharFactorsThrough_neg (I : Ideal A)
    {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) :
    CocharFactorsThrough I c.neg := fun a ha => by
  rw [cocharAlg_neg, AlgHom.comp_apply, hc a ha, map_zero]

omit [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] in
/-- The class of `-c` in `Y(T)` is the negative of the class of `c`. -/
lemma cocharLatticeOf_neg (I : Ideal A) [I.IsHopfIdeal k]
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (α : CharLattice k I) :
    cocharLatticeOf I c.neg (cocharFactorsThrough_neg I hc) α = -cocharLatticeOf I c hc α := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul α).val
  have h1 := cocharQuot_groupLike I c.neg (cocharFactorsThrough_neg I hc) (Additive.toMul α)
  have h2 := cocharQuot_groupLike I c hc (Additive.toMul α)
  rw [← ha, cocharQuot_mk] at h1 h2
  rw [cocharAlg_neg, AlgHom.comp_apply, h2, powAlgHom_neg_one_single] at h1
  exact (single_one_injective h1).symm

omit [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] in
/-- If `τ` maps `I` into itself, the class in `Y(T)` of `c ∘ τ^*` is the class of `c` composed
with the map of `X(T)` induced by `τ`. -/
lemma exists_cocharLatticeOf_cocharTwist (I : Ideal A) [I.IsHopfIdeal k] (τ : A →ₐc[k] A)
    (hτ : ∀ a ∈ I, τ a ∈ I) :
    ∃ f : CharLattice k I → CharLattice k I,
      ∀ (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
        (hc' : CocharFactorsThrough I (cocharTwist c τ)) (χ : CharLattice k I),
        cocharLatticeOf I (cocharTwist c τ) hc' χ = cocharLatticeOf I c hc (f χ) := by
  let τbar : (A ⧸ I) →ₐc[k] (A ⧸ I) :=
    quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom I).comp τ)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hτ a ha))
  refine ⟨fun χ => Additive.ofMul (groupLikeMap τbar (Additive.toMul χ)), fun c hc hc' χ => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul χ).val
  have h1 := cocharQuot_groupLike I (cocharTwist c τ) hc' (Additive.toMul χ)
  have h2 := cocharQuot_groupLike I c hc (groupLikeMap τbar (Additive.toMul χ))
  have h3 : (groupLikeMap τbar (Additive.toMul χ)).val = Ideal.Quotient.mk I (τ a) := by
    change τbar (Additive.toMul χ).val = _
    rw [← ha]; rfl
  rw [← ha, cocharQuot_mk, cocharAlg_cocharTwist] at h1
  rw [h3, cocharQuot_mk] at h2
  exact single_one_injective (h1.symm.trans h2)

/-- **`RegularCocharProperty` implies `FixedRegularCocharProperty`**, by summing a regular
cocharacter over the powers of the automorphism. -/
theorem fixedRegularCocharProperty_of_regularCocharProperty (hR : RegularCocharProperty k A) :
    FixedRegularCocharProperty k A := by
  intro I_T I_B hT hB hle τ m hm hsB hsT hτm
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨hB_hopf, hB_dom, _, _⟩ := id hB
  obtain ⟨c, hPc, hLc, hBneg⟩ := hR I_T I_B hT hB hle
  -- `τ` maps `I_T` into itself, and `τ^m - 1` maps `A` into `I_T`
  have hτI : ∀ a ∈ I_T, τ.toBialgHom a ∈ I_T := fun a ha =>
    mem_of_forall_killsIdeal I_T fun g hg => (hsT g).mpr hg a ha
  have hτmI : ∀ a : A, (⇑τ.toBialgHom)^[m] a - a ∈ I_T := fun a =>
    mem_of_forall_killsIdeal I_T fun g hg => by
      have h1 := congrArg (fun x : WithConv (A →ₐ[k] k) => x.ofConv a) (hτm g hg)
      simp only [pointsPullHom_iterate] at h1
      rw [map_sub, h1, sub_self]
  -- the translates of `c`
  let cs : ℕ → Cocharacter k (Spec[k] A) :=
    fun i => Nat.rec c (fun _ d => cocharTwist d τ.toBialgHom) i
  have hcs_succ : ∀ i, cs (i + 1) = cocharTwist (cs i) τ.toBialgHom := fun i => rfl
  have hcsPL : ∀ i, I_B = dynamicParabolicIdeal k A (cs i) ∧ I_T = dynamicLeviIdeal k A (cs i) := by
    intro i
    induction i with
    | zero => exact ⟨hPc, hLc⟩
    | succ i ih => rw [hcs_succ]; exact parabolic_levi_cocharTwist τ hsB hsT (cs i) ih.1 ih.2
  have hcsF : ∀ i, CocharFactorsThrough I_T (cs i) := fun i =>
    cocharFactorsThrough_of_dynamicLeviIdeal_le (cs i) hT (le_of_eq (hcsPL i).2.symm)
  have hcs_alg : ∀ i a, cocharAlg k (cs i) a = cocharAlg k c ((⇑τ.toBialgHom)^[i] a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih => intro a; rw [hcs_succ, cocharAlg_cocharTwist, ih, Function.iterate_succ_apply]
  have hcs_m : cs m = c := by
    have halg : cocharAlg k (cs m) = cocharAlg k c := AlgHom.ext fun a => by
      rw [hcs_alg]
      have h1 := hcsF 0 _ (hτmI a)
      rwa [map_sub, sub_eq_zero] at h1
    apply Cocharacter.ext k
    rw [← mapMulEquiv_cocharAlg k (cs m), ← mapMulEquiv_cocharAlg k c, halg]
  obtain ⟨f, hf⟩ := exists_cocharLatticeOf_cocharTwist I_T τ.toBialgHom hτI
  -- the sum of the translates
  obtain ⟨c', hc', hy⟩ := exists_cocharLatticeOf_eq I_T hT.isTorus
    (∑ i ∈ Finset.range m, cocharLatticeOf I_T (cs i) (hcsF i))
  have hy' : ∀ χ, cocharLatticeOf I_T c' hc' χ =
      ∑ i ∈ Finset.range m, cocharLatticeOf I_T (cs i) (hcsF i) χ := fun χ => by
    rw [hy]; exact map_sum (AddMonoidHom.eval χ : CocharLattice k I_T →+ ℤ) _ _
  have hsign : ∀ α ∈ rootSet I_T hT.isTorus,
      (0 ≤ cocharLatticeOf I_T c' hc' α ↔ 0 ≤ cocharLatticeOf I_T c (hcsF 0) α) ∧
      (cocharLatticeOf I_T c' hc' α = 0 ↔ cocharLatticeOf I_T c (hcsF 0) α = 0) ∧
      (0 ≤ -cocharLatticeOf I_T c' hc' α ↔ 0 ≤ -cocharLatticeOf I_T c (hcsF 0) α) := by
    intro α hα
    rw [hy']
    refine int_sum_sign hm _ _ (fun i => ?_) (fun i => ?_)
    · exact (dynamicParabolicIdeal_eq_dynamicParabolicIdeal_iff I_T hT.isTorus (cs i) c (hcsF i)
        (hcsF 0)).mp ((hcsPL i).1.symm.trans hPc) α hα
    · exact (dynamicLeviIdeal_eq_dynamicLeviIdeal_iff I_T hT.isTorus (cs i) c (hcsF i)
        (hcsF 0)).mp ((hcsPL i).2.symm.trans hLc) α hα
  -- `c'` is fixed by `τ`
  have hc'τ : CocharFactorsThrough I_T (cocharTwist c' τ.toBialgHom) := fun a ha => by
    rw [cocharAlg_cocharTwist]; exact hc' _ (hτI a ha)
  have hfix : cocharTwist c' τ.toBialgHom = c' := by
    refine cocharLatticeOf_injective I_T hT.isTorus hc'τ hc' ?_
    apply AddMonoidHom.ext; intro χ
    rw [hf c' hc' hc'τ χ, hy', hy']
    have h1 : ∀ i, cocharLatticeOf I_T (cs i) (hcsF i) (f χ) =
        cocharLatticeOf I_T (cs (i + 1)) (hcsF (i + 1)) χ := fun i =>
      (hf (cs i) (hcsF i) (hcsF (i + 1)) χ).symm
    simp only [h1]
    have h2 := Finset.sum_range_succ' (fun i => cocharLatticeOf I_T (cs i) (hcsF i) χ) m
    have h3 := Finset.sum_range_succ (fun i => cocharLatticeOf I_T (cs i) (hcsF i) χ) m
    have h4 : cocharLatticeOf I_T (cs m) (hcsF m) χ = cocharLatticeOf I_T (cs 0) (hcsF 0) χ :=
      congrArg (fun y : CocharLattice k I_T => y χ)
        (cocharLatticeOf_congr I_T hcs_m (hcsF m) (hcsF 0))
    linarith
  refine ⟨c', ?_, ?_, ?_, ?_⟩
  · apply AlgHom.ext; intro a
    have h1 := cocharAlg_cocharTwist c' τ.toBialgHom a
    rw [hfix] at h1
    exact h1.symm
  · rw [hPc]
    exact (dynamicParabolicIdeal_eq_dynamicParabolicIdeal_iff I_T hT.isTorus c c' (hcsF 0)
      hc').mpr fun α hα => (hsign α hα).1.symm
  · rw [hLc]
    exact (dynamicLeviIdeal_eq_dynamicLeviIdeal_iff I_T hT.isTorus c c' (hcsF 0)
      hc').mpr fun α hα => (hsign α hα).2.1.symm
  · have h1 : dynamicParabolicIdeal k A c'.neg = dynamicParabolicIdeal k A c.neg :=
      (dynamicParabolicIdeal_eq_dynamicParabolicIdeal_iff I_T hT.isTorus c'.neg c.neg
        (cocharFactorsThrough_neg I_T hc') (cocharFactorsThrough_neg I_T (hcsF 0))).mpr
        fun α hα => by
          rw [cocharLatticeOf_neg, cocharLatticeOf_neg]
          exact (hsign α hα).2.2
    rw [h1]; exact hBneg

end Averaging
/-! ### A stable Borel subgroup -/

section StableBorel

open NilpotentH1

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **A stable Borel subgroup** (Steinberg 1968, Theorem 7.2, for automorphisms of finite order).
Let `e` be a bialgebra automorphism of `A` with `(e^*)ⁿ = id` on `G(k)`, `n ≥ 1`. Assuming
`FixedRegularCocharProperty`, there is a Borel subgroup `B` of `G` with `e^*(B(k)) = B(k)`. -/
theorem exists_stable_borel (hF : FixedRegularCocharProperty k A)
    (e : A ≃ₐc[k] A) {n : ℕ} (hn : 0 < n)
    (hen : ∀ g : WithConv (A →ₐ[k] k), (pointsPullHom e.toBialgHom k)^[n] g = g) :
    ∃ I_B : Ideal A, IsBorelIdeal k A I_B ∧ ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B (pointsPullHom e.toBialgHom k g) ↔ KillsIdeal k A I_B g := by
  set s : WithConv (A →ₐ[k] k) →* WithConv (A →ₐ[k] k) := pointsPullHom e.toBialgHom k with hs
  set s' : WithConv (A →ₐ[k] k) →* WithConv (A →ₐ[k] k) := pointsPullHom e.symm.toBialgHom k
    with hs'
  have hs's : ∀ x, s' (s x) = x := fun x => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change x.ofConv (e (e.symm a)) = x.ofConv a
    rw [e.apply_symm_apply]
  obtain ⟨I_T, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨I_B, hB, hle⟩ := exists_borelIdeal_le_of_solvable (k := k) I_T
    (torus_solvable I_T hT.isTorus)
  obtain ⟨hB_hopf, hB_dom, _⟩ := id hB
  have hT₁ := hT.comap_bialgEquiv e
  have hB₁ := hB.comap_bialgEquiv e
  have _ := hT₁.isHopfIdeal
  have _ := hT₁.isDomain
  obtain ⟨hB₁_hopf, hB₁_dom, _⟩ := id hB₁
  obtain ⟨g, hg⟩ := maximalTori_conjugate I_T hT (Ideal.comap (e : A →+* A) I_T)
    hT₁
  have hB₂ := isBorelIdeal_conj hB₁ g
  obtain ⟨hB₂_hopf, hB₂_dom, _⟩ := id hB₂
  have hle₂ : Ideal.comap (conjAlgEquiv g).toRingHom (Ideal.comap (e : A →+* A) I_B) ≤ I_T := by
    rw [← hg]; exact Ideal.comap_mono (Ideal.comap_mono hle)
  obtain ⟨ν, hν, hνB⟩ := exists_normaliserPoints_conj_borel hT hB₂ hB hle₂ hle
  obtain ⟨_, _, _, hk₁, _, _⟩ := conj_hopfIdeal_properties ν
    (Ideal.comap (conjAlgEquiv g).toRingHom (Ideal.comap (e : A →+* A) I_B))
  obtain ⟨_, _, _, hk₂, _, _⟩ := conj_hopfIdeal_properties g (Ideal.comap (e : A →+* A) I_B)
  obtain ⟨_, _, _, hk₃, _, _⟩ := conj_hopfIdeal_properties g (Ideal.comap (e : A →+* A) I_T)
  have kB : ∀ x, KillsIdeal k A I_B x ↔ KillsIdeal k A I_B (s' (g⁻¹ * (ν⁻¹ * x * ν) * g)) := by
    intro x
    conv_lhs => rw [← hνB]
    rw [hk₁, hk₂, killsIdeal_comap_bialgEquiv_iff]
  have kT : ∀ x, KillsIdeal k A I_T x ↔ KillsIdeal k A I_T (s' (g⁻¹ * (ν⁻¹ * x * ν) * g)) := by
    intro x
    have h1 : KillsIdeal k A I_T x ↔ KillsIdeal k A I_T (ν⁻¹ * x * ν) := by
      rw [mem_normaliserPoints_iff] at hν
      refine ⟨fun hx => (hν x hx).2, fun hx => ?_⟩
      have h2 := (hν _ hx).1
      have e1 : ν * (ν⁻¹ * x * ν) * ν⁻¹ = x := by group
      rwa [e1] at h2
    rw [h1]
    conv_lhs => rw [← hg]
    rw [hk₃, killsIdeal_comap_bialgEquiv_iff]
  -- the automorphism `τ^* : x ↦ y s(x) y⁻¹`, `y = ν g`, stabilises `B` and `T`
  set τ : A ≃ₐc[k] A := (conjBialgEquiv (ν * g)).trans e with hτ
  have ht : ∀ x, pointsPullHom τ.toBialgHom k x = ν * g * s x * (ν * g)⁻¹ :=
    fun x => pointsPullHom_conjBialgEquiv_trans (ν * g) e x
  have hcancel : ∀ x, s' (g⁻¹ * (ν⁻¹ * (ν * g * s x * (ν * g)⁻¹) * ν) * g) = x := by
    intro x
    have e1 : g⁻¹ * (ν⁻¹ * (ν * g * s x * (ν * g)⁻¹) * ν) * g = s x := by group
    rw [e1, hs's]
  have htB : ∀ x, KillsIdeal k A I_B (pointsPullHom τ.toBialgHom k x) ↔ KillsIdeal k A I_B x := by
    intro x; rw [ht, kB, hcancel]
  have htT : ∀ x, KillsIdeal k A I_T (pointsPullHom τ.toBialgHom k x) ↔ KillsIdeal k A I_T x := by
    intro x; rw [ht, kT, hcancel]
  have hiter : ∀ x, (pointsPullHom τ.toBialgHom k)^[n] x =
      twistedNorm s (ν * g) n * x * (twistedNorm s (ν * g) n)⁻¹ := by
    intro x
    rw [iterate_twist_twistedNorm s (ν * g) _ ht, hen]
  have hy'T : KillsIdeal k A I_T (twistedNorm s (ν * g) n) :=
    killsIdeal_maxTorus_of_normalises hF hT hB hle _
      (fun x => by rw [← hiter]; exact iterate_iff _ (KillsIdeal k A I_B) htB n x)
      (fun x => by rw [← hiter]; exact iterate_iff _ (KillsIdeal k A I_T) htT n x)
  obtain ⟨c, hc, hBc, hTc, -⟩ := hF I_T I_B hT hB hle τ n hn htB htT (fun x hx => by
    rw [hiter, mul_comm_of_killsIdeal_isTorus I_T hT.isTorus hy'T hx]; group)
  have hy'L : twistedNorm s (ν * g) n ∈ leviSubgroup k k c :=
    (killsIdeal_levi_iff (R := k) (A := A) (c := c) k _).mp (hTc ▸ hy'T)
  obtain ⟨h, hh⟩ := exists_conj_borel_stable_of_twist c (hBc ▸ hB) τ.toBialgHom hc hn.ne'
    hy'L hiter (ν * g)⁻¹
  obtain ⟨_, _, _, hk₄, _, _⟩ := conj_hopfIdeal_properties h I_B
  refine ⟨_, isBorelIdeal_conj hB h, fun x => ?_⟩
  rw [hk₄, hk₄, hBc]
  have h1 := hh x
  have e1 : (ν * g)⁻¹ * pointsPullHom τ.toBialgHom k x * (ν * g)⁻¹⁻¹ = s x := by
    rw [ht]; group
  rwa [e1] at h1

end StableBorel

/-! ### Borel subgroups are self-normalising -/

section SelfNormalizing

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- Every Borel subgroup contains a maximal torus of `G`. -/
lemma exists_isMaxTorusIdeal_borel_le {I_B : Ideal A} (hB : IsBorelIdeal k A I_B) :
    ∃ I_T : Ideal A, IsMaxTorusIdeal k A I_T ∧ I_B ≤ I_T := by
  obtain ⟨I₁, hI₁⟩ := exists_isMaxTorusIdeal (k := k) A
  have _ := hI₁.isHopfIdeal
  have _ := hI₁.isDomain
  obtain ⟨I_B₁, hB₁, hle₁⟩ := exists_borelIdeal_le_of_solvable (k := k) I₁
    (torus_solvable I₁ hI₁.isTorus)
  obtain ⟨g, rfl⟩ := borelIdeals_conjugate hB₁ hB
  exact ⟨_, hI₁.conj g, Ideal.comap_mono hle₁⟩

/-- **Borel subgroups are self-normalising on `k`-points**: `N_G(B)(k) = B(k)`, assuming
`FixedRegularCocharProperty` (which holds for `G` connected reductive). -/
theorem killsIdeal_borel_of_normalises (hF : FixedRegularCocharProperty k A)
    {I_B : Ideal A} (hB : IsBorelIdeal k A I_B) (g : WithConv (A →ₐ[k] k))
    (hg : ∀ x, KillsIdeal k A I_B (g * x * g⁻¹) ↔ KillsIdeal k A I_B x) :
    KillsIdeal k A I_B g := by
  obtain ⟨hB_hopf, hB_dom, _, _⟩ := id hB
  have hmemB : ∀ x, KillsIdeal k A I_B x ↔ x ∈ killSubgroup (k := k) I_B :=
    fun x => (mem_killSubgroup_iff I_B x).symm
  obtain ⟨I_T, hT, hle⟩ := exists_isMaxTorusIdeal_borel_le hB
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have hT' := hT.conj g
  have _ := hT'.isHopfIdeal
  have _ := hT'.isDomain
  obtain ⟨_, _, _, hk, _, _⟩ := conj_hopfIdeal_properties g I_T
  have hle' : I_B ≤ Ideal.comap (conjAlgEquiv g).toRingHom I_T :=
    le_of_forall_killsIdeal (k := k) _ _ fun x hx => by
      have h1 : KillsIdeal k A I_B (g⁻¹ * x * g) := fun a ha => (hk x).mp hx a (hle ha)
      have h2 := (hg _).mpr h1
      have e1 : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
      rwa [e1] at h2
  obtain ⟨b, hbB, -, hb⟩ := exists_unipotent_conj_maxTorus_in_borel hB hT hT' hle hle'
  have hbB' := hbB
  rw [hmemB] at hbB'
  have hyT : ∀ x, KillsIdeal k A I_T ((b * g)⁻¹ * x * (b * g)⁻¹⁻¹) ↔ KillsIdeal k A I_T x := by
    intro x
    rw [hb x, hk]
    have e1 : (b * g)⁻¹ * x * (b * g)⁻¹⁻¹ = g⁻¹ * (b⁻¹ * x * b) * g := by group
    rw [e1]
  have hyB : ∀ x, KillsIdeal k A I_B ((b * g)⁻¹ * x * (b * g)⁻¹⁻¹) ↔ KillsIdeal k A I_B x := by
    intro x
    have e1 : g * ((b * g)⁻¹ * x * (b * g)⁻¹⁻¹) * g⁻¹ = b⁻¹ * x * b := by group
    rw [← hg, e1, hmemB, hmemB]
    constructor
    · intro h
      have h2 := mul_mem (mul_mem hbB' h) (inv_mem hbB')
      have e2 : b * (b⁻¹ * x * b) * b⁻¹ = x := by group
      rwa [e2] at h2
    · exact fun h => mul_mem (mul_mem (inv_mem hbB') h) hbB'
  have hy := killsIdeal_maxTorus_of_normalises hF hT hB hle _ hyB hyT
  have hy' : (b * g)⁻¹ ∈ killSubgroup (k := k) I_B := (hmemB _).mp fun a ha => hy a (hle ha)
  rw [hmemB]
  have h3 := mul_mem (inv_mem hbB') (inv_mem hy')
  have e3 : b⁻¹ * ((b * g)⁻¹)⁻¹ = g := by group
  rwa [e3] at h3

end SelfNormalizing

/-! ### Reductivity of `(G^σ)°` -/

section Main

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **The identity component of the fixed-point subgroup of a semisimple automorphism is
reductive** (Steinberg 1968, §9; cf. Richardson 1988), given the properties
`FixedRegularCocharProperty` and `FixedRadicalInStableBorels`. Let `G = Spec A` be connected
reductive over `k = k̄` and `σ` a bialgebra endomorphism of `A` with `σⁿ = id`, where `n ≥ 1` and
`(n : k) ≠ 0`. Then `H = (G^σ)° = Spec (A ⧸ fixedIdentityIdeal σ)` is connected and reductive. -/
theorem isReductive_fixedPoints_identityComponent
    (hred : IsReductive k (Spec[k] A))
    (σ : A →ₐc[k] A) {n : ℕ} (hn : 0 < n) (hnk : (n : k) ≠ 0) (hσ : ∀ a, σ^[n] a = a)
    (hF : FixedRegularCocharProperty k A) (hR : FixedRadicalInStableBorels k σ) :
    IsDomain (A ⧸ fixedIdentityIdeal σ) ∧
      IsReductive k (Spec[k] (A ⧸ fixedIdentityIdeal σ)) := by
  refine ⟨inferInstance, ?_⟩
  obtain ⟨e, rfl⟩ := exists_bialgEquiv_of_iterate σ hn hσ
  have hen : ∀ g : WithConv (A →ₐ[k] k), (pointsPullHom e.toBialgHom k)^[n] g = g := fun g => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [pointsPullHom_iterate, hσ]
  obtain ⟨I_B, hB, hsB⟩ := exists_stable_borel hF e hn hen
  obtain ⟨I_T, hT, hle, hsT⟩ := exists_stable_maxTorus_in_stable_borel hred e hn hnk hen hB hsB
  obtain ⟨c, hc, rfl, rfl, hBneg⟩ := hF I_T I_B hT hB hle e n hn hsB hsT (fun t _ => hen t)
  have _ := hT.isHopfIdeal
  have hsBneg : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A (dynamicParabolicIdeal k A c.neg) (pointsPullHom e.toBialgHom k g) ↔
        KillsIdeal k A (dynamicParabolicIdeal k A c.neg) g :=
    iff_of_forward_of_iterate _ _ (fun x hx => by
      rw [killsIdeal_parabolic_iff] at hx ⊢
      exact pointsPullHom_mem_parSubgroup e.toBialgHom c.neg
        (cocharAlg_neg_comp e.toBialgHom c hc) k hx) hn hen
  refine isReductive_fixedIdentity_of_opposite e.toBialgHom c hT.isTorus fun u hu => ?_
  exact ⟨(killsIdeal_parabolic_iff (R := k) (A := A) (c := c) k u).mp (hR _ hB hsB u hu),
    (killsIdeal_parabolic_iff (R := k) (A := A) (c := c.neg) k u).mp (hR _ hBneg hsBneg u hu)⟩

end Main
/-! ### Centralisers of semisimple elements of finite order -/

section InnerAutomorphism

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

lemma conjBialgEquiv_iterate (x : WithConv (A →ₐ[k] k)) (j : ℕ) (a : A) :
    (⇑(conjBialgEquiv x).toBialgHom)^[j] a = conjAlgEquiv (x ^ j) a := by
  induction j with
  | zero => rw [pow_zero, conjAlgEquiv_one]; rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, conjAlgEquiv_mul]; rfl

/-- The fixed points of conjugation by `x` are the `k`-points of the centraliser `C_G(x)`. -/
lemma killsIdeal_fixedPointsIdeal_conj_iff (x g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (fixedPointsIdeal (conjBialgEquiv x).toBialgHom) g ↔
      x * g * x⁻¹ = g := by
  rw [killsIdeal_fixedPointsIdeal_iff, pointsPullHom_conjBialgEquiv]

/-- **`C_G(x)°` is reductive** for `x ∈ G(k)` of finite order `n` prime to the characteristic,
`G` connected reductive (Steinberg 1968, 9.4 for inner automorphisms), given the same two
properties. Here `C_G(x)° = Spec (A ⧸ fixedIdentityIdeal σ)` with `σ` conjugation by `x`. -/
theorem isReductive_centraliser_identityComponent_of_pow_eq_one
    (hred : IsReductive k (Spec[k] A))
    (x : WithConv (A →ₐ[k] k)) {n : ℕ} (hn : 0 < n) (hnk : (n : k) ≠ 0) (hx : x ^ n = 1)
    (hF : FixedRegularCocharProperty k A)
    (hR : FixedRadicalInStableBorels k (conjBialgEquiv x).toBialgHom) :
    IsDomain (A ⧸ fixedIdentityIdeal (conjBialgEquiv x).toBialgHom) ∧
      IsReductive k (Spec[k] (A ⧸ fixedIdentityIdeal
        (conjBialgEquiv x).toBialgHom)) :=
  isReductive_fixedPoints_identityComponent hred _ hn hnk
    (fun a => by rw [conjBialgEquiv_iterate, hx, conjAlgEquiv_one]) hF hR

end InnerAutomorphism

end GroupScheme
end AlgebraicGeometry
