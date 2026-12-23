/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.FixedPoints.SteinbergTorsion
import AlgGroups.Structure.Levi.LeviNormaliser

/-!
# Centralisers of elementary abelian `p`-subgroups for very good primes

Throughout, `k` is an algebraically closed field, `H = Spec A` is a connected reductive group over
`k` (`hred : IsReductive k H`), `T = Spec (A ⧸ I)` is a maximal torus (`hT : IsMaxTorusIdeal k A I`)
with character lattice `X = CharLattice k I`, root system `Φ = rootSet I hT.isTorus`, and `p` is a
prime, very good for `(H, T)` (`IsVeryGoodCharGroup I hred hT p`) and invertible in `k`.
This file proves the following three statements, which complete the library's treatment of the
lemma on elementary abelian `p`-subgroups of `T` for very good `p`.

* **(b)** `p` does not divide the order of the fundamental group of `[H, H]`
  (`not_dvd_fundamentalGroup_derived_of_isVeryGood`), nor that of `H` itself
  (`not_dvd_fundamentalGroup_of_isVeryGood`); the centre half is
  `not_dvd_centreDerived_of_isVeryGood`.
* **(d)** For a finite abelian `p`-subgroup `E ≤ T(k)`, the set `Φ_E = {α ∈ Φ : α(E) = 1}`
  satisfies `Φ_E = Φ ∩ ℚΦ_E` (`rootsTrivialOnClosed_of_isVeryGood`), and `C_H(E)` is a Levi
  subgroup of `H` containing `T` (`centraliser_isLevi_and_normaliser_le_of_isVeryGood`), proper
  exactly when `E` is not central.
* **(e)** `N_{H(k)}(E) ≤ N_{H(k)}(C_H(E))` (`mem_leviNormaliser_centraliserIdentityIdeal_of_mem_normaliser`),
  so every proper `p`-local subgroup `N_H(E)` of this kind lies in the normaliser of a proper Levi
  subgroup.

## Main definitions

* `rootsTrivialOn I hT E hET`: `Φ_E`, the roots of `(H, T)` trivial on `E ≤ T(k)`.
* `RootsTrivialOnClosed I hT E hET`: `Φ_E = Φ ∩ ℚΦ_E`, i.e. `n α ∈ ℤΦ_E` with `n > 0` and
  `α ∈ Φ` forces `α ∈ Φ_E`.
* `RootDatumFundamentalGroup P`: `Ω / X`, the cokernel of `X → Ω = Hom(ℤΦ^∨, ℤ)` for a root datum `P`.

## Main results

* `finite_fundamentalGroup_and_card_dvd_det`: `Ω / X` is finite and its order divides the Cartan
  determinant `|det C_b|` of any base `b` (since `ℤΦ ≤ X ≤ Ω`, `|Ω / ℤΦ| = |det C|`).
* `exists_base_derived_det_eq`: a base `b` of `(H, T)` is transported to a base `b'` of
  `([H, H], T')` with the same Cartan determinant.
* `not_dvd_fundamentalGroup_of_isVeryGood`, `not_dvd_fundamentalGroup_derived_of_isVeryGood`:
  for very good `p`, `p ∤ |Ω / X(T)|`, and `p ∤ |Ω' / X(T')|` for `T'` a maximal torus of `[H, H]`
  contained in `T`.
* `comap_conjAlgEquiv_centraliserIdentityIdeal`: `g C_G(S)° g⁻¹ = C_G(g S g⁻¹)°`, as ideals.
* `mem_leviNormaliser_centraliserIdentityIdeal_of_mem_normaliser`: `N_{G(k)}(E) ≤ N_G(C_G(E)°)`
  for any subgroup `E ≤ G(k)`.
* `centraliserIdentityIdeal_eq_bot_iff`: for connected `G`, `C_G(S)° = G` iff `S` is central.
* `centraliserIdentityIdeal_eq_dynamicLeviIdeal`: if the cocharacter `c` through `T` vanishes on
  exactly the weights of `T` on `Lie G` that are trivial on `E`, then `C_G(E)° = L_G(c)`.
* `exists_cochar_pairing_eq_zero_iff_mem_perp`: such a cocharacter exists when `Φ_E = Φ ∩ ℚΦ_E`.
* `isLeviIdeal_centraliserIdentityIdeal`: general form of (d): for `E ≤ T(k)` finite of order prime
  to `char k` with `Φ_E = Φ ∩ ℚΦ_E`, `C_G(E)°` is a Levi subgroup containing `T`.
* `rootsTrivialOnClosed_of_isVeryGood`: for very good `p` and a finite abelian `p`-subgroup
  `E ≤ T(k)`, `Φ_E = Φ ∩ ℚΦ_E` (Herpel's lemma applied to the closed subsystem `Φ_E`, together with
  the exponent of `E`).
* `centraliser_isLevi_and_normaliser_le_of_isVeryGood`: the combined statement (d) + (e).

## Proof outline

For `E ≤ T(k)` the Lie algebra of `C_G(E)°` is the sum of the weight spaces of `T` on `Lie G` for the
characters trivial on `E` (the weight analysis of `AlgGroups.Structure.FixedPoints.SteinbergTorsion`). If `c` is a
cocharacter with `⟨α, c⟩ = 0` exactly on `Φ_E`, then `Lie L_G(c)` is the same sum. Hence
`L_G(c) ≤ C_G(E)°` follows from `dynamicLeviIdeal_le_of_pointDerivationKill_le`, while
`C_G(E)° ≤ L_G(c)` follows from the maximality of `C_G(E)°` and `diagConjCoeff_kerCharHom_mem` (the
kernel of a set of characters is central in any connected subgroup whose weights lie in it).
No root subgroups are used. The cocharacter `c` is a generic element of the annihilator of `Φ_E` in
`Y(T)`, found with `Φ_E = Φ ∩ ℚΦ_E`. The fundamental group statement for `[H, H]` uses the
transport of a base along the pairing-preserving bijection `Φ(H, T) ≃ Φ([H, H], T')` of
`AlgGroups.Structure.Radical.CentreDerived`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj commutatorElement

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Lattice

/-- In a finitely generated abelian group `X`, if no positive multiple of `β` lies in the subgroup
`N`, then some additive map `X → ℤ` vanishes on `N` and not at `β`. -/
lemma exists_addMonoidHom_vanishing_ne_zero {X : Type*} [AddCommGroup X] [Module.Finite ℤ X]
    (N : AddSubgroup X) (β : X) (h : ∀ m : ℕ, 0 < m → m • β ∉ N) :
    ∃ y : X →+ ℤ, (∀ x ∈ N, y x = 0) ∧ y β ≠ 0 := by
  let N' : Submodule ℤ X := N.toIntSubmodule
  let Q := X ⧸ N'
  let T : Submodule ℤ Q := Submodule.torsion ℤ Q
  let M := Q ⧸ T
  have : Module.Finite ℤ M := inferInstance
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let bM := Module.Free.chooseBasis ℤ M
  let m : M := Submodule.Quotient.mk (Submodule.Quotient.mk β : Q)
  have hm : m ≠ 0 := by
    intro h0
    have h1 : (Submodule.Quotient.mk β : Q) ∈ T := (Submodule.Quotient.mk_eq_zero T).mp h0
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp h1
    have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
    have h2 : (a : ℤ) • β ∈ N' := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]; exact ha
    generalize (a : ℤ) = z at ha0 h2
    apply h z.natAbs (Int.natAbs_pos.mpr ha0)
    have h3 : (z.natAbs : ℤ) • β ∈ N' := by
      rcases Int.natAbs_eq z with h4 | h4
      · rw [← h4]; exact h2
      · have h5 : (z.natAbs : ℤ) = -z := by omega
        rw [h5, neg_smul]
        exact N'.neg_mem h2
    rw [natCast_zsmul] at h3
    exact h3
  have hrepr : bM.repr m ≠ 0 := fun h0 => hm (by simpa using h0)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
  refine ⟨(bM.coord i).toAddMonoidHom.comp ((T.mkQ.comp N'.mkQ).toAddMonoidHom), ?_, ?_⟩
  · intro x hx
    change bM.coord i (T.mkQ (N'.mkQ x)) = 0
    have : N'.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N').mpr hx
    rw [this]; simp
  · change bM.coord i m ≠ 0
    simpa [Module.Basis.coord_apply] using hi

end Lattice


section Conjugation

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

lemma centraliserIdentityIdeal_conj_le (g : WithConv (A →ₐ[k] k)) (S : Set (WithConv (A →ₐ[k] k))) :
    centraliserIdentityIdeal k A ((fun s => g * s * g⁻¹) '' S) ≤
      Ideal.comap (conjAlgEquiv g).toRingHom (centraliserIdentityIdeal k A S) := by
  obtain ⟨hhopf, hdom, -, hk, -, -⟩ := conj_hopfIdeal_properties g (centraliserIdentityIdeal k A S)
  have := hhopf
  have := hdom
  have : (Ideal.comap (conjAlgEquiv g).toRingHom (centraliserIdentityIdeal k A S)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  refine centraliserIdentityIdeal_le (k := k) (A := A) _ _ fun x hx => ?_
  have h1 := mem_centraliser_of_killsIdeal_centraliserIdentityIdeal ((hk x).mp hx)
  rw [Subgroup.mem_centralizer_iff] at h1 ⊢
  rintro _ ⟨s, hs, rfl⟩
  have h2 := h1 s hs
  calc g * s * g⁻¹ * x = g * (s * (g⁻¹ * x * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * x * g) * s) * g⁻¹ := by rw [h2]
    _ = x * (g * s * g⁻¹) := by group

/-- **Conjugation of the identity component of a centraliser.** For `g ∈ G(k)` and `S ⊆ G(k)`,
`g C_G(S)° g⁻¹ = C_G(g S g⁻¹)°`, as ideals:
`comap (conjAlgEquiv g) (centraliserIdentityIdeal S) = centraliserIdentityIdeal (g S g⁻¹)`. -/
theorem comap_conjAlgEquiv_centraliserIdentityIdeal (g : WithConv (A →ₐ[k] k))
    (S : Set (WithConv (A →ₐ[k] k))) :
    Ideal.comap (conjAlgEquiv g).toRingHom (centraliserIdentityIdeal k A S) =
      centraliserIdentityIdeal k A ((fun s => g * s * g⁻¹) '' S) := by
  refine le_antisymm ?_ (centraliserIdentityIdeal_conj_le g S)
  have h := centraliserIdentityIdeal_conj_le g⁻¹ ((fun s => g * s * g⁻¹) '' S)
  have hS : ((fun s => g⁻¹ * s * g⁻¹⁻¹) '' ((fun s => g * s * g⁻¹) '' S)) = S := by
    rw [Set.image_image]
    ext s
    simp only [Set.mem_image, inv_inv]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa [mul_assoc] using ht
    · intro hs
      exact ⟨s, hs, by group⟩
  rw [hS] at h
  have h2 := Ideal.comap_mono (f := (conjAlgEquiv g).toRingHom) h
  rw [comap_conjAlgEquiv_comap_conjAlgEquiv (k := k), mul_inv_cancel] at h2
  have h3 : Ideal.comap (conjAlgEquiv (1 : WithConv (A →ₐ[k] k))).toRingHom
      (centraliserIdentityIdeal k A ((fun s => g * s * g⁻¹) '' S)) =
      centraliserIdentityIdeal k A ((fun s => g * s * g⁻¹) '' S) := by
    ext x
    rw [Ideal.mem_comap]
    exact Iff.of_eq (by rw [show (conjAlgEquiv (1 : WithConv (A →ₐ[k] k))).toRingHom x = x from
      conjAlgEquiv_one x])
  rw [h3] at h2
  exact h2

/-- **`N_G(E) ≤ N_G(C_G(E)°)`**: an element of `G(k)` normalising a subgroup `E ≤ G(k)` normalises
`C_G(E)°`. -/
theorem mem_leviNormaliser_centraliserIdentityIdeal_of_mem_normaliser
    (E : Subgroup (WithConv (A →ₐ[k] k))) {g : WithConv (A →ₐ[k] k)}
    (hg : g ∈ Subgroup.normalizer (E : Set (WithConv (A →ₐ[k] k)))) :
    g ∈ leviNormaliser k (centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) := by
  change Ideal.comap (conjAlgEquiv g).toRingHom _ = _
  rw [comap_conjAlgEquiv_centraliserIdentityIdeal]
  congr 1
  ext t
  simp only [Set.mem_image, SetLike.mem_coe]
  have hg' := (Subgroup.mem_normalizer_iff.mp hg)
  have hgi := (Subgroup.mem_normalizer_iff.mp (inv_mem hg))
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (hg' s).mp hs
  · intro ht
    refine ⟨g⁻¹ * t * g, ?_, by group⟩
    have := (hgi t).mp ht
    simpa using this

end Conjugation


section RootDatumFundamentalGroup

variable {Ix X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite Ix]
variable {P : RootDatum Ix X Y} [P.IsReduced]

/-- The fundamental group `Ω / X` of a root datum: the cokernel of the canonical map
`X → Ω = Hom(ℤΦ^∨, ℤ)`. -/
abbrev RootDatumFundamentalGroup (P : RootDatum Ix X Y) : Type _ :=
  WeightLattice P ⧸ LinearMap.range (toWeightLattice P)

theorem finite_fundamentalGroup_and_card_dvd_det [DecidableEq Ix] (b : P.Base) :
    Finite (RootDatumFundamentalGroup P) ∧ Nat.card (RootDatumFundamentalGroup P) ∣ b.cartanMatrix.det.natAbs := by
  have : Finite (WeightLattice P ⧸ rootSubmoduleInWeight P) := finite_weightQuot b
  have hle : (rootSubmoduleInWeight P).toAddSubgroup ≤ (LinearMap.range (toWeightLattice P)).toAddSubgroup := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hw
    exact ⟨x, rfl⟩
  have hdvd := AddSubgroup.index_dvd_of_le hle
  have hidx : ∀ N : Submodule ℤ (WeightLattice P),
      N.toAddSubgroup.index = Nat.card (WeightLattice P ⧸ N) := fun N => by
    rw [AddSubgroup.index]
    exact Nat.card_congr (Equiv.refl _)
  rw [hidx, hidx, natCard_weightQuot_eq_natAbs_det b] at hdvd
  refine ⟨?_, hdvd⟩
  refine Nat.finite_of_card_ne_zero ?_
  intro h0
  rw [h0, zero_dvd_iff] at hdvd
  exact Int.natAbs_ne_zero.mpr (isFiniteCartan_cartanMatrix_of_rootDatum P b).det_ne_zero hdvd

end RootDatumFundamentalGroup


section CentralizerLevi

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- The weights of `T` on `Lie C_G(E)°` lie in `K_E`: the components of `D ∈ Lie C_G(E)°` for the
characters `χ` not trivial on `E` vanish. -/
lemma torusWeightProj_eq_zero_of_mem_pointDerivationKill_centraliserIdentityIdeal
    (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEk : (Nat.card E : k) ≠ 0)
    {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k)
      (centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))))
    {χ : CharLattice k I} (hχ : χ ∉ torusSubgroupPerp I hT E hET) :
    torusWeightProj I hT χ D = 0 := by
  have hLie_eq : pointDerivationKill (k := k)
      (centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) =
      pointDerivationKill (k := k) (diagCentraliserIdeal k A
        (kerCharHom I hT (QuotientAddGroup.mk' (torusSubgroupPerp I hT E hET)))) :=
    pointDerivationKill_centraliserIdentityIdeal_eq I hT E hET hEk
  set π : CharLattice k I →+ (CharLattice k I ⧸ torusSubgroupPerp I hT E hET) :=
    QuotientAddGroup.mk' (torusSubgroupPerp I hT E hET) with hπ
  have hD' : D ∈ pointDerivationKill (k := k) (diagCentraliserIdeal k A (kerCharHom I hT π)) :=
    hLie_eq ▸ hD
  have hψ : π χ ≠ 0 := fun h0 => hχ ((QuotientAddGroup.eq_zero_iff χ).mp h0)
  have hproj0 : pdDiagWeightProj (M := CharLattice k I ⧸ torusSubgroupPerp I hT E hET)
      (kerCharHom I hT π) (π χ) D = 0 := by
    ext a
    exact hD' _ (Ideal.subset_span ⟨a, π χ, hψ, rfl⟩)
  have hcomp := pdDiagWeightProj_mapDomain_comp (M := CharLattice k I)
    (N := CharLattice k I ⧸ torusSubgroupPerp I hT E hET) (torusChar I hT) π
    (kerCharHom I hT π) (kerCharHom_apply I hT π) χ (π χ) D
  simp only [↓reduceIte, hproj0, map_zero] at hcomp
  exact hcomp.symm

/-- The `k`-points of a Levi subgroup `L_G(c) ⊇ T` all of whose roots (and the weights of `T` on
`Lie L`) are trivial on `E ≤ T(k)` centralise `E`. -/
lemma mem_centraliser_of_killsIdeal_dynamicLeviIdeal
    (hT : IsMaxTorusIdeal k A I)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEk : (Nat.card E : k) ≠ 0)
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (hroot : ∀ α, pdWeightSpace I hT.isTorus α ≠ ⊥ → cocharLatticeOf I c hc α = 0 →
      α ∈ torusSubgroupPerp I hT.isTorus E hET)
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A (dynamicLeviIdeal k A c) g) :
    g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))) := by
  set K := torusSubgroupPerp I hT.isTorus E hET with hK
  set π : CharLattice k I →+ (CharLattice k I ⧸ K) := QuotientAddGroup.mk' K with hπ
  have hJI : dynamicLeviIdeal k A c ≤ I :=
    dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hc
  have : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  have hLie : ∀ D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c),
      ∀ χ : CharLattice k I, π χ ≠ 0 → torusWeightProj I hT.isTorus χ D = 0 := by
    intro D hD χ hχ
    rw [pointDerivationKill_dynamicLeviIdeal_eq_iSup I hT.isTorus c hc,
      mem_iSup_pdWeightSpace_iff] at hD
    by_cases h0 : cocharLatticeOf I c hc χ = 0
    · have hχK : χ ∉ K := fun h => hχ ((QuotientAddGroup.eq_zero_iff χ).mpr h)
      by_cases hbot : pdWeightSpace I hT.isTorus χ = ⊥
      · have h1 := torusWeightProj_mem_pdWeightSpace I hT.isTorus χ D
        rw [hbot] at h1
        exact (Submodule.mem_bot k).mp h1
      · exact absurd (hroot χ hbot h0) hχK
    · exact hD χ h0
  have hmem : ∀ {ψ : CharLattice k I ⧸ K}, ψ ≠ 0 → ∀ a : A,
      diagConjCoeff (kerCharHom I hT.isTorus π) ψ a ∈ dynamicLeviIdeal k A c :=
    fun hψ a => diagConjCoeff_kerCharHom_mem I hT.isTorus π (dynamicLeviIdeal k A c) hJI hLie hψ a
  have hdiag : diagCentraliserIdeal k A (kerCharHom I hT.isTorus π) ≤ dynamicLeviIdeal k A c := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, m, hm, rfl⟩
    exact hmem hm a
  obtain ⟨_, _, hID_hopf, hID_red, ⟨eD, heD⟩, hID_pts⟩ :=
    diagIdeal_of_finite_torus_subgroup I hT.isTorus E hET hEk
  let I_D := RingHom.ker (kerCharHom I hT.isTorus π).toAlgHom.toRingHom
  have : I_D.IsHopfIdeal k := hID_hopf
  have : _root_.IsReduced (A ⧸ I_D) := hID_red
  have hcI : centraliserIdeal k A I_D = diagCentraliserIdeal k A (kerCharHom I hT.isTorus π) := by
    have h1 := centraliserIdeal_eq_diagCentraliserIdeal (k := k) (A := A) I_D eD
    have hcomp : eD.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom (R := k) I_D) =
        kerCharHom I hT.isTorus π := by
      apply BialgHom.coe_toAlgHom_injective; apply AlgHom.ext; intro a
      exact heD a
    rw [hcomp] at h1
    exact h1
  have hkill : KillsIdeal k A (centraliserIdeal k A I_D) g := fun x hx => hg x (hdiag (hcI ▸ hx))
  have hcomm := (killsIdeal_centraliserIdeal_kPoints_iff k A I_D g).mp hkill
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  exact (mul_inv_eq_iff_eq_mul.mp (hcomm h ((hID_pts h).mpr hh))).symm

/-- **`C_G(E)° = L_G(c)`** for a finite subgroup `E ≤ T(k)` of order prime to `char k` and a
cocharacter `c` through `T` whose vanishing on a root `α` is equivalent to `α` being trivial on `E`. -/
theorem centraliserIdentityIdeal_eq_dynamicLeviIdeal
    (hT : IsMaxTorusIdeal k A I)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEk : (Nat.card E : k) ≠ 0)
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (hroot : ∀ α, pdWeightSpace I hT.isTorus α ≠ ⊥ →
      (cocharLatticeOf I c hc α = 0 ↔ α ∈ torusSubgroupPerp I hT.isTorus E hET)) :
    centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) = dynamicLeviIdeal k A c := by
  have hC0I := centraliserIdentityIdeal_le_torus I hT.isTorus E hET
  have : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  have : (dynamicLeviIdeal k A c).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  apply le_antisymm
  · refine centraliserIdentityIdeal_le (k := k) (A := A) _ _ fun g hg => ?_
    exact mem_centraliser_of_killsIdeal_dynamicLeviIdeal I hT E hET hEk c hc
      (fun α h1 h2 => (hroot α h1).mp h2) hg
  · refine dynamicLeviIdeal_le_of_pointDerivationKill_le _ c (fun a ha => hc a (hC0I ha)) ?_
    intro D hD
    rw [pointDerivationKill_dynamicLeviIdeal_eq_iSup I hT.isTorus c hc, mem_iSup_pdWeightSpace_iff]
    intro α hα
    by_cases hαK : α ∈ torusSubgroupPerp I hT.isTorus E hET
    · by_cases hbot : pdWeightSpace I hT.isTorus α = ⊥
      · have h1 := torusWeightProj_mem_pdWeightSpace I hT.isTorus α D
        rw [hbot] at h1
        exact (Submodule.mem_bot k).mp h1
      · exact absurd ((hroot α hbot).mpr hαK) hα
    · exact torusWeightProj_eq_zero_of_mem_pointDerivationKill_centraliserIdentityIdeal I
        hT.isTorus E hET hEk hD hαK


/-! ### The roots trivial on `E`, rational closure, and the existence of `c` -/

/-- `Φ_E = {α ∈ Φ : α(E) = 1}`: the roots of `G` (with respect to `T`) that are trivial on the
subgroup `E ≤ T(k)`; these are the roots of `C_G(E)°`. -/
def rootsTrivialOn (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (E : Subgroup (WithConv (A →ₐ[k] k))) (hET : ∀ x ∈ E, KillsIdeal k A I x) :
    Set (CharLattice k I) :=
  {α | α ∈ rootSet I hT ∧ α ∈ torusSubgroupPerp I hT E hET}

/-- `Φ_E = Φ ∩ ℚΦ_E`: a root `α` of `G` with `n α ∈ ℤΦ_E` for some `n > 0` is trivial on `E`. -/
def RootsTrivialOnClosed (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (E : Subgroup (WithConv (A →ₐ[k] k))) (hET : ∀ x ∈ E, KillsIdeal k A I x) : Prop :=
  ∀ α ∈ rootSet I hT, (∃ n : ℕ, 0 < n ∧ n • α ∈ AddSubgroup.closure (rootsTrivialOn I hT E hET)) →
    α ∈ rootsTrivialOn I hT E hET

variable {I} in
lemma RootsTrivialOnClosed.mem_iff {hT : IsTorus k (Spec[k] (A ⧸ I))}
    {E : Subgroup (WithConv (A →ₐ[k] k))} {hET : ∀ x ∈ E, KillsIdeal k A I x}
    (h : RootsTrivialOnClosed I hT E hET) {α : CharLattice k I} (hα : α ∈ rootSet I hT) :
    α ∈ rootsTrivialOn I hT E hET ↔
      ∃ n : ℕ, 0 < n ∧ n • α ∈ AddSubgroup.closure (rootsTrivialOn I hT E hET) :=
  ⟨fun h1 => ⟨1, one_pos, by rw [one_smul]; exact AddSubgroup.subset_closure h1⟩, h α hα⟩

/-- **A cocharacter cutting out the roots trivial on `E`.** If `Φ_E = Φ ∩ ℚΦ_E`, some cocharacter
`c` through `T` has `⟨α, c⟩ = 0` exactly for the weights `α` of `T` on `Lie G` that are trivial
on `E`. -/
theorem exists_cochar_pairing_eq_zero_iff_mem_perp (hT : IsMaxTorusIdeal k A I)
    (E : Subgroup (WithConv (A →ₐ[k] k))) (hET : ∀ x ∈ E, KillsIdeal k A I x)
    (hcl : RootsTrivialOnClosed I hT.isTorus E hET) :
    ∃ (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c),
      ∀ α, pdWeightSpace I hT.isTorus α ≠ ⊥ →
        (cocharLatticeOf I c hc α = 0 ↔ α ∈ torusSubgroupPerp I hT.isTorus E hET) := by
  classical
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  let K := torusSubgroupPerp I hT.isTorus E hET
  let Φ := rootsTrivialOn I hT.isTorus E hET
  let F : Finset (CharLattice k I) := (finite_rootSet I hT.isTorus).toFinset.filter (· ∉ K)
  obtain ⟨y, hyP, hyF⟩ := exists_addMonoidHom_forall_ne_zero_of_closed (X := CharLattice k I)
    (fun y => ∀ α ∈ Φ, y α = 0) (fun _ _ => rfl)
    (fun N y z hy hz α hα => by
      rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hy α hα, hz α hα]; simp) F
    (fun β hβ => by
      obtain ⟨hβr, hβK⟩ := Finset.mem_filter.mp hβ
      have hβr' := (finite_rootSet I hT.isTorus).mem_toFinset.mp hβr
      obtain ⟨y, hy0, hy⟩ := exists_addMonoidHom_vanishing_ne_zero (AddSubgroup.closure Φ) β
        (fun m hm hmem => hβK (hcl β hβr' ⟨m, hm, hmem⟩).2)
      exact ⟨y, fun α hα => hy0 α (AddSubgroup.subset_closure hα), hy⟩)
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  refine ⟨c, hc, fun α hα => ?_⟩
  rw [hcy]
  by_cases h0 : α = 0
  · subst h0
    exact ⟨fun _ => K.zero_mem, fun _ => map_zero y⟩
  · constructor
    · intro hy0
      by_contra hnK
      exact hyF α (Finset.mem_filter.mpr
        ⟨(finite_rootSet I hT.isTorus).mem_toFinset.mpr ⟨h0, hα⟩, hnK⟩) hy0
    · intro hK
      exact hyP α ⟨⟨h0, hα⟩, hK⟩

end CentralizerLevi

/-! ### Very good primes: `Φ_E = Φ ∩ ℚΦ_E` -/

section VeryGood

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
lemma charEval_pow (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (α : CharLattice k I) (t : killSubgroup (k := k) I) (n : ℕ) :
    charEval I hT α (t ^ n) = (charEval I hT α t) ^ n := by
  simp only [charEval, map_pow, MonoidHom.pow_apply]

/-- The set of roots of `(G, T)` trivial on `E ≤ T(k)` is a closed subsystem of the root datum
`(X(T), Φ, Y(T), Φ^∨)`. -/
lemma isClosedSubsystem_rootsTrivialOn
    (E : Subgroup (WithConv (A →ₐ[k] k))) (hET : ∀ x ∈ E, KillsIdeal k A I x) :
    IsClosedSubsystem (reductiveRootDatum I hred hT)
      {β : rootSet I hT.isTorus | (β : CharLattice k I) ∈ torusSubgroupPerp I hT.isTorus E hET} := by
  refine ⟨fun {i j} hi hj => ?_, fun {i j l} hi hj hl => ?_⟩
  · have h : (j : CharLattice k I) = -(i : CharLattice k I) := hj
    show (j : CharLattice k I) ∈ torusSubgroupPerp I hT.isTorus E hET
    rw [h]
    exact neg_mem (show (i : CharLattice k I) ∈ torusSubgroupPerp I hT.isTorus E hET from hi)
  · have h : (l : CharLattice k I) = (i : CharLattice k I) + (j : CharLattice k I) := hl
    show (l : CharLattice k I) ∈ torusSubgroupPerp I hT.isTorus E hET
    rw [h]
    exact add_mem (show (i : CharLattice k I) ∈ torusSubgroupPerp I hT.isTorus E hET from hi)
      (show (j : CharLattice k I) ∈ torusSubgroupPerp I hT.isTorus E hET from hj)

/-- **Herpel's lemma for `Φ_E`.** If `p` is very good for `(G, T)` and `E ≤ T(k)` is a finite
abelian `p`-subgroup, then `Φ_E = Φ ∩ ℚΦ_E`: a root `α` with `n α ∈ ℤΦ_E` for some `n > 0` is
trivial on `E`. -/
theorem rootsTrivialOnClosed_of_isVeryGood
    {p : ℕ} (hp : p.Prime) (hvg : IsVeryGoodCharGroup I hred hT p)
    (E : Subgroup (WithConv (A →ₐ[k] k))) (hET : ∀ x ∈ E, KillsIdeal k A I x)
    (hEp : IsPGroup p E) : RootsTrivialOnClosed I hT.isTorus E hET := by
  classical
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have : (reductiveRootDatum I hred hT).IsReduced := isReduced_reductiveRootDatum I hred hT
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  set K := torusSubgroupPerp I hT.isTorus E hET with hK
  let Ψ : Set (rootSet I hT.isTorus) := {β | (β : CharLattice k I) ∈ K}
  have hΨ : IsClosedSubsystem (reductiveRootDatum I hred hT) Ψ :=
    isClosedSubsystem_rootsTrivialOn I hred hT E hET
  have himg : (reductiveRootDatum I hred hT).root '' Ψ = rootsTrivialOn I hT.isTorus E hET := by
    ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨β.2, hβ⟩
    · rintro ⟨hα, hαK⟩
      exact ⟨⟨α, hα⟩, hαK, rfl⟩
  have hSmem : ∀ x : CharLattice k I,
      x ∈ subsystemRootSpan (reductiveRootDatum I hred hT) Ψ ↔
        x ∈ AddSubgroup.closure (rootsTrivialOn I hT.isTorus E hET) := by
    intro x
    rw [subsystemRootSpan, himg, ← Submodule.mem_toAddSubgroup,
      Submodule.span_int_eq_addSubgroupClosure]
  -- `p^e x ∈ ℤΦ_E` implies `x ∈ ℤΦ_E`, by Herpel's lemma
  have key : ∀ (e : ℕ) (x : CharLattice k I),
      (p ^ e) • x ∈ subsystemRootSpan (reductiveRootDatum I hred hT) Ψ →
        x ∈ subsystemRootSpan (reductiveRootDatum I hred hT) Ψ := by
    intro e
    induction e with
    | zero => intro x hx; simpa using hx
    | succ e ih =>
      intro x hx
      apply ih
      have h1 : p • (p ^ e • x) ∈ subsystemRootSpan (reductiveRootDatum I hred hT) Ψ := by
        rw [← mul_smul, ← pow_succ']; exact hx
      have hq : p • (Submodule.Quotient.mk (p ^ e • x) :
          CharLattice k I ⧸ subsystemRootSpan (reductiveRootDatum I hred hT) Ψ) = 0 := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact h1
      exact (Submodule.Quotient.mk_eq_zero _).mp (herpel_lemma I hred hT hp hvg hΨ _ hq)
  rintro α hα ⟨n, hn, hnα⟩
  refine ⟨hα, ?_⟩
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hmα : m • α ∈ AddSubgroup.closure (rootsTrivialOn I hT.isTorus E hET) := by
    rw [← hSmem]
    apply key e
    rw [hSmem, ← mul_smul]
    exact hnα
  have hmK : m • α ∈ K :=
    (AddSubgroup.closure_le K).mpr
      (fun a (ha : a ∈ rootsTrivialOn I hT.isTorus E hET) => ha.2) hmα
  intro x
  set t : killSubgroup (k := k) I := ⟨x.1, (mem_killSubgroup_iff I x.1).mpr (hET x.1 x.2)⟩ with ht
  obtain ⟨s, hs⟩ := hEp x
  have h1 : (charEval I hT.isTorus α t) ^ m = 1 := by
    have := hmK x
    rwa [← natCast_zsmul, charEval_zsmul_left, zpow_natCast] at this
  have h2 : (charEval I hT.isTorus α t) ^ (p ^ s) = 1 := by
    rw [← charEval_pow]
    have : t ^ (p ^ s) = 1 := Subtype.ext (by
      have := congrArg Subtype.val hs
      simpa using this)
    rw [this, charEval_one_right]
  have hcop : Nat.Coprime m (p ^ s) :=
    Nat.Coprime.pow_right s ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm
  have := pow_gcd_eq_one.mpr ⟨h1, h2⟩
  rwa [Nat.Coprime.gcd_eq_one hcop, pow_one] at this

end VeryGood

/-! ### The main theorems -/

section Main

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
lemma natCard_ne_zero_of_isPGroup {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E] (hEp : IsPGroup p E) :
    (Nat.card E : k) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hEp
  rw [hn, Nat.cast_pow]
  exact pow_ne_zero _ hpk

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
/-- A subgroup of exponent dividing `p` is a `p`-group. -/
lemma isPGroup_of_pow_eq_one {p : ℕ} (E : Subgroup (WithConv (A →ₐ[k] k)))
    (hexp : ∀ x ∈ E, x ^ p = 1) : IsPGroup p E := fun g => ⟨1, by
  rw [pow_one]
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  exact hexp g.1 g.2⟩

/-- For a connected group `G`, `C_G(S)° = G` (the ideal is `⊥`) iff `S` is contained in the centre
of `G(k)`. -/
theorem centraliserIdentityIdeal_eq_bot_iff (S : Set (WithConv (A →ₐ[k] k))) :
    centraliserIdentityIdeal k A S = ⊥ ↔ ∀ s ∈ S, ∀ g : WithConv (A →ₐ[k] k), s * g = g * s := by
  constructor
  · intro h s hs g
    have hg : KillsIdeal k A (centraliserIdentityIdeal k A S) g := by
      intro x hx
      rw [h] at hx
      rw [Ideal.mem_bot.mp hx, map_zero]
    exact Subgroup.mem_centralizer_iff.mp
      (mem_centraliser_of_killsIdeal_centraliserIdentityIdeal hg) s hs
  · intro h
    have : (⊥ : Ideal A).IsHopfIdeal k :=
      { counit_eq_zero := fun a ha => by rw [Ideal.mem_bot.mp ha, map_zero]
        map_mkQ_comul_eq_zero := fun a ha => by rw [Ideal.mem_bot.mp ha, map_zero, map_zero]
        antipode_mem := fun a ha => by rw [Ideal.mem_bot.mp ha, map_zero]; exact zero_mem _ }
    refine le_bot_iff.mp (centraliserIdentityIdeal_le (k := k) (A := A) S ⊥ fun g _ => ?_)
    exact Subgroup.mem_centralizer_iff.mpr fun s hs => h s hs g

/-- **`C_G(E)°` is a Levi subgroup** (general form). Let `E ≤ T(k)` be a finite subgroup of order
prime to `char k` with `Φ_E = Φ ∩ ℚΦ_E`. Then `C_G(E)° = L_G(c)` for some cocharacter `c` of `T`. -/
theorem exists_cochar_centraliserIdentityIdeal_eq_dynamicLeviIdeal
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEk : (Nat.card E : k) ≠ 0)
    (hcl : RootsTrivialOnClosed I hT.isTorus E hET) :
    ∃ (c : Cocharacter k (Spec[k] A)) (_ : CocharFactorsThrough I c),
      centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) = dynamicLeviIdeal k A c := by
  obtain ⟨c, hc, hroot⟩ := exists_cochar_pairing_eq_zero_iff_mem_perp I hT E hET hcl
  exact ⟨c, hc, centraliserIdentityIdeal_eq_dynamicLeviIdeal I hT E hET hEk c hc hroot⟩

/-- **`C_G(E)°` is a Levi subgroup of `G` containing `T`** (general form). -/
theorem isLeviIdeal_centraliserIdentityIdeal
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEk : (Nat.card E : k) ≠ 0)
    (hcl : RootsTrivialOnClosed I hT.isTorus E hET) :
    IsLeviIdeal k A (centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) ∧
      centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) ≤ I := by
  obtain ⟨c, _, hc⟩ := exists_cochar_centraliserIdentityIdeal_eq_dynamicLeviIdeal I hT E hET hEk hcl
  exact ⟨⟨c, hc⟩, centraliserIdentityIdeal_le_torus I hT.isTorus E hET⟩

/-- **(d) `C_H(E)` is a Levi subgroup, for `p` very good.** Let `p` be a prime, very good for
`(H, T)` and invertible in `k`, and `E ≤ T(k)` a finite abelian `p`-subgroup (for instance an
elementary abelian one). Then `C_H(E)° = L_H(c)` for some cocharacter `c` of `T`. -/
theorem exists_cochar_centraliserIdentityIdeal_eq_dynamicLeviIdeal_of_isVeryGood
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0) (hvg : IsVeryGoodCharGroup I hred hT p)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEp : IsPGroup p E) :
    ∃ (c : Cocharacter k (Spec[k] A)) (_ : CocharFactorsThrough I c),
      centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) = dynamicLeviIdeal k A c :=
  exists_cochar_centraliserIdentityIdeal_eq_dynamicLeviIdeal I hT E hET
    (natCard_ne_zero_of_isPGroup hp hpk E hEp) (rootsTrivialOnClosed_of_isVeryGood I hred hT hp hvg E hET hEp)

/-- **`C_H(E)` is connected and equals the Levi subgroup, on `k`-points.** For `p` very good, the
`k`-points of `C_H(E)°` are exactly the centraliser `C_{H(k)}(E)`. -/
theorem killsIdeal_centraliserIdentityIdeal_iff_of_isVeryGood
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0) (hvg : IsVeryGoodCharGroup I hred hT p)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hEp : IsPGroup p E)
    (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) g ↔
      g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))) :=
  ⟨mem_centraliser_of_killsIdeal_centraliserIdentityIdeal,
    finiteAbelianPSubgroup_connected_centraliser_of_isVeryGood I hred hT hp hpk hvg E hcomm hEp g⟩

/-- **(d) + (e) of the very good prime lemma.** Let `p` be a prime, very good for the connected
reductive group `(H, T)` and invertible in `k`, and let `E ≤ T(k)` be a finite abelian `p`-subgroup
(e.g. elementary abelian). Then:
1. `C_H(E) = C_H(E)°` is a Levi subgroup `L = L_H(c)` of `H` containing `T`, with
   `L(k) = C_{H(k)}(E)`;
2. `L` is a proper subgroup of `H` iff `E` is not contained in the centre of `H(k)`;
3. `N_{H(k)}(E) ≤ N_{H(k)}(L)`. -/
theorem centraliser_isLevi_and_normaliser_le_of_isVeryGood
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0) (hvg : IsVeryGoodCharGroup I hred hT p)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEp : IsPGroup p E) :
    IsLeviIdeal k A (centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) ∧
    centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) ≤ I ∧
    (∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A (centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) g ↔
        g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k)))) ∧
    (centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) ≠ ⊥ ↔
      ¬ E ≤ Subgroup.center (WithConv (A →ₐ[k] k))) ∧
    Subgroup.normalizer (E : Set (WithConv (A →ₐ[k] k))) ≤
      leviNormaliser k (centraliserIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) := by
  have hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x := fun x hx y hy =>
    mul_comm_of_killsIdeal_isTorus I hT.isTorus (hET x hx) (hET y hy)
  have hEk := natCard_ne_zero_of_isPGroup hp hpk E hEp
  obtain ⟨hL, hle⟩ := isLeviIdeal_centraliserIdentityIdeal I hT E hET hEk
    (rootsTrivialOnClosed_of_isVeryGood I hred hT hp hvg E hET hEp)
  refine ⟨hL, hle, killsIdeal_centraliserIdentityIdeal_iff_of_isVeryGood I hred hT hp hpk hvg E hcomm hEp,
    ?_, fun g hg => mem_leviNormaliser_centraliserIdentityIdeal_of_mem_normaliser E hg⟩
  rw [Ne, centraliserIdentityIdeal_eq_bot_iff]
  constructor
  · intro h hE
    apply h
    intro s hs g
    exact (Subgroup.mem_center_iff.mp (hE hs) g).symm
  · intro h hE
    apply h
    intro s hs
    exact Subgroup.mem_center_iff.mpr fun g => (hE s hs g).symm

end Main

/-! ### The fundamental group of `[H, H]` -/

section FundamentalGroupDerived

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- **Very good primes do not divide `|Ω / X(T)|`**, for a finite reduced root datum. -/
theorem not_dvd_fundamentalGroup_of_isVeryGoodCharRootDatum
    {Ix X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite Ix] [Module.Finite ℤ X]
    (P : RootDatum Ix X Y) [P.IsReduced] {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharRootDatum P p) :
    Finite (RootDatumFundamentalGroup P) ∧ ¬ p ∣ Nat.card (RootDatumFundamentalGroup P) := by
  classical
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  obtain ⟨hfin, hdvd⟩ := finite_fundamentalGroup_and_card_dvd_det b
  exact ⟨hfin, fun hpd => not_dvd_det_of_isVeryGoodCharRootDatum hp hvg b (hpd.trans hdvd)⟩

/-- **(b), fundamental group of `H`.** If `p` is very good for `(H, T)`, then `p` does not divide
`|Ω / X(T)|`, where `Ω = Hom(ℤΦ^∨, ℤ)` is the weight lattice and `X(T) → Ω` the canonical map. -/
theorem not_dvd_fundamentalGroup_of_isVeryGood {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharGroup I hred hT p) :
    Finite (RootDatumFundamentalGroup (reductiveRootDatum I hred hT)) ∧
      ¬ p ∣ Nat.card (RootDatumFundamentalGroup (reductiveRootDatum I hred hT)) := by
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have : (reductiveRootDatum I hred hT).IsReduced := isReduced_reductiveRootDatum I hred hT
  exact not_dvd_fundamentalGroup_of_isVeryGoodCharRootDatum _ hp hvg

/-- **(b), fundamental group of `[H, H]`.** Let `p` be very good for `(H, T)` and `T' ≤ T` a maximal
torus of `[H, H]` (as given by `exists_maxTorus_derived_le`), with root datum
`P' = reductiveRootDatum I' _ hT'` of `([H, H], T')`. Then `p` does not divide the order
`|Ω(P') / X(T')|` of the fundamental group of the semisimple group `[H, H]`. -/
theorem not_dvd_fundamentalGroup_derived_of_isVeryGood {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharGroup I hred hT p)
    (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k] [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')]
    (hT' : IsMaxTorusIdeal k (A ⧸ derivedIdeal k A) I')
    (hle : I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I') :
    Finite (RootDatumFundamentalGroup (reductiveRootDatum I' (isReductive_derivedSubgroup hred) hT')) ∧
      ¬ p ∣ Nat.card
        (RootDatumFundamentalGroup (reductiveRootDatum I' (isReductive_derivedSubgroup hred) hT')) := by
  classical
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have : (reductiveRootDatum I hred hT).IsReduced := isReduced_reductiveRootDatum I hred hT
  have : Finite (rootSet I' hT'.isTorus) := finite_rootSet_subtype I' hT'
  have : (reductiveRootDatum I' (isReductive_derivedSubgroup hred) hT').IsReduced :=
    isReduced_reductiveRootDatum I' (isReductive_derivedSubgroup hred) hT'
  obtain ⟨b⟩ := nonempty_base_of_rootDatum (reductiveRootDatum I hred hT)
  obtain ⟨b', hdet⟩ := exists_base_derived_det_eq I hred hT I' hT' hle b
  obtain ⟨hfin, hdvd⟩ := finite_fundamentalGroup_and_card_dvd_det b'
  refine ⟨hfin, fun hpd => ?_⟩
  rw [hdet] at hdvd
  exact not_dvd_det_of_isVeryGoodCharRootDatum hp hvg b (hpd.trans hdvd)

end FundamentalGroupDerived

end GroupScheme
end AlgebraicGeometry
