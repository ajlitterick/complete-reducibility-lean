import AlgGroups.Structure.UnipotentRadicalRelative
import AlgGroups.Structure.CentralizerE
import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.BialgEquivTransport
import AlgGroups.Structure.DimRootBound
import AlgGroups.Structure.SubgroupRankBound
import AlgGroups.Structure.SimplyConnected
import AlgGroups.Structure.G2RootData
import AlgGroups.RootData.CorootSaturation
import AlgGroups.Structure.Lie.LeviSeparable

/-!
# Reductive subgroups of parabolic subgroups

Let `G = Spec A` be a connected affine algebraic group over an algebraically closed field `k`, `c` a
cocharacter of `G`, and `H` a connected reductive subgroup of `P_G(c)`. The limit map
`P_G(c) → L_G(c)` has kernel `U_G(c)`, and `(H ∩ U_G(c))°` is a connected unipotent normal subgroup
of `H`, hence trivial. So `H → L_G(c)` has finite kernel, and `dim H ≤ dim L_G(c)`.

## Main results

* `algDim_le_algDim_dynamicLevi_of_isReductive`: `dim H ≤ dim L_G(c)`.
* `algDim_le_four_of_G2_of_le_parabolic`: if `G` is simple of type `G₂` and `P_G(c) ≠ G`, then
  `dim H ≤ 4`, since at most two roots of `G₂` are orthogonal to `c ≠ 0`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] [IsAlgClosed k]

section Finite

variable {B : Type u} [CommRing B] [HopfAlgebra k B]

omit [IsAlgClosed k] in
/-- The trivial group has dimension `0`. -/
private lemma algDim_quotient_ker_counit :
    algDim (B ⧸ RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom) = 0 := by
  have hs : Function.Surjective (Bialgebra.counitAlgHom k B).toRingHom := fun x =>
    ⟨algebraMap k B x, by simp⟩
  rw [algDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs),
    algDim_eq_zero_iff_moduleFinite (k := k)]
  infer_instance

variable [Algebra.FiniteType k B]

/-- A point normalising `Spec (B ⧸ S)` normalises the identity component of its reduction. -/
private lemma killsIdeal_identityComponent_conj_of_normalizes (S : Ideal B) [S.IsHopfIdeal k]
    (h : WithConv (B →ₐ[k] k))
    (hS : ∀ x, KillsIdeal k B S x → KillsIdeal k B S (h * x * h⁻¹))
    {x : WithConv (B →ₐ[k] k)}
    (hx : KillsIdeal k B (Ideal.comap (Ideal.Quotient.mk S.radical)
      (identityComponentIdeal k (B ⧸ S.radical))) x) :
    KillsIdeal k B (Ideal.comap (Ideal.Quotient.mk S.radical)
      (identityComponentIdeal k (B ⧸ S.radical))) (h * x * h⁻¹) := by
  set N := Ideal.comap (Ideal.Quotient.mk S.radical)
      (identityComponentIdeal k (B ⧸ S.radical)) with hN
  have _ : N.IsHopfIdeal k := isHopfIdeal_comap_mk (k := k) _ _
  have _ : N.IsPrime := Ideal.comap_isPrime _ _
  have hrad : ∀ a, a ∈ S.radical ↔ ∀ g : WithConv (B →ₐ[k] k), KillsIdeal k B S g →
      g.ofConv a = 0 := by
    intro a
    rw [radical_eq_vanishingIdeal k B S]
    constructor
    · intro ha g hg
      exact ha g ((mem_killSubgroup_iff S g).mpr hg)
    · intro ha g hg
      exact ha g ((mem_killSubgroup_iff S g).mp hg)
  have hconj : ∀ (y : WithConv (B →ₐ[k] k)) (a : B),
      y.ofConv (conjAlgEquiv h a) = (h * y * h⁻¹).ofConv a := fun y a =>
    AlgHom.congr_fun (comp_conjAlgEquiv y h) a
  have hSN : S.radical ≤ N := fun a ha => by
    rw [hN, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Submodule.zero_mem _
  have hle : N ≤ Ideal.comap (conjAlgEquiv h).toRingHom N := by
    have _ : (Ideal.comap (conjAlgEquiv h).toRingHom N).IsPrime := Ideal.comap_isPrime _ _
    apply comap_identityComponentIdeal_le (k := k) S.radical
    · intro a ha
      apply hSN
      change conjAlgEquiv h a ∈ S.radical
      rw [hrad] at ha ⊢
      intro g hg
      rw [hconj]
      exact ha _ (hS g hg)
    · intro a ha
      have h1 := killsIdeal_one (k := k) N _ ha
      change (1 : WithConv (B →ₐ[k] k)).ofConv (conjAlgEquiv h a) = 0 at h1
      rw [hconj] at h1
      simpa using h1
  intro a ha
  rw [← hconj]
  exact hx _ (hle ha)

/-- **The limit map has finite kernel on a reductive group.** If `H = Spec (B ⧸ J)` is connected
reductive and `P_σ = Spec B`, then `H ∩ U_σ` has dimension `0`. -/
private lemma algDim_sup_dynamicUnipotent_eq_zero [_root_.IsReduced B]
    (σ : Cocharacter k ((Spec ↧B).asOver (Spec ↧k))) (hP : dynamicParabolicIdeal k B σ = ⊥)
    (J : Ideal B) [J.IsHopfIdeal k] [IsDomain (B ⧸ J)]
    (hJ : IsReductive k ((Spec ↧(B ⧸ J)).asOver (Spec ↧k))) :
    algDim (B ⧸ (J ⊔ dynamicUnipotentIdeal k B σ)) = 0 := by
  set U := dynamicUnipotentIdeal k B σ with hU
  have _ := isHopfIdeal_map_mk (k := k) J U
  have hSeq : Ideal.comap (Ideal.Quotient.mk J) (U.map (Ideal.Quotient.mk J)) = J ⊔ U := by
    rw [comap_map_mk_eq_sup, sup_comm]
  have hSh : (J ⊔ U).IsHopfIdeal k := hSeq ▸ isHopfIdeal_comap_mk (k := k) J _
  set S := J ⊔ U with hS
  have _ : _root_.IsReduced (B ⧸ S.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical S)
  obtain ⟨hNh, e, -⟩ := comap_mk_hopfIdeal_properties (k := k) S.radical
    (identityComponentIdeal k (B ⧸ S.radical))
  set N := Ideal.comap (Ideal.Quotient.mk S.radical)
      (identityComponentIdeal k (B ⧸ S.radical)) with hN
  have _ : IsDomain (B ⧸ N) := isDomain_of_bialgEquiv e
  have hSN : S ≤ N := fun a ha => by
    rw [hN, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical ha)]
    exact Submodule.zero_mem _
  have hUN : U ≤ N := le_sup_right.trans hSN
  have huni : IsUnipotent k ((Spec ↧(B ⧸ N)).asOver (Spec ↧k)) := by
    let q : (B ⧸ U) →ₐc[k] (B ⧸ N) :=
      quotLiftBialgHom U (Bialgebra.Quotient.mkBialgHom (R := k) N)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hUN ha))
    have hq : Function.Surjective q := fun y => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk U b, rfl⟩
    have : IsClosedImmersion (ofBialgHom q).left := isClosedImmersion_ofBialgHom_of_surjective _ hq
    exact isUnipotent_of_closedImmersion (ofBialgHom q) (isUnipotent_dynamicUnipotent σ)
  have hsup : ∀ x : WithConv (B →ₐ[k] k),
      KillsIdeal k B S x ↔ KillsIdeal k B J x ∧ KillsIdeal k B U x := by
    intro x
    refine ⟨fun h => ⟨fun a ha => h a (Ideal.mem_sup_left ha),
      fun a ha => h a (Ideal.mem_sup_right ha)⟩, fun h a ha => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add, h.1 y hy, h.2 z hz, add_zero]
  have hle := unipotentRadicalIdealOf_le (k := k) (I := J) (J := N) (le_sup_left.trans hSN) huni
    (fun h x hh hx => killsIdeal_identityComponent_conj_of_normalizes S h (fun y hy => by
      rw [hsup] at hy ⊢
      refine ⟨?_, killsIdeal_unipotent_conj σ (fun a ha => ?_) hy.2⟩
      · rw [← mem_killSubgroup_iff] at hh ⊢
        have hy1 := (mem_killSubgroup_iff J y).mpr hy.1
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hy1) (Subgroup.inv_mem _ hh)
      · rw [hP, Ideal.mem_bot] at ha
        rw [ha, map_zero]) hx)
  rw [(isReductive_iff_unipotentRadicalIdealOf_eq J).mp hJ] at hle
  have hNeq : N = RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom :=
    le_antisymm (fun a ha => killsIdeal_one (k := k) N a ha) hle
  rw [← algDim_quotient_radical, ← algDim_quotient_identityComponentIdeal (k := k),
    ← algDim_eq_of_ringEquiv e.toAlgEquiv.toRingEquiv, ← hN, hNeq]
  exact algDim_quotient_ker_counit

/-- The case `P_σ = Spec B` of `algDim_le_algDim_dynamicLevi_of_isReductive`. -/
private lemma algDim_le_of_dynamicParabolicIdeal_eq_bot [_root_.IsReduced B]
    (σ : Cocharacter k ((Spec ↧B).asOver (Spec ↧k))) (hP : dynamicParabolicIdeal k B σ = ⊥)
    (J : Ideal B) [J.IsHopfIdeal k] [IsDomain (B ⧸ J)]
    (hJ : IsReductive k ((Spec ↧(B ⧸ J)).asOver (Spec ↧k))) :
    algDim (B ⧸ J) ≤ algDim (B ⧸ dynamicLeviIdeal k B σ) := by
  let φ : B →ₐc[k] (B ⧸ J) :=
    (Bialgebra.Quotient.mkBialgHom (R := k) J).comp (limitBialgHom σ hP)
  have hdim := algDim_eq_algDim_ker_add_algDim_image φ
  dsimp only at hdim
  have hK : Ideal.map φ.toAlgHom.toRingHom (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom) =
      (dynamicUnipotentIdeal k B σ).map (Ideal.Quotient.mk J) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have ha0 : Coalgebra.counit (R := k) a = 0 := ha
      change Ideal.Quotient.mk J (dynCoeff k σ 0 a) ∈
        (dynamicUnipotentIdeal k B σ).map (Ideal.Quotient.mk J)
      apply Ideal.mem_map_of_mem
      have : dynCoeff k σ 0 a - algebraMap k B (Coalgebra.counit (R := k) a) ∈
          dynamicUnipotentIdeal k B σ := Ideal.subset_span (Or.inr ⟨a, rfl⟩)
      rwa [ha0, map_zero, sub_zero] at this
    · rw [Ideal.map_le_iff_le_comap]
      conv_lhs => rw [dynamicUnipotentIdeal]
      rw [Ideal.span_le]
      rintro x (⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩)
      · rw [dynCoeff_eq_zero_of_neg σ hP hn]
        exact Submodule.zero_mem _
      · have h1 : a - algebraMap k B (Coalgebra.counit (R := k) a) ∈
            RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom := by
          change Coalgebra.counit (R := k) (a - algebraMap k B (Coalgebra.counit (R := k) a)) = 0
          simp
        have h2 := Ideal.mem_map_of_mem φ.toAlgHom.toRingHom h1
        have h3 : φ.toAlgHom.toRingHom (a - algebraMap k B (Coalgebra.counit (R := k) a)) =
            Ideal.Quotient.mk J (dynCoeff k σ 0 a -
              algebraMap k B (Coalgebra.counit (R := k) a)) := by
          change Ideal.Quotient.mk J (limitAlgHom σ hP
            (a - algebraMap k B (Coalgebra.counit (R := k) a))) = _
          rw [map_sub, AlgHom.commutes, limitAlgHom_apply]
        rw [h3] at h2
        exact h2
  rw [hK, algDim_quot_map_mk, algDim_sup_dynamicUnipotent_eq_zero σ hP J hJ, zero_add] at hdim
  rw [← hdim]
  have _ : IsDomain (B ⧸ RingHom.ker φ.toAlgHom.toRingHom) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr (RingHom.ker_isPrime _)
  apply algDim_quotient_mono (k := k)
  · apply le_of_forall_killsIdeal (k := k)
    intro x hx
    obtain ⟨n, hn⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker φ hx
    have : x = kPointsPullHom (k := k) (limitBialgHom σ hP) (kPointsPullHom (k := k)
        (Bialgebra.Quotient.mkBialgHom (R := k) J) n) := by
      rw [← hn]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rfl
    rw [this]
    exact killsIdeal_levi_kPointsPullHom_limit σ hP _
  · exact RingHom.ker_ne_top _

end Finite

section General

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **A connected reductive subgroup of `P_G(c)` has dimension at most `dim L_G(c)`.** Let
`G = Spec A` be connected, `c` a cocharacter of `G` and `H = Spec (A ⧸ J)` a connected reductive
subgroup of `P_G(c)`. The projection `H → L_G(c)` has finite kernel, since `(H ∩ U_G(c))°` is
connected, unipotent and normal in `H`. -/
theorem algDim_le_algDim_dynamicLevi_of_isReductive
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hJ : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)))
    (hle : dynamicParabolicIdeal k A c ≤ J) :
    algDim (A ⧸ J) ≤ algDim (A ⧸ dynamicLeviIdeal k A c) := by
  have hc := cocharFactorsThrough_dynamicParabolicIdeal c
  have hPL := dynamicParabolicIdeal_le_dynamicLeviIdeal k A c
  have hL := map_mk_dynamicLeviIdeal (dynamicParabolicIdeal k A c) c hc
  have hbot : dynamicParabolicIdeal k (A ⧸ dynamicParabolicIdeal k A c)
      (cocharRestrict (dynamicParabolicIdeal k A c) c hc) = ⊥ := by
    rw [← map_mk_dynamicParabolicIdeal (dynamicParabolicIdeal k A c) c hc]
    exact Ideal.map_quotient_self _
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A c) := isDomain_dynamicParabolic c
  set P := dynamicParabolicIdeal k A c with hP
  have _ := isHopfIdeal_map_mk (k := k) P J
  obtain ⟨_, e, -⟩ := comap_mk_hopfIdeal_properties (k := k) P (J.map (Ideal.Quotient.mk P))
  let e' : (A ⧸ J) ≃ₐc[k] ((A ⧸ P) ⧸ J.map (Ideal.Quotient.mk P)) :=
    quotBialgEquivOfSurjective J
      ((Bialgebra.Quotient.mkBialgHom (R := k) (J.map (Ideal.Quotient.mk P))).comp
        (Bialgebra.Quotient.mkBialgHom (R := k) P))
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
      (fun a => Ideal.Quotient.eq_zero_iff_mem.trans (by
        change a ∈ Ideal.comap (Ideal.Quotient.mk P) (J.map (Ideal.Quotient.mk P)) ↔ a ∈ J
        rw [comap_map_mk_of_le hle]))
  have _ : IsDomain ((A ⧸ P) ⧸ J.map (Ideal.Quotient.mk P)) := isDomain_of_bialgEquiv e'.symm
  have h := algDim_le_of_dynamicParabolicIdeal_eq_bot (k := k) (cocharRestrict P c hc) hbot
    (J.map (Ideal.Quotient.mk P)) (isReductive_of_bialgEquiv e'.symm hJ)
  rw [← hL, algDim_quot_map_mk, algDim_quot_map_mk, sup_eq_right.mpr hle,
    sup_eq_right.mpr hPL] at h
  exact h

end General

section G2

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

include hred in
/-- A nonzero weight space of a maximal torus on `Lie G` with nonzero weight is a line. -/
private lemma finrank_pdWeightSpace_le_one {α : CharLattice k I} (hα : α ≠ 0) :
    Module.finrank k (pdWeightSpace I hT.isTorus α) ≤ 1 := by
  by_cases h : pdWeightSpace I hT.isTorus α = ⊥
  · rw [h, finrank_bot]; exact zero_le_one
  · exact (finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT α ⟨hα, h⟩).le

/-- **Roots of `G₂` on a line.** An additive functional on the character lattice which is nonzero
on some root vanishes on at most one pair `±γ` of roots. -/
private lemma exists_root_of_G2 (hG : IsOfDynkinType I hred hT SimpleDynkinType.G2)
    (ν : CharLattice k I →+ ℤ) (hν : ∃ α ∈ rootSet I hT.isTorus, ν α ≠ 0) :
    ∃ γ ∈ rootSet I hT.isTorus, ∀ α ∈ rootSet I hT.isTorus, ν α = 0 → α = γ ∨ α = -γ := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  let := isCrystallographic_reductiveRootDatum I hred hT
  let := free_charLattice I hT.isTorus
  obtain ⟨B, i, j, hB⟩ := hG.exists_isG2Base
  have hform : ∀ α ∈ rootSet I hT.isTorus, ∃ c d : ℤ, ((c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨
      (c = 1 ∧ d = 1) ∨ (c = 2 ∧ d = 1) ∨ (c = 3 ∧ d = 1) ∨ (c = 3 ∧ d = 2)) ∧
      (α = c • i.1 + d • j.1 ∨ α = -(c • i.1 + d • j.1)) := by
    intro α hα
    rcases (RootPairing.G2.mem_range_root_iff hB α).mp ⟨⟨α, hα⟩, rfl⟩ with h | h
    · obtain ⟨c, d, hcd, e⟩ := RootPairing.G2.exists_coeffs_of_mem_positiveRoots hB h
      exact ⟨c, d, hcd, Or.inl e⟩
    · obtain ⟨c, d, hcd, e⟩ := RootPairing.G2.exists_coeffs_of_mem_positiveRoots hB h
      exact ⟨c, d, hcd, Or.inr (neg_eq_iff_eq_neg.mp e)⟩
  have hne : ¬ (ν i.1 = 0 ∧ ν j.1 = 0) := by
    rintro ⟨h1, h2⟩
    obtain ⟨α, hα, h0⟩ := hν
    obtain ⟨c, d, -, rfl | rfl⟩ := hform α hα <;> exact h0 (by simp [h1, h2])
  by_cases hex : ∃ γ ∈ rootSet I hT.isTorus, ν γ = 0
  · obtain ⟨γ, hγ, hγ0⟩ := hex
    refine ⟨γ, hγ, fun α hα hα0 => ?_⟩
    obtain ⟨a, b, hab, hγe⟩ := hform γ hγ
    obtain ⟨c, d, hcd, hαe⟩ := hform α hα
    have e1 : a * ν i.1 + b * ν j.1 = 0 := by
      rcases hγe with rfl | rfl <;> simpa [← neg_add, -neg_add_rev, neg_eq_zero] using hγ0
    have e2 : c * ν i.1 + d * ν j.1 = 0 := by
      rcases hαe with rfl | rfl <;> simpa [← neg_add, -neg_add_rev, neg_eq_zero] using hα0
    have hac : c = a ∧ d = b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact absurd (show ν i.1 = 0 ∧ ν j.1 = 0 by omega) hne
    obtain ⟨rfl, rfl⟩ := hac
    rcases hγe with rfl | rfl <;> rcases hαe with rfl | rfl <;> simp
  · exact ⟨i.1, i.2, fun α hα h => absurd ⟨α, hα, h⟩ hex⟩

/-- For `G` simple of type `G₂` and `c` a cocharacter of `T` with `P_G(c) ≠ G`, the Levi subgroup
`L_G(c)` has dimension at most `4`. -/
private lemma algDim_dynamicLevi_le_four_of_G2
    (hG : IsOfDynkinType I hred hT SimpleDynkinType.G2) (hsc : IsSimplyConnected I hred hT)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hP : dynamicParabolicIdeal k A c ≠ ⊥) :
    algDim (A ⧸ dynamicLeviIdeal k A c) ≤ 4 := by
  have hrank : algDim (A ⧸ I) ≤ 2 := by
    obtain ⟨b, e, -⟩ := hG
    rw [← finrank_cocharLattice_eq_algDim I hT.isTorus,
      Module.finrank_eq_card_basis (RootPairing.corootBasisOfSpanEqTop b hsc),
      ← Fintype.card_congr e, Fintype.card_fin]
    exact le_of_eq rfl
  have hν : ∃ α ∈ rootSet I hT.isTorus, cocharLatticeOf I c hc α ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hP
    have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A c) := isDomain_dynamicParabolic c
    apply eq_bot_of_pointDerivationKill_eq_top (k := k)
    rw [pointDerivationKill_dynamicParabolicIdeal_eq_iSup I hT.isTorus c hc, eq_top_iff,
      ← iSup_pdWeightSpace I hT.isTorus]
    refine iSup_le fun α => ?_
    by_cases h0 : α = 0
    · exact le_iSup_of_le α (le_iSup_of_le (by rw [h0, map_zero]) le_rfl)
    · by_cases h : pdWeightSpace I hT.isTorus α = ⊥
      · rw [h]; exact bot_le
      · exact le_iSup_of_le α (le_iSup_of_le (hcon α ⟨h0, h⟩).ge le_rfl)
  obtain ⟨γ, hγ, hroots⟩ := exists_root_of_G2 I hred hT hG (cocharLatticeOf I c hc) hν
  have _ : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  have hle : pointDerivationKill (k := k) (dynamicLeviIdeal k A c) ≤
      pdWeightSpace I hT.isTorus 0 ⊔
        (pdWeightSpace I hT.isTorus γ ⊔ pdWeightSpace I hT.isTorus (-γ)) := by
    rw [pointDerivationKill_dynamicLeviIdeal_eq_iSup I hT.isTorus c hc]
    refine iSup_le fun α => iSup_le fun hα => ?_
    by_cases h0 : α = 0
    · rw [h0]; exact le_sup_left
    · by_cases h : pdWeightSpace I hT.isTorus α = ⊥
      · rw [h]; exact bot_le
      · rcases hroots α ⟨h0, h⟩ hα with rfl | rfl
        · exact le_sup_left.trans le_sup_right
        · exact le_sup_right.trans le_sup_right
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (pdWeightSpace I hT.isTorus 0)
    (pdWeightSpace I hT.isTorus γ ⊔ pdWeightSpace I hT.isTorus (-γ))
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (pdWeightSpace I hT.isTorus γ)
    (pdWeightSpace I hT.isTorus (-γ))
  have h4 := finrank_pdWeightSpace_le_one I hred hT hγ.1
  have h5 := finrank_pdWeightSpace_le_one I hred hT (neg_ne_zero.mpr hγ.1)
  have h6 : Module.finrank k (pdWeightSpace I hT.isTorus 0) = algDim (A ⧸ I) := by
    rw [pdWeightSpace_zero_of_isReductive I hred hT, ← (pointDerivationQuotEquiv (k := k) I).finrank_eq,
      algDim_eq_finrank_pointDerivation (k := k)]
  rw [← algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ dynamicLeviIdeal k A c),
    (pointDerivationQuotEquiv (k := k) (dynamicLeviIdeal k A c)).finrank_eq]
  omega

end G2

/-- **Reductive subgroups of proper parabolic subgroups of `G₂`.** Let `G` be simple of type `G₂`
(coroots spanning `Y(T)`, so no central torus). A closed connected reductive subgroup of `G`
contained in a proper parabolic subgroup `P_G(c)` has dimension at most `4`: its dimension is at
most that of the Levi subgroup `L_G(c)`, which has rank `2` and at most two roots. -/
theorem algDim_le_four_of_G2_of_le_parabolic (A : Type u) [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (hG : IsOfDynkinType I hred hT SimpleDynkinType.G2) (hsc : IsSimplyConnected I hred hT)
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hJ : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hP : dynamicParabolicIdeal k A c ≠ ⊥) (hle : dynamicParabolicIdeal k A c ≤ J) :
    algDim (A ⧸ J) ≤ 4 := by
  refine (algDim_le_algDim_dynamicLevi_of_isReductive c J hJ hle).trans ?_
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj c hT
  have _ : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  obtain ⟨-, -, hdim, -⟩ := conj_hopfIdeal_properties g (dynamicLeviIdeal k A c)
  rw [← hdim, ← dynamicLeviIdeal_cocharConj]
  refine algDim_dynamicLevi_le_four_of_G2 I hred hT hG hsc (cocharConj g c) hg fun h => hP ?_
  rw [dynamicParabolicIdeal_cocharConj] at h
  rw [eq_bot_iff]
  intro x hx
  have h1 : (conjAlgEquiv g).symm x ∈
      Ideal.comap (conjAlgEquiv g).toRingHom (dynamicParabolicIdeal k A c) := by
    change conjAlgEquiv g ((conjAlgEquiv g).symm x) ∈ dynamicParabolicIdeal k A c
    rwa [AlgEquiv.apply_symm_apply]
  rw [h, Ideal.mem_bot] at h1
  exact (map_eq_zero_iff _ (conjAlgEquiv g).symm.injective).mp h1

end GroupScheme
end AlgebraicGeometry
