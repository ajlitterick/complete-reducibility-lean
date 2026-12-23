/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Existence.FoldedRootDatum

/-!
# Folding

Let `G` be simply connected, `σ` a diagram automorphism such that distinct simple roots in an orbit are orthogonal, and `H = (G^σ)°`. Index the orbits on the simple
roots by `Fin t.rank`, and suppose that the matrix with entries `∑ ⟨α, β^∨⟩`, the sum over the `β` in an orbit, is the Cartan matrix of the type `t`.

* `IsFold.isOfDynkinType`: `H`, which is reductive, has the type `t`.

There is no assumption on the characteristic.

Reference: T. A. Springer, *Linear Algebraic Groups*, 2nd ed., 10.3.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme


variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}

namespace IsFold

variable {D : BaseIso b b} {t : SimpleDynkinType} {q : b.support → Fin t.rank} (hq : IsFold D q) (P : Pinning b) {σ : A →ₐc[k] A} (hσ : IsGraphAut P D σ)
  {I' : Ideal (A ⧸ fixedIdentityIdeal σ)} [I'.IsHopfIdeal k] [IsDomain ((A ⧸ fixedIdentityIdeal σ) ⧸ I')]
  (hle : I ≤ I'.comap (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)))
  (hredH : IsReductive k (Spec[k] (A ⧸ fixedIdentityIdeal σ))) (hT' : IsMaxTorusIdeal k (A ⧸ fixedIdentityIdeal σ) I')
  (hS : ∀ h, KillsIdeal k (A ⧸ fixedIdentityIdeal σ) I' h ↔ KillsIdeal k A I (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)) h))

/-- The elements of `Y(S)` are combinations of the sums of the simple coroots in the orbits. This is a statement about lattices. -/
theorem mem_span_orbitForms (hq : IsFold D q) (hsc : IsSimplyConnected I hred hT) {X : Type u} [AddCommGroup X] (res : CharLattice k I →+ X)
    (hres : Function.Surjective res) (hψ : ∀ χ, res (D.ψ χ) = res χ) (y : Fin t.rank → X →+ ℤ)
    (hy : ∀ c χ, y c (res χ) = ∑ i ∈ Finset.univ.filter (fun i => q i = c), (weylRootDatum I hred hT).coroot i.1.1 χ) (a : X →+ ℤ) :
    a ∈ Submodule.span ℤ (Set.range y) := by
  classical
  have hss := eq_zero_of_coroot_eq_zero_of_isSimplyConnected I hred hT hsc
  choose ω hω using fun i : b.support => HasFundamental.of_isSimplyConnected (b := b) hsc (Pi.single i 1)
  have hext : ∀ χ χ' : CharLattice k I, (∀ i : b.support, (weylRootDatum I hred hT).coroot i.1.1 χ = (weylRootDatum I hred hT).coroot i.1.1 χ') → χ = χ' :=
    fun χ χ' h => sub_eq_zero.1 (eq_zero_of_labels_of_isSemisimple (b := b) hss fun i hi => by rw [map_sub, h ⟨i, hi⟩, sub_self])
  have h1 : ∀ i, D.ψ (ω i) = ω (D.e i) := fun i => hext _ _ fun j => by
    obtain ⟨j, rfl⟩ := D.e.surjective j
    rw [D.coroot, hω, hω]
    by_cases h : j = i
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (D.e.injective h')]
  have h2 : ∀ i j, q i = q j → a (res (ω i)) = a (res (ω j)) := fun i j h => by
    obtain ⟨n, rfl⟩ := hq.trans i j h
    clear h
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ← ih, ← h1, hψ]
  let m : Fin t.rank → ℤ := fun c => a (res (ω (hq.surj c).choose))
  have hm : ∀ i, a (res (ω i)) = m (q i) := fun i => h2 _ _ (hq.surj (q i)).choose_spec.symm
  have h3 : ∀ χ : CharLattice k I, χ = ∑ i : b.support, (weylRootDatum I hred hT).coroot i.1.1 χ • ω i := fun χ => hext _ _ fun j => by
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_zsmul, hω, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro i _ hi; rw [map_zsmul, hω, Pi.single_eq_of_ne hi.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  have h4 : a = ∑ c, m c • y c := AddMonoidHom.ext fun x => by
    obtain ⟨χ, rfl⟩ := hres x
    rw [AddMonoidHom.finsetSum_apply]
    conv_lhs => rw [h3 χ, map_sum, map_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := q) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    change _ = m c • y c (res χ)
    rw [hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_zsmul, map_zsmul, hm, (Finset.mem_filter.1 hi).2, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h4]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

set_option maxHeartbeats 2000000 in
include hq hσ hle hS in
/-- **The type of the fixed points of a diagram automorphism.** -/
theorem isOfDynkinType (hsc : IsSimplyConnected I hred hT) (hdet : t.cartanMatrix.det ≠ 0) (hoff : ∀ c d, c ≠ d → t.cartanMatrix c d ≤ 0)
    (hcart : ∀ i d, t.cartanMatrix (q i) d = ∑ j ∈ Finset.univ.filter (fun j => q j = d), (weylRootDatum I hred hT).coroot j.1.1 i.1.1) :
    IsOfDynkinType I' hredH hT' t := by
  classical
  have hss := eq_zero_of_coroot_eq_zero_of_isSimplyConnected I hred hT hsc
  have := free_charLattice I' hT'.isTorus
  have := moduleFinite_charLattice I' hT'.isTorus
  have hsurj : Function.Surjective (fixedRes (σ := σ) hle) := charLatticeRes_surjective Ideal.Quotient.mk_surjective hle hT.isTorus hT'.isTorus
  choose y hy using hq.exists_orbitForm P hσ hle hS
  choose sec hsec using hq.surj
  let r : Fin t.rank → CharLattice k I' := fun c => fixedRes hle (sec c).1.1
  have hr : ∀ i, fixedRes hle i.1.1 = r (q i) := fun i => hq.res_eq P hσ hle hT' (hsec _).symm
  have hyr : ∀ c d, y d (r c) = t.cartanMatrix c d := fun c d => by
    rw [hy, ← hcart, hsec]
  have hli : LinearIndependent ℤ r := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun d => ?_)) i
    have h1 := congrArg (y d) hg
    rw [map_sum, map_zero] at h1
    change ∑ c, g c * t.cartanMatrix c d = 0
    refine (Finset.sum_congr rfl fun c _ => ?_).trans h1
    rw [map_zsmul, hyr, smul_eq_mul]
  have hrΦ : ∀ c, r c ∈ rootSet I' hT'.isTorus := fun c => by
    obtain ⟨N, ν, hN, hν⟩ := exists_form_of_linearIndependent hli fun d => if d = c then 0 else 1
    refine hq.res_mem_rootSet P hσ hle hredH hT' hS ν ((hν c).trans (by simp)) fun j hj => ?_
    rw [hr, hν, ite_eq_right (by rwa [hsec] at hj)]
    simpa using hN
  have hspan : ∀ δ ∈ rootSet I hT.isTorus, fixedRes hle δ ∈ Submodule.span ℤ (Set.range r) := fun δ hδ => by
    have h1 : ∀ μ ∈ posCone b, fixedRes hle μ ∈ Submodule.span ℤ (Set.range r) := fun μ hμ => by
      obtain ⟨n, -, rfl⟩ := exists_nonneg_of_mem_posCone hμ
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_zsmul, hr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    rcases isPos_or_neg (b := b) ⟨δ, hδ⟩ with h | h
    · exact h1 _ (mem_posCone_of_isPos h)
    · have h2 := h1 _ (mem_posCone_of_isPos h)
      rw [map_neg] at h2
      exact (Submodule.neg_mem_iff _).1 h2
  have hrat : ∀ x : CharLattice k I', ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Submodule.span ℤ (rootSet I' hT'.isTorus) := fun x => by
    obtain ⟨χ, rfl⟩ := hsurj x
    obtain ⟨n, hn, h1⟩ := IsSemisimpleGroup.exists_smul_mem_rootSpan (hred := hred) (hT := hT) hss χ
    refine ⟨n, hn, ?_⟩
    rw [← map_zsmul]
    generalize n • χ = z at h1
    induction h1 using Submodule.span_induction with
    | mem x hx => exact Submodule.span_mono (Set.range_subset_iff.2 hrΦ) (hspan x hx)
    | zero => rw [map_zero]; exact zero_mem _
    | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
    | smul a x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ _ hx
  have h2 : ∀ c, t.cartanMatrix c c = 2 := fun c => by
    obtain ⟨y', hy', -, -, h1, h2⟩ := hq.exists_orbitCochar P hσ c
    rw [← hyr, hy, ← h1, h2 _ (hsec c)]
  have hcor : ∀ c, y c = (reductiveRootDatum I' hredH hT').coroot ⟨r c, hrΦ c⟩ := fun c =>
    reductiveRootDatum_coroot_eq_of_mapsTo I' hredH hT' _ rfl hrat (hrΦ c) (by rw [hyr, h2]) fun x hx =>
      hq.reflection_mem P hσ hle hT' hS (i := sec c) (y := y c) (fun χ => by rw [hy, hsec]) hx
  -- the base
  have : (reductiveRootDatum I' hredH hT').IsCrystallographic := isCrystallographic_reductiveRootDatum I' hredH hT'
  have : Finite (rootSet I' hT'.isTorus) := finite_rootSet_subtype I' hT'
  set R := reductiveRootDatum I' hredH hT' with hR
  let sIdx : Fin t.rank → rootSet I' hT'.isTorus := fun c => ⟨r c, hrΦ c⟩
  have hinj : Function.Injective sIdx := fun c d h => hli.injective (congrArg Subtype.val h)
  let s : Finset (rootSet I' hT'.isTorus) := Finset.univ.image sIdx
  have hscoe : (s : Set (rootSet I' hT'.isTorus)) = sIdx '' Set.univ := by simp [s]
  have hpair : ∀ c d, R.pairingIn ℤ (sIdx c) (sIdx d) = t.cartanMatrix c d := fun c d => by
    have h1 : R.pairingIn ℤ (sIdx c) (sIdx d) = R.pairing (sIdx c) (sIdx d) := by
      have := R.algebraMap_pairingIn ℤ (sIdx c) (sIdx d)
      simpa using this
    rw [h1, reductiveRootDatum_pairing_eq_coroot_root, ← hyr, hcor]; rfl
  have hroots : Set.range r ⊆ R.root '' (s : Set (rootSet I' hT'.isTorus)) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨sIdx c, by simp [s], rfl⟩
  have hcoroots : Set.range y ⊆ R.coroot '' (s : Set (rootSet I' hT'.isTorus)) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨sIdx c, by simp [s], (hcor c).symm⟩
  have h₀ : LinearIndepOn ℤ R.root (s : Set (rootSet I' hT'.isTorus)) := by
    rw [hscoe]
    refine LinearIndepOn.image_of_comp sIdx R.root ?_
    have : LinearIndependent ℤ (R.root ∘ sIdx) := hli
    exact this.linearIndepOn_univ
  have h₁ : (s : Set (rootSet I' hT'.isTorus)).Pairwise fun i j => R.pairingIn ℤ i j ≤ 0 := by
    intro i hi j hj hij
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
    rw [hpair]
    exact hoff c d fun h => hij (by rw [h])
  have h₂ : ∀ i, R.coroot i ∈ Submodule.span ℤ (R.coroot '' (s : Set (rootSet I' hT'.isTorus))) := fun i =>
    Submodule.span_mono hcoroots (hq.mem_span_orbitForms hsc (fixedRes hle) hsurj (res_ψ P hσ hle hT') y hy _)
  have h₃ : ∀ i, R.root i ∈ Submodule.span ℤ (R.root '' (s : Set (rootSet I' hT'.isTorus))) := fun i => by
    obtain ⟨δ, hδ, h⟩ := exists_root_res_eq hT.isTorus hT'.isTorus hle i.2
    refine Submodule.span_mono hroots ?_
    change i.1 ∈ _
    rw [← h]
    exact hspan δ hδ
  let b' := RootPairing.Base.mkOfPairwiseLEZero R h₀ h₁ h₂ h₃
  have hb : b'.support = s := RootPairing.Base.mkOfPairwiseLEZero_support R h₀ h₁ h₂ h₃
  let f : Fin t.rank → b'.support := fun c => ⟨sIdx c, by rw [hb]; simp [s]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a c h => hinj (congrArg Subtype.val h), fun x => ?_⟩
    have hx : x.1 ∈ s := hb ▸ x.2
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨b', Equiv.ofBijective f hf, ?_⟩
  ext c d
  exact hpair c d

end IsFold

end GroupScheme
end AlgebraicGeometry
