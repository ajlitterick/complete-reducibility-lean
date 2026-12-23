/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Isomorphism.Graph
import ReductiveReps.Isomorphism.RegularHom
import AlgGroups.Structure.Cited.CitedIsomorphism

/-!
# The isomorphism theorem for simply connected groups

* `exists_bialgEquiv_of_baseIso`: two simply connected groups `G = Spec A` and `G' = Spec A'` over `k = k̄` with an isomorphism `D` of their character
  lattices matching simple roots and simple coroots are isomorphic, by an isomorphism which carries `T` onto `T'`, induces `D.ψ` on the characters and
  maps `x_α(a)` to `x_{ψα}(a)` for the simple roots `α`.
* `exists_baseIso`: such an isomorphism of character lattices exists if the two groups are simply connected with the same Cartan matrix.
* `isomorphismTheoremSC`: the statement `IsomorphismTheoremSC k` holds.

Reference: T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Theorem 9.6.2; the proof follows R. Steinberg, *The isomorphism and isogeny theorems for
reductive algebraic groups*, J. Algebra 216 (1999), 366-383.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A'] {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  {hred' : IsReductive k (Spec[k] A')} {hT' : IsMaxTorusIdeal k A' I'}
  {b : (reductiveRootDatum I hred hT).Base} {b' : (reductiveRootDatum I' hred' hT').Base}

section Points

variable (D : BaseIso b b') (P : Pinning b) (P' : Pinning b') {θ : WithConv (A →ₐ[k] k) →* WithConv (A' →ₐ[k] k)}
  (hx : ∀ i a, θ (P.x i a) = P'.x (D.e i) a) (hy : ∀ i a, θ (P.y i a) = P'.y (D.e i) a)

include hx hy

theorem map_γ (i : b.support) (s : kˣ) : θ (cocharEval (k := k) (P.γ i) s) = cocharEval (k := k) (P'.γ (D.e i)) s := by
  rw [← steinM_mul_inv_steinM_one I hred hT i.1.2 (P.c i) (P.mem i) (P.mk_eq i) (P.hγ i) (P.coroot i) s,
    ← steinM_mul_inv_steinM_one I' hred' hT' (D.e i).1.2 (P'.c _) (P'.mem _) (P'.mk_eq _) (P'.hγ _) (P'.coroot _) s]
  have h : ∀ t : k, θ (steinM I hred hT i.1.2 (P.c i) t) = steinM I' hred' hT' (D.e i).1.2 (P'.c (D.e i)) t := fun t => by
    change θ (P.x i t * P.y i (-t⁻¹) * P.x i t) = P'.x _ t * P'.y _ (-t⁻¹) * P'.x _ t
    rw [map_mul, map_mul, hx, hy]
  rw [map_mul, map_inv, h, h]

/-- The homomorphism of the groups of points on the torus. -/
theorem map_torus (hsc : IsSimplyConnected I hred hT) (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    ∃ ht' : ∀ a ∈ I', (θ t).ofConv a = 0, ∀ χ, torusPtChar I' (θ t) ht' (Multiplicative.ofAdd χ) = torusPtChar I t ht (Multiplicative.ofAdd (D.ψ.symm χ)) := by
  have h : t ∈ (torusGraph D.ψ).comap ((MonoidHom.id _).prod θ) := by
    refine P.torus_mem_of_γ_mem hsc _ (fun i s => ?_) ht
    refine ⟨cocharEval_kills I _ (P.hγ i) _, ?_, fun χ => ?_⟩
    · change ∀ a ∈ I', (θ _).ofConv a = 0
      rw [map_γ D P P' hx hy]; exact cocharEval_kills I' _ (P'.hγ _) _
    · change _ = torusPtChar I' (θ (cocharEval (k := k) (P.γ i) s)) _ _
      simp only [map_γ D P P' hx hy]
      exact (P.torusPtChar_γ i _ χ).trans ((congrArg _ (D.coroot i χ).symm).trans (P'.torusPtChar_γ (D.e i) _ (D.ψ χ)).symm)
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h2, fun χ => by have h4 := h3 (D.ψ.symm χ); rw [AddEquiv.apply_symm_apply] at h4; exact h4.symm⟩

/-- The homomorphism of the groups of points on the root subgroups. -/
theorem map_rootPt (β : CharLattice k I) (hβ : β ∈ rootSet I hT.isTorus) :
    ∃ β', ∃ hβ' : β' ∈ rootSet I' hT'.isTorus, ∃ d : k, ∀ a, θ (rootPt I hred hT hβ a) = rootPt I' hred' hT' hβ' (d * a) := by
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  let q : ∀ β : CharLattice k I, β ∈ rootSet I hT.isTorus → Prop := fun β hβ =>
    ∃ β', ∃ hβ' : β' ∈ rootSet I' hT'.isTorus, ∃ d : k, ∀ a, θ (rootPt I hred hT hβ a) = rootPt I' hred' hT' hβ' (d * a)
  let p : rootSet I hT.isTorus → Prop := fun i => q i.1 i.2 ∧ q (-i.1) (neg_mem_rootSet I hred hT i.2)
  have hn : ∀ j, θ (P.n j).1 = (P'.n (D.e j)).1 := fun j => by rw [P.n_eq, P'.n_eq, map_mul, map_mul, hx, hy]
  have hrefl : ∀ (j : b.support) {β β₁ : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) (hβ₁ : β₁ ∈ rootSet I hT.isTorus),
      (weylRootDatum I hred hT).s j.1.1 • β = β₁ → q β hβ → q β₁ hβ₁ := by
    rintro j β β₁ hβ hβ₁ h ⟨β', hβ', d, hd⟩
    obtain ⟨r, hr, hconj⟩ := exists_conj_rootPt_of_smul_eq I hred hT hβ hβ₁ (P.n j) (by rw [← h, ← P.mk_eq j]; rfl)
    obtain ⟨r', -, hconj'⟩ := exists_conj_rootPt_smul I' hred' hT' hβ' (P'.n (D.e j))
    refine ⟨_, smul_mem_rootSet I' hT'.isTorus (QuotientGroup.mk (P'.n (D.e j)) : WeylGroup k I') hβ', r' * (d * r⁻¹), fun a => ?_⟩
    have h4 := hconj (r⁻¹ * a)
    rw [mul_inv_cancel_left₀ hr] at h4
    rw [← h4, map_mul, map_mul, map_inv, hn, hd, hconj', mul_assoc, mul_assoc]
  have key : ∀ i, b.IsPos i → p i := fun i hi => by
    refine hi.induction_on_reflect (p := p) (fun i hi => ⟨?_, ?_⟩) fun i j hi hj => ?_
    · exact ⟨_, (D.e ⟨i, hi⟩).1.2, 1, fun a => by rw [one_mul]; exact hx ⟨i, hi⟩ a⟩
    · refine ⟨_, neg_mem_rootSet I' hred' hT' (D.e ⟨i, hi⟩).1.2, P'.c (D.e ⟨i, hi⟩) * (P.c ⟨i, hi⟩)⁻¹, fun a => ?_⟩
      have h := hy ⟨i, hi⟩ ((P.c ⟨i, hi⟩)⁻¹ * a)
      change θ (rootPt I hred hT _ (P.c ⟨i, hi⟩ * ((P.c ⟨i, hi⟩)⁻¹ * a))) = rootPt I' hred' hT' _ (_ * (_ * a)) at h
      rwa [mul_inv_cancel_left₀ (P.c_ne _), ← mul_assoc] at h
    · exact ⟨hrefl ⟨j, hj⟩ i.2 _ rfl hi.1, hrefl ⟨j, hj⟩ (neg_mem_rootSet I hred hT i.2) _ (by rw [smul_neg]; rfl) hi.2⟩
  rcases isPos_or_neg (b := b) ⟨β, hβ⟩ with h | h
  · exact (key _ h).1
  · obtain ⟨β', hβ', d, hd⟩ := (key _ h).2
    exact ⟨β', hβ', d, fun a => by rw [← hd a, rootPt_congr_root I hred hT (neg_neg β) _ hβ]⟩

end Points

/-- **The isomorphism theorem for simply connected groups** (Springer 9.6.2), with pinnings: an isomorphism of character lattices matching the simple roots and
the simple coroots comes from an isomorphism `G ≃ G'`, which can be chosen compatible with given pinnings. -/
theorem exists_bialgEquiv_of_baseIso (D : BaseIso b b') (P : Pinning b) (P' : Pinning b') (hsc : IsSimplyConnected I hred hT)
    (hsc' : IsSimplyConnected I' hred' hT') : ∃ E : A' ≃ₐc[k] A, (∀ f, f ∈ I' ↔ E f ∈ I) ∧
      (∀ i a f, (P.x i a).ofConv (E f) = (P'.x (D.e i) a).ofConv f) ∧ (∀ i a f, (P.y i a).ofConv (E f) = (P'.y (D.e i) a).ofConv f) ∧
      ∀ t (ht : ∀ a ∈ I, t.ofConv a = 0) t' (ht' : ∀ a ∈ I', t'.ofConv a = 0), (∀ f, t.ofConv (E f) = t'.ofConv f) →
        ∀ χ, torusPtChar I' t' ht' (Multiplicative.ofAdd (D.ψ χ)) = torusPtChar I t ht (Multiplicative.ofAdd χ) := by
  obtain ⟨θ, hx, hy⟩ := exists_pointsEquiv D P P' hsc hsc'
  have hx' : ∀ i a, θ.symm (P'.x i a) = P.x (D.symm.e i) a := fun i a => by
    rw [MulEquiv.symm_apply_eq, hx]; exact (congrArg (fun j => P'.x j a) (D.e.apply_symm_apply i)).symm
  have hy' : ∀ i a, θ.symm (P'.y i a) = P.y (D.symm.e i) a := fun i a => by
    rw [MulEquiv.symm_apply_eq, hy]; exact (congrArg (fun j => P'.y j a) (D.e.apply_symm_apply i)).symm
  have hT1 := map_torus D P P' (θ := θ.toMonoidHom) hx hy hsc
  have hT2 := map_torus D.symm P' P (θ := θ.symm.toMonoidHom) hx' hy' hsc'
  obtain ⟨F, hF⟩ := exists_bialgHom_of_rootPt hred hT hred' hT' θ.toMonoidHom D.ψ.symm hT1 (map_rootPt D P P' hx hy)
  obtain ⟨F', hF'⟩ := exists_bialgHom_of_rootPt hred' hT' hred hT θ.symm.toMonoidHom D.symm.ψ.symm hT2 (map_rootPt D.symm P' P hx' hy')
  have h1 : ∀ f, F' (F f) = f := fun f => sub_eq_zero.1 (eq_zero_of_forall_ofConv (k := k) fun x => by
    rw [map_sub, hF', hF]
    change (θ (θ.symm x)).ofConv f - _ = 0
    rw [MulEquiv.apply_symm_apply, sub_self])
  have h2 : ∀ f, F (F' f) = f := fun f => sub_eq_zero.1 (eq_zero_of_forall_ofConv (k := k) fun x => by
    rw [map_sub, hF, hF']
    change (θ.symm (θ x)).ofConv f - _ = 0
    rw [MulEquiv.symm_apply_apply, sub_self])
  have hv : ∀ (J : Ideal A) [IsDomain (A ⧸ J)] f, f ∈ J ↔ ∀ t : WithConv (A →ₐ[k] k), (∀ a ∈ J, t.ofConv a = 0) → t.ofConv f = 0 := fun J _ f => by
    refine ⟨fun hf t ht => ht f hf, fun h => Ideal.Quotient.eq_zero_iff_mem.1 (IsNilpotent.eq_zero ?_)⟩
    have : Algebra.FiniteType k (A ⧸ J) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
    exact isNilpotent_of_forall_algHom_eq_zero (k := k) fun χ => h (WithConv.toConv (χ.comp (Ideal.Quotient.mkₐ k J))) fun a ha => by
      change χ (Ideal.Quotient.mk J a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  have hv' : ∀ (J : Ideal A') [IsDomain (A' ⧸ J)] f, f ∈ J ↔ ∀ t : WithConv (A' →ₐ[k] k), (∀ a ∈ J, t.ofConv a = 0) → t.ofConv f = 0 := fun J _ f => by
    refine ⟨fun hf t ht => ht f hf, fun h => Ideal.Quotient.eq_zero_iff_mem.1 (IsNilpotent.eq_zero ?_)⟩
    have : Algebra.FiniteType k (A' ⧸ J) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
    exact isNilpotent_of_forall_algHom_eq_zero (k := k) fun χ => h (WithConv.toConv (χ.comp (Ideal.Quotient.mkₐ k J))) fun a ha => by
      change χ (Ideal.Quotient.mk J a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  refine ⟨BialgEquiv.ofBijective F (Function.bijective_iff_has_inverse.2 ⟨F', h1, h2⟩), fun f => ⟨fun hf => ?_, fun hf => ?_⟩, fun i a f => ?_, fun i a f => ?_,
    fun t ht t' ht' h χ => ?_⟩
  · refine (hv I _).2 fun t ht => ?_
    obtain ⟨ht', -⟩ := hT1 t ht
    exact (hF t f).trans (ht' f hf)
  · refine (hv' I' _).2 fun t ht => ?_
    obtain ⟨ht', -⟩ := hT2 t ht
    have h3 := ht' _ hf
    change (θ.symm t).ofConv (F f) = 0 at h3
    rw [hF] at h3
    change (θ (θ.symm t)).ofConv f = 0 at h3
    rwa [MulEquiv.apply_symm_apply] at h3
  · exact (hF _ f).trans (congrArg (fun z : WithConv (A' →ₐ[k] k) => z.ofConv f) (hx i a))
  · exact (hF _ f).trans (congrArg (fun z : WithConv (A' →ₐ[k] k) => z.ofConv f) (hy i a))
  · obtain rfl : t' = θ t := WithConv.ofConv_injective (AlgHom.ext fun f => (h f).symm.trans (hF t f))
    obtain ⟨ht₁, h3⟩ := hT1 t ht
    have h4 := h3 (D.ψ χ)
    rw [AddEquiv.symm_apply_apply] at h4
    exact h4

/-- Two simply connected groups with the same Cartan matrix have isomorphic character lattices, with matching simple roots and coroots. -/
theorem exists_baseIso (hsc : IsSimplyConnected I hred hT) (hsc' : IsSimplyConnected I' hred' hT') (e : b.support ≃ b'.support)
    (he : ∀ i j, b.cartanMatrix i j = b'.cartanMatrix (e i) (e j)) : ∃ D : BaseIso b b', D.e = e := by
  have := finite_rootSet_subtype I hT
  have := finite_rootSet_subtype I' hT'
  let L : CharLattice k I →+ (b.support → ℤ) := AddMonoidHom.pi fun i => (weylRootDatum I hred hT).coroot i.1.1
  let L' : CharLattice k I' →+ (b.support → ℤ) := AddMonoidHom.pi fun i => (weylRootDatum I' hred' hT').coroot (e i).1.1
  have hL : Function.Bijective L := by
    refine ⟨(injective_iff_map_eq_zero L).2 fun x hx => ?_, fun c => ?_⟩
    · exact eq_zero_of_labels_of_isSemisimple (b := b) (eq_zero_of_coroot_eq_zero_of_isSimplyConnected I hred hT hsc) fun i hi => congrFun hx ⟨i, hi⟩
    · obtain ⟨x, hx⟩ := HasFundamental.of_isSimplyConnected (b := b) hsc c
      exact ⟨x, funext hx⟩
  have hL' : Function.Bijective L' := by
    refine ⟨(injective_iff_map_eq_zero L').2 fun x hx => ?_, fun c => ?_⟩
    · refine eq_zero_of_labels_of_isSemisimple (b := b') (eq_zero_of_coroot_eq_zero_of_isSimplyConnected I' hred' hT' hsc') fun i hi => ?_
      have h := congrFun hx (e.symm ⟨i, hi⟩)
      change (weylRootDatum I' hred' hT').coroot (e (e.symm ⟨i, hi⟩)).1.1 x = 0 at h
      rwa [Equiv.apply_symm_apply] at h
    · obtain ⟨x, hx⟩ := HasFundamental.of_isSimplyConnected (b := b') hsc' fun i => c (e.symm i)
      exact ⟨x, funext fun i => (hx (e i)).trans (by rw [Equiv.symm_apply_apply])⟩
  let ψ := (AddEquiv.ofBijective L hL).trans (AddEquiv.ofBijective L' hL').symm
  have hψ : ∀ x, L' (ψ x) = L x := fun x => (AddEquiv.ofBijective L' hL').apply_symm_apply (L x)
  exact ⟨⟨ψ, e, fun i => hL'.1 (by
    rw [hψ]
    refine funext fun j => ?_
    have h := he i j
    rw [RootPairing.Base.cartanMatrix_eq_pairing, RootPairing.Base.cartanMatrix_eq_pairing] at h
    exact h), fun i χ => congrFun (hψ χ) i⟩, rfl⟩

/-- **The isomorphism theorem for simply connected groups**: `IsomorphismTheoremSC k` holds for every algebraically closed field `k`. -/
theorem isomorphismTheoremSC (k : Type u) [Field k] [IsAlgClosed k] : IsomorphismTheoremSC k := by
  intro A₁ _ _ _ _ A₂ _ _ _ _ hred₁ hred₂ I₁ _ _ I₂ _ _ hT₁ hT₂ t hsc₁ ht₁ hsc₂ ht₂
  obtain ⟨b₁, e₁, h₁⟩ := ht₁
  obtain ⟨b₂, e₂, h₂⟩ := ht₂
  obtain ⟨D, -⟩ := exists_baseIso (b := b₂) (b' := b₁) hsc₂ hsc₁ (e₂.symm.trans e₁) fun i j => by
    have h3 := congrFun (congrFun (h₂.trans h₁.symm) (e₂.symm i)) (e₂.symm j)
    simpa using h3
  obtain ⟨P₁⟩ := Pinning.nonempty b₁
  obtain ⟨P₂⟩ := Pinning.nonempty b₂
  obtain ⟨E, hE, -⟩ := exists_bialgEquiv_of_baseIso D P₂ P₁ hsc₂ hsc₁
  exact ⟨E, hE⟩

end GroupScheme
end AlgebraicGeometry
