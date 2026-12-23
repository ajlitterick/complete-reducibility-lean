/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Kempf.RationalRep

/-!
# Functions vanishing on the boundary of an orbit

`G = Spec A` is a connected affine algebraic group over `k = k̄` acting by simultaneous conjugation on `ι → G(k)`, for any (possibly infinite) index
type `ι`. The regular functions on `ι → G(k)` are the polynomials in the coordinates `x ↦ a(x i)`, `a ∈ A`, `i ∈ ι` (`tupleFun`).

* `exists_ne_zero_forall_map_ne_top`: for `B ⊆ C` domains, `C` of finite type over `B`, there is `b ≠ 0` in `B` such that `𝔪 C ≠ C` for all prime ideals
  `𝔪 ∌ b` of `B`; that is, the image of `Spec C` contains a nonempty open set.
* `exists_tupleFun_boundary`: orbits are open in their closure: some regular function is nonzero at `v` and vanishes on the closure of the orbit of `v` minus
  the orbit.
* `exists_rationalRep_boundary`: a rational representation `ρ` with an equivariant map `ev` such that `ev v ≠ 0` and `ev` vanishes on the boundary of the
  orbit of `v`.
-/

universe u v

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

/-- **The image of a dominant morphism of finite type contains a nonempty open set.** -/
theorem exists_ne_zero_forall_map_ne_top {B C : Type*} [CommRing B] [IsDomain B] [CommRing C] [IsDomain C] [Algebra B C] [Algebra.FiniteType B C]
    (hinj : Function.Injective (algebraMap B C)) :
    ∃ b : B, b ≠ 0 ∧ ∀ 𝔪 : Ideal B, 𝔪.IsPrime → b ∉ 𝔪 → 𝔪.map (algebraMap B C) ≠ ⊤ := by
  classical
  let K := FractionRing B
  have hinj' : Function.Injective (Algebra.linearMap B C) := hinj
  have : Nontrivial (K ⊗[B] C) := by
    have h1 : Function.Injective (LinearMap.lTensor K (Algebra.linearMap B C)) := Module.Flat.lTensor_preserves_injective_linearMap _ hinj'
    have : Nontrivial (K ⊗[B] B) := (TensorProduct.rid B K).toEquiv.nontrivial
    exact h1.nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (K ⊗[B] C)
  let F := (K ⊗[B] C) ⧸ M
  let _ : Field F := Ideal.Quotient.field M
  have : Algebra.FiniteType K F := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K M) (Ideal.Quotient.mkₐ_surjective K M)
  have : Module.Finite K F := finite_of_finite_type_of_isJacobsonRing K F
  let j : C →ₐ[B] F := ((Ideal.Quotient.mkₐ K M).restrictScalars B).comp Algebra.TensorProduct.includeRight
  have hBF : Function.Injective (algebraMap B F) := by
    rw [IsScalarTower.algebraMap_eq B K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective B K)
  have halg : ∀ x : F, IsAlgebraic B x := fun x => (IsFractionRing.isAlgebraic_iff B K F).2 (Algebra.IsAlgebraic.isAlgebraic x)
  let C₀ := integralClosure B F
  -- a common denominator for the generators of `C`
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := B) (A := C)
  have h1 : ∀ x : C, ∃ y : B, y ≠ 0 ∧ y • j x ∈ C₀ := fun x => by
    obtain ⟨y, hy, h⟩ := (halg (j x)).exists_integral_multiple
    exact ⟨y, hy, h⟩
  choose y hy0 hy using h1
  let b := ∏ x ∈ s, y x
  have hmem : ∀ x : C, ∃ N : ℕ, b ^ N • j x ∈ C₀ := by
    intro x
    have hx : x ∈ Algebra.adjoin B (s : Set C) := hs ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨1, ?_⟩
      rw [pow_one, show b = (∏ z ∈ s.erase x, y z) * y x from (Finset.prod_erase_mul s y hx).symm, mul_smul]
      exact C₀.smul_mem (hy x) _
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_smul, AlgHom.commutes]; exact C₀.algebraMap_mem r⟩
    | add x z _ _ hx hz =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨N', hN'⟩ := hz
      refine ⟨N + N', ?_⟩
      rw [map_add, smul_add]
      refine C₀.add_mem ?_ ?_
      · rw [add_comm N N', pow_add, mul_smul]; exact C₀.smul_mem hN _
      · rw [pow_add, mul_smul]; exact C₀.smul_mem hN' _
    | mul x z _ _ hx hz =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨N', hN'⟩ := hz
      refine ⟨N + N', ?_⟩
      rw [map_mul, pow_add, ← smul_mul_smul_comm]
      exact C₀.mul_mem hN hN'
  refine ⟨b, Finset.prod_ne_zero_iff.2 fun x _ => hy0 x, fun 𝔪 h𝔪 hb htop => hb ?_⟩
  -- lying over for the integral extension `B ⊆ C₀`
  have hint : Algebra.IsIntegral B C₀ := inferInstance
  obtain ⟨Q, hQ, hQ𝔪⟩ : ∃ Q : Ideal C₀, Q.IsPrime ∧ Q.comap (algebraMap B C₀) = 𝔪 := by
    refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔪 ?_
    have : RingHom.ker (algebraMap B C₀) = ⊥ := by
      rw [← RingHom.injective_iff_ker_eq_bot]
      intro p q hpq
      exact hBF (congrArg Subtype.val hpq)
    rw [this]; exact bot_le
  have key : ∀ x ∈ 𝔪.map (algebraMap B C), ∃ (N : ℕ) (h : b ^ N • j x ∈ C₀), (⟨_, h⟩ : C₀) ∈ Q := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      have h2 : j (algebraMap B C m) = algebraMap B F m := j.commutes m
      refine ⟨0, by rw [pow_zero, one_smul, h2]; exact C₀.algebraMap_mem m, ?_⟩
      rw [← hQ𝔪] at hm
      convert (Ideal.mem_comap.1 hm) using 1
      ext
      change b ^ 0 • j (algebraMap B C m) = algebraMap B F m
      rw [pow_zero, one_smul, h2]
    | zero => exact ⟨0, by simp, by convert Q.zero_mem using 1; ext; simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨N, hN, h3⟩ := hx
      obtain ⟨N', hN', h4⟩ := hz
      have e : b ^ (N + N') • j (x + z) = b ^ N' • (b ^ N • j x) + b ^ N • (b ^ N' • j z) := by
        rw [map_add, smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm N' N]
      refine ⟨N + N', e ▸ C₀.add_mem (C₀.smul_mem hN _) (C₀.smul_mem hN' _), ?_⟩
      convert Q.add_mem (Submodule.smul_of_tower_mem Q (b ^ N') h3) (Submodule.smul_of_tower_mem Q (b ^ N) h4) using 1
      ext
      exact e
    | smul c x _ hx =>
      obtain ⟨N, hN, h3⟩ := hx
      obtain ⟨N', hN'⟩ := hmem c
      have e : b ^ (N' + N) • j (c • x) = (b ^ N' • j c) * (b ^ N • j x) := by
        rw [smul_eq_mul, map_mul, pow_add, ← smul_mul_smul_comm]
      refine ⟨N' + N, e ▸ C₀.mul_mem hN' hN, ?_⟩
      convert Q.mul_mem_left ⟨_, hN'⟩ h3 using 1
      ext
      exact e
  obtain ⟨N, h, h5⟩ := key 1 (htop ▸ Submodule.mem_top)
  have h6 : b ^ N ∈ 𝔪 := by
    rw [← hQ𝔪, Ideal.mem_comap]
    convert h5 using 1
    ext
    change algebraMap B F (b ^ N) = b ^ N • j 1
    rw [map_one, Algebra.smul_def, mul_one]
  exact h𝔪.mem_of_pow_mem N h6

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section Tuples

variable {ι : Type v}

/-- Simultaneous conjugation on `ι → G(k)`. -/
noncomputable def conjTuples (ι : Type v) : WithConv (A →ₐ[k] k) →* Equiv.Perm (ι → WithConv (A →ₐ[k] k)) where
  toFun g := Equiv.piCongrRight fun _ => (MulAut.conj g).toEquiv
  map_one' := by ext x i : 2; simp
  map_mul' g h := by ext x i : 2; simp

@[simp] lemma conjTuples_apply (g : WithConv (A →ₐ[k] k)) (x : ι → WithConv (A →ₐ[k] k)) (i : ι) : conjTuples ι g x i = g * x i * g⁻¹ := rfl

variable (k A ι) in
/-- The regular functions on `ι → G(k)`. -/
def tupleFun : Subalgebra k ((ι → WithConv (A →ₐ[k] k)) → k) :=
  Algebra.adjoin k (Set.range fun p : ι × A => fun x => (x p.1).ofConv p.2)

lemma coord_mem_tupleFun (i : ι) (a : A) : (fun x : ι → WithConv (A →ₐ[k] k) => (x i).ofConv a) ∈ tupleFun k A ι :=
  Algebra.subset_adjoin ⟨(i, a), rfl⟩

private lemma ofConv_conj (g y : WithConv (A →ₐ[k] k)) (a : A) : (g * y * g⁻¹).ofConv a = y.ofConv (conjAlgEquiv g a) := by
  rw [conjAlgEquiv_apply]
  have h1 : ∀ (x z : WithConv (A →ₐ[k] k)) (b : A), (x * z).ofConv b = z.ofConv (leftTransAlgHom x b) := fun x z b => by
    let 𝓡 := Coalgebra.Repr.arbitrary k b
    change _ = z.ofConv ((leftTransAlgHom x).toLinearMap b)
    rw [leftTransAlgHom_toLinearMap, AlgHom.convMul_apply]
    simp only [LinearMap.comp_apply]
    rw [← 𝓡.eq]
    simp
  have h2 : ∀ (x z : WithConv (A →ₐ[k] k)) (b : A), (x * z).ofConv b = x.ofConv (rightTransAlgHom z b) := fun x z b => by
    let 𝓡 := Coalgebra.Repr.arbitrary k b
    change _ = x.ofConv ((rightTransAlgHom z).toLinearMap b)
    rw [rightTransAlgHom_toLinearMap, AlgHom.convMul_apply]
    simp only [LinearMap.comp_apply]
    rw [← 𝓡.eq]
    simp [mul_comm]
  rw [h2, h1]

lemma tupleFun_conj_mem {f : (ι → WithConv (A →ₐ[k] k)) → k} (hf : f ∈ tupleFun k A ι) (g : WithConv (A →ₐ[k] k)) :
    (fun x => f (conjTuples ι g x)) ∈ tupleFun k A ι := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, a⟩, rfl⟩ := hf
    simp only [conjTuples_apply, ofConv_conj]
    exact coord_mem_tupleFun i _
  | algebraMap r => exact (tupleFun k A ι).algebraMap_mem r
  | add f f' _ _ h h' => exact (tupleFun k A ι).add_mem h h'
  | mul f f' _ _ h h' => exact (tupleFun k A ι).mul_mem h h'

/-- `f(g x g⁻¹) = ∑ c_j(g) f_j(x)`, with `s = ∑ c_j ⊗ f_j`. -/
lemma exists_tensor_eq {f : (ι → WithConv (A →ₐ[k] k)) → k} (hf : f ∈ tupleFun k A ι) :
    ∃ s : A ⊗[k] ((ι → WithConv (A →ₐ[k] k)) → k), ∀ (g : WithConv (A →ₐ[k] k)) x,
      f (conjTuples ι g x) = Algebra.TensorProduct.productMap g.ofConv (Pi.evalAlgHom k (fun _ => k) x) s := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, a⟩, rfl⟩ := hf
    let 𝓡 := Coalgebra.Repr.arbitrary k a
    let 𝓛 := fun j => Coalgebra.Repr.arbitrary k (𝓡.left j)
    refine ⟨∑ j ∈ 𝓡.index, ∑ l ∈ (𝓛 j).index,
      (HopfAlgebra.antipode k (𝓡.right j) * (𝓛 j).left l) ⊗ₜ fun x => (x i).ofConv ((𝓛 j).right l), fun g x => ?_⟩
    have h1 : rightTransAlgHom g⁻¹ a = ∑ j ∈ 𝓡.index, g.ofConv (HopfAlgebra.antipode k (𝓡.right j)) • 𝓡.left j := by
      change (rightTransAlgHom g⁻¹).toLinearMap a = _
      rw [rightTransAlgHom_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply, ← 𝓡.eq, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; rfl
    have h2 : ∀ j, leftTransAlgHom g (𝓡.left j) = ∑ l ∈ (𝓛 j).index, g.ofConv ((𝓛 j).left l) • (𝓛 j).right l := fun j => by
      change (leftTransAlgHom g).toLinearMap (𝓡.left j) = _
      rw [leftTransAlgHom_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply, ← (𝓛 j).eq, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp
    change (conjTuples ι g x i).ofConv a = _
    rw [conjTuples_apply, ofConv_conj, conjAlgEquiv_apply, h1, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, h2, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Algebra.TensorProduct.productMap_apply_tmul, map_mul, smul_smul, smul_eq_mul]
    rfl
  | algebraMap r => exact ⟨algebraMap k _ r, fun g x => by rw [AlgHom.commutes]; rfl⟩
  | add f f' _ _ h h' =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨s', hs'⟩ := h'
    exact ⟨s + s', fun g x => by rw [map_add, ← hs, ← hs']; rfl⟩
  | mul f f' _ _ h h' =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨s', hs'⟩ := h'
    exact ⟨s * s', fun g x => by rw [map_mul, ← hs, ← hs']; rfl⟩

lemma exists_regular_orbitMap {f : (ι → WithConv (A →ₐ[k] k)) → k} (hf : f ∈ tupleFun k A ι) (x : ι → WithConv (A →ₐ[k] k)) :
    ∃ a : A, ∀ g : WithConv (A →ₐ[k] k), f (conjTuples ι g x) = g.ofConv a := by
  obtain ⟨s, hs⟩ := exists_tensor_eq hf
  refine ⟨Algebra.TensorProduct.productMap (AlgHom.id k A) ((Algebra.ofId k A).comp (Pi.evalAlgHom k (fun _ => k) x)) s, fun g => ?_⟩
  rw [hs]
  clear hs
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a f => simp [Algebra.ofId_apply]
  | add s t hs ht => rw [map_add, map_add, map_add, ← hs, ← ht]

/-- The span of the translates of a regular function is finite-dimensional. -/
lemma finiteDimensional_span_conj {f : (ι → WithConv (A →ₐ[k] k)) → k} (hf : f ∈ tupleFun k A ι) :
    FiniteDimensional k (Submodule.span k (Set.range fun g : WithConv (A →ₐ[k] k) => fun x => f (conjTuples ι g x))) := by
  obtain ⟨s, hs⟩ := exists_tensor_eq hf
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset s
  have : FiniteDimensional k (Submodule.span k ((fun p : A × ((ι → WithConv (A →ₐ[k] k)) → k) => p.2) '' (S : Set _))) :=
    FiniteDimensional.span_of_finite k (S.finite_toSet.image _)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ Submodule.span k ((fun p : A × ((ι → WithConv (A →ₐ[k] k)) → k) => p.2) '' (S : Set _)))
  rintro _ ⟨g, rfl⟩
  have : (fun x => f (conjTuples ι g x)) = ∑ p ∈ S, g.ofConv p.1 • p.2 := by
    funext x
    rw [hs, hS, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [Algebra.TensorProduct.productMap_apply_tmul]; rfl
  change (fun x => f (conjTuples ι g x)) ∈ _
  rw [this]
  exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)

variable [IsAlgClosed k] [Algebra.FiniteType k A]

private lemma eq_zero_of_forall_ofConv [_root_.IsReduced A] {a : A} (h : ∀ g : WithConv (A →ₐ[k] k), g.ofConv a = 0) : a = 0 := by
  have : _root_.IsReduced (A ⧸ (⊥ : Ideal A)) := isReduced_of_injective (RingEquiv.quotientBot A) (RingEquiv.quotientBot A).injective
  have h1 : Ideal.span {a} ≤ (⊥ : Ideal A) := le_of_forall_killsIdeal (k := k) _ _ fun g _ => (killsIdeal_span_iff _ _).2 fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact h g
  exact (Submodule.mem_bot A).1 (h1 (Ideal.mem_span_singleton_self a))

/-- `x` lies in the closure of the orbit of `v`. -/
def InOrbitClosure (v x : ι → WithConv (A →ₐ[k] k)) : Prop :=
  ∀ f ∈ tupleFun k A ι, (∀ g, f (conjTuples ι g v) = 0) → f x = 0

/-- **Orbits are open in their closure.** -/
theorem exists_tupleFun_boundary [IsDomain A] (v : ι → WithConv (A →ₐ[k] k)) :
    ∃ f ∈ tupleFun k A ι, f v ≠ 0 ∧ ∀ x, InOrbitClosure v x → (∀ g, x ≠ conjTuples ι g v) → f x = 0 := by
  classical
  -- `B` is the ring of functions on the closure of the orbit
  let B : Subalgebra k A :=
    { carrier := {a | ∃ f ∈ tupleFun k A ι, ∀ g : WithConv (A →ₐ[k] k), f (conjTuples ι g v) = g.ofConv a}
      mul_mem' := by
        rintro a b ⟨f, hf, h⟩ ⟨f', hf', h'⟩
        exact ⟨f * f', (tupleFun k A ι).mul_mem hf hf', fun g => by rw [map_mul, ← h, ← h']; rfl⟩
      add_mem' := by
        rintro a b ⟨f, hf, h⟩ ⟨f', hf', h'⟩
        exact ⟨f + f', (tupleFun k A ι).add_mem hf hf', fun g => by rw [map_add, ← h, ← h']; rfl⟩
      algebraMap_mem' := fun r => ⟨algebraMap k _ r, (tupleFun k A ι).algebraMap_mem r, fun g => by rw [AlgHom.commutes]; rfl⟩ }
  have : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_forall_map_ne_top (B := B) (C := A) Subtype.val_injective
  obtain ⟨f, hf, hfb⟩ := b.2
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : WithConv (A →ₐ[k] k), g₀.ofConv b.1 ≠ 0 := by
    by_contra! h
    exact hb0 (Subtype.ext (eq_zero_of_forall_ofConv h))
  have key : ∀ x, InOrbitClosure v x → (∀ g, x ≠ conjTuples ι g v) → f x = 0 := by
    intro x hx hne
    by_contra hfx
    choose F hF hFa using fun a : B => a.2
    have hwd : ∀ f ∈ tupleFun k A ι, ∀ a : B, (∀ g : WithConv (A →ₐ[k] k), f (conjTuples ι g v) = g.ofConv a.1) → f x = F a x := fun f hf a h => by
      have := hx (f - F a) ((tupleFun k A ι).sub_mem hf (hF a)) fun g => by rw [Pi.sub_apply, h, hFa, sub_self]
      exact sub_eq_zero.1 this
    let φ : B →ₐ[k] k := AlgHom.ofLinearMap
      { toFun := fun a => F a x
        map_add' := fun a a' => (hwd (F a + F a') ((tupleFun k A ι).add_mem (hF a) (hF a')) (a + a') fun g => by
          rw [Pi.add_apply, hFa, hFa]; exact (map_add _ _ _).symm).symm
        map_smul' := fun c a => (hwd (c • F a) ((tupleFun k A ι).smul_mem (hF a) c) (c • a) fun g => by
          rw [Pi.smul_apply, hFa]; exact (map_smul _ _ _).symm).symm }
      ((hwd 1 (one_mem _) 1 fun g => (map_one g.ofConv).symm).symm)
      (fun a a' => (hwd (F a * F a') ((tupleFun k A ι).mul_mem (hF a) (hF a')) (a * a') fun g => by
          rw [Pi.mul_apply, hFa, hFa]; exact (map_mul _ _ _).symm).symm)
    have hφ : ∀ a, φ a = F a x := fun a => rfl
    have hbφ : b ∉ RingHom.ker φ.toRingHom := fun h => hfx <| by
      rw [hwd f hf b hfb]; exact (RingHom.mem_ker.1 h : φ b = 0)
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (hb (RingHom.ker φ.toRingHom) (RingHom.ker_isPrime _) hbφ)
    let _ : Field (A ⧸ M) := Ideal.Quotient.field M
    have : Module.Finite k (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
    have hbij : Function.Bijective (algebraMap k (A ⧸ M)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e : k ≃ₐ[k] (A ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ M)) hbij
    let g : WithConv (A →ₐ[k] k) := toConv (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M))
    have hg : ∀ a : B, g.ofConv a.1 = φ a := fun a => by
      have h1 : (a.1 - algebraMap k A (φ a)) ∈ M := hle (Ideal.mem_map_of_mem _ (show a - algebraMap k B (φ a) ∈ RingHom.ker φ.toRingHom by
        rw [RingHom.mem_ker]
        change φ _ = 0
        rw [map_sub, AlgHom.commutes]; exact sub_self _))
      have h2 : g.ofConv (a.1 - algebraMap k A (φ a)) = 0 := by
        change e.symm (Ideal.Quotient.mk M _) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 h1, map_zero]
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
      exact h2
    refine hne g ?_
    funext i
    apply WithConv.ofConv_injective
    ext a
    obtain ⟨a', ha'⟩ := exists_regular_orbitMap (coord_mem_tupleFun i a) v
    have h1 := hwd _ (coord_mem_tupleFun i a) ⟨a', _, coord_mem_tupleFun i a, ha'⟩ ha'
    rw [← hφ, ← hg] at h1
    exact h1.trans (ha' g).symm
  -- translate, to be nonzero at `v`
  refine ⟨fun x => f (conjTuples ι g₀ x), tupleFun_conj_mem hf g₀, (hfb g₀).trans_ne hg₀, fun x hx hne => key _ ?_ ?_⟩
  · intro f' hf' h'
    refine hx _ (tupleFun_conj_mem hf' g₀) fun g => ?_
    have := h' (g₀ * g)
    rwa [map_mul] at this
  · intro g h
    refine hne (g₀⁻¹ * g) ?_
    rw [map_mul, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma InOrbitClosure.conj {v x : ι → WithConv (A →ₐ[k] k)} (h : InOrbitClosure v x) (g₀ : WithConv (A →ₐ[k] k)) :
    InOrbitClosure v (conjTuples ι g₀ x) := by
  intro f' hf' h'
  refine h _ (tupleFun_conj_mem hf' g₀) fun g => ?_
  have := h' (g₀ * g)
  rwa [map_mul] at this

/-- **A representation detecting the boundary of an orbit.** There are a rational representation `ρ` and a `G(k)`-equivariant map `ev` from `ι → G(k)`
to it, with regular coordinates, such that `ev v ≠ 0` and `ev x = 0` for all `x` in the closure of the orbit of `v` but not in the orbit. -/
theorem exists_rationalRep_boundary [IsDomain A] (v : ι → WithConv (A →ₐ[k] k)) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V) (ρ : Representation k (WithConv (A →ₐ[k] k)) V)
      (ev : (ι → WithConv (A →ₐ[k] k)) → V), IsRationalRep ρ ∧ (∀ g x, ρ g (ev x) = ev (conjTuples ι g x)) ∧
      (∀ Λ : Module.Dual k V, (fun x => Λ (ev x)) ∈ tupleFun k A ι) ∧ ev v ≠ 0 ∧
      ∀ x, InOrbitClosure v x → (∀ g, x ≠ conjTuples ι g v) → ev x = 0 := by
  obtain ⟨f, hf, hfv, hf0⟩ := exists_tupleFun_boundary v
  let F := Submodule.span k (Set.range fun g : WithConv (A →ₐ[k] k) => fun x => f (conjTuples ι g x))
  have : FiniteDimensional k F := finiteDimensional_span_conj hf
  have hF : F ≤ Subalgebra.toSubmodule (tupleFun k A ι) := Submodule.span_le.2 <| by
    rintro _ ⟨g, rfl⟩
    exact tupleFun_conj_mem hf g
  have hstab : ∀ g, ∀ f' ∈ F, (fun x => f' (conjTuples ι g x)) ∈ F := by
    intro g f' hf'
    induction hf' using Submodule.span_induction with
    | mem f' h =>
      obtain ⟨h, rfl⟩ := h
      refine Submodule.subset_span ⟨h * g, ?_⟩
      funext x
      change f (conjTuples ι (h * g) x) = f (conjTuples ι h (conjTuples ι g x))
      rw [map_mul]; rfl
    | zero => exact F.zero_mem
    | add f₁ f₂ _ _ h₁ h₂ => exact F.add_mem h₁ h₂
    | smul c f₁ _ h₁ => exact F.smul_mem c h₁
  obtain ⟨ρ, ev, h1, h2, h3, h4⟩ := exists_rationalRep_dual (conjTuples ι) F hstab fun f' hf' x => exists_regular_orbitMap (hF hf') x
  have hfF : f ∈ F := Submodule.subset_span ⟨1, by funext x; change f (conjTuples ι 1 x) = f x; rw [map_one]; rfl⟩
  refine ⟨Module.Dual k F, inferInstance, inferInstance, inferInstance, ρ, ev, h1, h2, fun Λ => ?_, fun h => hfv ?_, fun x hx hne => ?_⟩
  · obtain ⟨f', hf'⟩ := h4 Λ
    simp only [hf', h3]
    exact hF f'.2
  · exact (h3 v ⟨f, hfF⟩).symm.trans (by rw [h]; rfl)
  · ext f'
    rw [h3]
    change f'.1 x = 0
    have : ∀ f' ∈ F, f' x = 0 := by
      intro f' hf'
      induction hf' using Submodule.span_induction with
      | mem f' h =>
        obtain ⟨g₀, rfl⟩ := h
        refine hf0 _ (hx.conj g₀) fun g h => hne (g₀⁻¹ * g) ?_
        rw [map_mul, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      | zero => rfl
      | add f₁ f₂ _ _ h₁ h₂ => rw [Pi.add_apply, h₁, h₂, add_zero]
      | smul c f₁ _ h₁ => rw [Pi.smul_apply, h₁, smul_zero]
    exact this f'.1 f'.2

end Tuples

end GroupScheme
end AlgebraicGeometry
