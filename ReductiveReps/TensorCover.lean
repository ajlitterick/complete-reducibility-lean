/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.ProjectionReductive
import ReductiveReps.ReductiveModule
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RepresentationTheory.Basic

/-!
# Groups which act by tensor products of operators

Let `Y` be a closed connected subgroup of an affine algebraic group `Spec R`, with a faithful module `k^n` which is
semisimple for `Y`. Let `M ≤ k^n` be the image of an injective linear map `e : k^m ⊗ k^d → k^n`, and suppose that
every `y ∈ Y` acts on `M` as `t ⊗ s` for some `t ∈ GL_m(k)` and `s ∈ GL_d(k)`. This happens for the homogeneous
components of `k^n` as a module for a subgroup normalised by `Y`. The operators `t` and `s` are only determined up to
scalars, so `k^m` and `k^d` need not be `Y`-modules.

`exists_semisimple_tensorCover`: there is a connected semisimple group `S = Spec A` with modules `k^m` and `k^d` such
that `S` acts on `k^m ⊗ k^d` through `Y`, `k^m ⊗ k^d` is semisimple for `S`, and if `k^m` is semisimple for `S`, then
it is semisimple for the group of all `t` as above.

Let `Γ` be the group of triples `(t, s, y)` such that `y` acts on `M` as `t ⊗ s`. It is closed in
`GL_m × GL_d × Spec R`, and its identity component `Γ°` maps onto `Y`, as `Y` is connected. The unipotent radical of
`Γ°` acts trivially on the semisimple module `k^n`. So its elements have `y = 1`, and `t` and `s` are unipotent scalars.
Thus `Γ°` is reductive, and we take `S = [Γ°, Γ°]`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k]

section Points

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- The first projection `Spec (A ⊗ B) → Spec A` as a map of bialgebras. -/
noncomputable def inclLeft (k A B : Type u) [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] :
    A →ₐc[k] A ⊗[k] B :=
  (Bialgebra.TensorProduct.map (BialgHom.id k A) (Bialgebra.unitBialgHom k B)).comp
    (Bialgebra.TensorProduct.rid k k A).symm.toBialgHom

/-- The second projection `Spec (A ⊗ B) → Spec B` as a map of bialgebras. -/
noncomputable def inclRight (k A B : Type u) [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B]
    [HopfAlgebra k B] : B →ₐc[k] A ⊗[k] B :=
  (Bialgebra.TensorProduct.map (Bialgebra.unitBialgHom k A) (BialgHom.id k B)).comp
    (Bialgebra.TensorProduct.lid k B).symm.toBialgHom

lemma inclLeft_apply (a : A) : inclLeft k A B a = a ⊗ₜ[k] (1 : B) := by
  change (algebraMap k B 1 : B) |> fun b => a ⊗ₜ[k] b = a ⊗ₜ[k] (1 : B)
  simp

lemma inclRight_apply (b : B) : inclRight k A B b = (1 : A) ⊗ₜ[k] b := by
  change (algebraMap k A 1 : A) |> fun a => a ⊗ₜ[k] b = (1 : A) ⊗ₜ[k] b
  simp

/-- A point of a product is determined by its projections. -/
lemma tensor_point_ext {g h : WithConv (A ⊗[k] B →ₐ[k] k)}
    (h1 : kPointsPullHom (inclLeft k A B) g = kPointsPullHom (inclLeft k A B) h)
    (h2 : kPointsPullHom (inclRight k A B) g = kPointsPullHom (inclRight k A B) h) : g = h := by
  apply WithConv.ofConv_injective
  apply Algebra.TensorProduct.ext'
  intro a b
  have e : a ⊗ₜ[k] b = inclLeft k A B a * inclRight k A B b := by
    rw [inclLeft_apply, inclRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h1' : g.ofConv (inclLeft k A B a) = h.ofConv (inclLeft k A B a) :=
    AlgHom.congr_fun (congrArg WithConv.ofConv h1) a
  have h2' : g.ofConv (inclRight k A B b) = h.ofConv (inclRight k A B b) :=
    AlgHom.congr_fun (congrArg WithConv.ofConv h2) b
  rw [e, map_mul, map_mul, h1', h2']

/-- Two points give a point of the product. -/
lemma exists_tensor_point (x : WithConv (A →ₐ[k] k)) (y : WithConv (B →ₐ[k] k)) :
    ∃ g : WithConv (A ⊗[k] B →ₐ[k] k), kPointsPullHom (inclLeft k A B) g = x ∧
      kPointsPullHom (inclRight k A B) g = y := by
  refine ⟨WithConv.toConv (Algebra.TensorProduct.productMap x.ofConv y.ofConv), ?_, ?_⟩ <;>
    apply WithConv.ofConv_injective <;> apply AlgHom.ext <;> intro a
  · change Algebra.TensorProduct.productMap x.ofConv y.ofConv (inclLeft k A B a) = _
    rw [inclLeft_apply]; simp
  · change Algebra.TensorProduct.productMap x.ofConv y.ofConv (inclRight k A B a) = _
    rw [inclRight_apply]; simp

end Points

section Std

variable [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {A B : Type u} [CommRing A]
  [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- The module `k^n` of `Spec A` given by a homomorphism `Spec A → GL_n`. -/
noncomputable abbrev stdRep (f : GLHopf k n →ₐc[k] A) : Representation k (WithConv (A →ₐ[k] k)) (n → k) :=
  (stdComodule f).rep

lemma stdRep_apply (f : GLHopf k n →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) (v : n → k) (i : n) :
    stdRep f g v i = ∑ j, g.ofConv (f (glX k n i j)) * v j := by
  have h := LinearMap.toMatrix'_mulVec (stdRep f g) v
  rw [← h, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← stdComodule_toMatrix, LinearMap.toMatrix_eq_toMatrix']
  rfl

/-- The action through `GLHopf.pointsEquiv`. -/
lemma stdRep_eq_mulVec (f : GLHopf k n →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) (v : n → k) :
    stdRep f g v = (GLHopf.pointsEquiv k k n (kPointsPullHom f g) : Matrix n n k).mulVec v := by
  ext i
  rw [stdRep_apply]
  rfl

lemma stdRep_comp (f : GLHopf k n →ₐc[k] A) (h : A →ₐc[k] B) (g : WithConv (B →ₐ[k] k)) :
    stdRep (h.comp f) g = stdRep f (kPointsPullHom h g) := by
  refine LinearMap.ext fun v => ?_
  rw [stdRep_eq_mulVec, stdRep_eq_mulVec]
  rfl

lemma stdRep_id_pull (f : GLHopf k n →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) :
    stdRep (BialgHom.id k _) (kPointsPullHom f g) = stdRep f g := by
  refine LinearMap.ext fun v => ?_
  rw [stdRep_eq_mulVec, stdRep_eq_mulVec]
  rfl

lemma eq_one_of_stdRep_id {g : WithConv (GLHopf k n →ₐ[k] k)} (h : stdRep (BialgHom.id k _) g = 1) : g = 1 := by
  apply (GLHopf.pointsEquiv k k n).injective
  rw [map_one]
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  have := LinearMap.congr_fun h (Pi.single i 1)
  rw [stdRep_eq_mulVec] at this
  rw [Units.val_one, Matrix.one_mulVec]
  exact this

end Std

section Scalars

variable {U W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]

/-- If `t ⊗ s = t' ⊗ s'` with `t'` and `s` injective, then `t` is a scalar multiple of `t'`. -/
lemma exists_smul_of_tmul_eq [Nontrivial W] {t t' : U →ₗ[k] U} {s s' : W →ₗ[k] W} (hs : Function.Injective s)
    (h : ∀ u w, t u ⊗ₜ[k] s w = t' u ⊗ₜ[k] s' w) : ∃ c : k, ∀ u, t u = c • t' u := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hsw : s w ≠ 0 := fun h0 => hw (hs (by rw [h0, map_zero]))
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hsw
  refine ⟨(f (s w))⁻¹ * f (s' w), fun u => ?_⟩
  have := congrArg (TensorProduct.rid k U ∘ f.lTensor U) (h u w)
  simp only [Function.comp_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at this
  rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hf, one_smul]

lemma eq_one_of_scalar_of_unipotent [Nontrivial U] {t : U →ₗ[k] U} (hu : IsNilpotent (t - 1)) {c : k}
    (hc : ∀ u, t u = c • u) : t = 1 := by
  obtain ⟨m, hm⟩ := hu
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have key : ∀ j : ℕ, ((t - 1) ^ j) u = (c - 1) ^ j • u := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, hc, pow_succ, mul_smul, sub_smul c 1,
        one_smul]
      rfl
  have h0 := key m
  rw [hm, LinearMap.zero_apply] at h0
  have hc1 : c = 1 := by
    have := (smul_eq_zero.1 h0.symm).resolve_right hu
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)
  ext v
  rw [hc, hc1, one_smul]
  rfl

end Scalars

section Main

variable [IsAlgClosed k]

/-- Every linear automorphism of `k^n` is given by a point of `GL_n`. -/
lemma exists_stdRep_id_eq {n : Type} [Fintype n] [DecidableEq n] (t : (n → k) ≃ₗ[k] (n → k)) :
    ∃ g : WithConv (GLHopf k n →ₐ[k] k), ∀ v, stdRep (BialgHom.id k _) g v = t v := by
  let G : Matrix.GeneralLinearGroup n k :=
    ⟨LinearMap.toMatrix' t.toLinearMap, LinearMap.toMatrix' t.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]⟩
  refine ⟨(GLHopf.pointsEquiv k k n).symm G, fun v => ?_⟩
  rw [stdRep_eq_mulVec]
  change (GLHopf.pointsEquiv k k n ((GLHopf.pointsEquiv k k n).symm G) : Matrix n n k).mulVec v = _
  rw [MulEquiv.apply_symm_apply]
  exact LinearMap.toMatrix'_mulVec _ _

variable {R : Type u} [CommRing R] [HopfAlgebra k R] {n m d : Type} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]

/-- The points `(t, s, y)` of `GL_m × GL_d × Spec R` with `y ∈ Y` such that `y ∘ e = e ∘ (t ⊗ s)`. -/
noncomputable def tensorGroup {P : Type u} [CommRing P] [HopfAlgebra k P] (i₁ : GLHopf k m →ₐc[k] P)
    (i₂ : GLHopf k d →ₐc[k] P) (i₃ : R →ₐc[k] P) (σ : GLHopf k n →ₐc[k] R) (Y : Subgroup (WithConv (R →ₐ[k] k)))
    (e : (m → k) ⊗[k] (d → k) →ₗ[k] (n → k)) : Subgroup (WithConv (P →ₐ[k] k)) where
  carrier := {g | kPointsPullHom i₃ g ∈ Y ∧
    ∀ z, stdRep (i₃.comp σ) g (e z) = e ((stdRep i₁).tprod (stdRep i₂) g z)}
  one_mem' := ⟨by rw [map_one]; exact Y.one_mem, fun z => by simp only [map_one]; rfl⟩
  mul_mem' {g h} hg hh := ⟨by rw [map_mul]; exact Y.mul_mem hg.1 hh.1, fun z => by
    rw [map_mul, map_mul, mul_apply_eq_comp, hh.2, hg.2]; rfl⟩
  inv_mem' {g} hg := ⟨by rw [map_inv]; exact Y.inv_mem hg.1, fun z => by
    have h1 : ∀ {V : Type _} [AddCommGroup V] [Module k V] (ρ : Representation k (WithConv (P →ₐ[k] k)) V) (v : V),
        ρ g (ρ g⁻¹ v) = v := fun ρ v => by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    have h2 : ∀ v, stdRep (i₃.comp σ) g⁻¹ (stdRep (i₃.comp σ) g v) = v := fun v => by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    conv_lhs => rw [← h1 ((stdRep i₁).tprod (stdRep i₂)) z]
    rw [← hg.2, h2]⟩

/-- The group `tensorGroup` is closed if `Y` is. -/
lemma isZariskiClosedPoints_tensorGroup {P : Type u} [CommRing P] [HopfAlgebra k P] (i₁ : GLHopf k m →ₐc[k] P)
    (i₂ : GLHopf k d →ₐc[k] P) (i₃ : R →ₐc[k] P) (σ : GLHopf k n →ₐc[k] R) (Y : Subgroup (WithConv (R →ₐ[k] k)))
    (hY : IsZariskiClosedPoints Y) (e : (m → k) ⊗[k] (d → k) →ₗ[k] (n → k)) :
    IsZariskiClosedPoints (tensorGroup i₁ i₂ i₃ σ Y e) := by
  intro x hx
  refine ⟨hY _ fun a ha => hx (i₃ a) fun g hg => ha _ hg.1, fun z => ?_⟩
  -- it suffices to compare matrix entries, and these are the values of an element of `P`
  suffices h : (stdRep (i₃.comp σ) x) ∘ₗ e = e ∘ₗ ((stdRep i₁).tprod (stdRep i₂) x) from LinearMap.congr_fun h z
  apply ((Pi.basisFun k m).tensorProduct (Pi.basisFun k d)).ext
  rintro ⟨i, j⟩
  ext l
  let F : P := (∑ q, e (Pi.single i 1 ⊗ₜ Pi.single j 1) q • i₃ (σ (glX k n l q))) -
    ∑ a, ∑ b, e (Pi.single a 1 ⊗ₜ Pi.single b 1) l • (i₁ (glX k m a i) * i₂ (glX k d b j))
  have hF : ∀ g : WithConv (P →ₐ[k] k), g.ofConv F =
      stdRep (i₃.comp σ) g (e (Pi.single i 1 ⊗ₜ Pi.single j 1)) l -
        e ((stdRep i₁).tprod (stdRep i₂) g (Pi.single i 1 ⊗ₜ Pi.single j 1)) l := by
    intro g
    have h1 : ∀ {r : Type} [Fintype r] [DecidableEq r] (f : GLHopf k r →ₐc[k] P) (i : r),
        stdRep f g (Pi.single i 1) = ∑ a, g.ofConv (f (glX k r a i)) • (Pi.single a (1 : k) : r → k) := by
      intro r _ _ f i
      ext a
      rw [stdRep_apply, Finset.sum_apply]
      simp [Pi.single_apply]
    rw [Representation.tprod_apply, TensorProduct.map_tmul, h1, h1, stdRep_apply, map_sub, map_sum, map_sum,
      TensorProduct.sum_tmul, map_sum, Finset.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, TensorProduct.tmul_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, map_mul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have h0 := hx F fun g hg => by rw [hF, hg.2, sub_self]
  rw [hF, sub_eq_zero] at h0
  simpa [Module.Basis.tensorProduct_apply] using h0

/-- The proof of `exists_semisimple_tensorCover` for a product `Spec P` of `GL_m`, `GL_d` and `Spec R`. -/
private theorem tensorCover_aux [Algebra.FiniteType k R] [Nonempty m] [Nonempty d]
    {P : Type u} [CommRing P] [HopfAlgebra k P] [Algebra.FiniteType k P] (i₁ : GLHopf k m →ₐc[k] P)
    (i₂ : GLHopf k d →ₐc[k] P) (i₃ : R →ₐc[k] P)
    (hext : ∀ g : WithConv (P →ₐ[k] k), kPointsPullHom i₁ g = 1 → kPointsPullHom i₂ g = 1 →
      kPointsPullHom i₃ g = 1 → g = 1)
    (hex : ∀ a b c, ∃ g : WithConv (P →ₐ[k] k), kPointsPullHom i₁ g = a ∧ kPointsPullHom i₂ g = b ∧
      kPointsPullHom i₃ g = c)
    (σ : GLHopf k n →ₐc[k] R) (hσ : Function.Injective (kPointsPullHom (k := k) σ))
    (Y : Subgroup (WithConv (R →ₐ[k] k))) (hY : IsConnectedClosedPoints Y)
    (hYs : ((stdRep σ).restrict Y).IsSemisimpleRepresentation)
    (e : (m → k) ⊗[k] (d → k) →ₗ[k] (n → k)) (he : Function.Injective e)
    (hsp : ∀ y ∈ Y, ∃ (t : (m → k) ≃ₗ[k] (m → k)) (s : (d → k) ≃ₗ[k] (d → k)), ∀ u w,
      stdRep σ y (e (u ⊗ₜ w)) = e (t u ⊗ₜ s w)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (_ : Algebra.FiniteType k A) (_ : IsDomain A)
      (φ : GLHopf k m →ₐc[k] A) (ψ : GLHopf k d →ₐc[k] A),
      IsReductive k (Spec[k] A) ∧
      radicalIdeal k A = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom ∧
      (∀ g, ∃ y ∈ Y, ∀ u w, stdRep σ y (e (u ⊗ₜ w)) = e (stdRep φ g u ⊗ₜ stdRep ψ g w)) ∧
      ((stdRep φ).tprod (stdRep ψ)).IsSemisimpleRepresentation ∧
      ((stdRep φ).IsSemisimpleRepresentation → ∀ U : Submodule k (m → k),
        (∀ y ∈ Y, ∀ (t : (m → k) ≃ₗ[k] (m → k)) (s : (d → k) ≃ₗ[k] (d → k)),
          (∀ u w, stdRep σ y (e (u ⊗ₜ w)) = e (t u ⊗ₜ s w)) → ∀ u ∈ U, t u ∈ U) →
        ∃ U' : Submodule k (m → k), IsCompl U U' ∧
          ∀ y ∈ Y, ∀ (t : (m → k) ≃ₗ[k] (m → k)) (s : (d → k) ≃ₗ[k] (d → k)),
            (∀ u w, stdRep σ y (e (u ⊗ₜ w)) = e (t u ⊗ₜ s w)) → ∀ u ∈ U', t u ∈ U') := by
  let Γ := tensorGroup i₁ i₂ i₃ σ Y e
  have hΓ : IsZariskiClosedPoints Γ := isZariskiClosedPoints_tensorGroup i₁ i₂ i₃ σ Y hY.1 e
  let J := closureIdentityIdeal Γ
  let q : P →ₐc[k] P ⧸ J := Bialgebra.Quotient.mkBialgHom (R := k) J
  have hft : Algebra.FiniteType k (P ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  -- the points of `Γ°`
  have hpt : ∀ g : WithConv ((P ⧸ J) →ₐ[k] k), kPointsPullHom q g ∈ Γ := fun g =>
    mem_of_mem_killSubgroup_closureIdentityIdeal hΓ
      ((mem_killSubgroup_iff _ _).2 (killsIdeal_kPointsPullHom_mk J g))
  -- `Γ°` maps onto `Y`
  have hmap : Γ.map (kPointsPullHom i₃) = Y := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hg.1
    · intro hy
      obtain ⟨t, s, hts⟩ := hsp y hy
      obtain ⟨gt, hgt⟩ := exists_stdRep_id_eq t
      obtain ⟨gs, hgs⟩ := exists_stdRep_id_eq s
      obtain ⟨g, h3, e2, e3⟩ := hex gt gs y
      refine ⟨g, ⟨by rw [e3]; exact hy, fun z => ?_⟩, e3⟩
      suffices h : (stdRep (i₃.comp σ) g) ∘ₗ e = e ∘ₗ ((stdRep i₁).tprod (stdRep i₂) g) from LinearMap.congr_fun h z
      refine TensorProduct.ext' fun u w => ?_
      change stdRep (i₃.comp σ) g (e (u ⊗ₜ w)) = e (stdRep i₁ g u ⊗ₜ stdRep i₂ g w)
      have a1 : stdRep i₁ g u = t u := by rw [← hgt, ← h3, stdRep_id_pull]
      have a2 : stdRep i₂ g w = s w := by rw [← hgs, ← e2, stdRep_id_pull]
      rw [stdRep_comp, e3, hts, a1, a2]
  have honto : ∀ y ∈ Y, ∃ g : WithConv ((P ⧸ J) →ₐ[k] k), kPointsPullHom (q.comp i₃) g = y := by
    intro y hy
    have hcl : closureIdentityIdeal Y ≤ vanishingIdeal k R Y :=
      haveI := hY.2
      closureIdentityIdeal_le Y _ le_rfl (killsIdeal_vanishingIdeal_of_mem Y.one_mem)
    have hy' : y ∈ killSubgroup (k := k) (closureIdentityIdeal (Γ.map (kPointsPullHom (k := k) i₃))) := by
      rw [hmap, mem_killSubgroup_iff]
      exact fun a ha => hcl ha y hy
    obtain ⟨g, hg, rfl⟩ := exists_mem_killSubgroup_closureIdentityIdeal_map i₃ Γ hy'
    rw [mem_killSubgroup_iff] at hg
    exact ⟨WithConv.toConv (Ideal.Quotient.liftₐ J g.ofConv hg), rfl⟩
  let φ₀ := q.comp i₁
  let ψ₀ := q.comp i₂
  have c3 : ∀ g, stdRep ((q.comp i₃).comp σ) g = stdRep σ (kPointsPullHom (q.comp i₃) g) := stdRep_comp σ _
  have hact : ∀ g z, stdRep ((q.comp i₃).comp σ) g (e z) = e ((stdRep φ₀).tprod (stdRep ψ₀) g z) := by
    intro g z
    have h := (hpt g).2 z
    rw [← stdRep_comp] at h
    refine h.trans (congrArg e ?_)
    rw [Representation.tprod_apply, Representation.tprod_apply, ← stdRep_comp, ← stdRep_comp]
  have hV : (stdRep ((q.comp i₃).comp σ)).IsSemisimpleRepresentation := by
    refine hYs.of_same_operators (fun y => ?_) fun g => ?_
    · obtain ⟨g, hg⟩ := honto y y.2
      exact ⟨g, by rw [c3, hg]; rfl⟩
    · exact ⟨⟨kPointsPullHom (q.comp i₃) g, (hpt g).1⟩, (c3 g).symm⟩
  have hten : ((stdRep φ₀).tprod (stdRep ψ₀)).IsSemisimpleRepresentation := hV.of_injective e he hact
  -- `Γ°` is reductive
  have hred : IsReductive k (Spec[k] (P ⧸ J)) := by
    rw [isReductive_iff_unipotentRadical_trivial]
    refine unipotentRadicalPoints_eq_bot_iff.1 (eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2 ?_)
    have hu := unipotentRadicalPoints_normal_and_unipotent.2 g hg
    have hunip : ∀ {r : Type} [Fintype r] [DecidableEq r] (f : GLHopf k r →ₐc[k] P ⧸ J),
        IsNilpotent (stdRep f g - 1) := fun f => by
      have h1 := (jordan_comodule (stdComodule f) g).2.1
      rwa [← (show g = _ from hu)] at h1
    have h1 : stdRep ((q.comp i₃).comp σ) g = 1 :=
      (stdComodule ((q.comp i₃).comp σ)).rep_eq_one_of_mem_unipotentRadicalPoints hV hg
    have hts : ∀ u w, stdRep φ₀ g u ⊗ₜ[k] stdRep ψ₀ g w = u ⊗ₜ[k] w := fun u w => by
      apply he
      have := hact g (u ⊗ₜ w)
      rw [h1] at this
      exact this.symm
    have hinj : ∀ {r : Type} [Fintype r] [DecidableEq r] (f : GLHopf k r →ₐc[k] P ⧸ J),
        Function.Injective (stdRep f g) := fun f => ((stdComodule f).toAutHom g).injective
    have ht : stdRep φ₀ g = 1 := by
      obtain ⟨c, hc⟩ := exists_smul_of_tmul_eq (t' := LinearMap.id) (s' := LinearMap.id) (hinj ψ₀) hts
      exact eq_one_of_scalar_of_unipotent (hunip φ₀) hc
    have hs : stdRep ψ₀ g = 1 := by
      obtain ⟨c, hc⟩ := exists_smul_of_tmul_eq (t' := LinearMap.id) (s' := LinearMap.id) (hinj φ₀)
        (t := stdRep ψ₀ g) fun w u => by
          simpa using congrArg (TensorProduct.comm k _ _) (hts u w)
      exact eq_one_of_scalar_of_unipotent (hunip ψ₀) hc
    apply kPointsPullHom_mk_injective J
    rw [map_one]
    refine hext _ ?_ ?_ ?_
    · exact eq_one_of_stdRep_id ((stdRep_id_pull φ₀ g).trans ht)
    · exact eq_one_of_stdRep_id ((stdRep_id_pull ψ₀ g).trans hs)
    · apply hσ
      rw [map_one]
      exact eq_one_of_stdRep_id ((stdRep_id_pull ((q.comp i₃).comp σ) g).trans h1)
  -- the derived subgroup
  let D := derivedIdeal k (P ⧸ J)
  let δ : (P ⧸ J) →ₐc[k] (P ⧸ J) ⧸ D := Bialgebra.Quotient.mkBialgHom (R := k) D
  have hrange : (kPointsPullHom (k := k) δ).range = derivedPoints k (P ⧸ J) := by
    ext g
    rw [← killsIdeal_derivedIdeal_iff]
    constructor
    · rintro ⟨x, rfl⟩; exact killsIdeal_kPointsPullHom_mk D x
    · exact fun hg => ⟨WithConv.toConv (Ideal.Quotient.liftₐ D g.ofConv hg), rfl⟩
  have c1 : ∀ g, stdRep (δ.comp φ₀) g = stdRep φ₀ (kPointsPullHom δ g) := stdRep_comp φ₀ δ
  have c2 : ∀ g, stdRep (δ.comp ψ₀) g = stdRep ψ₀ (kPointsPullHom δ g) := stdRep_comp ψ₀ δ
  have hδ : ∀ g, kPointsPullHom δ g ∈ derivedPoints k (P ⧸ J) := fun g => hrange ▸ ⟨g, rfl⟩
  have hδ' : ∀ g ∈ derivedPoints k (P ⧸ J), ∃ g', kPointsPullHom δ g' = g := fun g hg => by rwa [← hrange] at hg
  refine ⟨(P ⧸ J) ⧸ D, inferInstance, inferInstance,
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective, inferInstance,
    δ.comp φ₀, δ.comp ψ₀, isReductive_derivedSubgroup hred, radicalIdeal_derivedSubgroup_eq_ker_counit hred,
    fun g => ?_, ?_, fun hφ U hU => ?_⟩
  · refine ⟨kPointsPullHom (q.comp i₃) (kPointsPullHom δ g), (hpt (kPointsPullHom δ g)).1, fun u w => ?_⟩
    rw [← c3, hact, c1, c2]
    rfl
  · refine (hten.restrict_normal (derivedPoints k (P ⧸ J))).of_same_operators (fun g => ?_) fun g => ?_
    · obtain ⟨g', hg'⟩ := hδ' g g.2
      refine ⟨g', ?_⟩
      change TensorProduct.map (stdRep (δ.comp φ₀) g') (stdRep (δ.comp ψ₀) g') = _
      rw [c1, c2, hg']
      rfl
    · refine ⟨⟨_, hδ g⟩, ?_⟩
      change _ = TensorProduct.map (stdRep (δ.comp φ₀) g) (stdRep (δ.comp ψ₀) g)
      rw [c1, c2]
      rfl
  · have hφ₀ : (stdRep φ₀).IsSemisimpleRepresentation := by
      refine (stdComodule φ₀).isSemisimpleRepresentation_of_derivedPoints hred ?_
      refine hφ.of_same_operators (fun g => ⟨⟨_, hδ g⟩, ?_⟩) fun g => ?_
      · exact (c1 g).symm
      · obtain ⟨g', hg'⟩ := hδ' g g.2
        exact ⟨g', by rw [c1, hg']; rfl⟩
    obtain ⟨π, a, b, c⟩ := hφ₀.exists_projection U fun g u hu =>
      hU _ (hpt g).1 ((stdComodule φ₀).toAutHom g) ((stdComodule ψ₀).toAutHom g)
        (fun u w => by
          have := hact g (u ⊗ₜ w)
          rw [c3] at this
          exact this) u hu
    refine ⟨LinearMap.ker π,
      by simpa using LinearMap.isCompl_of_proj (f := π.codRestrict U a) fun u => Subtype.ext (b u u.2),
      fun y hy t s hts u hu => ?_⟩
    obtain ⟨g, hg⟩ := honto y hy
    obtain ⟨r, hr⟩ := exists_smul_of_tmul_eq (t := t.toLinearMap) (s := s.toLinearMap) (t' := stdRep φ₀ g)
      (s' := stdRep ψ₀ g) s.injective fun u w => he (by
        have h1 := hact g (u ⊗ₜ w)
        rw [c3, hg, hts] at h1
        exact h1)
    have := hr u
    change t u = _ at this
    rw [LinearMap.mem_ker] at hu ⊢
    rw [this, map_smul, c, hu, map_zero, smul_zero]

/-- **Tensor covers.** Let `Y` be a closed connected subgroup of `Spec R` with a faithful module `k^n` which is
semisimple for `Y`, let `e : k^m ⊗ k^d → k^n` be injective, and suppose that every `y ∈ Y` acts on the image of `e` as
`t ⊗ s` for some `t` and `s`. Then there is a connected semisimple group `S = Spec A` with modules `k^m` and `k^d` such
that

* every element of `S` acts on `k^m ⊗ k^d` as an element of `Y` does;
* `k^m ⊗ k^d` is semisimple for `S`;
* if `k^m` is semisimple for `S`, then it is semisimple for the set of all `t` which occur for some `y ∈ Y`. -/
theorem exists_semisimple_tensorCover [Algebra.FiniteType k R] [Nonempty m] [Nonempty d]
    (σ : GLHopf k n →ₐc[k] R) (hσ : Function.Injective (kPointsPullHom (k := k) σ))
    (Y : Subgroup (WithConv (R →ₐ[k] k))) (hY : IsConnectedClosedPoints Y)
    (hYs : ((stdRep σ).restrict Y).IsSemisimpleRepresentation)
    (e : (m → k) ⊗[k] (d → k) →ₗ[k] (n → k)) (he : Function.Injective e)
    (hsp : ∀ y ∈ Y, ∃ (t : (m → k) ≃ₗ[k] (m → k)) (s : (d → k) ≃ₗ[k] (d → k)), ∀ u w,
      stdRep σ y (e (u ⊗ₜ w)) = e (t u ⊗ₜ s w)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (_ : Algebra.FiniteType k A) (_ : IsDomain A)
      (φ : GLHopf k m →ₐc[k] A) (ψ : GLHopf k d →ₐc[k] A),
      IsReductive k (Spec[k] A) ∧
      radicalIdeal k A = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom ∧
      (∀ g, ∃ y ∈ Y, ∀ u w, stdRep σ y (e (u ⊗ₜ w)) = e (stdRep φ g u ⊗ₜ stdRep ψ g w)) ∧
      ((stdRep φ).tprod (stdRep ψ)).IsSemisimpleRepresentation ∧
      ((stdRep φ).IsSemisimpleRepresentation → ∀ U : Submodule k (m → k),
        (∀ y ∈ Y, ∀ (t : (m → k) ≃ₗ[k] (m → k)) (s : (d → k) ≃ₗ[k] (d → k)),
          (∀ u w, stdRep σ y (e (u ⊗ₜ w)) = e (t u ⊗ₜ s w)) → ∀ u ∈ U, t u ∈ U) →
        ∃ U' : Submodule k (m → k), IsCompl U U' ∧
          ∀ y ∈ Y, ∀ (t : (m → k) ≃ₗ[k] (m → k)) (s : (d → k) ≃ₗ[k] (d → k)),
            (∀ u w, stdRep σ y (e (u ⊗ₜ w)) = e (t u ⊗ₜ s w)) → ∀ u ∈ U', t u ∈ U') := by
  have hR : Algebra.FiniteType k (GLHopf k d ⊗[k] R) := .trans (S := GLHopf k d) inferInstance inferInstance
  have hP : Algebra.FiniteType k (GLHopf k m ⊗[k] (GLHopf k d ⊗[k] R)) :=
    .trans (S := GLHopf k m) inferInstance inferInstance
  refine tensorCover_aux (inclLeft k _ _) ((inclRight k _ _).comp (inclLeft k _ _))
    ((inclRight k _ _).comp (inclRight k _ _)) (fun g h1 h2 h3 => ?_) (fun a b c => ?_) σ hσ Y hY hYs e he hsp
  · refine tensor_point_ext (by rw [h1, map_one]) (tensor_point_ext ?_ ?_)
    · rw [map_one, map_one]; exact h2
    · rw [map_one, map_one]; exact h3
  · obtain ⟨g', h1, h2⟩ := exists_tensor_point b c
    obtain ⟨g, h3, h4⟩ := exists_tensor_point a g'
    exact ⟨g, h3, by rw [← h1, ← h4]; rfl, by rw [← h2, ← h4]; rfl⟩

end Main

end GroupScheme
end AlgebraicGeometry
