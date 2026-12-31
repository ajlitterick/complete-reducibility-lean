/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Isomorphism.SemiInvariant
import ReductiveReps.Isomorphism.KummerExtension
import Mathlib.Algebra.MvPolynomial.Funext
import ReductiveReps.HighestWeight.Normal
import AlgGroups.Structure.Isogeny.PointHom

/-!
# Roots of highest weight coefficients in the function field

Let `G = Spec A` be connected reductive, `K` its field of functions, on which `G(k)` acts by right translations. Let `F` be the matrix coefficient of a highest
weight vector of weight `χ`, and suppose that the labels `⟨χ, α^∨⟩ = ℓ m_α` of `χ` are divisible by `ℓ`.

* `transR`, `transL`: the translations on `K`; `invField c`: the functions which are invariant under left translations by `P_{-c}`.
* `kummerCond_x`: the elements `x_α(a)` fix `F`.
* `exists_kummerCond_n`: the translate of `F` by `n_α` is `h ^ ℓ F` for some `h ∈ K`.
* `finite_kummerSpan`: the space spanned by the `ℓ`-th roots of the functions `gF / F` is finite-dimensional.
-/

set_option linter.unusedSectionVars false

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic KummerExtension

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

theorem rightTrans_injective (g : WithConv (A →ₐ[k] k)) : Function.Injective (rightTransAlgHom g : A →ₐ[k] A) := fun x y h => by
  have h1 := congrArg (rightTransAlgHom g⁻¹) h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← rightTransAlgHom_mul, inv_mul_cancel, rightTransAlgHom_one] at h1

theorem leftTrans_injective (g : WithConv (A →ₐ[k] k)) : Function.Injective (leftTransAlgHom g : A →ₐ[k] A) := fun x y h => by
  have h1 := congrArg (leftTransAlgHom g⁻¹) h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← leftTransAlgHom_mul, mul_inv_cancel, leftTransAlgHom_one] at h1

/-- An injective endomorphism of `A` extended to the field of fractions. -/
noncomputable def extK (φ : A →ₐ[k] A) (hφ : Function.Injective φ) : FractionRing A →ₐ[k] FractionRing A :=
  IsFractionRing.liftAlgHom (g := (IsScalarTower.toAlgHom k A (FractionRing A)).comp φ) 
    (show Function.Injective ⇑((IsScalarTower.toAlgHom k A (FractionRing A)).comp φ) from (IsFractionRing.injective A (FractionRing A)).comp hφ)

theorem extK_algebraMap (φ : A →ₐ[k] A) (hφ : Function.Injective φ) (a : A) :
    extK φ hφ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (φ a) := by
  rw [extK, IsFractionRing.liftAlgHom_apply]
  exact IsFractionRing.lift_algebraMap _ a

theorem algHomK_ext {φ ψ : FractionRing A →ₐ[k] FractionRing A} (h : ∀ a, φ (algebraMap A _ a) = ψ (algebraMap A _ a)) : φ = ψ := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A x
  rw [map_div₀, map_div₀, h, h]

variable (k A) in
/-- The action of `G(k)` on the field of functions by right translations. -/
noncomputable def transR : WithConv (A →ₐ[k] k) →* (FractionRing A →ₐ[k] FractionRing A) where
  toFun g := extK (rightTransAlgHom g) (rightTrans_injective g)
  map_one' := algHomK_ext fun a => by rw [extK_algebraMap, rightTransAlgHom_one]; rfl
  map_mul' g h := algHomK_ext fun a => by
    rw [AlgHom.mul_apply, extK_algebraMap, extK_algebraMap, extK_algebraMap, rightTransAlgHom_mul]; rfl

/-- Left translations on the field of functions. -/
noncomputable def transL (g : WithConv (A →ₐ[k] k)) : FractionRing A →ₐ[k] FractionRing A := extK (leftTransAlgHom g) (leftTrans_injective g)

theorem transR_algebraMap (g : WithConv (A →ₐ[k] k)) (a : A) :
    transR k A g (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (rightTransAlgHom g a) := extK_algebraMap _ (rightTrans_injective g) a

theorem transL_algebraMap (g : WithConv (A →ₐ[k] k)) (a : A) :
    transL g (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (leftTransAlgHom g a) := extK_algebraMap _ (leftTrans_injective g) a

theorem transL_transR (g h : WithConv (A →ₐ[k] k)) (z : FractionRing A) : transL g (transR k A h z) = transR k A h (transL g z) := by
  have h1 : (transL g).comp (transR k A h) = (transR k A h).comp (transL g) := algHomK_ext fun a => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, transR_algebraMap, transL_algebraMap, transL_algebraMap, transR_algebraMap]
    exact congrArg _ (AlgHom.congr_fun (leftTransAlgHom_comp_rightTransAlgHom g h) a)
  exact AlgHom.congr_fun h1 z

/-- The functions invariant under left translations by `P_{-c}`. -/
noncomputable def invField (c : Cocharacter k (Spec[k] A)) : Subfield (FractionRing A) :=
  ⨅ q : {q : WithConv (A →ₐ[k] k) // KillsIdeal k A (dynamicParabolicIdeal k A c.neg) q},
    (transL q.1 : FractionRing A →+* FractionRing A).eqLocusField (RingHom.id _)

theorem mem_invField {c : Cocharacter k (Spec[k] A)} {z : FractionRing A} :
    z ∈ invField c ↔ ∀ q, KillsIdeal k A (dynamicParabolicIdeal k A c.neg) q → transL q z = z := by
  rw [invField, Subfield.mem_iInf]
  exact ⟨fun h q hq => h ⟨q, hq⟩, fun h q => h q.1 q.2⟩

theorem transR_mem_invField (c : Cocharacter k (Spec[k] A)) (g : WithConv (A →ₐ[k] k)) (z : FractionRing A) (hz : z ∈ invField c) :
    transR k A g z ∈ invField c :=
  mem_invField.2 fun q hq => by rw [transL_transR, mem_invField.1 hz q hq]

variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I} {b : (reductiveRootDatum I hred hT).Base}
  {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hy : PosOn b (cocharLatticeOf I c hc)) (P : Pinning b)
  {F : A} {χ : CharLattice k I} (hF : HighestFunction I c F χ)

include hF in
theorem HighestFunction.ne_zero : F ≠ 0 := fun h => by
  have h1 := hF.one
  rw [h, map_zero] at h1
  exact zero_ne_one h1

include hF in
theorem HighestFunction.map_ne_zero : algebraMap A (FractionRing A) F ≠ 0 := fun h =>
  hF.ne_zero (IsFractionRing.injective A (FractionRing A) (h.trans (map_zero _).symm))

include hF hc hy in
/-- The elements `x_α(a)` fix `F`. -/
theorem kummerCond_x (ℓ : ℕ) (i : b.support) (a : k) : KummerCond (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ (P.x i a) 1 := by
  refine ⟨one_ne_zero, one_mem _, ?_⟩
  rw [one_pow, one_mul, transR_algebraMap]
  congr 1
  refine sub_eq_zero.1 (eq_zero_of_forall_ofConv (k := k) fun g => ?_)
  have hx : KillsIdeal k A (dynamicUnipotentIdeal k A c) (P.x i a) := rootPt_kills_unipotent (hred := hred) i.1.2 hc (hy _ i.2) a
  rw [map_sub, ofConv_rightTrans, hF.right_unipotent _ hx, sub_self]

include hF hc hy in
/-- **The translate of `F` by `n_α` is an `ℓ`-th power times `F`.** -/
theorem exists_kummerCond_n {ℓ : ℕ} (hℓ : 0 < ℓ) (i : b.support) {m : ℕ} (hm : (weylRootDatum I hred hT).coroot i.1.1 χ = (ℓ * m : ℕ)) :
    ∃ h, KummerCond (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ (P.n i).1 h := by
  obtain ⟨d, hd, hd0, hd1, hd2⟩ := exists_levi_cochar i
  obtain ⟨s₁, hs₁, hcell⟩ := exists_cellPt_function hc hy P i hd hd0 hd1
  obtain ⟨s₀, b₀, hs₀, hb₀⟩ := exists_coordinate hc hy P i hd hd0 hd2
  have hinj := IsFractionRing.injective A (FractionRing A)
  have hs₀' : algebraMap A (FractionRing A) s₀ ≠ 0 := fun h => hs₀ (hinj (h.trans (map_zero _).symm))
  have hdense : ∀ f : A, (∀ g q s, CellPt P i c d g q s → g.ofConv f = 0) → f = 0 := fun f hf => by
    refine (mul_eq_zero.1 (eq_zero_of_forall_ofConv (k := k) (a := s₁ * f) fun g => ?_)).resolve_left hs₁
    rw [map_mul]
    by_cases h : g.ofConv s₁ = 0
    · rw [h, zero_mul]
    · obtain ⟨q, s, hg⟩ := hcell g h
      rw [hf g q s hg, mul_zero]
  have h1 : rightTransAlgHom (P.n i).1 F * s₀ ^ (ℓ * m) = (-b₀) ^ (ℓ * m) * F := by
    refine sub_eq_zero.1 (hdense _ fun g q s hg => ?_)
    have h2 : g.ofConv F = q.ofConv F := by
      obtain ⟨hq, u, hu, rfl⟩ := hg
      have hxu : KillsIdeal k A (dynamicUnipotentIdeal k A c) (P.x i s * u) := killsIdeal_unip_mul
        (rootPt_kills_unipotent (hred := hred) i.1.2 hc (hy _ i.2) s) (killsIdeal_unip_of_levi_cochar hc hy hd hd2 hu)
      rw [mul_assoc, hF.left_parabolic hc hy hq, ← one_mul (P.x i s * u), hF.right_unipotent _ hxu, hF.one, mul_one]
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_neg, ofConv_rightTrans, hF.apply_n hc hy P i hd hd0 hd2 hm hg, hb₀ g q s hg, h2]
    ring
  let h := (-(algebraMap A (FractionRing A) b₀ / algebraMap A (FractionRing A) s₀)) ^ m
  have h2 : transR k A (P.n i).1 (algebraMap A (FractionRing A) F) = h ^ ℓ * algebraMap A (FractionRing A) F := by
    have h3 := congrArg (algebraMap A (FractionRing A)) h1
    rw [map_mul, map_mul, map_pow, map_pow, map_neg] at h3
    rw [transR_algebraMap, ← pow_mul, mul_comm m ℓ, ← neg_div, div_pow, div_mul_eq_mul_div, ← h3, mul_div_cancel_right₀ _ (pow_ne_zero _ hs₀')]
  refine ⟨h, fun h0 => ?_, ?_, h2⟩
  · rw [h0, zero_pow hℓ.ne', zero_mul] at h2
    exact hF.map_ne_zero ((map_eq_zero _).1 h2)
  · refine pow_mem (neg_mem (mem_invField.2 fun q hq => ?_)) m
    have hq0 : leftTransAlgHom q s₀ ≠ 0 := fun h => hs₀ (leftTrans_injective q (h.trans (map_zero _).symm))
    have hq0' : algebraMap A (FractionRing A) (leftTransAlgHom q s₀) ≠ 0 := fun h => hq0 (hinj (h.trans (map_zero _).symm))
    rw [map_div₀, transL_algebraMap, transL_algebraMap, div_eq_div_iff hq0' hs₀', ← map_mul, ← map_mul]
    congr 1
    refine sub_eq_zero.1 (hdense _ fun g q' s hg => ?_)
    rw [map_sub, map_mul, map_mul, ofConv_leftTrans, ofConv_leftTrans, hb₀ _ _ _ (hg.left_mul P i hq), hb₀ g q' s hg]
    ring

theorem exists_degree_bound {N : ℕ} (r : A →ₐ[k] MvPolynomial (Fin N) k) (F : A) : ∃ d, ∀ g : WithConv (A →ₐ[k] k), (r (rightTransAlgHom g F)).totalDegree ≤ d := by
  have key : ∀ z : A ⊗[k] A, ∃ d, ∀ g : WithConv (A →ₐ[k] k), r (Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp g.ofConv)
      (fun _ _ => Commute.all _ _) z) ∈ MvPolynomial.restrictTotalDegree (Fin N) k d := fun z => by
    induction z with
    | add x y hx hy =>
      obtain ⟨d, hd⟩ := hx
      obtain ⟨e, he⟩ := hy
      refine ⟨max d e, fun g => ?_⟩
      rw [map_add, map_add]
      refine add_mem ?_ ?_
      · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (((MvPolynomial.mem_restrictTotalDegree _ _ _).1 (hd g)).trans (le_max_left _ _))
      · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (((MvPolynomial.mem_restrictTotalDegree _ _ _).1 (he g)).trans (le_max_right _ _))
    | tmul x y =>
      refine ⟨(r x).totalDegree, fun g => ?_⟩
      rw [Algebra.TensorProduct.lift_tmul, mul_comm]
      change r (algebraMap k A (g.ofConv y) * x) ∈ _
      rw [← Algebra.smul_def, map_smul]
      exact Submodule.smul_mem _ _ ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 le_rfl)
  obtain ⟨d, hd⟩ := key (Coalgebra.comul (R := k) F)
  exact ⟨d, fun g => (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (hd g)⟩

include hF hc hy in
/-- **The `ℓ`-th roots of the functions `gF / F` span a finite-dimensional space.** -/
theorem finite_kummerSpan {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Module.Finite k (kummerSpan (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ) ∧
      ∀ v ∈ kummerSpan (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ, ∃ w : A, algebraMap A (FractionRing A) w = v * algebraMap A (FractionRing A) F := by
  obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c hc
  let r : A →ₐ[k] MvPolynomial (Fin N) k := (prodPt I hred hT αs fun i => (hαs i).1).ofConv
  have hr : ∀ (a : Fin N → k) (f : A), MvPolynomial.aeval a (r f) = ((List.ofFn fun i => rootPt I hred hT (hαs i).1 (a i)).prod).ofConv f := fun a f => by
    rw [list_prod_rootPt_eq_convPost I hred hT αs (fun i => (hαs i).1) a, convPost_ofConv_apply]
  have hrU : ∀ a : Fin N → k, KillsIdeal k A (dynamicUnipotentIdeal k A c) (List.ofFn fun i => rootPt I hred hT (hαs i).1 (a i)).prod := fun a => by
    rw [killsIdeal_unipotent_iff]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    exact (killsIdeal_unipotent_iff k _).1 (rootPt_kills_unipotent (hred := hred) (hαs j).1 hc (hαs j).2 _)
  obtain ⟨d, hd⟩ := exists_degree_bound r F
  have hrF : r F = 1 := MvPolynomial.funext fun a => by
    have h1 := hr a F
    rw [← one_mul (List.prod _), hF.right_unipotent _ (hrU a), hF.one] at h1
    rw [map_one, ← h1]; rfl
  let D : Submodule k A :=
    { carrier := {w | (∀ q, KillsIdeal k A (dynamicParabolicIdeal k A c.neg) q → leftTransAlgHom q w = q.ofConv F • w) ∧ r w ∈ MvPolynomial.restrictTotalDegree (Fin N) k d}
      zero_mem' := ⟨fun q _ => by rw [map_zero, smul_zero], by rw [map_zero]; exact zero_mem _⟩
      add_mem' := fun hx hy => ⟨fun q hq => by rw [map_add, hx.1 q hq, hy.1 q hq, smul_add], by rw [map_add]; exact add_mem hx.2 hy.2⟩
      smul_mem' := fun a x hx => ⟨fun q hq => by rw [map_smul, hx.1 q hq, smul_comm], by rw [map_smul]; exact Submodule.smul_mem _ _ hx.2⟩ }
  have hDfin : Module.Finite k D := by
    let j : D →ₗ[k] MvPolynomial.restrictTotalDegree (Fin N) k d := (r.toLinearMap.domRestrict D).codRestrict _ fun w => w.2.2
    refine Module.Finite.of_injective j ((injective_iff_map_eq_zero j).2 fun w hw => Subtype.ext ?_)
    have hw0 : r w.1 = 0 := congrArg Subtype.val hw
    refine eq_zero_of_forall_cell c fun u p hu hp => ?_
    obtain ⟨t, ht, hv⟩ := exists_torus_unipotent hc hy hp
    have hq : KillsIdeal k A (dynamicParabolicIdeal k A c.neg) (u * t) := (killsIdeal_parabolic_iff k _).2 (mul_mem ((killsIdeal_parabolic_iff k _).1 fun a ha =>
      hu a (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A _ ha)) (torus_le_parSubgroup hT (CocharFactorsThrough.neg I hc) ht))
    obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c hc αs hαs hinj hall _ hv
    rw [show u * p = (u * t) * (t⁻¹ * p) by group, ← ofConv_leftTrans, w.2.1 _ hq, map_smul, ← ha, ← hr, hw0, map_zero, smul_zero]
  have hint := isIntegrallyClosed_hopf (k := k) (A := A)
  have hKinj := IsFractionRing.injective A (FractionRing A)
  have hgen : ∀ g h, KummerCond (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ g h →
      ∃ w ∈ D, algebraMap A (FractionRing A) w = h * algebraMap A (FractionRing A) F := fun g h H => by
    have h1 : (h * algebraMap A (FractionRing A) F) ^ ℓ = algebraMap A (FractionRing A) (rightTransAlgHom g F * F ^ (ℓ - 1)) := by
      rw [map_mul, ← transR_algebraMap, H.eq, map_pow, mul_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel hℓ]
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := A) hℓ (x := h * algebraMap A (FractionRing A) F)
      (by rw [h1]; exact isIntegral_algebraMap)
    refine ⟨w, ⟨fun q hq => hKinj ?_, ?_⟩, hw⟩
    · have h2 : leftTransAlgHom q F = q.ofConv F • F := sub_eq_zero.1 (eq_zero_of_forall_ofConv (k := k) fun g => by
        rw [map_sub, ofConv_leftTrans, hF.left_parabolic hc hy hq, map_smul, smul_eq_mul, sub_self])
      rw [← transL_algebraMap, hw, map_mul, mem_invField.1 H.mem q hq, transL_algebraMap, h2, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, hw]
      ring
    · rw [← hw, ← map_pow] at h1
      have h2 := congrArg r (hKinj h1)
      rw [map_pow, map_mul, map_pow, hrF, one_pow, mul_one] at h2
      rw [MvPolynomial.mem_restrictTotalDegree]
      by_cases h0 : r w = 0
      · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
      have h3 := MvPolynomial.totalDegree_mul_of_isDomain h0 (pow_ne_zero (ℓ - 1) h0)
      rw [← pow_succ', Nat.sub_add_cancel hℓ, h2] at h3
      exact (Nat.le_add_right _ _).trans (h3.symm.le.trans (hd g))
  have hspan : ∀ v ∈ kummerSpan (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ,
      ∃ w ∈ D, algebraMap A (FractionRing A) w = v * algebraMap A (FractionRing A) F := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem z hz => obtain ⟨g, H⟩ := hz; exact hgen g z H
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, zero_mul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨w, h1, h2⟩ := hx
      obtain ⟨w', h1', h2'⟩ := hy
      exact ⟨w + w', add_mem h1 h1', by rw [map_add, h2, h2', add_mul]⟩
    | smul a x _ hx =>
      obtain ⟨w, h1, h2⟩ := hx
      refine ⟨a • w, Submodule.smul_mem _ _ h1, ?_⟩
      rw [Algebra.smul_def, map_mul, h2, ← IsScalarTower.algebraMap_apply, Algebra.smul_def, mul_assoc]
  refine ⟨?_, fun v hv => ?_⟩
  · let ι : A →ₗ[k] FractionRing A := (IsScalarTower.toAlgHom k A (FractionRing A)).toLinearMap
    have hfin : Module.Finite k (D.map ι) := inferInstance
    let j : kummerSpan (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ →ₗ[k] D.map ι :=
      ((LinearMap.mulRight k (algebraMap A (FractionRing A) F)).domRestrict _).codRestrict _ fun v => by
        obtain ⟨w, h1, h2⟩ := hspan v.1 v.2
        exact ⟨w, h1, h2⟩
    exact Module.Finite.of_injective j fun x y hxy => Subtype.ext (mul_right_cancel₀ hF.map_ne_zero (congrArg Subtype.val hxy))
  · obtain ⟨w, -, h⟩ := hspan v hv
    exact ⟨w, h⟩

end GroupScheme
end AlgebraicGeometry
