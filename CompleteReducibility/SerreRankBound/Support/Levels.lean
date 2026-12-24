/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.AdjointRep
import CompleteReducibility.SerreRankBound.Support.Parabolic

/-!
# Complete reducibility from the first cohomology of the levels

Let `H` be connected reductive with maximal torus `T`, let `c` be a cocharacter of `T`, and let `ψ : Y → L_c` be a homomorphism. The group `Y` acts on the level `𝔥_n`, the sum of the root
spaces for the roots on which `c` has the value `n`.

* `Graded.exists_conj_of_split'`: let the image of `φ : Y → H` lie in `L Q_i`. If the extension of the trivial module by `𝔥_i` which is given by `φ` splits, then an element of `Q_i(k)`
  conjugates the image into `L Q_{i+1}`.
* `LevelCohomology.LevelRep`: the representation of `Y` on `𝔥_n` in the coordinates given by the root vectors. It exists by `LevelModule.exists_levelRep`.
* `LevelCohomology.LevelSplits`: the first cohomology of `Y` with coefficients in `𝔥_n` vanishes. This is stated for extensions of the trivial module by `𝔥_n`.
* `LevelCohomology.gcr_of_levelSplits`: let `P_c` be minimal among the parabolic subgroups containing the image of `φ : Y → H`, and `ψ` the composite of `φ` with the projection
  `P_c → L_c`. **If the first cohomology vanishes for all `n > 0`, then the image of `φ` is `H`-completely reducible.** This is the usual argument with nonabelian cohomology.
* `LeviProjection.lev c n`: the part of degree `n` of the Lie algebra for the cocharacter `c`. `LeviProjection.exists_root`: simultaneous weight vectors in a level come from roots.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct Classical

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound

namespace Graded

open PointDerivation

/-- Evaluation of a combination of point derivations. -/
theorem pd_sum_apply {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] {J : Type*} [Fintype J] (z : J → k) (D : J → PointDerivation k A) (a : A) :
    (∑ β, z β • D β) a = ∑ β, z β * algebraMap k k (D β a) := by
  change (∑ β, z β • D β).toLinearMap a = _
  let F : PointDerivation k A →ₗ[k] k := { toFun := fun D => D a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (map_sum F _ _).trans (Finset.sum_congr rfl fun β _ => map_smul F _ _)

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
  (coef : CharLattice k I →+ ℚ) (m : ℤ) (hm : 0 < m)
  (hmc : ∀ x, (cocharLatticeOf I c hc x : ℚ) = m * coef x)
  (hint : ∀ β ∈ rootSet I hT.isTorus, ∃ z : ℤ, coef β = z)

include hm hmc hint in
/-- **Conjugation into `L Q_{i+1}`** if an extension splits. The representations `S` in the hypothesis have the action of the Levi component of `φ` on the submodule
`𝔥_i`. -/
theorem exists_conj_of_split' {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B] (IX : Ideal A) [IX.IsHopfIdeal k]
    (φ : A →ₐc[k] B) (hIX : ∀ a, a ∈ IX ↔ φ a = 0) {i : ℕ} (hi : 1 ≤ i)
    (hX : InLQ I hred hT c coef i (WithConv.toConv (Ideal.Quotient.mkₐ k IX) : WithConv (A →ₐ[k] A ⧸ IX)))
    (hsplit : ∀ S : Representation k (WithConv (B →ₐ[k] k)) (Lev I hT c hc (m * i) ⊕ Unit → k), IsRational S →
      (∀ g v, S g v (Sum.inr ()) = v (Sum.inr ())) →
      (∀ g (u l : WithConv (A →ₐ[k] k)), Dy c 1 u → KillsIdeal k A (dynamicLeviIdeal k A c) l → kPointsPullHom (k := k) φ g = u * l → ∀ z : Lev I hT c hc (m * i) → k,
        ∑ β, S g (Sum.elim z 0) (Sum.inl β) • rootDer I hred hT β.1.2 = Ad l (∑ β, z β • rootDer I hred hT β.1.2)) →
      ∃ v, v (Sum.inr ()) = 1 ∧ ∀ g, S g v = v) :
    ∃ u ∈ QPts I hred hT coef i k, ∀ (R : Type u) [CommRing R] [Algebra k R] (x : WithConv (A →ₐ[k] R)), KillsIdeal k A IX x →
      InLQ I hred hT c coef (i + 1) (convPost k A (Algebra.ofId k R) u * x * (convPost k A (Algebra.ofId k R) u)⁻¹) := by
  have hpos : 0 < m * i := by positivity
  set x₀ : WithConv (A →ₐ[k] A ⧸ IX) := WithConv.toConv (Ideal.Quotient.mkₐ k IX) with hx₀
  obtain ⟨q, hq, l₀, hl, hx⟩ := hX
  have hqD := QPts_Dy I hred hT c hc coef m hm hmc hi hq
  obtain ⟨r, hr⟩ := der_decomp I hred hT c hc hpos.ne' (cf c q (m * i)).ofConv (cf_leibniz c hpos hqD) (cf_homog c q _)
  choose M hM using fun β => levi_conj_root I hred hT c hc hl hpos β
  -- evaluation at the points of `Y`
  let ψ : (A ⧸ IX) →ₐ[k] B := Ideal.Quotient.liftₐ IX (φ : A →ₐ[k] B) fun a ha => (hIX a).1 ha
  have hψ : ∀ a, ψ (Ideal.Quotient.mk IX a) = φ a := fun a => rfl
  have hψi : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun y hy => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hIX a).2 hy)
  let ev : WithConv (B →ₐ[k] k) → (A ⧸ IX) →ₐ[k] k := fun g => g.ofConv.comp ψ
  have hevx : ∀ g, convPost k A (ev g) x₀ = kPointsPullHom (k := k) φ g := fun g =>
    WithConv.ofConv_injective (AlgHom.ext fun a => convPost_ofConv _ _ _)
  have hdec : ∀ g, kPointsPullHom (k := k) φ g = convPost k A (ev g) q * convPost k A (ev g) l₀ := fun g => by rw [← hevx, hx, map_mul]
  have hqg : ∀ g, Dy c (m * i) (convPost k A (ev g) q) := fun g => QPts_Dy I hred hT c hc coef m hm hmc hi (convPost_Q I hred hT coef _ hq)
  have hlg : ∀ g, KillsIdeal k A (dynamicLeviIdeal k A c) (convPost k A (ev g) l₀) := fun g => levi_convPost _ hl
  have hrg : ∀ g a, (cf c (convPost k A (ev g) q) (m * i)).ofConv a = ∑ β, ev g (r β) * algebraMap k k (rootDer I hred hT β.1.2 a) := fun g a => by
    rw [← pushC_cf, pushC_apply, hr, map_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [map_mul, AlgHom.commutes]
  have hMg : ∀ g β a, (Lf (convPost k A (ev g) l₀) * Df k (rootDer I hred hT β.1.2) * Lf (convPost k A (ev g) l₀)⁻¹).ofConv a =
      ∑ β', ev g (M β β') * algebraMap k k (rootDer I hred hT β'.1.2 a) := fun g β a => by
    have h1 : pushC (ev g) (Df (A ⧸ IX) (rootDer I hred hT β.1.2)) = Df k (rootDer I hred hT β.1.2) :=
      WithConv.ofConv_injective (LinearMap.ext fun _ => (ev g).commutes _)
    rw [← map_inv, ← pushC_Lf, ← pushC_Lf, ← h1, ← pushC_mul, ← pushC_mul, pushC_apply, hM, map_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [map_mul, AlgHom.commutes]
  -- multiplicativity
  have hlmul : ∀ g h, convPost k A (ev (g * h)) l₀ = convPost k A (ev g) l₀ * convPost k A (ev h) l₀ := fun g h => by
    refine levi_unique hpos (hqg (g * h)) ((hqg g).mul c hpos ((hqg h).conj c (hlg g))) (hlg (g * h)) (levi_mul (hlg g) (hlg h)) ?_
    rw [← hdec (g * h), map_mul, hdec g, hdec h]; group
  have hqmul : ∀ g h, convPost k A (ev (g * h)) q = convPost k A (ev g) q * (convPost k A (ev g) l₀ * convPost k A (ev h) q * (convPost k A (ev g) l₀)⁻¹) := fun g h => by
    have h1 := hdec (g * h)
    rw [hlmul, map_mul, hdec g, hdec h] at h1
    rw [← mul_left_inj (convPost k A (ev g) l₀ * convPost k A (ev h) l₀), ← h1]; group
  have hconjsum : ∀ g (z : Lev I hT c hc (m * i) → k) (δ : WithConv (A →ₗ[k] k)), (∀ a, δ.ofConv a = ∑ β, z β * algebraMap k k (rootDer I hred hT β.1.2 a)) →
      ∀ a, (Lf (convPost k A (ev g) l₀) * δ * Lf (convPost k A (ev g) l₀)⁻¹).ofConv a =
        ∑ β', (∑ β, z β * ev g (M β β')) * algebraMap k k (rootDer I hred hT β'.1.2 a) := fun g z δ hδ a => by
    have h1 : δ = ∑ β, z β • Df k (rootDer I hred hT β.1.2) := WithConv.ofConv_injective (LinearMap.ext fun a => by
      rw [hδ, WithConv.ofConv_sum, LinearMap.sum_apply]; rfl)
    rw [h1, Finset.mul_sum, Finset.sum_mul, WithConv.ofConv_sum, LinearMap.sum_apply]
    have h2 : ∀ β, (Lf (convPost k A (ev g) l₀) * z β • Df k (rootDer I hred hT β.1.2) * Lf (convPost k A (ev g) l₀)⁻¹).ofConv a =
        z β * ∑ β', ev g (M β β') * algebraMap k k (rootDer I hred hT β'.1.2 a) := fun β => by
      rw [mul_smul_comm, smul_mul_assoc, ← hMg]; rfl
    simp_rw [h2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hMmul : ∀ g h β β'', ev (g * h) (M β β'') = ∑ β', ev h (M β β') * ev g (M β' β'') := fun g h β => congrFun (lev_indep I hred hT c hc _ _ fun a => by
    rw [← hMg, hlmul, ← hconjsum g _ _ (fun a => hMg h β a), mul_inv_rev, Lf_mul, Lf_mul]
    simp only [mul_assoc])
  have hrmul : ∀ g h β', ev (g * h) (r β') = ev g (r β') + ∑ β, ev h (r β) * ev g (M β β') := fun g h => congrFun (lev_indep I hred hT c hc _ _ fun a => by
    rw [← hrg, hqmul, cf_mul_top c hpos (hqg g) ((hqg h).conj c (hlg g)), cf_mul_levi (levi_inv c (hlg g)), cf_levi_mul (hlg g), WithConv.ofConv_add, LinearMap.add_apply, hrg g,
      hconjsum g _ _ (fun a => hrg h a), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [add_mul])
  have hev1 : ∀ y, ev 1 (Ideal.Quotient.mk IX y) = algebraMap k k (Coalgebra.counit (R := k) y) := fun y => by
    change algebraMap k k (Coalgebra.counit (R := k) (φ y)) = _
    rw [CoalgHomClass.counit_comp_apply]
  have hq1 : convPost k A (ev 1) q = 1 ∧ convPost k A (ev 1) l₀ = 1 := by
    have h0 := hdec 1
    rw [map_one] at h0
    have h1 : convPost k A (ev 1) l₀ = 1 := (levi_unique hpos (Dy.one c _) (hqg 1) (levi_of_cf c fun n hn => by rw [cf_one, ite_eq_right hn]) (hlg 1) (by rw [← h0, one_mul])).symm
    exact ⟨by rw [h1, mul_one] at h0; exact h0.symm, h1⟩
  have hM1 : ∀ β β', ev 1 (M β β') = if β = β' then 1 else 0 := fun β => congrFun (lev_indep I hred hT c hc _ _ fun a => by
    rw [← hMg, hq1.2, inv_one, Lf_one, one_mul, mul_one]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; rfl)
  have hr1 : ∀ β, ev 1 (r β) = 0 := fun β => congrFun (lev_indep I hred hT c hc (fun β => ev 1 (r β)) 0 fun a => by
    rw [← hrg, hq1.1, cf_one, ite_eq_right hpos.ne']; simp) β
  -- the extension of the trivial module by `𝔥_i`
  let act : WithConv (B →ₐ[k] k) → (Lev I hT c hc (m * i) ⊕ Unit → k) →ₗ[k] (Lev I hT c hc (m * i) ⊕ Unit → k) := fun g =>
    { toFun := fun v => Sum.elim (fun β' => ∑ β, v (Sum.inl β) * ev g (M β β') + v (Sum.inr ()) * ev g (r β')) fun _ => v (Sum.inr ())
      map_add' := fun v w => by
        funext s; rcases s with β | _
        · simp only [Sum.elim_inl, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
        · rfl
      map_smul' := fun z v => by
        funext s; rcases s with β | _
        · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc]
        · rfl }
  have hactl : ∀ g v β', act g v (Sum.inl β') = ∑ β, v (Sum.inl β) * ev g (M β β') + v (Sum.inr ()) * ev g (r β') := fun _ _ _ => rfl
  have hactr : ∀ g v, act g v (Sum.inr ()) = v (Sum.inr ()) := fun _ _ => rfl
  let S : Representation k (WithConv (B →ₐ[k] k)) (Lev I hT c hc (m * i) ⊕ Unit → k) :=
    { toFun := act
      map_one' := LinearMap.ext fun v => funext fun s => by
        rcases s with β | _
        · rw [hactl]; simp [hM1, hr1]
        · rfl
      map_mul' := fun g h => LinearMap.ext fun v => funext fun s => by
        rcases s with β | _
        · rw [mul_apply_eq_comp, hactl, hactl, hactr, hrmul]
          simp_rw [hactl, hMmul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm, mul_add, Finset.mul_sum]
          simp only [mul_assoc]; ring
        · rfl }
  have hS : ∀ g v, S g v = act g v := fun _ _ => rfl
  obtain ⟨v, hv1, hv⟩ := hsplit S (fun f v => by
    refine ⟨∑ β', (∑ β, algebraMap k B (v (Sum.inl β)) * ψ (M β β') + algebraMap k B (v (Sum.inr ())) * ψ (r β')) * algebraMap k B (f (Pi.single (Sum.inl β') 1)) +
      algebraMap k B (v (Sum.inr ()) * f (Pi.single (Sum.inr ()) 1)), fun g => ?_⟩
    have h1 : S g v = ∑ s, S g v s • Pi.single s (1 : k) := by
      conv_lhs => rw [← Finset.univ_sum_single (S g v)]
      exact Finset.sum_congr rfl fun s _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h1, map_sum, Fintype.sum_sum_type]
    simp only [map_smul, smul_eq_mul, map_add, map_sum, map_mul, AlgHom.commutes, Finset.univ_unique, Finset.sum_singleton]
    rfl) hactr (fun g u l hu hl' hul z => by
    have hul' : convPost k A (ev g) l₀ = l := levi_unique one_pos ((hqg g).mono c (by omega)) hu (hlg g) hl' (by rw [← hdec g, hul])
    refine PointDerivation.ext fun a => ?_
    have h1 := hconjsum g z (toConvDual (∑ β, z β • rootDer I hred hT β.1.2)) (fun a => by
      change (∑ β, z β • rootDer I hred hT β.1.2) a = _
      exact pd_sum_apply z _ a) a
    have h2 : (Ad l (∑ β, z β • rootDer I hred hT β.1.2)) a = (toConvDual (Ad l (∑ β, z β • rootDer I hred hT β.1.2))).ofConv a := rfl
    rw [h2, toConvDual_Ad, ← hul']
    refine Eq.trans ?_ h1.symm
    refine (pd_sum_apply _ _ a).trans (Finset.sum_congr rfl fun β' _ => ?_)
    rw [hS, hactl]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, add_zero])
  -- the resulting element of `Q_i(k)`
  have hφ : ∀ β', r β' = algebraMap k (A ⧸ IX) (v (Sum.inl β')) - ∑ β, algebraMap k (A ⧸ IX) (v (Sum.inl β)) * M β β' := fun β' => by
    apply hψi
    refine eq_of_forall_point (k := k) fun g => ?_
    have h1 := congrFun (hv g) (Sum.inl β')
    rw [hS, hactl, hv1, one_mul] at h1
    change ev g (r β') = ev g _
    rw [map_sub, AlgHom.commutes, map_sum]
    simp_rw [map_mul, AlgHom.commutes]
    exact eq_sub_of_add_eq' h1
  obtain ⟨u, hu, hu'⟩ := conj_into I hred hT c hc coef m hm hmc hint hi hq hl r hr M hM _ hφ
  refine ⟨u, hu, fun R _ _ x hxI => ?_⟩
  let ξ : (A ⧸ IX) →ₐ[k] R := Ideal.Quotient.liftₐ IX x.ofConv hxI
  have h1 := convPost_LQ I hred hT c coef ξ hu'
  rw [← hx, map_mul, map_mul, map_inv] at h1
  have h2 : convPost k A ξ (convPost k A (Algebra.ofId k (A ⧸ IX)) u) = convPost k A (Algebra.ofId k R) u := by
    apply WithConv.ofConv_injective
    ext y
    rw [convPost_ofConv, convPost_ofConv, convPost_ofConv]
    exact ξ.commutes _
  have h3 : convPost k A ξ x₀ = x := by
    apply WithConv.ofConv_injective
    ext y
    rw [convPost_ofConv]; rfl
  rwa [h2, h3] at h1

include hm hmc hint in
/-- `Q_i` is trivial if `i` is larger than the degrees of all roots. -/
theorem qpts_eq_one {R : Type u} [CommRing R] [Algebra k R] {i : ℕ} (hi : ∀ β ∈ rootSet I hT.isTorus, coef β < i) {q : WithConv (A →ₐ[k] R)} (hq : q ∈ QPts I hred hT coef i R) :
    q = 1 := by
  induction hq using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨β, hβ, r, hle, -⟩ := hx
    exact absurd hle (not_le.2 (hi β hβ))
  | one => rfl
  | mul x y _ _ hx hy => rw [hx, hy, one_mul]
  | inv x _ hx => rw [hx, inv_one]

end Graded

namespace LeviProjection

section LieLevel
open LinearlyReductiveExtension _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded SL2Ext

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The part of degree `n` of the Lie algebra for the cocharacter `c`. -/
def lev (c : Cocharacter k (Spec[k] A)) (n : ℤ) : Submodule k (PointDerivation k A) where
  carrier := {D | ∀ t : kˣ, Ad (cocharEval (k := k) c t) D = ((t ^ n : kˣ) : k) • D}
  zero_mem' := fun t => by rw [map_zero, smul_zero]
  add_mem' := fun {D E} hD hE t => by rw [map_add, hD t, hE t, smul_add]
  smul_mem' := fun a D hD t => by rw [map_smul, hD t, smul_comm]

variable [Algebra.FiniteType k A] [IsDomain A]

/-- The action of `SL₂` on the Lie algebra of `H`, through `ψ`. -/
noncomputable def adAct (ψ : A →ₐc[k] SLHopf k (Fin 2)) : Representation k (WithConv (SLHopf k (Fin 2) →ₐ[k] k)) (PointDerivation k A) := (AdRep k A).comp (kPointsPullHom (k := k) ψ)

end LieLevel

section Weights
open SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- Points of `T` commute with the weight projections. -/
theorem proj_Ad {γ : Cocharacter k (Spec[k] A)} (hγ : CocharFactorsThrough I γ) (t : kˣ) (β : CharLattice k I) (D : PointDerivation k A) :
    torusWeightProj I hT.isTorus β (Ad (cocharEval (k := k) γ t) D) = Ad (cocharEval (k := k) γ t) (torusWeightProj I hT.isTorus β D) := by
  have ht := cocharEval_kills I γ hγ t
  refine torusWeightProj_Ad I hT.isTorus ((killsIdeal_centraliserIdeal_kPoints_iff (k := k) (A := A) I _).2 fun s hs => ?_) β D
  rw [mul_inv_eq_iff_eq_mul]
  have h1 := killsIdeal_mul_of_isHopfIdeal I ht hs
  have h2 := killsIdeal_mul_of_isHopfIdeal I hs ht
  refine eq_of_torusPtChar_eq (hT' := hT.isTorus) h1 h2 fun χ => ?_
  exact (torusPtChar_mul I ht hs h1 _).trans ((mul_comm _ _).trans (torusPtChar_mul I hs ht h2 _).symm)

/-- **Simultaneous weight vectors in a level come from roots.** -/
theorem exists_root {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) {n : ℤ} (hn : n ≠ 0) {v : PointDerivation k A} (hv : v ∈ lev c n) (hv0 : v ≠ 0) {J : Type*}
    (γ : J → Cocharacter k (Spec[k] A)) (hγ : ∀ j, CocharFactorsThrough I (γ j)) (m : J → ℤ)
    (h : ∀ j t, Ad (cocharEval (k := k) (γ j) t) v = ((t ^ m j : kˣ) : k) • v) :
    ∃ β : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = n ∧ ∀ j, cocharLatticeOf I (γ j) (hγ j) β.1 = m j := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨β, hβ⟩ : ∃ β, torusWeightProj I hT.isTorus β v ≠ 0 := by
    by_contra! hc
    exact hv0 (ext_torusWeightProj I hT.isTorus fun α => by rw [hc, map_zero])
  have hm := torusWeightProj_mem_pdWeightSpace I hT.isTorus β v
  have key : ∀ (δ : Cocharacter k (Spec[k] A)) (hδ : CocharFactorsThrough I δ) (m : ℤ), (∀ t, Ad (cocharEval (k := k) δ t) v = ((t ^ m : kˣ) : k) • v) →
      cocharLatticeOf I δ hδ β = m := fun δ hδ m h1 => by
    by_contra hne
    obtain ⟨t, ht⟩ := exists_unit_zpow_ne k hne
    have h2 := proj_Ad I hT hδ t β v
    rw [h1, map_smul, Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hδ t hm, ← sub_eq_zero, ← sub_smul] at h2
    refine ht (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hβ) ▸ ?_)
    exact (Units.val_zpow_eq_zpow_val _ _)
  have h1 := key c hc n hv
  exact ⟨⟨β, fun h0 => hn (by rw [← h1, h0, map_zero]), (Submodule.ne_bot_iff _).2 ⟨_, hm, hβ⟩⟩, h1, fun j => key _ (hγ j) _ (h j)⟩

end Weights

end LeviProjection

/-! ### The cohomology of the levels -/

namespace LevelCohomology

open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded LeviProjection LinearlyReductiveExtension SerreBound

section Splits
open scoped MonoidalCategory MonObj

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- `H¹(Y, 𝔥_n) = 0`, where `𝔥_n` is the sum of the root spaces for the roots on which `c` has the value `n`, and `Y` acts through `ψ : Y → L_c`: every rational representation of `Y` which is
an extension of the trivial module by `𝔥_n` has a fixed vector outside `𝔥_n`. -/
def LevelSplits (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c) {B : Type u} [CommRing B] [HopfAlgebra k B] (ψ : A →ₐc[k] B) (n : ℤ) : Prop :=
  haveI := finite_rootSet_subtype I hT
  ∀ S : Representation k (WithConv (B →ₐ[k] k)) (Lev I hT c hc n ⊕ Unit → k), IsRational S → (∀ g v, S g v (Sum.inr ()) = v (Sum.inr ())) →
    (∀ g, ∀ z : Lev I hT c hc n → k, ∑ β, S g (Sum.elim z 0) (Sum.inl β) • rootDer I hred hT β.1.2 =
      Ad (kPointsPullHom (k := k) ψ g) (∑ β, z β • rootDer I hred hT β.1.2)) →
    ∃ v, v (Sum.inr ()) = 1 ∧ ∀ g, S g v = v

set_option maxHeartbeats 1000000 in
/-- **Complete reducibility from the cohomology of the levels.** -/
theorem gcr_of_levelSplits (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B] (φ : A →ₐc[k] B)
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c) (hmin : Minimal c (kPointsPullHom (k := k) φ).range) (ψ : A →ₐc[k] B)
    (hψ : ∀ x, kPointsPullHom (k := k) ψ x = limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hmin.1 ⟨x, rfl⟩⟩)
    (hB : ∀ n : ℤ, 0 < n → LevelSplits I hred hT c hc ψ n) : GCR (kPointsPullHom (k := k) φ).range := by
  have hφc : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k c := fun x => hmin.1 ⟨x, rfl⟩
  have hirr := hmin.lirr
  have hrange : limitImage c (kPointsPullHom (k := k) φ).range = (kPointsPullHom (k := k) ψ).range := by
    ext y
    rw [mem_limitImage_iff c hmin.1]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, hψ x⟩
    · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, (hψ x).symm⟩
  rw [hrange] at hirr
  have := finite_rootSet_subtype I hT
  let coef : CharLattice k I →+ ℚ := (Int.castAddHom ℚ).comp (cocharLatticeOf I c hc)
  have hmc : ∀ x, (cocharLatticeOf I c hc x : ℚ) = (1 : ℤ) * coef x := fun x => by rw [Int.cast_one, one_mul]; rfl
  have hint : ∀ β ∈ rootSet I hT.isTorus, ∃ z : ℤ, coef β = z := fun β _ => ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ β : rootSet I hT.isTorus, coef β.1 < N := by
    obtain ⟨N, hN⟩ := (Set.finite_range fun β : rootSet I hT.isTorus => cocharLatticeOf I c hc β.1).bddAbove
    refine ⟨(N + 1).toNat, fun β => ?_⟩
    have h3 : cocharLatticeOf I c hc β.1 ≤ N := hN ⟨β, rfl⟩
    have h4 : cocharLatticeOf I c hc β.1 < ((N + 1).toNat : ℤ) := by have := Int.self_le_toNat (N + 1); omega
    change ((cocharLatticeOf I c hc β.1 : ℤ) : ℚ) < _
    exact_mod_cast h4
  have key : ∀ d i : ℕ, 1 ≤ i → N ≤ i + d → ∀ (φ' : A →ₐc[k] B) (hφ' : ∀ x, kPointsPullHom (k := k) φ' x ∈ parSubgroup k k c),
      (∀ x, limitMapPoints c ⟨_, hφ' x⟩ = kPointsPullHom (k := k) ψ x) →
      InLQ I hred hT c coef i (WithConv.toConv (Ideal.Quotient.mkₐ k (RingHom.ker φ'.toAlgHom.toRingHom)) : WithConv (A →ₐ[k] A ⧸ RingHom.ker φ'.toAlgHom.toRingHom)) →
      ∃ u, ∀ x, u * kPointsPullHom (k := k) φ' x * u⁻¹ = kPointsPullHom (k := k) ψ x := by
    intro d
    induction d with
    | zero =>
      intro i hi hiN φ' hφ' hlim hX
      obtain ⟨q, hq, l, hl, hx⟩ := hX
      rw [qpts_eq_one I hred hT c hc coef 1 one_pos hmc hint (fun β hβ => lt_of_lt_of_le (hN ⟨β, hβ⟩) (by exact_mod_cast hiN)) hq, one_mul] at hx
      refine ⟨1, fun y => ?_⟩
      rw [one_mul, inv_one, mul_one, ← hlim]
      refine (limitMapPoints_eq_self c ((killsIdeal_levi_iff k _).1 fun z hz => ?_) _).symm
      have h1 := hl z hz
      rw [← hx] at h1
      have h3 : φ' z = 0 := Ideal.Quotient.eq_zero_iff_mem.1 h1
      change y.ofConv (φ' z) = 0
      rw [h3, map_zero]
    | succ d ih =>
      intro i hi hiN φ' hφ' hlim hX
      have hdec : ∀ x, kPointsPullHom (k := k) φ' x * (kPointsPullHom (k := k) ψ x)⁻¹ ∈ uniSubgroup k k c := fun x => by
        have h1 := limitMapPoints_inv_mul_mem_uniSubgroup c (hφ' x)
        rw [hlim] at h1
        have h3 := conj_mem_uni c (hφ' x) h1
        convert h3 using 1; group
      obtain ⟨u, hu, hu'⟩ := exists_conj_of_split' I hred hT c hc coef 1 one_pos hmc hint (RingHom.ker φ'.toAlgHom.toRingHom) φ' (fun _ => Iff.rfl) hi hX fun S hS1 hS2 hS3 =>
        hB _ (by omega) S hS1 hS2 fun g z => hS3 g _ (kPointsPullHom (k := k) ψ g) ((Dy_one_iff c).2 ((killsIdeal_unipotent_iff k _).2 (hdec g)))
          ((killsIdeal_levi_iff k _).2 (hirr.1 ⟨_, rfl⟩)) (inv_mul_cancel_right _ _).symm z
      have huU : u ∈ uniSubgroup k k c := (killsIdeal_unipotent_iff k _).1 ((Dy_one_iff c).1 ((QPts_Dy I hred hT c hc coef 1 one_pos hmc hi hu).mono c (by omega)))
      have hφ'' : ∀ x, kPointsPullHom (k := k) (Conjugation.conjHom φ' u) x ∈ parSubgroup k k c := fun x => by
        rw [Conjugation.conjHom_points]
        exact mul_mem (mul_mem (mem_parSubgroup_of_mem_uniSubgroup huU) (hφ' x)) (inv_mem (mem_parSubgroup_of_mem_uniSubgroup huU))
      obtain ⟨u₁, h1⟩ := ih (i + 1) (by omega) (by omega) (Conjugation.conjHom φ' u) hφ'' (fun x => by
        rw [← hlim]
        have h3 : (⟨_, hφ'' x⟩ : parSubgroup k k c) = ⟨u, mem_parSubgroup_of_mem_uniSubgroup huU⟩ * ⟨_, hφ' x⟩ * ⟨u, mem_parSubgroup_of_mem_uniSubgroup huU⟩⁻¹ := Subtype.ext (Conjugation.conjHom_points φ' u x)
        rw [h3, map_mul, map_mul, map_inv, limitMapPoints_uni c huU, one_mul, inv_one, mul_one]) (by
        set J := RingHom.ker (Conjugation.conjHom φ' u).toAlgHom.toRingHom with hJdef
        have hred' : IsDomain (A ⧸ J) := Function.Injective.isDomain (Ideal.Quotient.lift J (Conjugation.conjHom φ' u).toAlgHom.toRingHom fun _ hz => hz) (RingHom.kerLift_injective _)
        let x : WithConv (A →ₐ[k] A ⧸ J) := WithConv.toConv ((Ideal.Quotient.mkₐ k J).comp (conjAlgEquiv u).symm.toAlgHom)
        have h3 := hu' (A ⧸ J) x fun z hz => Ideal.Quotient.eq_zero_iff_mem.2 (show Conjugation.conjHom φ' u ((conjAlgEquiv u).symm z) = 0 by
          rw [Conjugation.conjHom_apply, AlgEquiv.apply_symm_apply]; exact hz)
        rw [Conjugation.conj_point] at h3
        have h4 : WithConv.toConv (x.ofConv.comp (conjAlgEquiv u).toAlgHom) = WithConv.toConv (Ideal.Quotient.mkₐ k J) :=
          WithConv.ofConv_injective (AlgHom.ext fun z => congrArg (Ideal.Quotient.mk J) ((conjAlgEquiv u).symm_apply_apply z))
        rwa [h4] at h3)
      refine ⟨u₁ * u, fun x => ?_⟩
      rw [← h1 x, Conjugation.conjHom_points]; group
  obtain ⟨u, hu⟩ := key N 1 le_rfl (by omega) φ hφc (fun x => (hψ x).symm) (inLQ_one I hred hT c hc coef 1 one_pos hmc hint fun z hz => by
    refine Ideal.Quotient.eq_zero_iff_mem.2 (eq_of_forall_point (k := k) fun x => ?_)
    rw [map_zero]
    exact (killsIdeal_parabolic_iff k _).2 (hφc x) z hz)
  have h1 : conjSubgroup u (kPointsPullHom (k := k) φ).range = (kPointsPullHom (k := k) ψ).range := by
    ext y
    rw [conjSubgroup, Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, by rw [← hu]; simp [MulAut.conj_apply]⟩
    · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, by rw [← hu]; simp [MulAut.conj_apply]⟩
  have h3 := hirr.gcr hred
  rw [GCR, ← isGCompletelyReducible_conj_iff k A (Spec.mapMulEquiv u) _, ← map_conjSubgroup_mapMulEquiv, h1]
  exact h3

theorem gcr_conj_iff (X : Subgroup (WithConv (A →ₐ[k] k))) (g : WithConv (A →ₐ[k] k)) : GCR (conjSubgroup g X) ↔ GCR X := by
  rw [GCR, GCR, ← isGCompletelyReducible_conj_iff k A (Spec.mapMulEquiv g) (X.map _), ← map_conjSubgroup_mapMulEquiv]

end Splits

section Rep
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
  {B : Type u} [CommRing B] [HopfAlgebra k B]

/-- `σ` is the representation of `Y` on the level `𝔥_n`, with `Y` acting through `ψ`, in the coordinates given by the root vectors. -/
def LevelRep (ψ : A →ₐc[k] B) (n : ℤ) (σ : Representation k (WithConv (B →ₐ[k] k)) (Lev I hT c hc n → k)) : Prop :=
  ∀ g z, ∑ β, σ g z β • rootDer I hred hT β.1.2 = Ad (kPointsPullHom (k := k) ψ g) (∑ β, z β • rootDer I hred hT β.1.2)

end Rep

end LevelCohomology

namespace LevelModule

open LevelCohomology _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded ReflectionParabolic

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {c : Cocharacter k (Spec[k] A)} {hc : CocharFactorsThrough I c} {B : Type u} [CommRing B] [HopfAlgebra k B]

variable (I hred hT c hc) in
/-- The vector of the level with given coordinates. -/
noncomputable def levVec (n : ℤ) : (Lev I hT c hc n → k) →ₗ[k] PointDerivation k A where
  toFun z := ∑ β, z β • rootDer I hred hT β.1.2
  map_add' z w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a z := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem levVec_injective (n : ℤ) : Function.Injective (levVec I hred hT c hc n) := (injective_iff_map_eq_zero _).2 fun z hz => lev_indep I hred hT c hc (R := k) z 0 fun a => by
  rw [← pd_sum_apply, show (∑ β, z β • rootDer I hred hT β.1.2) = 0 from hz]
  simp

/-- **The action on a level.** -/
theorem exists_levelRep (ψ : A →ₐc[k] B) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {n : ℤ} (hn : n ≠ 0) :
    ∃ σ : Representation k (WithConv (B →ₐ[k] k)) (Lev I hT c hc n → k), LevelRep I hred hT c hc ψ n σ ∧ IsRational σ := by
  classical
  let P := levVec I hred hT c hc n
  have hP : Function.Injective P := levVec_injective n
  have hrange : LinearMap.range P = dynWeightSpace c n := by
    refine le_antisymm ?_ fun D hD => ?_
    · rintro _ ⟨z, rfl⟩
      refine Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ ?_
      have := mem_dynWeightSpace_of_mem_pdWeightSpace I hT.isTorus c hc (rootDer_mem_pdWeightSpace I hred hT β.1.2)
      rwa [β.2] at this
    · have h1 := proj_mem_span I hred hT c hc hn D
      rw [(mem_dynWeightSpace_iff _ _ _).1 hD] at h1
      refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.range P) h1
      rintro _ ⟨β, rfl⟩
      refine ⟨Pi.single β 1, ?_⟩
      change ∑ β', (Pi.single β 1 : Lev I hT c hc n → k) β' • rootDer I hred hT β'.1.2 = _
      rw [Finset.sum_eq_single β (fun β' _ hne => by rw [Pi.single_eq_of_ne hne, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
  let R : Representation k (WithConv (B →ₐ[k] k)) (PointDerivation k A) := (AdRep k A).comp (kPointsPullHom (k := k) ψ)
  have hR : IsRational R := fun f v => by
    obtain ⟨F, hF⟩ := isRational_AdRep (k := k) (A := A) f v
    exact ⟨ψ F, fun g => hF _⟩
  have hst : ∀ g, LinearMap.range P ≤ (LinearMap.range P).comap (R g) := fun g x hx => by
    rw [hrange] at hx
    rw [Submodule.mem_comap, hrange]
    exact Ad_mem_dynWeightSpace (hψ ⟨g, rfl⟩) hx
  let e := (LinearEquiv.ofInjective P hP).symm
  let σ : Representation k (WithConv (B →ₐ[k] k)) (Lev I hT c hc n → k) := (e.conjAlgEquiv k).toMulEquiv.toMonoidHom.comp (R.subrepresentation _ hst)
  have he : ∀ g v, e (R.subrepresentation _ hst g v) = σ g (e v) := fun g v => by change _ = e (R.subrepresentation _ hst g (e.symm (e v))); rw [e.symm_apply_apply]
  refine ⟨σ, fun g z => ?_, (hR.sub _ hst).of_surjective e.toLinearMap e.surjective he⟩
  obtain ⟨v, rfl⟩ := e.surjective z
  rw [← he]
  have hPe : ∀ v, P (e v) = v.1 := fun v => congrArg Subtype.val ((LinearEquiv.ofInjective P hP).apply_symm_apply v)
  exact (hPe _).trans (congrArg (R g) (hPe v).symm)

end LevelModule

end SerreRankBound
end GroupScheme
end AlgebraicGeometry
