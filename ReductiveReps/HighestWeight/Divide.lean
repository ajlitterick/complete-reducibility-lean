/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.Primitive
import ReductiveReps.HighestWeight.Normal
import AlgGroups.Structure.Lie.TwoRootFixed

/-!
# Roots of highest weights

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)` and let `b` be a base of its roots.

* `hasSimple_of_nsmul`: if `n • lam` with `0 < n` is the highest weight of a simple module, then so is `lam`.

The matrix coefficient of a highest weight vector of weight `n • lam` is a regular function `F` on `G`, equal to `(n • lam)(t)` at the point `u t u'` of
the open cell. The function with the value `lam(t)` there is rational and its `n`-th power is `F`. As `A` is integrally closed it is regular, and it is
a vector of weight `lam` in `A`, fixed by the positive root subgroups.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}

section Limit

open scoped MonoidalCategory MonObj

variable (c : Cocharacter k (Spec[k] A))

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- Limits along `c` are multiplicative on `P_c(k)`. -/
theorem limit_mul_eq {p q l m n : WithConv (A →ₐ[k] k)} (hp : KillsIdeal k A (dynamicParabolicIdeal k A c) p)
    (hq : KillsIdeal k A (dynamicParabolicIdeal k A c) q) (hl : ∀ a, l.ofConv a = p.ofConv (dynCoeff k c 0 a))
    (hm : ∀ a, m.ofConv a = q.ofConv (dynCoeff k c 0 a)) (hn : ∀ a, n.ofConv a = (p * q).ofConv (dynCoeff k c 0 a)) : n = l * m := by
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  have key : ∀ (g x : WithConv (A →ₐ[k] k)) (hg : g ∈ parSubgroup k k c), (∀ a, x.ofConv a = g.ofConv (dynCoeff k c 0 a)) →
      limitMap k A c ⟨e g, (mem_dynamicParabolic_mapMulEquiv_iff k A c g).mpr hg⟩ = e x := fun g x hg hx => by
    obtain ⟨y, hy, h⟩ := CommutingCocharacters.limitMap_mapMulEquiv k A c g hg
    rw [h]
    congr 1
    exact WithConv.ofConv_injective (AlgHom.ext fun a => (hy a).trans (hx a).symm)
  have hp' := (killsIdeal_parabolic_iff k _).1 hp
  have hq' := (killsIdeal_parabolic_iff k _).1 hq
  refine e.injective ?_
  rw [map_mul, ← key p l hp' hl, ← key q m hq' hm, ← key (p * q) n (mul_mem hp' hq') hn, ← map_mul]
  congr 1
  exact Subtype.ext (map_mul e p q)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- A point of `L_c(k)` is its own limit. -/
theorem limit_eq_self {l m : WithConv (A →ₐ[k] k)} (hl : KillsIdeal k A (dynamicLeviIdeal k A c) l)
    (hm : ∀ a, m.ofConv a = l.ofConv (dynCoeff k c 0 a)) : m = l := by
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  have hl' := (killsIdeal_parabolic_iff k _).1 fun a ha => hl a (dynamicParabolicIdeal_le_dynamicLeviIdeal (R := k) (A := A) (c := c) ha)
  obtain ⟨y, hy, h⟩ := CommutingCocharacters.limitMap_mapMulEquiv k A c l hl'
  have h1 : e l ∈ dynamicLevi k A c := (mem_dynamicLevi_mapMulEquiv_iff k A c l).2 ((killsIdeal_levi_iff k _).1 hl)
  have h2 := congrArg Subtype.val (limitRetract_of_mem_levi k A c ⟨e l, h1⟩)
  change limitMap k A c ⟨e l, _⟩ = e l at h2
  have h3 : y = l := e.injective (h.symm.trans h2)
  rw [← h3]
  exact WithConv.ofConv_injective (AlgHom.ext fun a => (hm a).trans (hy a).symm)

end Limit

/-- The unipotent radicals of the two opposite Borel subgroups, on a highest weight vector: `U_c` fixes it, and `U_{-c}` fixes it modulo the other
weight spaces. -/
theorem IsHighest.unipotent_apply {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
    (hρ : IsRational ρ) {mu : CharLattice k I} (h : IsHighest b ρ mu) {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c)
    (hy : PosOn b (cocharLatticeOf I c hc)) {v : V} (hv : v ∈ wt I ρ mu) :
    (∀ x, KillsIdeal k A (dynamicUnipotentIdeal k A c) x → ρ x v = v) ∧
    ∀ x, KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) x → ρ x v - v ∈ ⨆ (ν) (_ : ν ≠ mu), wt I ρ ν := by
  have htop := h.isTop hy
  refine ⟨fun x hx => ?_, fun u hu => ?_⟩
  · obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c hc
    obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c hc αs hαs hinj hall x hx
    rw [← ha]
    refine List.prod_induction (fun g => ρ g v = v) (fun a b ha hb => ?_) (by rw [map_one]; rfl) (fun z hz => ?_)
    · rw [map_mul, mul_apply_eq_comp, hb, ha]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact htop.rootPt_apply (hred := hred) (hT := hT) hρ (hαs i).1 (hαs i).2 hv _
  · set y := cocharLatticeOf I c hc with hydef
    let L : Submodule k V := ⨆ (ν) (_ : y ν < y mu), wt I ρ ν
    have hL : L ≤ ⨆ (ν) (_ : ν ≠ mu), wt I ρ ν := iSup₂_le fun ν hν => le_iSup₂_of_le ν (fun h => by rw [h] at hν; exact lt_irrefl _ hν) le_rfl
    refine hL ?_
    -- a negative root subgroup moves a weight vector by vectors of smaller weights
    have hneg : ∀ α (hα : α ∈ rootSet I hT.isTorus), y α < 0 → ∀ a ν, y ν ≤ y mu → ∀ w ∈ wt I ρ ν, ρ (rootPt I hred hT hα a) w - w ∈ L :=
      fun α hα hlt a ν hν w hw => by
        obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hα
        rw [(hX.mono (Nat.le_succ N)).rep_apply, Finset.sum_range_succ', hX.zero, pow_zero, one_smul, one_apply_eq_self, add_sub_cancel_right]
        refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ?_ (hX.mem_wt hw (n + 1))))
        rw [map_add, map_nsmul, nsmul_eq_mul]
        have : ((n + 1 : ℕ) : ℤ) * y α < 0 := mul_neg_of_pos_of_neg (by positivity) hlt
        linarith
    have hstab : ∀ α (hα : α ∈ rootSet I hT.isTorus), y α < 0 → ∀ a, ∀ w ∈ L, ρ (rootPt I hred hT hα a) w ∈ L := fun α hα hlt a => by
      have : L ≤ L.comap (ρ (rootPt I hred hT hα a)) := iSup₂_le fun ν hν w hw => by
        have h1 := add_mem (hneg α hα hlt a ν hν.le w hw) (show w ∈ L from Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν hw))
        rwa [sub_add_cancel] at h1
      exact this
    have hc' := CocharFactorsThrough.neg I hc
    obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c.neg hc'
    obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c.neg hc' αs hαs hinj hall u hu
    suffices h1 : ρ u v - v ∈ L ∧ ∀ w ∈ L, ρ u w ∈ L from h1.1
    rw [← ha]
    refine List.prod_induction (fun g => ρ g v - v ∈ L ∧ ∀ w ∈ L, ρ g w ∈ L) (fun g g' hg hg' => ⟨?_, fun w hw => ?_⟩)
      ⟨by rw [map_one, one_apply_eq_self, sub_self]; exact zero_mem _, fun w hw => by rw [map_one]; exact hw⟩ (fun z hz => ?_)
    · have h2 := add_mem (hg.2 _ hg'.1) hg.1
      rw [map_sub, sub_add_sub_cancel] at h2
      rw [map_mul, mul_apply_eq_comp]; exact h2
    · rw [map_mul, mul_apply_eq_comp]; exact hg.2 _ (hg'.2 _ hw)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      have h1 := (hαs i).2
      rw [cocharLatticeOf_neg I c hc] at h1
      have h2 : y (αs i) < 0 := by change 0 < -(cocharLatticeOf I c hc (αs i)) at h1; rw [hydef]; omega
      exact ⟨hneg _ (hαs i).1 h2 _ mu le_rfl v hv, hstab _ (hαs i).1 h2 _⟩

/-- **Roots of highest weights are highest weights.** -/
theorem hasSimple_of_nsmul {lam : CharLattice k I} {n : ℕ} (hn : 0 < n) (h : HasSimple b (n • lam)) : HasSimple b lam := by
  obtain ⟨m, σ, hσ, -, h⟩ := h
  obtain ⟨y, hy⟩ := exists_posOn b
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  obtain ⟨v, hv, hv0⟩ := (wt I σ (n • lam)).ne_bot_iff.1 h.ne_bot
  obtain ⟨hU, hU'⟩ := h.unipotent_apply hσ hc hy hv
  have hLT : dynamicLeviIdeal k A c = I := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hy.isRegularCochar
  -- the function `lam` on `P_c`
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul lam).val
  have hlam : ∀ t (ht : ∀ a ∈ I, t.ofConv a = 0), torusPtChar I t ht (Multiplicative.ofAdd lam) = t.ofConv a := fun t ht => by
    rw [torusPtChar_ofAdd, ← ha]; rfl
  let E := dynCoeff k c 0 a
  have hE : ∀ p, KillsIdeal k A (dynamicParabolicIdeal k A c) p → ∃ (l : WithConv (A →ₐ[k] k)) (hl : ∀ a ∈ I, l.ofConv a = 0),
      (∀ a, l.ofConv a = p.ofConv (dynCoeff k c 0 a)) ∧ KillsIdeal k A (dynamicUnipotentIdeal k A c) (l⁻¹ * p) ∧
      p.ofConv E = torusPtChar I l hl (Multiplicative.ofAdd lam) := fun p hp => by
    obtain ⟨l, h1, h2, h3⟩ := BMR.exists_limit c hp
    rw [hLT] at h2
    exact ⟨l, h2, h1, h3, by rw [hlam l h2, h1]⟩
  have hEmul : ∀ p q, KillsIdeal k A (dynamicParabolicIdeal k A c) p → KillsIdeal k A (dynamicParabolicIdeal k A c) q →
      (p * q).ofConv E = p.ofConv E * q.ofConv E := fun p q hp hq => by
    obtain ⟨l, hl, h1, -, h2⟩ := hE p hp
    obtain ⟨l', hl', h1', -, h2'⟩ := hE q hq
    have hpq : KillsIdeal k A (dynamicParabolicIdeal k A c) (p * q) :=
      (killsIdeal_parabolic_iff k _).2 (mul_mem ((killsIdeal_parabolic_iff k _).1 hp) ((killsIdeal_parabolic_iff k _).1 hq))
    obtain ⟨l'', hl'', h1'', -, h2''⟩ := hE _ hpq
    obtain rfl := limit_mul_eq c hp hq h1 h1' h1''
    rw [h2, h2', h2'', torusPtChar_mul I hl hl' hl'']
  -- the matrix coefficient
  obtain ⟨π, -, hπ1, hπ2⟩ := exists_wtProj hT hσ (n • lam)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  let f : Module.Dual k (Fin m → k) := (v j)⁻¹ • ((LinearMap.proj j : (Fin m → k) →ₗ[k] k) ∘ₗ π)
  have hfv : f v = 1 := by
    change (v j)⁻¹ • (π v) j = 1
    rw [hπ1 v hv]; exact inv_mul_cancel₀ hj
  have hf0 : ∀ w ∈ ⨆ (ν) (_ : ν ≠ n • lam), wt I σ ν, f w = 0 := fun w hw => by
    have : (⨆ (ν) (_ : ν ≠ n • lam), wt I σ ν) ≤ LinearMap.ker f := iSup₂_le fun ν hν w hw => by
      change (v j)⁻¹ • (π w) j = 0
      rw [hπ2 ν hν w hw]; simp
    exact this hw
  obtain ⟨F, hF⟩ := hσ f v
  have hFcell : ∀ u p, KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u → KillsIdeal k A (dynamicParabolicIdeal k A c) p →
      (u * p).ofConv F = p.ofConv E ^ n := fun u p hu hp => by
    obtain ⟨l, hl, -, h1, h2⟩ := hE p hp
    have h3 : σ p v = torusPtChar I l hl (Multiplicative.ofAdd (n • lam)) • v := by
      have : p = l * (l⁻¹ * p) := by group
      rw [this, map_mul, mul_apply_eq_comp, hU _ h1, hv l hl]
    have h4 : f (σ u v) = 1 := by
      have h5 := hf0 _ (hU' u hu)
      rwa [map_sub, hfv, sub_eq_zero] at h5
    rw [← hF, map_mul, mul_apply_eq_comp, h3, map_smul, map_smul, h4, smul_eq_mul, mul_one, ofAdd_nsmul, map_pow, h2]
  have hF0 : F ≠ 0 := fun h0 => by
    have h1 := hF 1
    rw [map_one, one_apply_eq_self, hfv, h0, map_zero] at h1
    exact one_ne_zero h1
  -- its root is a rational function, and `A` is integrally closed
  obtain ⟨s, B, hs, hB⟩ := exists_mul_eq_on_cell c E
  have hBF : B ^ n = s ^ n * F := by
    refine sub_eq_zero.1 (eq_zero_of_forall_cell c fun u p hu hp => ?_)
    rw [map_sub, map_mul, map_pow, map_pow, hB u p hu hp, hFcell u p hu hp, mul_pow, sub_self]
  have := isIntegrallyClosed_hopf (k := k) (A := A)
  let K := FractionRing A
  have hsK : algebraMap A K s ≠ 0 := fun h => hs (IsFractionRing.injective A K (h.trans (map_zero _).symm))
  obtain ⟨φ, hφ⟩ : ∃ φ : A, algebraMap A K φ = algebraMap A K B / algebraMap A K s := by
    refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hn ?_
    have h1 : (algebraMap A K B / algebraMap A K s) ^ n = algebraMap A K F := by
      rw [div_pow, div_eq_iff (pow_ne_zero n hsK), ← map_pow, hBF, map_mul, map_pow, mul_comm]
    rw [h1]; exact isIntegral_algebraMap
  have hφB : B = s * φ := IsFractionRing.injective A K (by rw [map_mul, hφ, mul_div_cancel₀ _ hsK])
  have hφ0 : φ ≠ 0 := fun h0 => by
    rw [hφB, h0, mul_zero, zero_pow hn.ne'] at hBF
    exact (mul_ne_zero (pow_ne_zero n hs) hF0) hBF.symm
  -- `φ` is semi-invariant under `P_c`
  have hsemi : ∀ q, KillsIdeal k A (dynamicParabolicIdeal k A c) q → rightTransAlgHom q φ = q.ofConv E • φ := fun q hq => by
    have hR : ∀ (g : WithConv (A →ₐ[k] k)) x, g.ofConv (rightTransAlgHom q x) = (g * q).ofConv x := fun g x => by
      rw [← comp_rightTransAlgHom]; rfl
    have h1 : s * rightTransAlgHom q s * (rightTransAlgHom q φ - q.ofConv E • φ) = 0 := by
      refine eq_zero_of_forall_cell c fun u p hu hp => ?_
      have hpq : KillsIdeal k A (dynamicParabolicIdeal k A c) (p * q) :=
        (killsIdeal_parabolic_iff k _).2 (mul_mem ((killsIdeal_parabolic_iff k _).1 hp) ((killsIdeal_parabolic_iff k _).1 hq))
      have h2 := hB u p hu hp
      have h3 := hB u (p * q) hu hpq
      rw [hEmul p q hp hq] at h3
      rw [hφB, map_mul] at h2 h3
      rw [← mul_assoc u p q] at h3
      rw [map_mul, map_mul, map_sub, map_smul, hR, hR, smul_eq_mul]
      linear_combination (u * p).ofConv s * h3 - (u * p * q).ofConv s * q.ofConv E * h2
    have h2 : rightTransAlgHom q s ≠ 0 := fun h0 => hs (by
      have h3 : ∀ g : WithConv (A →ₐ[k] k), g.ofConv s = 0 := fun g => by
        have h4 := hR (g * q⁻¹) s
        rwa [h0, map_zero, inv_mul_cancel_right, eq_comm] at h4
      exact eq_zero_of_forall_cell c fun u p _ _ => h3 _)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (mul_ne_zero hs h2))
  -- the module generated by `φ`
  obtain ⟨W, hW, hφW⟩ := (regularComodule k A).exists_fg_subcomodule_mem φ
  let w : W.toSubmodule := ⟨φ, hφW⟩
  have hw0 : w ≠ 0 := fun h => hφ0 (congrArg Subtype.val h)
  have hrep : ∀ q, KillsIdeal k A (dynamicParabolicIdeal k A c) q → W.toComodule.rep q w = q.ofConv E • w := fun q hq =>
    Subtype.ext ((regularSubcomodule_toAutHom_apply W q w).trans (hsemi q hq))
  have hwt : w ∈ wt I W.toComodule.rep lam := fun t ht => by
    have ht' : KillsIdeal k A (dynamicLeviIdeal k A c) t := by rw [hLT]; exact ht
    have htP : KillsIdeal k A (dynamicParabolicIdeal k A c) t := fun x hx =>
      ht' x (dynamicParabolicIdeal_le_dynamicLeviIdeal (R := k) (A := A) (c := c) hx)
    obtain ⟨l, hl, h1, -, h2⟩ := hE t htP
    obtain rfl := limit_eq_self c ht' h1
    rw [hrep _ htP, h2]
  exact hasSimple_of_fixed W.toComodule.isRational_rep hwt hw0 fun i hi => rootPt_apply_of_line hwt hw0 i.2 fun a =>
    ⟨_, hrep _ ((killsIdeal_parabolic_iff k _).2 (rootPt_mem_parSubgroup_of_pos I hred hT i.2 hc (hy.pos_of_isPos hi) a))⟩

end GroupScheme
end AlgebraicGeometry
