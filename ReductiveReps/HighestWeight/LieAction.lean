/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Algebra.DirectSum.LinearMap
import ReductiveReps.HighestWeight.Primitive
import AlgGroups.Structure.Lie.RootBracket

/-!
# The action of the Lie algebra on a rational representation

`G = Spec A` is an affine algebraic group over the algebraically closed field `k`, with `A` reduced, and `ρ` is a finite-dimensional rational
representation of `G(k)`.

* `IsRational.act hρ X`: the operator on `V` given by a linear functional `X` on `A`. It is `ρ g` for the functional `g ∈ G(k)` (`act_point`), it is
  multiplicative for the convolution product (`act_mul`) and natural in `V` (`act_natural`).
* `IsRational.lie hρ D`: the action of a point derivation `D ∈ Lie(G)`, with `lie_lie` (brackets), `lie_Ad` (conjugation by `G(k)`), `lie_natural`.
* `dchar I μ D`: the value at `D` of the differential of the character `μ` of `T = Spec (A ⧸ I)`; `Lie(T)` acts on the weight space of `μ` through
  `dchar I μ` (`lie_of_mem_wt`), and on the root space of `β` through `dchar I β` (`lie_eq_dchar_smul`).
* `IsRational.lie_rootDer_of_fixed`: a vector fixed by the root subgroup `U_α` is killed by `Lie(U_α)`.
* `IsRational.trace_lie_cocharDer`: `tr_V(dy(1) dz(1)) = ∑_ν dim(V_ν) ⟨ν, y⟩ ⟨ν, z⟩` in `k`, for cocharacters `y`, `z` of `T`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

open PointDerivation

section Points

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- Regular functions on a reduced group are determined by their values at the points. -/
theorem eq_of_forall_point [_root_.IsReduced A] {F F' : A} (h : ∀ g : WithConv (A →ₐ[k] k), g.ofConv F = g.ofConv F') : F = F' := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (sub_ne_zero.2 hne)
  exact hφ (by rw [map_sub, sub_eq_zero]; exact h (WithConv.toConv φ))

/-- Regular functions which agree on the points of a reduced closed subgroup `Spec (A ⧸ I)` agree modulo `I`. -/
theorem mk_eq_of_forall_point {I : Ideal A} [_root_.IsReduced (A ⧸ I)] {F F' : A}
    (h : ∀ t : WithConv (A →ₐ[k] k), (∀ a ∈ I, t.ofConv a = 0) → t.ofConv F = t.ofConv F') : Ideal.Quotient.mk I F = Ideal.Quotient.mk I F' := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (sub_ne_zero.2 hne)
  refine hφ ?_
  rw [map_sub, sub_eq_zero]
  exact h (WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k I))) fun a ha => by
    change φ (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

end Points

section Act

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {σ : Representation k (WithConv (A →ₐ[k] k)) W}

namespace IsRational

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] in
theorem point_choose (hρ : IsRational ρ) (f : Module.Dual k V) (v : V) (g : WithConv (A →ₐ[k] k)) : g.ofConv (hρ f v).choose = f (ρ g v) :=
  ((hρ f v).choose_spec g).symm

/-- The matrix coefficient `g ↦ f (ρ g v)`, as an element of `A`. -/
noncomputable def mcoeff (hρ : IsRational ρ) : Module.Dual k V →ₗ[k] V →ₗ[k] A :=
  LinearMap.mk₂ k (fun f v => (hρ f v).choose)
    (fun f f' v => eq_of_forall_point (k := k) fun g => by
      rw [map_add g.ofConv, point_choose, point_choose, point_choose]; rfl)
    (fun c f v => eq_of_forall_point (k := k) fun g => by rw [map_smul g.ofConv, point_choose, point_choose]; rfl)
    (fun f v v' => eq_of_forall_point (k := k) fun g => by
      rw [map_add g.ofConv, point_choose, point_choose, point_choose, map_add, map_add])
    (fun c f v => eq_of_forall_point (k := k) fun g => by rw [map_smul g.ofConv, point_choose, point_choose, map_smul, map_smul])

theorem mcoeff_apply (hρ : IsRational ρ) (f : Module.Dual k V) (v : V) (g : WithConv (A →ₐ[k] k)) : g.ofConv (hρ.mcoeff f v) = f (ρ g v) :=
  hρ.point_choose f v g

variable [FiniteDimensional k V] [FiniteDimensional k W]

/-- The action of a linear functional on the coordinate ring. -/
noncomputable def act (hρ : IsRational ρ) : (A →ₗ[k] k) →ₗ[k] Module.End k V :=
  LinearMap.mk₂ k (fun X v => ∑ i, X (hρ.mcoeff ((Module.finBasis k V).coord i) v) • Module.finBasis k V i)
    (fun X Y v => by simp [add_smul, Finset.sum_add_distrib]) (fun c X v => by simp [mul_smul, Finset.smul_sum])
    (fun X v w => by simp [add_smul, Finset.sum_add_distrib]) (fun c X v => by simp [mul_smul, Finset.smul_sum])

theorem dual_act (hρ : IsRational ρ) (f : Module.Dual k V) (X : A →ₗ[k] k) (v : V) : f (hρ.act X v) = X (hρ.mcoeff f v) := by
  have h : f = ∑ i, f (Module.finBasis k V i) • (Module.finBasis k V).coord i := by
    refine (Module.finBasis k V).ext fun j => ?_
    simp
  conv_rhs => rw [h, map_sum, LinearMap.sum_apply, map_sum]
  change f (∑ i, X (hρ.mcoeff ((Module.finBasis k V).coord i) v) • Module.finBasis k V i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

omit [IsAlgClosed k] [FiniteDimensional k V] in
theorem ext_dual {v w : V} (h : ∀ f : Module.Dual k V, f v = f w) : v = w := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  exact fun f => by rw [map_sub, h, sub_self]

theorem act_point (hρ : IsRational ρ) (g : WithConv (A →ₐ[k] k)) : hρ.act g.ofConv.toLinearMap = ρ g :=
  LinearMap.ext fun v => ext_dual fun f => by rw [dual_act]; exact hρ.mcoeff_apply f v g

/-- The comultiplication of a matrix coefficient. -/
theorem comul_mcoeff (hρ : IsRational ρ) (f : Module.Dual k V) (v : V) : Coalgebra.comul (R := k) (hρ.mcoeff f v) =
    ∑ i, hρ.mcoeff f (Module.finBasis k V i) ⊗ₜ[k] hρ.mcoeff ((Module.finBasis k V).coord i) v := by
  have : _root_.IsReduced (A ⊗[k] A) := isReduced_tensorProduct_of_isAlgClosed (k := k)
  have : Algebra.FiniteType k (A ⊗[k] A) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  by_contra hne
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (sub_ne_zero.2 hne)
  refine hφ ?_
  let g : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp Algebra.TensorProduct.includeLeft)
  let h : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp Algebra.TensorProduct.includeRight)
  have h1 : ∀ a b : A, φ (a ⊗ₜ[k] b) = g.ofConv a * h.ofConv b := fun a b => by
    change _ = φ (a ⊗ₜ 1) * φ (1 ⊗ₜ b)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h2 : ∀ x : A ⊗[k] A, φ x = LinearMap.mul' k k (TensorProduct.map g.ofConv.toLinearMap h.ofConv.toLinearMap x) := fun x => by
    induction x with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b => rw [h1]; rfl
  have h3 : φ (Coalgebra.comul (R := k) (hρ.mcoeff f v)) = (g * h).ofConv (hρ.mcoeff f v) := h2 _
  rw [map_sub, h3, mcoeff_apply, map_sum, map_mul, mul_apply_eq_comp, sub_eq_zero]
  simp only [h1, mcoeff_apply]
  conv_lhs => rw [← (Module.finBasis k V).sum_repr (ρ h v), map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl

theorem act_mul (hρ : IsRational ρ) (X Y : WithConv (A →ₗ[k] k)) : hρ.act (X * Y).ofConv = hρ.act X.ofConv * hρ.act Y.ofConv :=
  LinearMap.ext fun v => ext_dual fun f => by
    rw [dual_act, mul_apply_eq_comp, dual_act]
    change LinearMap.mul' k k (TensorProduct.map X.ofConv Y.ofConv (Coalgebra.comul (R := k) (hρ.mcoeff f v))) = _
    rw [comul_mcoeff, map_sum, map_sum]
    conv_rhs => rw [← (Module.finBasis k V).sum_repr (hρ.act Y.ofConv v), map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← Module.Basis.coord_apply, dual_act]; rfl

/-- The action is natural for equivariant maps. -/
theorem act_natural (hρ : IsRational ρ) (hσ : IsRational σ) (φ : V →ₗ[k] W) (hφ : ∀ g v, φ (ρ g v) = σ g (φ v)) (X : A →ₗ[k] k) (v : V) :
    φ (hρ.act X v) = hσ.act X (φ v) := ext_dual fun f => by
  rw [dual_act, ← LinearMap.comp_apply, dual_act]
  refine congrArg X (eq_of_forall_point (k := k) fun g => ?_)
  rw [mcoeff_apply, mcoeff_apply, LinearMap.comp_apply, hφ]

/-- The action of the Lie algebra of point derivations. -/
noncomputable def lie (hρ : IsRational ρ) : PointDerivation k A →ₗ[k] Module.End k V where
  toFun D := hρ.act D.toLinearMap
  map_add' D E := hρ.act.map_add D.toLinearMap E.toLinearMap
  map_smul' c D := hρ.act.map_smul c D.toLinearMap

theorem lie_apply (hρ : IsRational ρ) (D : PointDerivation k A) : hρ.lie D = hρ.act D.toLinearMap := rfl

theorem lie_lie (hρ : IsRational ρ) (D E : PointDerivation k A) : hρ.lie ⁅D, E⁆ = hρ.lie D * hρ.lie E - hρ.lie E * hρ.lie D := by
  change hρ.act (toConvDual D * toConvDual E - toConvDual E * toConvDual D).ofConv = _
  rw [WithConv.ofConv_sub, map_sub, act_mul, act_mul]; rfl

theorem lie_Ad (hρ : IsRational ρ) (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) : hρ.lie (Ad g D) = ρ g * hρ.lie D * ρ g⁻¹ := by
  change hρ.act (toConvDual (Ad g D)).ofConv = _
  rw [toConvDual_Ad, act_mul, act_mul]
  exact congrArg₂ _ (congrArg₂ _ (hρ.act_point g) rfl) (hρ.act_point g⁻¹)

theorem lie_natural (hρ : IsRational ρ) (hσ : IsRational σ) (φ : V →ₗ[k] W) (hφ : ∀ g v, φ (ρ g v) = σ g (φ v)) (D : PointDerivation k A) (v : V) :
    φ (hρ.lie D v) = hσ.lie D (φ v) := act_natural hρ hσ φ hφ _ v

end IsRational

end Act

/-! ### Characters and their differentials -/

section Torus

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A) [I.IsHopfIdeal k]

/-- A function on `G` which restricts to the character `μ` of `T`. -/
noncomputable def charLift (μ : CharLattice k I) : A := (Ideal.Quotient.mk_surjective (Additive.toMul μ).val).choose

theorem mk_charLift (μ : CharLattice k I) : Ideal.Quotient.mk I (charLift I μ) = (Additive.toMul μ).val :=
  (Ideal.Quotient.mk_surjective (Additive.toMul μ).val).choose_spec

/-- The differential of the character `μ` of `T`, on `Lie(T)`. (On the rest of `Lie(G)` its values depend on a choice.) -/
noncomputable def dchar (μ : CharLattice k I) : Module.Dual k (PointDerivation k A) where
  toFun D := D (charLift I μ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I}

theorem dchar_apply {μ : CharLattice k I} {D : PointDerivation k A} (hD : D ∈ pointDerivationKill (k := k) I) {a : A}
    (ha : Ideal.Quotient.mk I a = (Additive.toMul μ).val) : dchar I μ D = D a := by
  have h : charLift I μ - a ∈ I := by rw [← Ideal.Quotient.eq, mk_charLift, ha]
  have := hD _ h
  rwa [map_sub, sub_eq_zero] at this

theorem counit_of_mk_eq {μ : CharLattice k I} {a : A} (ha : Ideal.Quotient.mk I a = (Additive.toMul μ).val) : Coalgebra.counit (R := k) a = 1 := by
  have h1 : Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) = 1 := by rw [ha]; exact (Additive.toMul μ).isGroupLikeElem_val.counit_eq_one
  exact h1

theorem dchar_add {D : PointDerivation k A} (hD : D ∈ pointDerivationKill (k := k) I) (μ ν : CharLattice k I) :
    dchar I (μ + ν) D = dchar I μ D + dchar I ν D := by
  have h : Ideal.Quotient.mk I (charLift I μ * charLift I ν) = (Additive.toMul (μ + ν)).val := by
    rw [map_mul, mk_charLift, mk_charLift]; rfl
  rw [dchar_apply hD h, D.apply_mul, counit_of_mk_eq (mk_charLift I μ), counit_of_mk_eq (mk_charLift I ν), one_mul, mul_one, add_comm]; rfl

/-- The differential at `D ∈ Lie(T)`, as a homomorphism `X(T) → k`. -/
noncomputable def dcharHom {D : PointDerivation k A} (hD : D ∈ pointDerivationKill (k := k) I) : CharLattice k I →+ k :=
  AddMonoidHom.mk' (fun μ => dchar I μ D) (dchar_add hD)

theorem dchar_cocharDer {γ : Cocharacter k (Spec[k] A)} (hγ : CocharFactorsThrough I γ) (μ : CharLattice k I) :
    dchar I μ (cocharDer k γ) = ((cocharLatticeOf I γ hγ μ : ℤ) : k) := cocharDer_groupLike I hγ (Additive.toMul μ) _ (mk_charLift I μ)

variable [IsAlgClosed k]

/-- An element of `Lie(T)` is determined by the differentials of the characters. -/
theorem eq_zero_of_dchar (hT : IsTorus k (Spec[k] (A ⧸ I))) {D : PointDerivation k A} (hD : D ∈ pointDerivationKill (k := k) I)
    (h : ∀ μ, dchar I μ D = 0) : D = 0 := by
  let D' : (A ⧸ I) →ₗ[k] k := (I.restrictScalars k).liftQ D.toLinearMap fun a ha => hD a ha
  have hD' : ∀ a, D' (Ideal.Quotient.mk I a) = D a := fun a => rfl
  have h0 : D' ∘ₗ (torusCharEquiv I hT).symm.toLinearEquiv.toLinearMap = 0 := by
    refine LinearMap.ext fun x => ?_
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single μ c =>
      have h1 : (torusCharEquiv I hT).symm (AddMonoidAlgebra.single μ c) = c • (Additive.toMul μ).val := by
        have h2 : (torusCharEquiv I hT) (c • (Additive.toMul μ).val) = AddMonoidAlgebra.single μ c := by
          rw [map_smul, torusCharEquiv_groupLike]; simp
        rw [← h2]
        exact (torusCharEquiv I hT).toAlgEquiv.symm_apply_apply _
      change D' ((torusCharEquiv I hT).symm (AddMonoidAlgebra.single μ c)) = 0
      rw [h1, map_smul, ← mk_charLift, hD']
      exact (congrArg (c • ·) (h μ)).trans (smul_zero c)
  ext a
  obtain ⟨x, hx⟩ := (torusCharEquiv I hT).symm.surjective (Ideal.Quotient.mk I a)
  rw [← hD', ← hx]
  exact LinearMap.congr_fun h0 x

variable [Algebra.FiniteType k A] [_root_.IsReduced A] [_root_.IsReduced (A ⧸ I)]

/-- `Lie(T)` acts on the root space of `β` through the differential of `β`. -/
theorem lie_eq_dchar_smul (hT : IsTorus k (Spec[k] (A ⧸ I))) {β : CharLattice k I} {h x : PointDerivation k A}
    (hh : h ∈ pointDerivationKill (k := k) I) (hx : x ∈ pdWeightSpace I hT β) : ⁅h, x⁆ = dchar I β h • x := by
  ext a
  have h1 : Ideal.Quotient.mk I (adCoeff x a) = Ideal.Quotient.mk I (x a • charLift I β) := mk_eq_of_forall_point fun t ht => by
    have h2 : t.ofConv (adCoeff x a) = Ad t x a := AdR_eq_Ad_apply t x a
    rw [h2, Ad_of_mem_pdWeightSpace I hT t ht hx, map_smul, torusPtChar_ofAdd, ← mk_charLift]
    exact mul_comm _ _
  have h2 := hh _ (Ideal.Quotient.eq.1 h1)
  have h3 := congrArg TrivSqZeroExt.snd (AdR_toDualAlgHom h x a)
  have h4 : TrivSqZeroExt.snd (AdR (WithConv.toConv h.toDualAlgHom) x a) = h (adCoeff x a) := toDualAlgHom_snd h _
  rw [h4] at h3
  rw [map_sub, sub_eq_zero, h3, map_smul] at h2
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h2
  rw [h2]; exact mul_comm _ _

end Torus

/-! ### The action on weight vectors and on vectors fixed by root subgroups -/

namespace IsRational

section Weights

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
  {I : Ideal A} [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- `Lie(T)` acts on the weight space of `μ` through the differential of `μ`. -/
theorem lie_of_mem_wt (hρ : IsRational ρ) {μ : CharLattice k I} {v : V} (hv : v ∈ wt I ρ μ) {h : PointDerivation k A}
    (hh : h ∈ pointDerivationKill (k := k) I) : hρ.lie h v = dchar I μ h • v := ext_dual fun f => by
  rw [lie_apply, dual_act]
  have h1 : Ideal.Quotient.mk I (hρ.mcoeff f v) = Ideal.Quotient.mk I (f v • charLift I μ) := mk_eq_of_forall_point fun t ht => by
    rw [mcoeff_apply, hv t ht, map_smul, torusPtChar_ofAdd, ← mk_charLift, map_smul]
    exact mul_comm _ _
  have h2 := hh _ (Ideal.Quotient.eq.1 h1)
  rw [map_sub, sub_eq_zero, map_smul] at h2
  rw [map_smul]
  exact h2.trans (mul_comm _ _)

end Weights

section Reductive

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

omit [IsDomain (A ⧸ I)] in
/-- A vector fixed by the root subgroup of `α` is killed by its Lie algebra. -/
theorem lie_rootDer_of_fixed (hρ : IsRational ρ) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) {v : V}
    (hv : ∀ a, ρ (rootPt I hred hT hα a) v = v) : hρ.lie (rootDer I hred hT hα) v = 0 := ext_dual fun f => by
  have := IsAlgClosed.instInfinite (K := k)
  rw [lie_apply, dual_act, map_zero]
  change rootDer I hred hT hα (hρ.mcoeff f v) = 0
  rw [rootDer_apply]
  have h1 : (GaHopf.equivPoly k).symm (rootComorph I hred hT hα (hρ.mcoeff f v)) = Polynomial.C (f v) := Polynomial.funext fun a => by
    have h2 := hρ.mcoeff_apply f v (rootPt I hred hT hα a)
    rw [hv] at h2
    rw [Polynomial.eval_C, ← h2, ← Polynomial.coe_aeval_eq_eval]; rfl
  have h3 : rootComorph I hred hT hα (hρ.mcoeff f v) = algebraMap k (GaHopf k) (f v) := by
    rw [AlgEquiv.symm_apply_eq] at h1
    rw [h1]; exact (GaHopf.equivPoly k).commutes (f v)
  rw [h3, PointDerivation.apply_algebraMap]

omit [IsDomain (A ⧸ I)] in
/-- The operators of a root space kill the vectors fixed by the root subgroup. -/
theorem lie_of_fixed (hρ : IsRational ρ) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) {v : V}
    (hv : ∀ a, ρ (rootPt I hred hT hα a) v = v) {x : PointDerivation k A} (hx : x ∈ pdWeightSpace I hT.isTorus α) : hρ.lie x v = 0 := by
  rw [pdWeightSpace_eq_span_rootDer I hred hT hα] at hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [map_smul, LinearMap.smul_apply, hρ.lie_rootDer_of_fixed hα hv, smul_zero]

variable (ρ) in
/-- `∑_ν dim(V_ν) ⟨ν, y⟩ ⟨ν, z⟩`. -/
noncomputable def _root_.AlgebraicGeometry.GroupScheme.wtGram (I : Ideal A) [I.IsHopfIdeal k] (y z : CocharLattice k I) : ℤ :=
  ∑ᶠ ν : CharLattice k I, (Module.finrank k (wt I ρ ν) : ℤ) * (y ν * z ν)

include hT in
/-- **The trace form on `Lie(T)`.** `tr_V(dy(1) dz(1)) = ∑_ν dim(V_ν) ⟨ν, y⟩ ⟨ν, z⟩` in `k`. -/
theorem trace_lie_cocharDer (hρ : IsRational ρ) {γ δ : Cocharacter k (Spec[k] A)} (hγ : CocharFactorsThrough I γ)
    (hδ : CocharFactorsThrough I δ) : LinearMap.trace k V (hρ.lie (cocharDer k γ) * hρ.lie (cocharDer k δ)) =
      ((wtGram ρ I (cocharLatticeOf I γ hγ) (cocharLatticeOf I δ hδ) : ℤ) : k) := by
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_wt hT.isTorus (ρ := ρ)) (iSup_wt_eq_top hT.isTorus hρ)
  have hact : ∀ ν, ∀ v ∈ wt I ρ ν, (hρ.lie (cocharDer k γ) * hρ.lie (cocharDer k δ)) v =
      (((cocharLatticeOf I γ hγ ν * cocharLatticeOf I δ hδ ν : ℤ)) : k) • v := fun ν v hv => by
    rw [mul_apply_eq_comp, hρ.lie_of_mem_wt hv (cocharDer_mem_pointDerivationKill I hδ), map_smul,
      hρ.lie_of_mem_wt hv (cocharDer_mem_pointDerivationKill I hγ), dchar_cocharDer hγ, dchar_cocharDer hδ, smul_smul, Int.cast_mul, mul_comm]
  have hmaps : ∀ ν, Set.MapsTo (hρ.lie (cocharDer k γ) * hρ.lie (cocharDer k δ)) (wt I ρ ν) (wt I ρ ν) := fun ν v hv => by
    rw [hact ν v hv]; exact Submodule.smul_mem _ _ hv
  have hfin : {ν | wt I ρ ν ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_wt hT.isTorus)
  rw [LinearMap.trace_eq_sum_trace_restrict' hint hfin hmaps, wtGram, finsum_eq_sum_of_support_subset (s := hfin.toFinset), Int.cast_sum]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    have h1 : (hρ.lie (cocharDer k γ) * hρ.lie (cocharDer k δ)).restrict (hmaps ν) =
        (((cocharLatticeOf I γ hγ ν * cocharLatticeOf I δ hδ ν : ℤ)) : k) • LinearMap.id := LinearMap.ext fun v => Subtype.ext (hact ν v v.2)
    rw [h1, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm, Int.cast_mul (Module.finrank k (wt I ρ ν) : ℤ), Int.cast_natCast]
  · intro ν hν
    rw [Set.Finite.coe_toFinset]
    intro h0
    refine hν ?_
    change (Module.finrank k (wt I ρ ν) : ℤ) * _ = 0
    rw [h0, finrank_bot, Nat.cast_zero, zero_mul]

end Reductive

end IsRational

end GroupScheme
end AlgebraicGeometry
