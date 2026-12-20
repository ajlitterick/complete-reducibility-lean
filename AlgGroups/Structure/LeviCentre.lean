/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlgGroups.Structure.VeryGoodCentralizers
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# The centre of a Levi subgroup containing a maximal torus

Throughout, `k` is an algebraically closed field, `H = Spec A` is a connected reductive group over
`k` (`hred : IsReductive k H`), `T = Spec (A ⧸ I)` is a maximal torus (`hT : IsMaxTorusIdeal k A I`)
with character lattice `X = CharLattice k I` and root system `Φ = rootSet I hT.isTorus`, and
`L = Spec (A ⧸ J)` is a Levi subgroup of `H` containing `T` (`hL : IsLeviIdeal k A J`, `J ≤ I`).
Its roots are `Φ_L = leviIdealRoots I hT.isTorus J`: the roots `α` whose weight space in `Lie H`
lies in `Lie L`. For `J = dynamicLeviIdeal k A c` with `c` factoring through `T` these are the
roots `α` with `⟨α, c⟩ = 0` (`leviIdealRoots_dynamicLeviIdeal`).

## Main definitions

* `torusKernel I hT S`: the subgroup `{t ∈ T(k) : α(t) = 1 for all α ∈ S}` of `H(k)`, for `S ⊆ X`.
* `subgroupCentre Q`: the centre `Z(Q)` of a subgroup `Q ≤ G`, as a subgroup of `G`.
* `centrePTorsion p Q`: `Z(Q)_p = {x ∈ Z(Q) | x ^ p = 1}`.
* `leviIdealRoots I hT J`: the roots of `(L, T)`.

## Main results

* `subgroupCentre_killSubgroup_eq_torusKernel`: `Z(L)(k) = {t ∈ T(k) : α(t) = 1 for all α ∈ Φ_L}`.
  Equivalently (`mem_subgroupCentre_killSubgroup_iff`) `C_{L(k)}(L(k))` is this group, and
  (`subgroupCentreKillSubgroupEquivHom`) it is `Hom(X / ℤΦ_L, kˣ)`.
* `torusKernelEquivHom`: `{t ∈ T(k) : α(t) = 1, α ∈ S} ≃* Hom(X / ℤS, kˣ)`.
* `leviIdealRoots_dynamicLeviIdeal`: for `J = dynamicLeviIdeal k A c`, `Φ_L = {α ∈ Φ | ⟨α, c⟩ = 0}`.
* `natCard_centrePTorsion_eq_natCard_addMonoidHom`: for a prime `p` invertible in `k`,
  `|Z(L)_p| = |Hom(X / ℤΦ_L, ℤ/p)|`.
* `natCard_centrePTorsion_eq_pow_finrank`: if `X / ℤΦ_L` has no `p`-torsion this is `p ^ r`, where
  `r = Module.finrank ℤ (X ⧸ span ℤ Φ_L)` (the rank of the quotient modulo its torsion, which is
  `dim Z(L)`).
* `isElemAb_centrePTorsion`, `finite_centrePTorsion`: `Z(L)_p` is a finite elementary abelian group.
* `finrank_quotient_leviIdealRoots_pos`, `centrePTorsion_ne_bot`: if `L ≠ H` then `r ≥ 1`, and (for
  `p` with no torsion in `X / ℤΦ_L`) `Z(L)_p ≠ 1`.
* `leviIdealRoots_rationally_closed`: `Φ_L = Φ ∩ ℚΦ_L` (every Levi subgroup is "parabolic" in this sense);
  `eq_of_leviIdealRoots_eq`: a Levi subgroup `L ⊇ T` is determined by `Φ_L`.
* `eq_of_centrePTorsion_le_subgroupCentre`: for Levi subgroups `T ≤ L ≤ M` with `X / ℤΦ_L`, `X / ℤΦ_M`
  free of `p`-torsion, if `Z(L)_p ≤ Z(M)` then `ℚΦ_L = ℚΦ_M`, `Φ_L = Φ_M` and `L = M`.
* `centralizer_centrePTorsion_eq_killSubgroup_of_isVeryGood`: for `p` very good and `L ≠ H`,
  `Z(L)_p ≠ 1` and `C_{H(k)}(Z(L)_p) = L(k)` (via `torsion_quotient_leviIdealRoots_of_isVeryGood`).

All of these are proved without a dimension theory: the rank `r` replaces `dim Z(L)`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj
open ReflectionParabolic

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Lattice lemmas -/

section Lattice

/-- If `Q` is a finitely generated abelian group without `p`-torsion, then
`|Hom(Q, ℤ/p)| = p ^ rank Q`. -/
lemma natCard_addMonoidHom_zmod_eq_pow_finrank (p : ℕ) [Fact p.Prime] (Q : Type*) [AddCommGroup Q]
    [Module.Finite ℤ Q] (h : ∀ x : Q, p • x = 0 → x = 0) :
    Nat.card (Q →+ ZMod p) = p ^ Module.finrank ℤ Q := by
  let tor := Submodule.torsion ℤ Q
  have hk : ∀ (f : Q →ₗ[ℤ] ZMod p), tor ≤ LinearMap.ker f := by
    intro f x hx
    obtain ⟨⟨n, hn⟩, hnx⟩ := (Submodule.mem_torsion_iff x).1 hx
    have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have hnx : n • x = 0 := hnx
    have hfin : 0 < addOrderOf x := by
      rw [addOrderOf_pos_iff]
      exact isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, hn0, hnx⟩
    have hp : p.Prime := Fact.out
    have hndvd : ¬ p ∣ addOrderOf x := by
      rintro ⟨m, hm⟩
      have h1 : m • x = 0 := h _ (by rw [← mul_smul, ← hm]; exact addOrderOf_nsmul_eq_zero x)
      have h2 := addOrderOf_dvd_of_nsmul_eq_zero h1
      rw [hm] at h2 hfin
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · simp [h] at hfin
        · exact h
      have := Nat.le_of_dvd hm0 h2
      nlinarith [hp.two_le]
    have h3 : ((addOrderOf x : ℕ) : ZMod p) * f x = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
    have h4 : ((addOrderOf x : ℕ) : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    exact (mul_eq_zero.1 h3).resolve_left h4
  have e1 : (Q →+ ZMod p) ≃ (Q →ₗ[ℤ] ZMod p) := (addMonoidHomLequivInt ℤ).toEquiv
  have e2 : (Q →ₗ[ℤ] ZMod p) ≃ ((Q ⧸ tor) →ₗ[ℤ] ZMod p) :=
    { toFun := fun f => tor.liftQ f (hk f)
      invFun := fun g => g.comp tor.mkQ
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext; simp }
  have e3 := ((Module.finBasis ℤ (Q ⧸ tor)).constr ℤ (M' := ZMod p)).toEquiv
  have hr : Module.finrank ℤ (Q ⧸ tor) = Module.finrank ℤ Q :=
    finrank_quotient_eq_of_le_torsion fun ⦃x⦄ a => a
  rw [Nat.card_congr (e1.trans (e2.trans e3.symm)), Nat.card_fun]
  simp [hr]

/-- For submodules `S ≤ B` of a finitely generated `ℤ`-module with `rank (X / S) = rank (X / B)`,
every `b ∈ B` has a nonzero multiple in `S` (i.e. `ℚS = ℚB`). -/
lemma exists_smul_mem_of_finrank_quotient_eq {X : Type*} [AddCommGroup X] [Module.Finite ℤ X]
    (S B : Submodule ℤ X) (hAB : S ≤ B)
    (h : Module.finrank ℤ (X ⧸ S) = Module.finrank ℤ (X ⧸ B)) (b : X) (hb : b ∈ B) :
    ∃ m : ℤ, m ≠ 0 ∧ m • b ∈ S := by
  have h1 := S.finrank_quotient_add_finrank
  have h2 := B.finrank_quotient_add_finrank
  have h3 := (S.submoduleOf B).finrank_quotient_add_finrank
  have h4 : Module.finrank ℤ (S.submoduleOf B) = Module.finrank ℤ S :=
    (Submodule.submoduleOfEquivOfLe hAB).finrank_eq
  have h5 : Module.finrank ℤ (B ⧸ S.submoduleOf B) = 0 := by omega
  rw [Module.finrank_eq_zero_iff] at h5
  obtain ⟨m, hm, h6⟩ := h5 (Submodule.Quotient.mk ⟨b, hb⟩)
  refine ⟨m, hm, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h6
  simpa [Submodule.submoduleOf] using h6

end Lattice

/-! ### Points of a diagonalisable group, and commutation with them -/

section Points

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable {M : Type u} [AddCommGroup M]

/-- The point of `H` obtained by evaluating `k[M]` at the character `ξ : M → k`, through a
comorphism `φ : A → k[M]` (for instance that of a torus, or of a diagonalisable subgroup). -/
noncomputable def diagPoint (φ : A →ₐc[k] AddMonoidAlgebra k M) (ξ : Multiplicative M →* k) :
    WithConv (A →ₐ[k] k) :=
  WithConv.toConv ((AddMonoidAlgebra.lift k k M ξ).comp (φ : A →ₐ[k] AddMonoidAlgebra k M))

lemma convPost_lift_convPost_singleZero (ξ : Multiplicative M →* k) (g : WithConv (A →ₐ[k] k)) :
    convPost k A (AddMonoidAlgebra.lift k k M ξ) (convPost k A AddMonoidAlgebra.singleZeroAlgHom g) = g := by
  apply WithConv.ofConv_injective
  ext a
  rw [convPost_ofConv_apply, convPost_ofConv_apply]
  simp

lemma diagPoint_conj (φ : A →ₐc[k] AddMonoidAlgebra k M) (ξ : Multiplicative M →* k)
    (g : WithConv (A →ₐ[k] k)) :
    diagPoint φ ξ * g * (diagPoint φ ξ)⁻¹ =
      convPost k A (AddMonoidAlgebra.lift k k M ξ) (diagOrbitHom k φ g) := by
  have h1 : convPost k A (AddMonoidAlgebra.lift k k M ξ) (diagCharT k φ) = diagPoint φ ξ := by
    apply WithConv.ofConv_injective
    ext a
    rw [convPost_ofConv_apply]
    simp [diagCharT, diagPoint]
  have h3 : diagOrbitHom k φ g =
      diagCharT k φ * (convPost k A AddMonoidAlgebra.singleZeroAlgHom) g * (diagCharT k φ)⁻¹ := rfl
  rw [h3, map_mul, map_mul, map_inv, h1, convPost_lift_convPost_singleZero]

lemma diagPoint_mul (φ : A →ₐc[k] AddMonoidAlgebra k M) (ξ θ : Multiplicative M →* k) :
    diagPoint φ ξ * diagPoint φ θ = diagPoint φ (ξ * θ) := by
  have h : ∀ ζ, diagPoint φ ζ =
      kPointsPullHom φ (WithConv.toConv (AddMonoidAlgebra.lift k k M ζ)) := by
    intro ζ; rfl
  rw [h, h, h, ← map_mul]
  congr 1
  apply WithConv.ofConv_injective
  ext m
  simp

lemma diagPoint_one (φ : A →ₐc[k] AddMonoidAlgebra k M) : diagPoint φ 1 = 1 := by
  have := diagPoint_mul φ 1 1
  rw [mul_one] at this
  exact mul_eq_left.1 this

lemma diagPoint_conj_coeff (φ : A →ₐc[k] AddMonoidAlgebra k M) (ξ : Multiplicative M →* k)
    (g : WithConv (A →ₐ[k] k)) (m : M) (a : A) :
    (diagPoint φ ξ * g * (diagPoint φ ξ)⁻¹).ofConv (diagConjCoeff φ m a)
      = ξ (Multiplicative.ofAdd m) * g.ofConv (diagConjCoeff φ m a) := by
  rw [diagPoint_conj, convPost_ofConv_apply]
  have : (diagOrbitHom k φ g).ofConv (diagConjCoeff φ m a)
      = AddMonoidAlgebra.single m (g.ofConv (diagConjCoeff φ m a)) := by
    ext n
    rw [diagOrbitHom_coeff, diagConjCoeff_comp]
    by_cases h : m = n
    · subst h; simp
    · simp [h]
  rw [this, AddMonoidAlgebra.lift_single]
  simp [mul_comm]

/-- A point `diagPoint φ ξ` of a diagonalisable group commutes with every point of the diagonal
centraliser of `φ`. -/
lemma diagPoint_commute (φ : A →ₐc[k] AddMonoidAlgebra k M) (ξ : Multiplicative M →* k)
    (g : WithConv (A →ₐ[k] k)) (hg : KillsIdeal k A (diagCentralizerIdeal k A φ) g) :
    diagPoint φ ξ * g = g * diagPoint φ ξ := by
  have h := diagPoint_conj φ ξ g
  rw [(killsIdeal_diagCentralizerIdeal_iff k φ g).1 hg, convPost_lift_convPost_singleZero] at h
  exact mul_inv_eq_iff_eq_mul.1 h

/-- The `m`-weight coefficients `diagConjCoeff φ m a` all lie in `J`. -/
def DiagCoeffIn (φ : A →ₐc[k] AddMonoidAlgebra k M) (m : M) (J : Ideal A) : Prop :=
  ∀ a : A, diagConjCoeff φ m a ∈ J

lemma DiagCoeffIn.apply {φ : A →ₐc[k] AddMonoidAlgebra k M} {m : M} {J : Ideal A}
    (h : DiagCoeffIn φ m J)
    {D : GroupScheme.PointDerivation k A} (hD : D ∈ pointDerivationKill J) (a : A) (z : k)
    (hz : z = D (diagConjCoeff φ m a)) : z = 0 := hz.trans (hD _ (h a))

variable [Algebra.FiniteType k A] in
lemma diagCoeffIn_of_commute
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (ξ : Multiplicative M →* k) (J : Ideal A)
    [_root_.IsReduced (A ⧸ J)]
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A J g → diagPoint φ ξ * g = g * diagPoint φ ξ)
    (m : M) (hne : ξ (Multiplicative.ofAdd m) ≠ 1) : DiagCoeffIn φ m J := by
  intro a
  refine mem_of_forall_killsIdeal (k := k) J ?_
  intro g hg
  have h1 := diagPoint_conj_coeff φ ξ g m a
  rw [h g hg, mul_inv_cancel_right] at h1
  have h2 : (ξ (Multiplicative.ofAdd m) - 1) * g.ofConv (diagConjCoeff φ m a) = 0 := by
    rw [sub_mul, ← h1, one_mul, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

lemma lift_comp_mapDomain {N : Type u} [AddCommGroup N] (π : M →+ N) (ξ : Multiplicative M →* k)
    (θ : Multiplicative N →* k)
    (h : ∀ m, θ (Multiplicative.ofAdd (π m)) = ξ (Multiplicative.ofAdd m)) (x : AddMonoidAlgebra k M) :
    AddMonoidAlgebra.lift k k M ξ x =
      AddMonoidAlgebra.lift k k N θ (AddMonoidAlgebra.mapDomainAlgHom k k π x) := by
  have : AddMonoidAlgebra.lift k k M ξ =
      (AddMonoidAlgebra.lift k k N θ).comp (AddMonoidAlgebra.mapDomainAlgHom k k π) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro m
      simp [h]
    · exact Subsingleton.elim _ _
  rw [this]; rfl

/-- A character of `M` trivial on the kernel of a surjection `π : M → N` factors through `π`. -/
lemma exists_factor_of_ker_le {N : Type u} [AddCommGroup N] (π : M →+ N) (hπ : Function.Surjective π)
    (ξ : Multiplicative M →* k) (hS : ∀ m, π m = 0 → ξ (Multiplicative.ofAdd m) = 1) :
    ∃ θ : Multiplicative N →* k, ∀ m, θ (Multiplicative.ofAdd (π m)) = ξ (Multiplicative.ofAdd m) := by
  let ξ' : M →+ Additive kˣ := MonoidHom.toAdditiveRight (ξ.toHomUnits)
  have hS : π.ker ≤ ξ'.ker := by
    intro α h1
    show ξ' α = 0
    apply Additive.toMul.injective
    apply Units.ext
    exact hS α h1
  refine ⟨(Units.coeHom k).comp (AddMonoidHom.toMultiplicativeLeft (π.liftOfSurjective hπ ⟨ξ', hS⟩)),
    fun m => ?_⟩
  have := AddMonoidHom.liftOfRightInverse_comp_apply π _ (Function.rightInverse_surjInv hπ) ⟨ξ', hS⟩ m
  exact congrArg (fun z => ((Additive.toMul z : kˣ) : k)) this

lemma eq_one_of_mem_closure_of_forall (S : Set M) (ξ : Multiplicative M →* k)
    (hS : ∀ m ∈ S, ξ (Multiplicative.ofAdd m) = 1) :
    ∀ m ∈ AddSubgroup.closure S, ξ (Multiplicative.ofAdd m) = 1 := by
  intro m hm
  induction hm using AddSubgroup.closure_induction with
  | mem x hx => exact hS x hx
  | zero => exact map_one ξ
  | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, one_mul]
  | neg x _ hx =>
    have : ξ (Multiplicative.ofAdd (-x)) * ξ (Multiplicative.ofAdd x) = 1 := by
      rw [← map_mul, ← ofAdd_add, neg_add_cancel]; exact map_one ξ
    rwa [hx, mul_one] at this

lemma exists_quotient_ker_eq_closure (S : Set M) :
    ∃ (N : Type u) (_ : AddCommGroup N) (π : M →+ N), Function.Surjective π ∧
      ∀ m, π m = 0 ↔ m ∈ AddSubgroup.closure S :=
  ⟨M ⧸ AddSubgroup.closure S, inferInstance, QuotientAddGroup.mk' (AddSubgroup.closure S),
    QuotientAddGroup.mk'_surjective _, fun m => QuotientAddGroup.eq_zero_iff m⟩

end Points

/-! ### Points of the torus and the subgroup cut out by characters -/

section TorusKernel

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable (I : Ideal A) [I.IsHopfIdeal k]
variable (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))

/-- The point of `H` lying in `T`, at which each character `χ ∈ X(T)` takes the value `ξ χ`. -/
noncomputable def torusPoint (ξ : Multiplicative (CharLattice k I) →* k) : WithConv (A →ₐ[k] k) :=
  diagPoint (torusChar I hT) ξ

lemma torusPoint_apply (ξ : Multiplicative (CharLattice k I) →* k) (a : A) :
    (torusPoint I hT ξ).ofConv a = AddMonoidAlgebra.lift k k (CharLattice k I) ξ (torusChar I hT a) :=
  rfl

lemma torusPoint_kills (ξ : Multiplicative (CharLattice k I) →* k) :
    KillsIdeal k A I (torusPoint I hT ξ) := by
  intro x hx
  rw [torusPoint_apply, (torusChar_eq_zero_iff I hT x).2 hx, map_zero]

/-- Every point of `H` killing `I` is of the form `torusPoint I hT ξ`. -/
lemma exists_torusPoint (x : WithConv (A →ₐ[k] k)) (hx : KillsIdeal k A I x) :
    ∃ ξ : Multiplicative (CharLattice k I) →* k, x = torusPoint I hT ξ := by
  let f : (A ⧸ I) →ₐ[k] k := Ideal.Quotient.liftₐ I x.ofConv hx
  let s : AddMonoidAlgebra k (CharLattice k I) →ₐ[k] (A ⧸ I) :=
    ((torusCharEquiv I hT).symm.toBialgHom : AddMonoidAlgebra k (CharLattice k I) →ₐ[k] (A ⧸ I))
  have hs : ∀ y, s (torusCharEquiv I hT y) = y := fun y => (torusCharEquiv I hT).symm_apply_apply y
  let ξ : Multiplicative (CharLattice k I) →* k :=
    (AddMonoidAlgebra.lift k k (CharLattice k I)).symm (f.comp s)
  have hξ : AddMonoidAlgebra.lift k k (CharLattice k I) ξ = f.comp s := Equiv.apply_symm_apply _ _
  refine ⟨ξ, ?_⟩
  apply WithConv.ofConv_injective
  ext a
  rw [torusPoint_apply, hξ, torusChar_apply, AlgHom.comp_apply, hs]
  rfl

/-- For `t ∈ T(k)` and `α ∈ X(T)`, the value `α(t)` of `charEval`, as a map on `T(k)`. -/
noncomputable def charEvalHom (α : CharLattice k I) : killSubgroup (k := k) I →* kˣ :=
  (MonoidHom.eval (Multiplicative.ofAdd α)).comp (torusPointsEquiv I hT).toMonoidHom

lemma charEvalHom_apply (α : CharLattice k I) (t : killSubgroup (k := k) I) :
    charEvalHom I hT α t = charEval I hT α t := rfl

/-- `α(t) = ξ(α)` when `t = torusPoint ξ`. -/
lemma charEval_torusPoint (ξ : Multiplicative (CharLattice k I) →* k) (α : CharLattice k I)
    (t : killSubgroup (k := k) I) (h : t.1 = torusPoint I hT ξ) :
    ((charEval I hT α t : kˣ) : k) = ξ (Multiplicative.ofAdd α) := by
  obtain ⟨b, hb⟩ := (torusCharEquiv I hT).surjective (AddMonoidAlgebra.single α 1)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have ha : torusChar I hT a = AddMonoidAlgebra.single α 1 := by rw [torusChar_apply]; exact hb
  rw [charEval_val_eq I hT α t ha, h, torusPoint_apply, ha, AddMonoidAlgebra.lift_single]
  simp

/-- The subgroup `{t ∈ T(k) : α(t) = 1 for all α ∈ S}` of `T(k)`. -/
noncomputable def torusKernelPoints (S : Set (CharLattice k I)) : Subgroup (killSubgroup (k := k) I) :=
  ⨅ α ∈ S, (charEvalHom I hT α).ker

lemma mem_torusKernelPoints_iff (S : Set (CharLattice k I)) (t : killSubgroup (k := k) I) :
    t ∈ torusKernelPoints I hT S ↔ ∀ α ∈ S, charEval I hT α t = 1 := by
  simp [torusKernelPoints, charEvalHom_apply]

/-- The subgroup `{t ∈ T(k) : α(t) = 1 for all α ∈ S}` of `H(k)`: the points of the diagonalisable
subgroup of `T` cut out by the characters in `S`. -/
noncomputable def torusKernel (S : Set (CharLattice k I)) : Subgroup (WithConv (A →ₐ[k] k)) :=
  (torusKernelPoints I hT S).map (killSubgroup (k := k) I).subtype

lemma mem_torusKernel_iff (S : Set (CharLattice k I)) (x : WithConv (A →ₐ[k] k)) :
    x ∈ torusKernel I hT S ↔
      ∃ h : x ∈ killSubgroup (k := k) I, ∀ α ∈ S, charEval I hT α ⟨x, h⟩ = 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.2, (mem_torusKernelPoints_iff I hT S t).1 ht⟩
  · rintro ⟨h, h1⟩
    exact ⟨⟨x, h⟩, (mem_torusKernelPoints_iff I hT S _).2 h1, rfl⟩

lemma torusKernel_le_killSubgroup (S : Set (CharLattice k I)) :
    torusKernel I hT S ≤ killSubgroup (k := k) I := by
  intro x hx
  exact ((mem_torusKernel_iff I hT S x).1 hx).1

lemma killsIdeal_of_mem_torusKernel {S : Set (CharLattice k I)} {x : WithConv (A →ₐ[k] k)}
    (hx : x ∈ torusKernel I hT S) : KillsIdeal k A I x :=
  (mem_killSubgroup_iff I x).1 (torusKernel_le_killSubgroup I hT S hx)

/-- A homomorphism from `Multiplicative X` trivial on a subset `S` is trivial on `ℤS`
and so factors through the quotient `X / ℤS`. -/
lemma exists_hom_comp_mk_eq {X : Type*} [AddCommGroup X] (S : Set X)
    (f : Multiplicative X →* kˣ) (hf : ∀ α ∈ S, f (Multiplicative.ofAdd α) = 1) :
    ∃ g : Multiplicative (X ⧸ Submodule.span ℤ S) →* kˣ,
      g.comp (AddMonoidHom.toMultiplicative (Submodule.mkQ (Submodule.span ℤ S)).toAddMonoidHom) = f := by
  let f' : X →ₗ[ℤ] Additive kˣ := (MonoidHom.toAdditiveRight f).toIntLinearMap
  have hker : Submodule.span ℤ S ≤ LinearMap.ker f' := by
    rw [Submodule.span_le]
    intro α hα
    exact Additive.toMul.injective (hf α hα)
  refine ⟨AddMonoidHom.toMultiplicativeLeft ((Submodule.span ℤ S).liftQ f' hker).toAddMonoidHom, ?_⟩
  ext x
  rfl

/-- **The group `{t ∈ T(k) : α(t) = 1, α ∈ S}` is `Hom(X / ℤS, kˣ)`.** Restriction along
`X → X / ℤS` identifies the points of `T` killed by the characters of `S` with the characters
of `X / ℤS` into `kˣ`. -/
noncomputable def torusKernelPointsEquivHom (S : Set (CharLattice k I)) :
    torusKernelPoints I hT S ≃* (Multiplicative (CharLattice k I ⧸ Submodule.span ℤ S) →* kˣ) := by
  let mkM : Multiplicative (CharLattice k I) →* Multiplicative (CharLattice k I ⧸ Submodule.span ℤ S) :=
    AddMonoidHom.toMultiplicative (Submodule.mkQ (Submodule.span ℤ S)).toAddMonoidHom
  have hmk : Function.Surjective mkM := fun y => by
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (Multiplicative.toAdd y)
    exact ⟨Multiplicative.ofAdd x, by
      change Multiplicative.ofAdd (Submodule.mkQ (Submodule.span ℤ S) x) = y
      rw [hx]; rfl⟩
  let Φ : (Multiplicative (CharLattice k I ⧸ Submodule.span ℤ S) →* kˣ) →* torusKernelPoints I hT S :=
    { toFun := fun g => ⟨(torusPointsEquiv I hT).symm (g.comp mkM), by
        rw [mem_torusKernelPoints_iff]
        intro α hα
        change (torusPointsEquiv I hT ((torusPointsEquiv I hT).symm (g.comp mkM)))
          (Multiplicative.ofAdd α) = 1
        rw [MulEquiv.apply_symm_apply]
        have : mkM (Multiplicative.ofAdd α) = 1 :=
          congrArg Multiplicative.ofAdd ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hα))
        simp [this]⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        simp [MonoidHom.mul_comp] }
  refine (MulEquiv.ofBijective Φ ⟨fun g₁ g₂ h => ?_, fun x => ?_⟩).symm
  · have h1 := congrArg (fun z : torusKernelPoints I hT S => torusPointsEquiv I hT z.1) h
    simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply] at h1
    exact (MonoidHom.cancel_right hmk).1 h1
  · obtain ⟨g, hg⟩ := exists_hom_comp_mk_eq S (torusPointsEquiv I hT x.1) (fun α hα => by
      have := (mem_torusKernelPoints_iff I hT S x.1).1 x.2 α hα
      exact this)
    refine ⟨g, Subtype.ext ?_⟩
    simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [show g.comp mkM = torusPointsEquiv I hT x.1 from hg, MulEquiv.symm_apply_apply]

/-- The same, for the subgroup `torusKernel I hT S ≤ H(k)`. -/
noncomputable def torusKernelEquivHom (S : Set (CharLattice k I)) :
    torusKernel I hT S ≃* (Multiplicative (CharLattice k I ⧸ Submodule.span ℤ S) →* kˣ) :=
  (Subgroup.equivMapOfInjective (torusKernelPoints I hT S) (killSubgroup (k := k) I).subtype
    (Subgroup.subtype_injective _)).symm.trans (torusKernelPointsEquivHom I hT S)

end TorusKernel

/-! ### Centres and their `p`-torsion in an abstract group -/

section Centre

variable {G : Type*} [Group G]

/-- The centre `Z(Q)` of a subgroup `Q ≤ G`, as a subgroup of `G`. -/
def subgroupCentre (Q : Subgroup G) : Subgroup G := Q ⊓ Subgroup.centralizer (Q : Set G)

lemma mem_subgroupCentre_iff {Q : Subgroup G} {x : G} :
    x ∈ subgroupCentre Q ↔ x ∈ Q ∧ ∀ y ∈ Q, x * y = y * x := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun y hy => (Subgroup.mem_centralizer_iff.1 h2 y hy).symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Subgroup.mem_centralizer_iff.2 fun y hy => (h2 y hy).symm⟩

/-- `subgroupCentre Q` is the image in `G` of Mathlib's `Subgroup.center Q`. -/
lemma subgroupCentre_eq_map_center (Q : Subgroup G) :
    subgroupCentre Q = (Subgroup.center Q).map Q.subtype := by
  ext x
  rw [mem_subgroupCentre_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨x, h1⟩, Subgroup.mem_center_iff.2 fun y => Subtype.ext ?_, rfl⟩
    exact (h2 y y.2).symm
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, fun y hy => by
      have := Subgroup.mem_center_iff.1 hz ⟨y, hy⟩
      exact (congrArg Subtype.val this).symm⟩

/-- `Z(Q)_p`: the elements `x` of the centre of `Q` with `x ^ p = 1`. -/
def centrePTorsion (p : ℕ) (Q : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ subgroupCentre Q ∧ x ^ p = 1}
  one_mem' := ⟨(subgroupCentre Q).one_mem, one_pow p⟩
  mul_mem' := by
    rintro a b ⟨ha, ha2⟩ ⟨hb, hb2⟩
    refine ⟨(subgroupCentre Q).mul_mem ha hb, ?_⟩
    have hc : Commute a b := ((mem_subgroupCentre_iff.1 ha).2 b (mem_subgroupCentre_iff.1 hb).1)
    rw [hc.mul_pow, ha2, hb2, one_mul]
  inv_mem' := by
    rintro a ⟨ha, ha2⟩
    exact ⟨(subgroupCentre Q).inv_mem ha, by rw [inv_pow, ha2, inv_one]⟩

lemma mem_centrePTorsion_iff {p : ℕ} {Q : Subgroup G} {x : G} :
    x ∈ centrePTorsion p Q ↔ x ∈ subgroupCentre Q ∧ x ^ p = 1 := Iff.rfl

lemma centrePTorsion_le_subgroupCentre (p : ℕ) (Q : Subgroup G) :
    centrePTorsion p Q ≤ subgroupCentre Q := fun _ hx => hx.1

/-- `Z(Q)_p` is elementary abelian: its elements commute and have order dividing `p`. -/
lemma isElemAb_centrePTorsion (p : ℕ) (Q : Subgroup G) :
    (∀ x ∈ centrePTorsion p Q, ∀ y ∈ centrePTorsion p Q, x * y = y * x) ∧
      ∀ x ∈ centrePTorsion p Q, x ^ p = 1 :=
  ⟨fun _ hx y hy => (mem_subgroupCentre_iff.1 hx.1).2 y (mem_subgroupCentre_iff.1 hy.1).1,
    fun _ hx => hx.2⟩

end Centre

/-! ### `p`-torsion characters -/

section Torsion

variable {M : Type*} [AddCommGroup M] {p : ℕ} [Fact p.Prime] {ζ : kˣ}

/-- The character `m ↦ ζ ^ (f m)` of `M` attached to a homomorphism `f : M → ℤ/p`. -/
noncomputable def zmodHomChar (hζ : IsPrimitiveRoot ζ p) (f : M →+ ZMod p) : Multiplicative M →* kˣ :=
  (AddChar.zmodChar p hζ.pow_eq_one).toMonoidHom.comp (AddMonoidHom.toMultiplicative f)

lemma zmodHomChar_apply (hζ : IsPrimitiveRoot ζ p) (f : M →+ ZMod p) (m : M) :
    zmodHomChar hζ f (Multiplicative.ofAdd m) = ζ ^ (f m).val := rfl

lemma zmod_eq_of_pow_val_eq (hζ : IsPrimitiveRoot ζ p) (a b : ZMod p)
    (h : ζ ^ a.val = ζ ^ b.val) : a = b :=
  ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

lemma exists_zmodHomChar (hζ : IsPrimitiveRoot ζ p) (ξ : Multiplicative M →* kˣ)
    (hξ : ∀ m, ξ m ^ p = 1) : ∃ f : M →+ ZMod p, ξ = zmodHomChar hζ f := by
  have hζ' : IsPrimitiveRoot (ζ : k) p := IsPrimitiveRoot.coe_units_iff.2 hζ
  have h1 : ∀ m : M, ∃ a : ZMod p, ζ ^ a.val = ξ (Multiplicative.ofAdd m) := by
    intro m
    have h2 : ((ξ (Multiplicative.ofAdd m) : kˣ) : k) ^ p = 1 := by
      rw [← Units.val_pow_eq_pow_val, hξ, Units.val_one]
    obtain ⟨i, hi, e⟩ := hζ'.eq_pow_of_pow_eq_one h2
    refine ⟨i, Units.ext ?_⟩
    rw [ZMod.val_natCast_of_lt hi, Units.val_pow_eq_pow_val, e]
  choose f hf using h1
  have hadd : ∀ a b : ZMod p, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    intro a b
    have := (AddChar.zmodChar p hζ.pow_eq_one).map_add_eq_mul a b
    simpa only [AddChar.zmodChar_apply] using this
  refine ⟨AddMonoidHom.mk' f ?_, ?_⟩
  · intro a b
    apply zmod_eq_of_pow_val_eq hζ
    rw [hadd, hf, hf, hf, ofAdd_add, map_mul]
  · apply MonoidHom.ext
    intro m
    exact (hf (Multiplicative.toAdd m)).symm

end Torsion

/-! ### Roots of a Levi subgroup, and the centre -/

section LeviCentre

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- The roots `Φ_L` of `(L, T)` for a closed subgroup `L = Spec (A ⧸ J)` containing the torus
`T = Spec (A ⧸ I)`: the roots `α` of `(H, T)` whose weight space in `Lie H` lies in `Lie L`. -/
def leviIdealRoots (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (J : Ideal A) :
    Set (CharLattice k I) :=
  {α | α ∈ rootSet I hT ∧ pdWeightSpace I hT α ≤ pointDerivationKill (k := k) J}

lemma leviIdealRoots_subset_rootSet (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (J : Ideal A) :
    leviIdealRoots I hT J ⊆ rootSet I hT := fun _ h => h.1

lemma leviIdealRoots_mono (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {J₁ J₂ : Ideal A}
    (h : J₁ ≤ J₂) : leviIdealRoots I hT J₂ ⊆ leviIdealRoots I hT J₁ := fun _ hα =>
  ⟨hα.1, hα.2.trans fun _ hD x hx => hD x (h hx)⟩

/-- The weights of `T` on `Lie L_G(c)` other than `0` are roots with `⟨α, c⟩ = 0`. -/
lemma mem_rootSet_and_cochar_eq_zero_of_torusWeightProj_ne_zero (hM : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (D : GroupScheme.PointDerivation k A) (hD : D ∈ pointDerivationKill (dynamicLeviIdeal k A c))
    (χ : CharLattice k I) (hne : torusWeightProj I hM.isTorus χ D ≠ 0) (hχ0 : χ ≠ 0) :
    χ ∈ rootSet I hM.isTorus ∧ cocharLatticeOf I c hc χ = 0 := by
  have hkill := pointDerivationKill_dynamicLeviIdeal_eq_iSup I hM.isTorus c hc
  have hle : dynamicLeviIdeal k A c ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hM).2 hc
  have h1 := torusWeightProj_mem_pointDerivationKill I hM.isTorus _ hle hD χ
  have h2 := torusWeightProj_mem_pdWeightSpace I hM.isTorus χ D
  constructor
  · refine (mem_rootSet_iff I hM.isTorus χ).2 ⟨hχ0, ?_⟩
    intro hbot
    rw [hbot] at h2
    exact hne ((Submodule.mem_bot k).1 h2)
  · by_contra hcne
    have hind := iSupIndep_pdWeightSpace I hM.isTorus χ
    rw [Submodule.disjoint_def] at hind
    apply hne
    apply hind _ h2
    rw [hkill] at h1
    have hle2 : (⨆ α, ⨆ (_ : (cocharLatticeOf I c hc) α = 0), pdWeightSpace I hM.isTorus α) ≤
        ⨆ j, ⨆ (_ : j ≠ χ), pdWeightSpace I hM.isTorus j := by
      refine iSup_le fun β => iSup_le fun hβ => ?_
      exact le_iSup_of_le β (le_iSup_of_le (fun e => hcne (e ▸ hβ)) le_rfl)
    exact hle2 h1

/-- **Bridge.** The roots of the Levi subgroup `L_H(c) ⊇ T` are the roots `α` of `(H, T)` with
`⟨α, c⟩ = 0`. -/
theorem leviIdealRoots_dynamicLeviIdeal (hM : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    leviIdealRoots I hM.isTorus (dynamicLeviIdeal k A c) =
      {α | α ∈ rootSet I hM.isTorus ∧ cocharLatticeOf I c hc α = 0} := by
  ext α
  constructor
  · rintro ⟨hα, hle⟩
    refine ⟨hα, ?_⟩
    obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((mem_rootSet_iff I hM.isTorus α).1 hα).2
    have hDp := (mem_pdWeightSpace_iff I hM.isTorus α D).1 hD
    exact (mem_rootSet_and_cochar_eq_zero_of_torusWeightProj_ne_zero I hM c hc D (hle hD) α
      (by rw [hDp]; exact hD0) ((mem_rootSet_iff I hM.isTorus α).1 hα).1).2
  · rintro ⟨hα, hcα⟩
    refine ⟨hα, ?_⟩
    rw [pointDerivationKill_dynamicLeviIdeal_eq_iSup I hM.isTorus c hc]
    exact le_iSup_of_le α (le_iSup_of_le hcα le_rfl)

lemma mem_leviIdealRoots_dynamicLeviIdeal_iff (hM : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (α : CharLattice k I) :
    α ∈ leviIdealRoots I hM.isTorus (dynamicLeviIdeal k A c) ↔
      α ∈ rootSet I hM.isTorus ∧ cocharLatticeOf I c hc α = 0 := by
  rw [leviIdealRoots_dynamicLeviIdeal I hM c hc]; rfl

/-- A nonzero weight space of `T` on `Lie H` lying in `Lie L` is incompatible with all the
`α`-coefficients `diagConjCoeff (torusChar I hT) α a` lying in the ideal `J` of `L`. -/
lemma false_of_diagCoeffIn (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (J : Ideal A) (α : CharLattice k I)
    (hle : pdWeightSpace I hT α ≤ pointDerivationKill (k := k) J)
    (hα : pdWeightSpace I hT α ≠ ⊥) (hb : DiagCoeffIn (M := CharLattice k I) (torusChar I hT) α J) : False := by
  obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα
  apply hD0
  have hDp := (mem_pdWeightSpace_iff I hT α D).1 hD
  apply PointDerivation.ext
  intro a
  have e := torusWeightProj_apply I hT α D a
  rw [hDp] at e
  exact hb.apply (hle hD) a _ e

/-- A point `torusPoint ξ` commuting with `L_H(c)(k)` has `ξ α = 1` for every root `α` of
`L_H(c)` (the weight space of `α` lies in `Lie L_H(c)`, so a nontrivial `ξ α` would force
the `α`-weight part of every function to vanish on `L`). -/
lemma eval_eq_one_of_commute (hM : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (ξ : Multiplicative (CharLattice k I) →* k)
    (h : ∀ g, KillsIdeal k A (dynamicLeviIdeal k A c) g →
      torusPoint I hM.isTorus ξ * g = g * torusPoint I hM.isTorus ξ)
    (α : CharLattice k I) (hα : α ∈ rootSet I hM.isTorus) (hcα : cocharLatticeOf I c hc α = 0) :
    ξ (Multiplicative.ofAdd α) = 1 := by
  have hT := hM.isTorus
  have hdom : IsDomain (A ⧸ dynamicLeviIdeal k A c) := IsLeviIdeal.isDomain ⟨c, rfl⟩
  have hle : pdWeightSpace I hT α ≤ pointDerivationKill (dynamicLeviIdeal k A c) := by
    rw [pointDerivationKill_dynamicLeviIdeal_eq_iSup I hT c hc]
    exact le_iSup_of_le α (le_iSup_of_le hcα le_rfl)
  by_contra hne
  have hb : DiagCoeffIn (M := CharLattice k I) (torusChar I hT) α (dynamicLeviIdeal k A c) := by
    exact diagCoeffIn_of_commute (M := CharLattice k I) (torusChar I hT) ξ (dynamicLeviIdeal k A c) h α hne
  exact false_of_diagCoeffIn I hT (dynamicLeviIdeal k A c) α hle
    ((mem_rootSet_iff I hT α).1 hα).2 hb

/-- Conversely, a point `torusPoint ξ` with `ξ α = 1` for all roots `α` of `L_H(c)` commutes
with `L_H(c)(k)`. -/
lemma commute_of_eval_eq_one (hM : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (ξ : Multiplicative (CharLattice k I) →* k)
    (h : ∀ α ∈ rootSet I hM.isTorus, cocharLatticeOf I c hc α = 0 → ξ (Multiplicative.ofAdd α) = 1)
    (g : WithConv (A →ₐ[k] k)) (hg : KillsIdeal k A (dynamicLeviIdeal k A c) g) :
    torusPoint I hM.isTorus ξ * g = g * torusPoint I hM.isTorus ξ := by
  have hdom : IsDomain (A ⧸ dynamicLeviIdeal k A c) := IsLeviIdeal.isDomain ⟨c, rfl⟩
  obtain ⟨N, _, π, hπ, hker⟩ := exists_quotient_ker_eq_closure (M := CharLattice k I)
    {α | α ∈ rootSet I hM.isTorus ∧ cocharLatticeOf I c hc α = 0}
  have hle : dynamicLeviIdeal k A c ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hM).2 hc
  have hw : ∀ D ∈ pointDerivationKill (dynamicLeviIdeal k A c), ∀ (χ : CharLattice k I),
      π χ ≠ 0 → (torusWeightProj I hM.isTorus χ) D = 0 := by
    intro D hD χ hχ
    by_contra hne
    apply hχ
    by_cases hχ0 : χ = 0
    · rw [hχ0, map_zero]
    · exact (hker χ).2 (AddSubgroup.subset_closure
        (mem_rootSet_and_cochar_eq_zero_of_torusWeightProj_ne_zero I hM c hc D hD χ hne hχ0))
  have key : ∀ {ψ : N}, ψ ≠ 0 → ∀ (a : A),
      (diagConjCoeff (kerCharHom I hM.isTorus π) ψ) a ∈ dynamicLeviIdeal k A c :=
    diagConjCoeff_kerCharHom_mem I hM.isTorus π (dynamicLeviIdeal k A c) hle hw
  have hclos : ∀ m ∈ AddSubgroup.closure {α | α ∈ rootSet I hM.isTorus ∧ cocharLatticeOf I c hc α = 0},
      ξ (Multiplicative.ofAdd m) = 1 :=
    eq_one_of_mem_closure_of_forall _ ξ (fun m hm => h m hm.1 hm.2)
  obtain ⟨θ, hθ⟩ := exists_factor_of_ker_le π hπ ξ (fun m hm => hclos m ((hker m).1 hm))
  have heq : torusPoint I hM.isTorus ξ = diagPoint (kerCharHom I hM.isTorus π) θ := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    have e1 : (diagPoint (kerCharHom I hM.isTorus π) θ).ofConv a =
      AddMonoidAlgebra.lift k k N θ (kerCharHom I hM.isTorus π a) := rfl
    rw [torusPoint_apply, e1, kerCharHom_apply]
    exact lift_comp_mapDomain _ _ _ hθ _
  rw [heq]
  apply diagPoint_commute
  have hspan : diagCentralizerIdeal k A (kerCharHom I hM.isTorus π) ≤ dynamicLeviIdeal k A c := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, m, hm, rfl⟩
    exact key hm a
  intro x hx
  exact hg _ (hspan hx)

/-- A point of `H` commuting with a Levi subgroup `L_H(c) ⊇ T` and lying in it, lies in `T`. -/
lemma killsIdeal_of_commute_dynamicLeviIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (x : WithConv (A →ₐ[k] k))
    (h : ∀ g, KillsIdeal k A (dynamicLeviIdeal k A c) g → x * g = g * x) :
    KillsIdeal k A I x := by
  have hle : dynamicLeviIdeal k A c ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hM).2 hc
  exact (centralizer_maximalTorus_kPoints_eq_self hred I hM.isTorus hM.forall_eq x).1
    (fun t ht => h t (fun a ha => ht a (hle ha)))

/-- **The centre of a Levi subgroup** (cocharacter form). For `c` a cocharacter factoring through
the maximal torus `T`, a point `x` of `H` lies in the centre of `L_H(c)(k)` iff `x ∈ T(k)` and
`α(x) = 1` for every root `α` of `H` with `⟨α, c⟩ = 0`. -/
theorem subgroupCentre_killSubgroup_dynamicLeviIdeal_eq_torusKernel
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    [(dynamicLeviIdeal k A c).IsHopfIdeal k] :
    subgroupCentre (killSubgroup (k := k) (dynamicLeviIdeal k A c)) =
      torusKernel I hM.isTorus {α | α ∈ rootSet I hM.isTorus ∧ cocharLatticeOf I c hc α = 0} := by
  have hle : dynamicLeviIdeal k A c ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hM).2 hc
  ext x
  rw [mem_subgroupCentre_iff, mem_torusKernel_iff]
  constructor
  · rintro ⟨hxL, hcomm⟩
    have hcomm' : ∀ g, KillsIdeal k A (dynamicLeviIdeal k A c) g → x * g = g * x := fun g hg =>
      hcomm g ((mem_killSubgroup_iff _ g).2 hg)
    have hxT := killsIdeal_of_commute_dynamicLeviIdeal I hred hM c hc x hcomm'
    refine ⟨(mem_killSubgroup_iff I x).2 hxT, fun α hα => ?_⟩
    obtain ⟨ξ, hξ⟩ := exists_torusPoint I hM.isTorus x hxT
    apply Units.ext
    rw [charEval_torusPoint I hM.isTorus ξ α _ hξ, Units.val_one]
    refine eval_eq_one_of_commute I hM c hc ξ (fun g hg => ?_) α hα.1 hα.2
    rw [← hξ]
    exact hcomm' g hg
  · rintro ⟨hxT, hα⟩
    have hxT' := (mem_killSubgroup_iff I x).1 hxT
    refine ⟨(mem_killSubgroup_iff _ x).2 fun a ha => hxT' a (hle ha), fun y hy => ?_⟩
    obtain ⟨ξ, hξ⟩ := exists_torusPoint I hM.isTorus x hxT'
    have := commute_of_eval_eq_one I hM c hc ξ (fun α h1 h2 => by
      have h3 := hα α ⟨h1, h2⟩
      have h4 := charEval_torusPoint I hM.isTorus ξ α ⟨x, hxT⟩ hξ
      rw [h3, Units.val_one] at h4
      exact h4.symm) y ((mem_killSubgroup_iff _ y).1 hy)
    rw [← hξ] at this
    exact this

/-- **The centre of a Levi subgroup.** Let `L = Spec (A ⧸ J) ⊇ T` be a Levi subgroup of the connected
reductive group `H`. Then `Z(L)(k) = {t ∈ T(k) : α(t) = 1 for all roots α of (L, T)}`. -/
theorem subgroupCentre_killSubgroup_eq_torusKernel
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    {J : Ideal A} [J.IsHopfIdeal k] (hL : IsLeviIdeal k A J) (hJI : J ≤ I) :
    subgroupCentre (killSubgroup (k := k) J) =
      torusKernel I hM.isTorus (leviIdealRoots I hM.isTorus J) := by
  obtain ⟨c, hc, rfl⟩ := hL.exists_cocharFactorsThrough I hM hJI
  rw [leviIdealRoots_dynamicLeviIdeal I hM c hc]
  exact subgroupCentre_killSubgroup_dynamicLeviIdeal_eq_torusKernel I hred hM c hc

/-- The same, in the form: `C_{L(k)}(L(k)) = Z(L)(k)` is the set of `t ∈ T(k)` with `α(t) = 1`
for all `α ∈ Φ_L`. -/
theorem mem_subgroupCentre_killSubgroup_iff
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    {J : Ideal A} [J.IsHopfIdeal k] (hL : IsLeviIdeal k A J) (hJI : J ≤ I)
    (x : WithConv (A →ₐ[k] k)) :
    (x ∈ killSubgroup (k := k) J ∧ ∀ y ∈ killSubgroup (k := k) J, x * y = y * x) ↔
      ∃ h : x ∈ killSubgroup (k := k) I,
        ∀ α ∈ leviIdealRoots I hM.isTorus J, charEval I hM.isTorus α ⟨x, h⟩ = 1 := by
  rw [← mem_subgroupCentre_iff, subgroupCentre_killSubgroup_eq_torusKernel I hred hM hL hJI,
    mem_torusKernel_iff]

end LeviCentre

/-! ### The `p`-torsion of the group cut out by characters -/

section Cardinality

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable (I : Ideal A) [I.IsHopfIdeal k]
variable (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))

/-- **`p`-torsion of the centre, abstractly.** Let `Q ≤ H(k)` have centre `Z(Q) = {t ∈ T(k) : α(t) = 1,
α ∈ S}`, and let `p` be a prime invertible in `k`. Then the elements of `Z(Q)` of order dividing `p` are
in bijection with `Hom(X / ℤS, ℤ/p)`. -/
theorem natCard_centrePTorsion_eq (p : ℕ) [Fact p.Prime] (hchar : (p : k) ≠ 0)
    (Q : Subgroup (WithConv (A →ₐ[k] k))) (S : Set (CharLattice k I))
    (h : subgroupCentre Q = torusKernel I hT S) :
    Nat.card (centrePTorsion p Q) = Nat.card ((CharLattice k I ⧸ Submodule.span ℤ S) →+ ZMod p) := by
  have : NeZero (p : k) := ⟨hchar⟩
  obtain ⟨ζ0, hζ0⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k p
  obtain ⟨ζ, rfl⟩ := hζ0.isUnit (Fact.out : p.Prime).ne_zero
  have hζ : IsPrimitiveRoot ζ p := IsPrimitiveRoot.coe_units_iff.1 hζ0
  let mk : CharLattice k I →+ CharLattice k I ⧸ Submodule.span ℤ S :=
    (Submodule.mkQ (Submodule.span ℤ S)).toAddMonoidHom
  have hmk : ∀ α ∈ S, mk α = 0 := fun α hα =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hα)
  have hpow : ∀ f : (CharLattice k I ⧸ Submodule.span ℤ S) →+ ZMod p,
      (zmodHomChar hζ (f.comp mk)) ^ p = 1 := by
    intro f
    apply MonoidHom.ext
    intro m
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective m
    rw [zmodHomChar_apply, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  let F : ((CharLattice k I ⧸ Submodule.span ℤ S) →+ ZMod p) → centrePTorsion p Q := fun f =>
    ⟨((torusPointsEquiv I hT).symm (zmodHomChar hζ (f.comp mk))).1, by
      refine ⟨?_, ?_⟩
      · rw [h, mem_torusKernel_iff]
        refine ⟨((torusPointsEquiv I hT).symm (zmodHomChar hζ (f.comp mk))).2, fun α hα => ?_⟩
        change (torusPointsEquiv I hT ((torusPointsEquiv I hT).symm (zmodHomChar hζ (f.comp mk))))
          (Multiplicative.ofAdd α) = 1
        rw [MulEquiv.apply_symm_apply, zmodHomChar_apply, AddMonoidHom.comp_apply, hmk α hα, map_zero,
          ZMod.val_zero, pow_zero]
      · have := congrArg Subtype.val (show ((torusPointsEquiv I hT).symm (zmodHomChar hζ (f.comp mk))) ^ p = 1 by
          rw [← map_pow, hpow, map_one])
        simpa using this⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro f g hfg
    have h1 : zmodHomChar hζ (f.comp mk) = zmodHomChar hζ (g.comp mk) := by
      have := congrArg Subtype.val hfg
      exact (torusPointsEquiv I hT).symm.injective (Subtype.ext this)
    apply AddMonoidHom.ext
    intro x
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
    exact zmod_eq_of_pow_val_eq hζ _ _ (DFunLike.congr_fun h1 (Multiplicative.ofAdd m))
  · rintro ⟨x, hx1, hx2⟩
    rw [h, mem_torusKernel_iff] at hx1
    obtain ⟨hxT, hS⟩ := hx1
    let t : killSubgroup (k := k) I := ⟨x, hxT⟩
    have htp : t ^ p = 1 := Subtype.ext (by simpa [t] using hx2)
    have hψp : ∀ m, torusPointsEquiv I hT t m ^ p = 1 := fun m => by
      have := DFunLike.congr_fun (show torusPointsEquiv I hT t ^ p = 1 by rw [← map_pow, htp, map_one]) m
      simpa using this
    obtain ⟨f0, hf0⟩ := exists_zmodHomChar hζ _ hψp
    have hker : Submodule.span ℤ S ≤ LinearMap.ker f0.toIntLinearMap := by
      rw [Submodule.span_le]
      intro α hα
      have h1 : torusPointsEquiv I hT t (Multiplicative.ofAdd α) = 1 := hS α hα
      rw [hf0, zmodHomChar_apply] at h1
      have h2 : f0 α = 0 :=
        zmod_eq_of_pow_val_eq hζ _ _ (by rw [h1, ZMod.val_zero, pow_zero])
      exact h2
    have hcomp : (((Submodule.span ℤ S).liftQ f0.toIntLinearMap hker).toAddMonoidHom).comp mk = f0 := by
      ext m
      rfl
    refine ⟨((Submodule.span ℤ S).liftQ f0.toIntLinearMap hker).toAddMonoidHom, ?_⟩
    apply Subtype.ext
    show ((torusPointsEquiv I hT).symm (zmodHomChar hζ _)).1 = x
    rw [hcomp, ← hf0, MulEquiv.symm_apply_apply]

end Cardinality

/-! ### The `p`-torsion of the centre of a Levi subgroup -/

section LeviTorsion

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- `Hom(Q, ℤ/p)` is finite for a finitely generated abelian group `Q`. -/
lemma finite_addMonoidHom_zmod (p : ℕ) [Fact p.Prime] (Q : Type*) [AddCommGroup Q]
    [Module.Finite ℤ Q] : Finite (Q →+ ZMod p) := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := ℤ) (M := Q))
  refine Finite.of_injective (fun (f : Q →+ ZMod p) (i : s) => f i) fun f g h => ?_
  have hle : Submodule.span ℤ (s : Set Q) ≤ LinearMap.eqLocus f.toIntLinearMap g.toIntLinearMap :=
    Submodule.span_le.2 fun x hx => congrFun h ⟨x, hx⟩
  ext x
  have hx : x ∈ Submodule.span ℤ (s : Set Q) := by rw [hs]; trivial
  exact hle hx

/-- **`|Z(L)_p| = |Hom(X / ℤΦ_L, ℤ/p)|`.** For a Levi subgroup `L ⊇ T` of the connected reductive group
`H` and a prime `p` invertible in `k`, the elements of order dividing `p` in the centre of `L(k)`
are in bijection with the homomorphisms `X / ℤΦ_L → ℤ/p`. -/
theorem natCard_centrePTorsion_eq_natCard_addMonoidHom
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    {J : Ideal A} [J.IsHopfIdeal k] (hL : IsLeviIdeal k A J) (hJI : J ≤ I)
    (p : ℕ) [Fact p.Prime] (hchar : (p : k) ≠ 0) :
    Nat.card (centrePTorsion p (killSubgroup (k := k) J)) =
      Nat.card ((CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J)) →+ ZMod p) :=
  natCard_centrePTorsion_eq I hM.isTorus p hchar _ _
    (subgroupCentre_killSubgroup_eq_torusKernel I hred hM hL hJI)

/-- **`Z(L)_p` is finite.** -/
theorem finite_centrePTorsion
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    {J : Ideal A} [J.IsHopfIdeal k] (hL : IsLeviIdeal k A J) (hJI : J ≤ I)
    (p : ℕ) [Fact p.Prime] (hchar : (p : k) ≠ 0) :
    Finite (centrePTorsion p (killSubgroup (k := k) J)) := by
  have := moduleFinite_charLattice I hM.isTorus
  have := finite_addMonoidHom_zmod p
    (CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J))
  apply Nat.finite_of_card_ne_zero
  rw [natCard_centrePTorsion_eq_natCard_addMonoidHom I hred hM hL hJI p hchar]
  exact Nat.card_pos.ne'

/-- **`Z(L)_p ≅ (ℤ/p)^r`.** If `X / ℤΦ_L` has no `p`-torsion then `|Z(L)_p| = p ^ r`, where
`r = Module.finrank ℤ (X ⧸ span ℤ Φ_L)` is the rank of `X / ℤΦ_L` (equivalently, of its quotient
by torsion; this is `dim Z(L)`). Together with the elementary abelian structure
(`isElemAb_centrePTorsion`), `Z(L)_p ≅ (ℤ/p)^r`. -/
theorem natCard_centrePTorsion_eq_pow_finrank
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    {J : Ideal A} [J.IsHopfIdeal k] (hL : IsLeviIdeal k A J) (hJI : J ≤ I)
    (p : ℕ) [Fact p.Prime] (hchar : (p : k) ≠ 0)
    (htors : ∀ x : CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J),
      p • x = 0 → x = 0) :
    Nat.card (centrePTorsion p (killSubgroup (k := k) J)) =
      p ^ Module.finrank ℤ (CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J)) := by
  have := moduleFinite_charLattice I hM.isTorus
  rw [natCard_centrePTorsion_eq_natCard_addMonoidHom I hred hM hL hJI p hchar]
  exact natCard_addMonoidHom_zmod_eq_pow_finrank p _ htors

/-- **The character group of the centre.** Restriction identifies `Z(L)(k)` with
`Hom(X / ℤΦ_L, kˣ)`. -/
noncomputable def subgroupCentreKillSubgroupEquivHom
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    {J : Ideal A} [J.IsHopfIdeal k] (hL : IsLeviIdeal k A J) (hJI : J ≤ I) :
    subgroupCentre (killSubgroup (k := k) J) ≃*
      (Multiplicative (CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J)) →* kˣ) :=
  (MulEquiv.subgroupCongr (subgroupCentre_killSubgroup_eq_torusKernel I hred hM hL hJI)).trans
    (torusKernelEquivHom I hM.isTorus _)

/-- Cocharacter form of `natCard_centrePTorsion_eq_pow_finrank`: for `L = L_H(c) ⊇ T` and
`Φ_L = {α ∈ Φ | ⟨α, c⟩ = 0}`. -/
theorem natCard_centrePTorsion_dynamicLeviIdeal_eq_pow_finrank
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    [(dynamicLeviIdeal k A c).IsHopfIdeal k]
    (p : ℕ) [Fact p.Prime] (hchar : (p : k) ≠ 0)
    (htors : ∀ x : CharLattice k I ⧸ Submodule.span ℤ
        {α | α ∈ rootSet I hM.isTorus ∧ cocharLatticeOf I c hc α = 0}, p • x = 0 → x = 0) :
    Nat.card (centrePTorsion p (killSubgroup (k := k) (dynamicLeviIdeal k A c))) =
      p ^ Module.finrank ℤ (CharLattice k I ⧸ Submodule.span ℤ
        {α | α ∈ rootSet I hM.isTorus ∧ cocharLatticeOf I c hc α = 0}) := by
  have hJI : dynamicLeviIdeal k A c ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hM).2 hc
  have h := leviIdealRoots_dynamicLeviIdeal I hM c hc
  rw [← h] at htors ⊢
  exact natCard_centrePTorsion_eq_pow_finrank I hred hM ⟨c, rfl⟩ hJI p hchar htors

end LeviTorsion

/-! ### Rank, nontriviality, and comparison of Levi subgroups -/

section LeviCorollaries

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- If no nonzero multiple of `β` lies in the submodule `N` of a finitely generated `ℤ`-module
`X`, then `X / N` has positive rank. -/
lemma finrank_quotient_pos_of_forall_smul_notMem {X : Type*} [AddCommGroup X] [Module.Finite ℤ X]
    (N : Submodule ℤ X) (β : X) (h : ∀ m : ℤ, m ≠ 0 → m • β ∉ N) :
    0 < Module.finrank ℤ (X ⧸ N) := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [Module.finrank_eq_zero_iff] at h0
  obtain ⟨a, ha, hax⟩ := h0 (Submodule.Quotient.mk β)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hax
  exact h a ha hax

/-- Every element of `ℤΦ_L` pairs to zero with the cocharacter `c`. -/
lemma cocharLatticeOf_eq_zero_of_mem_span (hM : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (x : CharLattice k I)
    (hx : x ∈ Submodule.span ℤ (leviIdealRoots I hM.isTorus (dynamicLeviIdeal k A c))) :
    cocharLatticeOf I c hc x = 0 := by
  have : Submodule.span ℤ (leviIdealRoots I hM.isTorus (dynamicLeviIdeal k A c)) ≤
      LinearMap.ker (cocharLatticeOf I c hc).toIntLinearMap := by
    rw [Submodule.span_le, leviIdealRoots_dynamicLeviIdeal I hM c hc]
    exact fun α h => h.2
  exact this hx

/-- **`Φ_L = Φ ∩ ℚΦ_L`.** Every Levi subgroup `L ⊇ T` is "parabolic" in the sense that a root `α`
with a nonzero multiple in `ℤΦ_L` is a root of `L`. -/
theorem leviIdealRoots_rationally_closed (hM : IsMaxTorusIdeal k A I)
    {J : Ideal A} (hL : IsLeviIdeal k A J) (hJI : J ≤ I)
    (α : CharLattice k I) (hα : α ∈ rootSet I hM.isTorus) (m : ℤ) (hm : m ≠ 0)
    (hmα : m • α ∈ Submodule.span ℤ (leviIdealRoots I hM.isTorus J)) :
    α ∈ leviIdealRoots I hM.isTorus J := by
  obtain ⟨c, hc, rfl⟩ := hL.exists_cocharFactorsThrough I hM hJI
  have := cocharLatticeOf_eq_zero_of_mem_span I hM c hc _ hmα
  rw [map_zsmul, smul_eq_mul] at this
  rw [mem_leviIdealRoots_dynamicLeviIdeal_iff I hM c hc]
  exact ⟨hα, (mul_eq_zero.1 this).resolve_left hm⟩

/-- A Levi subgroup `L ⊇ T` is determined by its roots. -/
theorem eq_of_leviIdealRoots_eq (hM : IsMaxTorusIdeal k A I)
    {J₁ J₂ : Ideal A} (hL₁ : IsLeviIdeal k A J₁) (hL₂ : IsLeviIdeal k A J₂)
    (hJ₁ : J₁ ≤ I) (hJ₂ : J₂ ≤ I)
    (h : leviIdealRoots I hM.isTorus J₁ = leviIdealRoots I hM.isTorus J₂) : J₁ = J₂ := by
  obtain ⟨c₁, hc₁, rfl⟩ := hL₁.exists_cocharFactorsThrough I hM hJ₁
  obtain ⟨c₂, hc₂, rfl⟩ := hL₂.exists_cocharFactorsThrough I hM hJ₂
  refine (dynamicLeviIdeal_eq_dynamicLeviIdeal_iff I hM.isTorus c₁ c₂ hc₁ hc₂).2 fun α hα => ?_
  have := Set.ext_iff.1 h α
  rw [mem_leviIdealRoots_dynamicLeviIdeal_iff I hM c₁ hc₁, mem_leviIdealRoots_dynamicLeviIdeal_iff I hM c₂ hc₂]
    at this
  exact ⟨fun h1 => (this.1 ⟨hα, h1⟩).2, fun h2 => (this.2 ⟨hα, h2⟩).2⟩

/-- A Levi subgroup `L ⊇ T` other than `H` has `X / ℤΦ_L` of positive rank: `r ≥ 1`. -/
theorem finrank_quotient_leviIdealRoots_pos (hM : IsMaxTorusIdeal k A I)
    {J : Ideal A} (hL : IsLeviIdeal k A J) (hJI : J ≤ I) (hJ : J ≠ ⊥) :
    0 < Module.finrank ℤ (CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J)) := by
  have := moduleFinite_charLattice I hM.isTorus
  obtain ⟨c, hc, rfl⟩ := hL.exists_cocharFactorsThrough I hM hJI
  obtain ⟨x0, hx0⟩ : ∃ x, cocharLatticeOf I c hc x ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ
    have : IsDomain (A ⧸ dynamicLeviIdeal k A c) := IsLeviIdeal.isDomain ⟨c, rfl⟩
    apply eq_bot_of_pointDerivationKill_eq_top (k := k)
    rw [pointDerivationKill_dynamicLeviIdeal_eq_iSup I hM.isTorus c hc, eq_top_iff,
      ← iSup_pdWeightSpace I hM.isTorus]
    exact iSup_le fun α => le_iSup_of_le α (le_iSup_of_le (h α) le_rfl)
  refine finrank_quotient_pos_of_forall_smul_notMem _ x0 fun m hm hmem => ?_
  have := cocharLatticeOf_eq_zero_of_mem_span I hM c hc _ hmem
  rw [map_zsmul, smul_eq_mul] at this
  exact hx0 ((mul_eq_zero.1 this).resolve_left hm)

/-- **(a) The centre of a proper Levi has nontrivial `p`-torsion.** If `L ≠ H` and `X / ℤΦ_L` has no
`p`-torsion, `Z(L)_p` contains a non-identity element. -/
theorem centrePTorsion_ne_bot
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    {J : Ideal A} [J.IsHopfIdeal k] (hL : IsLeviIdeal k A J) (hJI : J ≤ I) (hJ : J ≠ ⊥)
    (p : ℕ) [Fact p.Prime] (hchar : (p : k) ≠ 0)
    (htors : ∀ x : CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J),
      p • x = 0 → x = 0) :
    centrePTorsion p (killSubgroup (k := k) J) ≠ ⊥ := by
  intro h
  have h1 := natCard_centrePTorsion_eq_pow_finrank I hred hM hL hJI p hchar htors
  rw [h, Subgroup.card_bot] at h1
  exact (Nat.one_lt_pow (finrank_quotient_leviIdealRoots_pos I hM hL hJI hJ).ne'
    (Fact.out : p.Prime).one_lt).ne h1

/-- Elements of `Z(M)_p` lie in `Z(L)_p` for Levi subgroups `T ≤ L ≤ M`. -/
lemma centrePTorsion_le_of_le (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hM : IsMaxTorusIdeal k A I)
    {J₁ J₂ : Ideal A} [J₁.IsHopfIdeal k] [J₂.IsHopfIdeal k]
    (hL₂ : IsLeviIdeal k A J₂) (hJ₂I : J₂ ≤ I) (hJ₁I : J₁ ≤ I) (hJ : J₂ ≤ J₁) (p : ℕ) :
    centrePTorsion p (killSubgroup (k := k) J₂) ≤ centrePTorsion p (killSubgroup (k := k) J₁) := by
  rintro x ⟨hx, hxp⟩
  refine ⟨?_, hxp⟩
  have hxM := mem_subgroupCentre_iff.1 hx
  have hx' : x ∈ torusKernel I hM.isTorus (leviIdealRoots I hM.isTorus J₂) := by
    rw [← subgroupCentre_killSubgroup_eq_torusKernel I hred hM hL₂ hJ₂I]; exact hx
  have hxT := killsIdeal_of_mem_torusKernel I hM.isTorus hx'
  refine mem_subgroupCentre_iff.2 ⟨(mem_killSubgroup_iff _ x).2 fun a ha => hxT a (hJ₁I ha),
    fun y hy => hxM.2 y ?_⟩
  exact (mem_killSubgroup_iff _ y).2 fun a ha => ((mem_killSubgroup_iff _ y).1 hy) a (hJ ha)

/-- **(b) Comparison of Levi subgroups `T ≤ L ≤ M`.** Let `L = Spec (A ⧸ J₁)` and `M = Spec (A ⧸ J₂)` be
Levi subgroups of the connected reductive group `H` with `T ≤ L ≤ M` (`J₂ ≤ J₁ ≤ I`), `p` a prime
invertible in `k`, and suppose `X / ℤΦ_L` and `X / ℤΦ_M` have no `p`-torsion. If every element of `Z(L)_p`
is central in `M`, then `L` and `M` have the same rank data: `ℚΦ_L = ℚΦ_M` (every element of `ℤΦ_M` has a
nonzero multiple in `ℤΦ_L`, and `rank X/ℤΦ_L = rank X/ℤΦ_M`), `Φ_L = Φ_M`, and `L = M`. -/
theorem eq_of_centrePTorsion_le_subgroupCentre
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)
    {J₁ J₂ : Ideal A} [J₁.IsHopfIdeal k] [J₂.IsHopfIdeal k]
    (hL₁ : IsLeviIdeal k A J₁) (hL₂ : IsLeviIdeal k A J₂) (hJ₁I : J₁ ≤ I) (hJ : J₂ ≤ J₁)
    (p : ℕ) [Fact p.Prime] (hchar : (p : k) ≠ 0)
    (htors₁ : ∀ x : CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J₁),
      p • x = 0 → x = 0)
    (htors₂ : ∀ x : CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J₂),
      p • x = 0 → x = 0)
    (hcen : centrePTorsion p (killSubgroup (k := k) J₁) ≤ subgroupCentre (killSubgroup (k := k) J₂)) :
    Module.finrank ℤ (CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J₁)) =
        Module.finrank ℤ (CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J₂)) ∧
      (∀ β ∈ Submodule.span ℤ (leviIdealRoots I hM.isTorus J₂), ∃ m : ℤ, m ≠ 0 ∧
        m • β ∈ Submodule.span ℤ (leviIdealRoots I hM.isTorus J₁)) ∧
      leviIdealRoots I hM.isTorus J₁ = leviIdealRoots I hM.isTorus J₂ ∧ J₁ = J₂ := by
  have := moduleFinite_charLattice I hM.isTorus
  have hJ₂I : J₂ ≤ I := hJ.trans hJ₁I
  have hsub : leviIdealRoots I hM.isTorus J₁ ⊆ leviIdealRoots I hM.isTorus J₂ :=
    leviIdealRoots_mono I hM.isTorus hJ
  have hE : centrePTorsion p (killSubgroup (k := k) J₁) = centrePTorsion p (killSubgroup (k := k) J₂) :=
    le_antisymm (fun x hx => ⟨hcen hx, hx.2⟩) (centrePTorsion_le_of_le I hred hM hL₂ hJ₂I hJ₁I hJ p)
  have hrank : Module.finrank ℤ (CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J₁)) =
      Module.finrank ℤ (CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J₂)) := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    show p ^ _ = p ^ _
    rw [← natCard_centrePTorsion_eq_pow_finrank I hred hM hL₁ hJ₁I p hchar htors₁,
      ← natCard_centrePTorsion_eq_pow_finrank I hred hM hL₂ hJ₂I p hchar htors₂, hE]
  have hQ : ∀ β ∈ Submodule.span ℤ (leviIdealRoots I hM.isTorus J₂), ∃ m : ℤ, m ≠ 0 ∧
      m • β ∈ Submodule.span ℤ (leviIdealRoots I hM.isTorus J₁) := fun β hβ =>
    exists_smul_mem_of_finrank_quotient_eq _ _ (Submodule.span_mono hsub) hrank β hβ
  have hΦ : leviIdealRoots I hM.isTorus J₁ = leviIdealRoots I hM.isTorus J₂ := by
    refine Set.Subset.antisymm hsub fun α hα => ?_
    obtain ⟨m, hm, hmα⟩ := hQ α (Submodule.subset_span hα)
    exact leviIdealRoots_rationally_closed I hM hL₁ hJ₁I α hα.1 m hm hmα
  exact ⟨hrank, hQ, hΦ, eq_of_leviIdealRoots_eq I hM hL₁ hL₂ hJ₁I hJ₂I hΦ⟩

end LeviCorollaries

/-! ### Very good primes -/

section VeryGoodLevi

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hM : IsMaxTorusIdeal k A I)

/-- The roots of a Levi subgroup `L ⊇ T` form a closed subsystem of `Φ`. -/
lemma isClosedSubsystem_leviIdealRoots {J : Ideal A} (hL : IsLeviIdeal k A J) (hJI : J ≤ I) :
    IsClosedSubsystem (reductiveRootDatum I hred hM)
      {β : rootSet I hM.isTorus | (β : CharLattice k I) ∈ leviIdealRoots I hM.isTorus J} := by
  obtain ⟨c, hc, rfl⟩ := hL.exists_cocharFactorsThrough I hM hJI
  refine ⟨fun {i j} hi hj => ?_, fun {i j l} hi hj hl => ?_⟩
  · have h : (j : CharLattice k I) = -(i : CharLattice k I) := hj
    have hi' := (mem_leviIdealRoots_dynamicLeviIdeal_iff I hM c hc _).1
      (show (i : CharLattice k I) ∈ leviIdealRoots I hM.isTorus (dynamicLeviIdeal k A c) from hi)
    show (j : CharLattice k I) ∈ leviIdealRoots I hM.isTorus (dynamicLeviIdeal k A c)
    refine (mem_leviIdealRoots_dynamicLeviIdeal_iff I hM c hc _).2 ⟨j.2, ?_⟩
    rw [h, map_neg, hi'.2, neg_zero]
  · have h : (l : CharLattice k I) = (i : CharLattice k I) + (j : CharLattice k I) := hl
    have hi' := (mem_leviIdealRoots_dynamicLeviIdeal_iff I hM c hc _).1
      (show (i : CharLattice k I) ∈ leviIdealRoots I hM.isTorus (dynamicLeviIdeal k A c) from hi)
    have hj' := (mem_leviIdealRoots_dynamicLeviIdeal_iff I hM c hc _).1
      (show (j : CharLattice k I) ∈ leviIdealRoots I hM.isTorus (dynamicLeviIdeal k A c) from hj)
    show (l : CharLattice k I) ∈ leviIdealRoots I hM.isTorus (dynamicLeviIdeal k A c)
    refine (mem_leviIdealRoots_dynamicLeviIdeal_iff I hM c hc _).2 ⟨l.2, ?_⟩
    rw [h, map_add, hi'.2, hj'.2, add_zero]

/-- **No `p`-torsion in `X / ℤΦ_L` for `p` very good** (Herpel's lemma applied to the closed subsystem
`Φ_L`): for `p` very good for `(H, T)`, `X(T) / ℤΦ_L` has no element of order `p`. -/
theorem torsion_quotient_leviIdealRoots_of_isVeryGood {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharGroup I hred hM p) {J : Ideal A} (hL : IsLeviIdeal k A J) (hJI : J ≤ I) :
    ∀ x : CharLattice k I ⧸ Submodule.span ℤ (leviIdealRoots I hM.isTorus J), p • x = 0 → x = 0 := by
  have hΨ := isClosedSubsystem_leviIdealRoots I hred hM hL hJI
  have hspan : subsystemRootSpan (reductiveRootDatum I hred hM)
      {β : rootSet I hM.isTorus | (β : CharLattice k I) ∈ leviIdealRoots I hM.isTorus J} =
      Submodule.span ℤ (leviIdealRoots I hM.isTorus J) := by
    unfold subsystemRootSpan
    congr 1
    ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact hβ
    · intro hα
      exact ⟨⟨α, hα.1⟩, hα, rfl⟩
  rw [← hspan]
  intro x hx
  exact herpel_lemma I hred hM hp hvg hΨ x hx

/-- **`Z(L)_p ≠ 1` and `C_H(Z(L)_p) = L` for very good `p`.** Let `p` be a prime, very good for the
connected reductive group `(H, T)` and invertible in `k`, and `L ⊇ T` a Levi subgroup with `L ≠ H`.
Then `E = Z(L)_p` is nontrivial and `C_{H(k)}(E) = L(k)`. -/
theorem centralizer_centrePTorsion_eq_killSubgroup_of_isVeryGood
    {p : ℕ} (hp : p.Prime) (hchar : (p : k) ≠ 0) (hvg : IsVeryGoodCharGroup I hred hM p)
    {J : Ideal A} [J.IsHopfIdeal k] (hL : IsLeviIdeal k A J) (hJI : J ≤ I) (hJ : J ≠ ⊥) :
    centrePTorsion p (killSubgroup (k := k) J) ≠ ⊥ ∧
      Subgroup.centralizer (centrePTorsion p (killSubgroup (k := k) J) :
        Set (WithConv (A →ₐ[k] k))) = killSubgroup (k := k) J := by
  have : Fact p.Prime := ⟨hp⟩
  have htorsL := torsion_quotient_leviIdealRoots_of_isVeryGood I hred hM hp hvg hL hJI
  have hE1 := centrePTorsion_ne_bot I hred hM hL hJI hJ p hchar htorsL
  refine ⟨hE1, ?_⟩
  set E := centrePTorsion p (killSubgroup (k := k) J) with hEdef
  have : Finite E := finite_centrePTorsion I hred hM hL hJI p hchar
  have hET : ∀ x ∈ E, KillsIdeal k A I x := fun x hx =>
    killsIdeal_of_mem_torusKernel I hM.isTorus
      (by rw [← subgroupCentre_killSubgroup_eq_torusKernel I hred hM hL hJI]; exact hx.1)
  have hEp : IsPGroup p E := isPGroup_of_pow_eq_one E (fun x hx => hx.2)
  obtain ⟨hLevi, hle, hcent, -, -⟩ :=
    centralizer_isLevi_and_normalizer_le_of_isVeryGood I hred hM hp hchar hvg E hET hEp
  have := hLevi.isHopfIdeal
  have hdomJ : IsDomain (A ⧸ J) := hL.isDomain
  have hLM : ∀ g, KillsIdeal k A J g →
      g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))) := fun g hg =>
    Subgroup.mem_centralizer_iff.2 fun x hx =>
      (mem_subgroupCentre_iff.1 hx.1).2 g ((mem_killSubgroup_iff J g).2 hg)
  have hJM : centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) ≤ J :=
    le_of_forall_killsIdeal (k := k) _ _ fun g hg => (hcent g).2 (hLM g hg)
  have htorsM := torsion_quotient_leviIdealRoots_of_isVeryGood I hred hM hp hvg hLevi hle
  have hEc : ∀ x ∈ E, ∀ y ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))), x * y = y * x :=
    fun x hx y hy => Subgroup.mem_centralizer_iff.1 hy x hx
  have hcen : E ≤ subgroupCentre (killSubgroup (k := k)
      (centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))))) := by
    intro x hx
    refine mem_subgroupCentre_iff.2 ⟨(mem_killSubgroup_iff _ x).2 ((hcent x).2 ?_), fun y hy => hEc x hx y ?_⟩
    · exact Subgroup.mem_centralizer_iff.2 fun e he =>
        (isElemAb_centrePTorsion p (killSubgroup (k := k) J)).1 e he x hx
    · exact (hcent y).1 ((mem_killSubgroup_iff _ y).1 hy)
  obtain ⟨-, -, -, hMJ⟩ := eq_of_centrePTorsion_le_subgroupCentre I hred hM hL hLevi hJI hJM p hchar
    htorsL htorsM hcen
  ext g
  calc g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k)))
      ↔ KillsIdeal k A (centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) g :=
        (hcent g).symm
    _ ↔ KillsIdeal k A J g := by rw [← hMJ]
    _ ↔ g ∈ killSubgroup (k := k) J := (mem_killSubgroup_iff J g).symm

end VeryGoodLevi

end GroupScheme
end AlgebraicGeometry
