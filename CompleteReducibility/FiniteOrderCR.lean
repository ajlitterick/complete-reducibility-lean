/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.FixedPointsCR
import Mathlib.RepresentationTheory.Maschke

/-!
# Fixed points of automorphisms of finite order prime to the characteristic

Let `Γ` be a finite group whose order is nonzero in `k = k̄`.

* `FinFun k Γ`: the ring of functions `Γ → k`, with the Hopf algebra structure of the constant group `Γ`.
* `hasComplements_finFun`: its rational modules are completely reducible (Maschke).
* `finAct σ`, `isActionByAutomorphisms_finAct`: the action of `Γ` on `G = Spec A` given by a family `σ` of Hopf algebra maps.
* `fixedPointsFiniteOrderCR`: the named proposition `FixedPointsFiniteOrderCR k A` holds: for an automorphism `σ` of the reductive group `G` with `σⁿ = 1` and
  `n ≠ 0` in `k`, the group `H = C_G(σ)°` is reductive, and a closed subgroup of `H` is `H`-completely reducible iff it is `G`-completely reducible (M. Bate,
  B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005), Corollary 3.21 for `S = ⟨σ⟩`).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- The functions on a finite group `Γ`. -/
def FinFun (k : Type u) (Γ : Type) : Type u := Γ → k

variable {k : Type u} [Field k] {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]

noncomputable instance : CommRing (FinFun k Γ) := inferInstanceAs (CommRing (Γ → k))
noncomputable instance : Algebra k (FinFun k Γ) := inferInstanceAs (Algebra k (Γ → k))
instance : _root_.IsReduced (FinFun k Γ) := inferInstanceAs (_root_.IsReduced (Γ → k))
instance : Algebra.FiniteType k (FinFun k Γ) := inferInstanceAs (Algebra.FiniteType k (Γ → k))

/-- Evaluation at `g ∈ Γ`. -/
def finEv (g : Γ) : FinFun k Γ →ₐ[k] k := Pi.evalAlgHom k (fun _ : Γ => k) g

/-- An algebra map into `k^Γ` from its values. -/
def finMk {R : Type u} [CommRing R] [Algebra k R] (f : Γ → R →ₐ[k] k) : R →ₐ[k] FinFun k Γ := (AlgHom.pi f : R →ₐ[k] (Γ → k))

/-- The tensor product `R ⊗ k^Γ` is the ring of functions `Γ → R`. -/
noncomputable def finPi (R : Type u) [CommRing R] [Algebra k R] : R ⊗[k] FinFun k Γ ≃ₐ[k] (Γ → R) := Algebra.TensorProduct.piScalarRight k k R Γ

omit [Group Γ] in
lemma lift_finEv {R : Type u} [CommRing R] [Algebra k R] (p : R →ₐ[k] k) (g : Γ) (z : R ⊗[k] FinFun k Γ) :
    Algebra.TensorProduct.lift p (finEv g) (fun _ _ => Commute.all _ _) z = p (finPi R z g) := by
  have h : Algebra.TensorProduct.lift p (finEv g) (fun _ _ => Commute.all _ _) =
      (p.comp (Pi.evalAlgHom k (fun _ : Γ => R) g)).comp (finPi (Γ := Γ) R).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a f
    rw [Algebra.TensorProduct.lift_tmul]
    change _ = p (Algebra.TensorProduct.piScalarRight k k R Γ (a ⊗ₜ f) g)
    have h1 : Algebra.TensorProduct.piScalarRight k k R Γ (a ⊗ₜ f) g = (finEv g f : k) • a := Algebra.TensorProduct.piScalarRight_tmul_apply k k R a f g
    exact (mul_comm _ _).trans ((map_smul p _ a).symm.trans (congrArg p h1.symm))
  exact AlgHom.congr_fun h z

omit [Group Γ] in
/-- Every point of `k^Γ` is an evaluation. -/
lemma exists_finEv (p : FinFun k Γ →ₐ[k] k) : ∃ g, p = finEv g := by
  let e : Γ → FinFun k Γ := fun g => (Pi.single g 1 : Γ → k)
  have h1 : ∑ g, e g = 1 := Finset.univ_sum_single (fun _ : Γ => (1 : k))
  have h2 : ∑ g, p (e g) = 1 := by rw [← map_sum, h1, map_one]
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h2.trans_ne one_ne_zero)
  refine ⟨g, AlgHom.ext fun f => ?_⟩
  have h3 : f * e g = (finEv g f) • e g := by
    funext x
    change f x * (Pi.single g 1 : Γ → k) x = f g • (Pi.single g 1 : Γ → k) x
    by_cases hx : x = g
    · subst hx; rfl
    · simp [Pi.single_eq_of_ne hx]
  have h4 := congrArg p h3
  rw [map_mul, map_smul, smul_eq_mul] at h4
  exact mul_right_cancel₀ hg h4

/-- The comultiplication of `k^Γ`. -/
noncomputable def finComul : FinFun k Γ →ₐ[k] FinFun k Γ ⊗[k] FinFun k Γ :=
  (finPi (k := k) (Γ := Γ) (FinFun k Γ)).symm.toAlgHom.comp
    (AlgHom.pi fun h : Γ => finMk fun g => finEv (g * h))

lemma ptMul_finEv (g h : Γ) : ptMul finComul (finEv (k := k) g) (finEv h) = finEv (g * h) := by
  apply AlgHom.ext; intro f
  change Algebra.TensorProduct.lift (finEv g) (finEv h) (fun _ _ => Commute.all _ _) ((finPi (k := k) (Γ := Γ) (FinFun k Γ)).symm _) = _
  rw [lift_finEv, AlgEquiv.apply_symm_apply]
  rfl

/-- The antipode of `k^Γ`. -/
noncomputable def finAntipode : FinFun k Γ →ₐ[k] FinFun k Γ := finMk fun g => finEv g⁻¹

omit [Fintype Γ] [DecidableEq Γ] in
lemma finEv_comp_antipode (g : Γ) : (finEv (k := k) g).comp finAntipode = finEv g⁻¹ := rfl

variable [IsAlgClosed k]

/-- The Hopf algebra of the constant group `Γ`. -/
noncomputable instance : HopfAlgebra k (FinFun k Γ) :=
  hopfAlgebraOfPoints finComul (finEv 1) finAntipode
    (fun p q r => by
      obtain ⟨a, rfl⟩ := exists_finEv p
      obtain ⟨b, rfl⟩ := exists_finEv q
      obtain ⟨c, rfl⟩ := exists_finEv r
      simp only [ptMul_finEv, mul_assoc])
    (fun p => by
      obtain ⟨a, rfl⟩ := exists_finEv p
      rw [ptMul_finEv, one_mul])
    (fun p => by
      obtain ⟨a, rfl⟩ := exists_finEv p
      rw [ptMul_finEv, mul_one])
    (fun p => by
      obtain ⟨a, rfl⟩ := exists_finEv p
      rw [finEv_comp_antipode, ptMul_finEv, inv_mul_cancel])
    (fun p => by
      obtain ⟨a, rfl⟩ := exists_finEv p
      rw [finEv_comp_antipode, ptMul_finEv, mul_inv_cancel])

omit [Group Γ] [Fintype Γ] [IsAlgClosed k] in
lemma finEv_injective : Function.Injective fun g : Γ => finEv (k := k) g := fun g h e => by
  by_contra hne
  have h1 := AlgHom.congr_fun e (Pi.single g 1 : Γ → k)
  change (Pi.single g 1 : Γ → k) g = (Pi.single g 1 : Γ → k) h at h1
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h1
  exact one_ne_zero h1

variable (k Γ) in
/-- The points of the constant group `Γ`. -/
noncomputable def finPts : Γ ≃ WithConv (FinFun k Γ →ₐ[k] k) :=
  Equiv.ofBijective (fun g => toConv (finEv g)) ⟨fun _ _ h => finEv_injective (congrArg WithConv.ofConv h), fun p => by
    obtain ⟨g, hg⟩ := exists_finEv p.ofConv
    exact ⟨g, WithConv.ofConv_injective hg.symm⟩⟩

lemma finPts_mul (g h : Γ) : finPts k Γ g * finPts k Γ h = finPts k Γ (g * h) := by
  apply WithConv.ofConv_injective
  rw [ofConv_mul_eq]
  exact ptMul_finEv g h

lemma finPts_one : finPts k Γ 1 = 1 := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rfl

/-- **Maschke's theorem** for the constant group `Γ`. -/
theorem hasComplements_finFun (hΓ : (Fintype.card Γ : k) ≠ 0) : HasComplements (k := k) (FinFun k Γ) := by
  intro m ρ _ S hS
  have hfin : Finite (WithConv (FinFun k Γ →ₐ[k] k)) := Finite.of_equiv _ (finPts k Γ)
  have hcard : NeZero (Nat.card (WithConv (FinFun k Γ →ₐ[k] k)) : k) := ⟨by
    rwa [← Nat.card_congr (finPts k Γ), Nat.card_eq_fintype_card]⟩
  have hss : Representation.IsSemisimpleRepresentation ρ := inferInstance
  obtain ⟨N, hN⟩ := exists_isCompl (⟨S, fun g v hv => hS g v hv⟩ : Subrepresentation ρ)
  refine ⟨N.toSubmodule, fun g w hw => N.apply_mem_toSubmodule g hw, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hN ⊢
  exact ⟨congrArg Subrepresentation.toSubmodule hN.1, congrArg Subrepresentation.toSubmodule hN.2⟩

section Act

variable {A : Type u} [CommRing A] [HopfAlgebra k A] (σ : Γ → A →ₐc[k] A)

/-- The action of `Γ` on `G = Spec A` defined by a family of Hopf algebra maps. -/
noncomputable def finAct : A →ₐ[k] FinFun k Γ ⊗[k] A :=
  ((Algebra.TensorProduct.comm k A (FinFun k Γ)).toAlgHom.comp (finPi (k := k) (Γ := Γ) A).symm.toAlgHom).comp
    (AlgHom.pi fun g => (σ g).toAlgHom)

omit [IsAlgClosed k] [Group Γ] in
lemma lift_comp_finAct (g : Γ) (x : A →ₐ[k] k) :
    (Algebra.TensorProduct.lift (finEv g) x fun _ _ => Commute.all _ _).comp (finAct σ) = x.comp (σ g).toAlgHom := by
  have h : (Algebra.TensorProduct.lift (finEv g) x fun _ _ => Commute.all _ _).comp (Algebra.TensorProduct.comm k A (FinFun k Γ)).toAlgHom =
      Algebra.TensorProduct.lift x (finEv g) fun _ _ => Commute.all _ _ := by
    apply Algebra.TensorProduct.ext'
    intro a f
    simp [mul_comm]
  apply AlgHom.ext; intro a
  have h1 := AlgHom.congr_fun h ((finPi (k := k) (Γ := Γ) A).symm fun g => σ g a)
  rw [lift_finEv, AlgEquiv.apply_symm_apply] at h1
  exact h1

lemma actPt_finAct (g : Γ) (x : WithConv (A →ₐ[k] k)) : actPt (finAct σ) (finPts k Γ g) x = kPointsPullHom (k := k) (σ g) x :=
  WithConv.ofConv_injective (lift_comp_finAct σ g x.ofConv)

/-- A family of Hopf algebra maps with `σ (g h) = σ h ∘ σ g` defines an action by automorphisms. -/
theorem isActionByAutomorphisms_finAct (h1 : ∀ a, σ 1 a = a) (hmul : ∀ g h a, σ (g * h) a = σ h (σ g a)) : IsActionByAutomorphisms (finAct σ) where
  one_act x := by
    rw [← finPts_one, actPt_finAct]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    exact congrArg x.ofConv (h1 a)
  mul_act s t x := by
    obtain ⟨g, rfl⟩ := (finPts k Γ).surjective s
    obtain ⟨h, rfl⟩ := (finPts k Γ).surjective t
    rw [finPts_mul, actPt_finAct, actPt_finAct, actPt_finAct]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    exact congrArg x.ofConv (hmul g h a)
  act_mul s x y := by
    obtain ⟨g, rfl⟩ := (finPts k Γ).surjective s
    rw [actPt_finAct, actPt_finAct, actPt_finAct, map_mul]

end Act

variable (k) in
/-- The named proposition `FixedPointsFiniteOrderCR k A` holds. -/
theorem fixedPointsFiniteOrderCR (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] : FixedPointsFiniteOrderCR k A := by
  intro hred σ n hn hnk hσ
  have _ : NeZero n := ⟨hn.ne'⟩
  let τ : ℕ → A →ₐc[k] A := fun m => Nat.rec (BialgHom.id k A) (fun _ f => σ.comp f) m
  have hτ : ∀ m a, τ m a = σ^[m] a := fun m => by
    induction m with
    | zero => exact fun a => rfl
    | succ m ih =>
      intro a
      rw [Function.iterate_succ_apply', ← ih]
      rfl
  have hmod : ∀ m a, σ^[m % n] a = σ^[m] a := fun m a => by
    have h1 : ∀ q a, σ^[n * q] a = a := fun q => by
      induction q with
      | zero => exact fun a => rfl
      | succ q ih => intro a; rw [Nat.mul_succ, Function.iterate_add_apply, hσ, ih]
    conv_rhs => rw [← Nat.mod_add_div m n, Function.iterate_add_apply, h1]
  let s : Multiplicative (ZMod n) → A →ₐc[k] A := fun i => τ i.toAdd.val
  have hα : IsActionByAutomorphisms (finAct s) := isActionByAutomorphisms_finAct s (fun a => by
      change τ (0 : ZMod n).val a = a
      rw [hτ, ZMod.val_zero]; rfl) fun i j a => by
      change τ (i.toAdd + j.toAdd).val a = τ _ (τ _ a)
      rw [hτ, hτ, hτ, ZMod.val_add, hmod, ← Function.iterate_add_apply, add_comm]
  have hc : HasComplements (k := k) (FinFun k (Multiplicative (ZMod n))) := hasComplements_finFun (by
    rwa [Fintype.card_multiplicative, ZMod.card])
  have hfix : fixedPtsAction hα = fixedPoints σ := by
    ext x
    rw [mem_fixedPtsAction_iff, mem_fixedPoints_iff]
    constructor
    · intro h
      have h1 := h (finPts k _ (Multiplicative.ofAdd ((1 : ℕ) : ZMod n)))
      rw [actPt_finAct] at h1
      refine Eq.trans ?_ h1
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change x.ofConv (σ a) = x.ofConv (τ ((1 : ℕ) : ZMod n).val a)
      rw [hτ, ZMod.val_natCast, hmod]; rfl
    · intro h t
      obtain ⟨i, rfl⟩ := (finPts k _).surjective t
      rw [actPt_finAct]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change x.ofConv (τ _ a) = x.ofConv a
      rw [hτ]
      generalize i.toAdd.val = m
      induction m generalizing a with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply, ih]
        exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
  have hI : fixedIdentityIdeal σ = centraliserActionIdentityIdeal hα := by
    rw [fixedIdentityIdeal_eq_closureIdentityIdeal, centraliserActionIdentityIdeal, hfix]
  have key : ∀ (J : Ideal A) [J.IsHopfIdeal k], J = centraliserActionIdentityIdeal hα → IsReductive k (Spec[k] (A ⧸ J)) ∧
      ∀ X : Subgroup (WithConv ((A ⧸ J) →ₐ[k] k)), IsZariskiClosedPoints X →
        (IsGCompletelyReducible k (A ⧸ J) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).toMonoidHom) ↔
          IsGCompletelyReducible k A ((X.map (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J))).map
            (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) := by
    rintro J _ rfl
    have h := isReductive_and_isGCompletelyReducible_iff_centraliserAction hα hred hc
    exact ⟨h.1, fun X _ => h.2 X⟩
  exact key _ hI

end GroupScheme
end AlgebraicGeometry
