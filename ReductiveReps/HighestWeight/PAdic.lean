/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.Existence
import ReductiveReps.Weights.Linearise
import AlgGroups.Structure.Cited.CitedIsogeny
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The `p`-adic form of Steinberg's tensor product theorem

Let `G = Spec A` be connected reductive over an algebraically closed field of characteristic `p`, with maximal torus `T = Spec (A ⧸ I)` and a base `b` of
its roots. Suppose that the fundamental weights exist in `X(T)` (`HasFundamental b`).

* `HasFundamental.of_isSimplyConnected`: simply connected groups satisfy this.
* `HasFundamental.exists_decomp`: a dominant weight is `lam₀ + N • lam₁`, where the labels of `lam₀` lie in `[0, N)` and `lam₁` is dominant.
* `HasFundamental.exists_equiv_tprod_twist_one`: a simple module is `L(lam₀) ⊗ L(lam₁)^[1]` with `lam₀` restricted.
* `HasFundamental.exists_equiv_twist_tprod`: a simple module with a nonzero label is `R^[s] ⊗ B`, where `R` is simple with restricted highest weight,
  which has a nonzero label, and `B` is simple.
* `HasFundamental.exists_equiv_piTensor`: a simple module is `χ ⊗ ⨂_{i < n} L(mu_i)^[i]`, where the `mu_i` are restricted and `χ` is a character of
  the algebraic group `G`; if `G` is semisimple then `χ = 1`.
* `finrank_eq_one_of_labels`: a simple module whose highest weight has all labels zero is a line.

Source of the statement: Steinberg, *Representations of algebraic groups*, Nagoya Math. J. 22 (1963).
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### Linear algebra of twists and tensor products -/

section Linear

variable {k : Type u} [Field k]

/-- The tensor product of a family of representations. -/
noncomputable def piRep {ι G : Type*} [Monoid G] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    (σ : ∀ i, Representation k G (M i)) : Representation k G (⨂[k] i, M i) :=
  PiTensorProduct.mapMonoidHom.comp (MonoidHom.pi σ)

theorem piRep_tprod {ι G : Type*} [Monoid G] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    (σ : ∀ i, Representation k G (M i)) (g : G) (x : ∀ i, M i) :
    piRep σ g (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k fun i => σ i g (x i) :=
  PiTensorProduct.map_tprod (fun i => σ i g) x

theorem finrank_piTensor {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)] :
    Module.finrank k (⨂[k] i, M i) = ∏ i, Module.finrank k (M i) := by
  classical
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun i => Module.finBasis k (M i)), Fintype.card_pi]
  simp

instance {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)] :
    FiniteDimensional k (⨂[k] i, M i) :=
  Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.finBasis k (M i))

variable {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A surjection between spaces of the same finite dimension, as an equivalence. -/
noncomputable def equivOfSurjective [FiniteDimensional k M] [FiniteDimensional k N] (f : M →ₗ[k] N) (hf : Function.Surjective f)
    (h : Module.finrank k M = Module.finrank k N) : M ≃ₗ[k] N :=
  LinearEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).2 hf, hf⟩

/-- A tensor factor of a simple representation is simple. -/
theorem noSub_of_noSub_tprod_right {G : Type*} [Monoid G] {σ : Representation k G M} {τ : Representation k G N} [Nontrivial M]
    (h : NoSub (σ.tprod τ)) : NoSub τ := fun U hU => by
  have hst : ∀ g, ∀ w ∈ LinearMap.range (U.subtype.lTensor M), σ.tprod τ g w ∈ LinearMap.range (U.subtype.lTensor M) := by
    rintro g _ ⟨z, rfl⟩
    refine ⟨TensorProduct.map (σ g) ((τ g).restrict (hU g)) z, ?_⟩
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [Representation.tprod_apply]
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k M, f v ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 h0)
  rcases h _ hst with h1 | h1
  · left
    refine eq_bot_iff.2 fun u hu => ?_
    have h2 : v ⊗ₜ[k] u ∈ LinearMap.range (U.subtype.lTensor M) := ⟨v ⊗ₜ ⟨u, hu⟩, rfl⟩
    rw [h1, Submodule.mem_bot] at h2
    have h3 := congrArg ((TensorProduct.lid k N).toLinearMap ∘ₗ f.rTensor N) h2
    rw [map_zero, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul] at h3
    exact (smul_eq_zero.1 h3).resolve_left hf
  · right
    refine eq_top_iff.2 fun w _ => ?_
    have h2 : v ⊗ₜ[k] w ∈ LinearMap.range (U.subtype.lTensor M) := h1 ▸ trivial
    obtain ⟨z, hz⟩ := h2
    have h3 : ∀ z, U.mkQ (TensorProduct.lid k N (f.rTensor N (U.subtype.lTensor M z))) = 0 := fun z => by
      induction z with
      | add x y hx hy => simp only [map_add, hx, hy, add_zero]
      | tmul x y => simp
    have h4 := h3 z
    rw [hz, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_zero] at h4
    exact (Submodule.Quotient.mk_eq_zero U).1 (h4.resolve_left hf)

variable (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem exists_pow_eq_frob (r : ℕ) (c : k) : ∃ d : k, d ^ p ^ r = c :=
  ⟨(iterateFrobeniusEquiv k p r).symm c, (iterateFrobeniusEquiv k p r).apply_symm_apply c⟩

/-- The twist of the `s`-th twist is the `(s + 1)`-st twist. -/
noncomputable def twistTwistEquiv (s : ℕ) : FrobTwist k p 1 (FrobTwist k p s M) ≃ₗ[k] FrobTwist k p (s + 1) M where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := by
    obtain ⟨d, rfl⟩ := exists_pow_eq_frob p (s + 1) c
    have h1 : d ^ p ^ (s + 1) • v = toTwist k p 1 (toTwist k p s (d • (show M from v))) := by
      have h2 := toTwist_smul p 1 (d ^ p ^ s) (toTwist k p s (show M from v))
      rw [toTwist_smul p s, h2, ← pow_mul, pow_one, ← pow_succ]; rfl
    rw [h1]
    exact toTwist_smul p (s + 1) d (show M from v)

/-- The twist of a tensor product is the tensor product of the twists. -/
theorem exists_twist_tprodEquiv [FiniteDimensional k M] [FiniteDimensional k N] (r : ℕ) :
    ∃ e : FrobTwist k p r M ⊗[k] FrobTwist k p r N ≃ₗ[k] FrobTwist k p r (M ⊗[k] N),
      ∀ (x : M) (y : N), e (toTwist k p r x ⊗ₜ toTwist k p r y) = toTwist k p r (x ⊗ₜ y) := by
  let f : FrobTwist k p r M →ₗ[k] FrobTwist k p r N →ₗ[k] FrobTwist k p r (M ⊗[k] N) :=
    LinearMap.mk₂ k (fun x y => toTwist k p r ((show M from x) ⊗ₜ[k] (show N from y))) (fun x x' y => add_tmul (R := k) (M := M) (N := N) x x' y)
      (fun c x y => by
        obtain ⟨d, rfl⟩ := exists_pow_eq_frob p r c
        exact (congrArg (fun z : M => toTwist k p r (z ⊗ₜ[k] (show N from y))) (toTwist_smul p r d (show M from x)).symm).trans
          (by
            change toTwist k p r ((d • (show M from x)) ⊗ₜ[k] (show N from y)) = _
            rw [← smul_tmul', toTwist_smul]))
      (fun x y y' => tmul_add (R := k) (M := M) (N := N) x y y')
      (fun c x y => by
        obtain ⟨d, rfl⟩ := exists_pow_eq_frob p r c
        exact (congrArg (fun z : N => toTwist k p r ((show M from x) ⊗ₜ[k] z)) (toTwist_smul p r d (show N from y)).symm).trans
          (by
            change toTwist k p r ((show M from x) ⊗ₜ[k] (d • (show N from y))) = _
            rw [tmul_smul, toTwist_smul]))
  have hs : Function.Surjective (TensorProduct.lift f) := fun z => by
    have : ∀ z : M ⊗[k] N, ∃ w, TensorProduct.lift f w = toTwist k p r z := fun z => by
      induction z with
      | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
      | tmul x y => exact ⟨toTwist k p r x ⊗ₜ toTwist k p r y, rfl⟩
    exact this z
  refine ⟨equivOfSurjective _ hs ?_, fun x y => rfl⟩
  rw [Module.finrank_tensorProduct, finrank_twist, finrank_twist, finrank_twist, Module.finrank_tensorProduct]

/-- The twist of a tensor product of a family is the tensor product of the twists. -/
theorem exists_twist_piEquiv {n : ℕ} (M : Fin n → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)] (r : ℕ) :
    ∃ e : (⨂[k] i, FrobTwist k p r (M i)) ≃ₗ[k] FrobTwist k p r (⨂[k] i, M i),
      ∀ x : ∀ i, M i, e (PiTensorProduct.tprod k fun i => toTwist k p r (x i)) = toTwist k p r (PiTensorProduct.tprod k x) := by
  let f : (∀ i, FrobTwist k p r (M i)) →ₘₗ[k] FrobTwist k p r (⨂[k] i, M i) :=
    { toFun := fun x => toTwist k p r (PiTensorProduct.tprod k (fun i => (show M i from x i)))
      map_update_add' := fun x i a b => (PiTensorProduct.tprod k (s := M)).map_update_add x i a b
      map_update_smul' := fun x i c a => by
        obtain ⟨d, rfl⟩ := exists_pow_eq_frob p r c
        refine (congrArg (fun z => toTwist k p r (PiTensorProduct.tprod k (Function.update (β := M) x i z)))
          (toTwist_smul p r d (show M i from a)).symm).trans ?_
        have h := (PiTensorProduct.tprod k (s := M)).map_update_smul (show ∀ i, M i from x) i d (show M i from a)
        refine (congrArg (toTwist k p r) h).trans ?_
        rw [toTwist_smul]
        rfl }
  have hs : Function.Surjective (PiTensorProduct.lift f) := fun z => by
    have : ∀ z : ⨂[k] i, M i, ∃ w, PiTensorProduct.lift f w = toTwist k p r z := fun z => by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c x =>
        obtain ⟨d, hd⟩ : ∃ d : k, d = c ^ p ^ r := ⟨_, rfl⟩
        refine ⟨d • PiTensorProduct.tprod k fun i => toTwist k p r (x i), ?_⟩
        rw [map_smul, PiTensorProduct.lift.tprod, toTwist_smul, hd]
        rfl
      | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    exact this z
  refine ⟨equivOfSurjective _ hs ?_, fun x => PiTensorProduct.lift.tprod _⟩
  rw [finrank_twist, finrank_piTensor, finrank_piTensor]
  simp only [finrank_twist]

/-- Splitting off the first factor of a tensor product indexed by `Fin (n + 1)`. -/
theorem exists_consEquiv {n : ℕ} (M : Fin (n + 1) → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)] :
    ∃ e : M 0 ⊗[k] (⨂[k] i : Fin n, M i.succ) ≃ₗ[k] ⨂[k] i, M i,
      ∀ (a : M 0) (x : ∀ i : Fin n, M i.succ), e (a ⊗ₜ PiTensorProduct.tprod k x) = PiTensorProduct.tprod k (Fin.cons a x) := by
  let f : M 0 →ₗ[k] (⨂[k] i : Fin n, M i.succ) →ₗ[k] ⨂[k] i, M i :=
    PiTensorProduct.lift.toLinearMap ∘ₗ (PiTensorProduct.tprod k (s := M)).curryLeft
  have hf : ∀ (a : M 0) (x : ∀ i : Fin n, M i.succ), TensorProduct.lift f (a ⊗ₜ PiTensorProduct.tprod k x) = PiTensorProduct.tprod k (Fin.cons a x) :=
    fun a x => by simp [f]
  have hs : Function.Surjective (TensorProduct.lift f) := fun z => by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      refine ⟨c • (x 0 ⊗ₜ PiTensorProduct.tprod k (Fin.tail x)), ?_⟩
      rw [map_smul, hf, Fin.cons_self_tail]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
  refine ⟨equivOfSurjective _ hs ?_, hf⟩
  rw [Module.finrank_tensorProduct, finrank_piTensor, finrank_piTensor, Fin.prod_univ_succ]

/-- `V₀ ⊗ (⨂_{i < n} V_{i+1}^[i])^[1] ≅ ⨂_{i < n+1} V_i^[i]`, compatibly with the actions. -/
theorem exists_horner {G : Type*} [Monoid G] {n : ℕ} (M : Fin (n + 1) → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, FiniteDimensional k (M i)] (σ : ∀ i, Representation k G (M i)) :
    ∃ e : M 0 ⊗[k] FrobTwist k p 1 (⨂[k] i : Fin n, FrobTwist k p (i : ℕ) (M i.succ)) ≃ₗ[k] ⨂[k] i : Fin (n + 1), FrobTwist k p (i : ℕ) (M i),
      ∀ g x, e ((σ 0).tprod (twistRep p 1 (piRep fun i : Fin n => twistRep p (i : ℕ) (σ i.succ))) g x) =
        piRep (fun i : Fin (n + 1) => twistRep p (i : ℕ) (σ i)) g (e x) := by
  obtain ⟨e₁, he₁⟩ := exists_twist_piEquiv (k := k) p (fun i : Fin n => FrobTwist k p (i : ℕ) (M i.succ)) 1
  obtain ⟨e₂, he₂⟩ := exists_consEquiv (k := k) (fun i : Fin (n + 1) => FrobTwist k p (i : ℕ) (M i))
  let e₃ : (⨂[k] i : Fin n, FrobTwist k p 1 (FrobTwist k p (i : ℕ) (M i.succ))) ≃ₗ[k] ⨂[k] i : Fin n, FrobTwist k p ((i.succ : Fin (n + 1)) : ℕ) (M i.succ) :=
    PiTensorProduct.congr fun i => twistTwistEquiv p (i : ℕ)
  let e₀ : M 0 ≃ₗ[k] FrobTwist k p ((0 : Fin (n + 1)) : ℕ) (M 0) :=
    { toFun := fun v => v
      invFun := fun v => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c v => by
        refine (toTwist_smul p 0 c v).trans ?_
        rw [pow_zero, pow_one]; rfl }
  let e := (TensorProduct.congr e₀ (e₁.symm.trans e₃)).trans e₂
  refine ⟨e, fun g => ?_⟩
  suffices h : e.toLinearMap ∘ₗ (σ 0).tprod (twistRep p 1 (piRep fun i : Fin n => twistRep p (i : ℕ) (σ i.succ))) g =
      piRep (fun i : Fin (n + 1) => twistRep p (i : ℕ) (σ i)) g ∘ₗ e.toLinearMap from fun x => LinearMap.congr_fun h x
  -- the elements `a ⊗ toTwist (⨂ x)` span
  have key : ∀ (a : M 0) (x : ∀ i : Fin n, M i.succ),
      e (a ⊗ₜ toTwist k p 1 (PiTensorProduct.tprod k fun i : Fin n => toTwist k p (i : ℕ) (x i))) =
        PiTensorProduct.tprod k (s := fun i : Fin (n + 1) => FrobTwist k p (i : ℕ) (M i)) (Fin.cons (α := M) a x) := fun a x => by
    have h1 : e₁.symm (toTwist k p 1 (PiTensorProduct.tprod k fun i : Fin n => toTwist k p (i : ℕ) (x i))) =
        PiTensorProduct.tprod k fun i : Fin n => toTwist k p 1 (toTwist k p (i : ℕ) (x i)) := by
      rw [LinearEquiv.symm_apply_eq]; exact (he₁ _).symm
    change e₂ (e₀ a ⊗ₜ e₃ (e₁.symm _)) = _
    rw [h1]
    change e₂ (e₀ a ⊗ₜ PiTensorProduct.congr (fun i : Fin n => twistTwistEquiv p (i : ℕ) (M := M i.succ)) (PiTensorProduct.tprod k _)) = _
    rw [PiTensorProduct.congr_tprod]
    exact he₂ _ _
  refine TensorProduct.ext' fun a z => ?_
  have hz : ∀ z : ⨂[k] i : Fin n, FrobTwist k p (i : ℕ) (M i.succ),
      e ((σ 0).tprod (twistRep p 1 (piRep fun i : Fin n => twistRep p (i : ℕ) (σ i.succ))) g (a ⊗ₜ toTwist k p 1 z)) =
        piRep (fun i : Fin (n + 1) => twistRep p (i : ℕ) (σ i)) g (e (a ⊗ₜ toTwist k p 1 z)) := fun z => by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [toTwist_smul, tmul_smul, map_smul, map_smul, map_smul, map_smul]
      congr 1
      have h2 : (σ 0).tprod (twistRep p 1 (piRep fun i : Fin n => twistRep p (i : ℕ) (σ i.succ))) g
            (a ⊗ₜ toTwist k p 1 (PiTensorProduct.tprod k fun i : Fin n => toTwist k p (i : ℕ) (show M i.succ from x i))) =
          σ 0 g a ⊗ₜ toTwist k p 1 (PiTensorProduct.tprod k fun i : Fin n => toTwist k p (i : ℕ) (σ i.succ g (x i))) := by
        rw [Representation.tprod_apply, TensorProduct.map_tmul, twistRep_apply, piRep_tprod]; rfl
      refine (congrArg e h2).trans ?_
      refine (key _ _).trans ?_
      refine Eq.trans ?_ (congrArg _ (key a fun i => x i)).symm
      refine Eq.trans ?_ (piRep_tprod _ _ _).symm
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  exact hz z

end Linear

/-! ### Fundamental weights -/

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- The fundamental weights exist in `X(T)`: every family of labels on the simple coroots is attained by a character. -/
def HasFundamental (b : (reductiveRootDatum I hred hT).Base) : Prop :=
  ∀ c : b.support → ℤ, ∃ lam : CharLattice k I, ∀ i : b.support, (weylRootDatum I hred hT).coroot i.1.1 lam = c i

variable {b : (reductiveRootDatum I hred hT).Base}

/-- A simply connected group has fundamental weights. -/
theorem HasFundamental.of_isSimplyConnected (hsc : IsSimplyConnected I hred hT) : HasFundamental b := fun c => by
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  have := finite_rootSet_subtype I hT
  let v : b.support → CocharLattice k I := fun i => (reductiveRootDatum I hred hT).coroot i.1
  have hv : LinearIndependent ℤ v := b.linearIndepOn_coroot
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rw [← hsc, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : (reductiveRootDatum I hred hT).coroot '' (b.support : Set (rootSet I hT.isTorus)) ⊆ (Submodule.span ℤ (Set.range v) : Set (CocharLattice k I)) := by
      rintro _ ⟨j, hj, rfl⟩
      exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    have h2 : AddSubmonoid.closure ((reductiveRootDatum I hred hT).coroot '' (b.support : Set (rootSet I hT.isTorus))) ≤
        (Submodule.span ℤ (Set.range v)).toAddSubmonoid := (AddSubmonoid.closure_le).2 h1
    rcases b.coroot_mem_or_neg_mem i with h | h
    · exact h2 h
    · exact (Submodule.neg_mem_iff _).1 (h2 h)
  let B := Module.Basis.mk hv hsp
  let φ : Module.Dual ℤ (CharLattice k I →ₗ[ℤ] ℤ) :=
    (B.constr ℤ c) ∘ₗ (addMonoidHomLequivInt ℤ (A := CharLattice k I) (B := ℤ)).symm.toLinearMap
  refine ⟨(Module.evalEquiv ℤ (CharLattice k I)).symm φ, fun i => ?_⟩
  have h1 := Module.apply_evalEquiv_symm_apply ℤ (CharLattice k I) ((v i).toIntLinearMap) φ
  have h2 : (addMonoidHomLequivInt ℤ (A := CharLattice k I) (B := ℤ)).symm ((v i).toIntLinearMap) = B i := by
    rw [Module.Basis.mk_apply]; rfl
  refine h1.trans ?_
  change B.constr ℤ c ((addMonoidHomLequivInt ℤ (A := CharLattice k I) (B := ℤ)).symm ((v i).toIntLinearMap)) = c i
  rw [h2, B.constr_basis]

/-- **`p`-adic decomposition of weights.** A dominant weight is `lam₀ + N • lam₁` with the labels of `lam₀` in `[0, N)` and `lam₁` dominant. -/
theorem HasFundamental.exists_decomp (h : HasFundamental b) {N : ℕ} (hN : 0 < N) {lam : CharLattice k I} (hlam : Dominant b lam) :
    ∃ lam₀ lam₁ : CharLattice k I, lam = lam₀ + N • lam₁ ∧ Restricted b N lam₀ ∧ Dominant b lam₁ ∧
      ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam₁ = (weylRootDatum I hred hT).coroot i.1 lam / N := by
  obtain ⟨lam₁, h1⟩ := h fun i => (weylRootDatum I hred hT).coroot i.1.1 lam / N
  have h2 : ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam₁ = (weylRootDatum I hred hT).coroot i.1 lam / N := fun i hi => h1 ⟨i, hi⟩
  refine ⟨lam - N • lam₁, lam₁, (sub_add_cancel _ _).symm, fun i hi => ?_, fun i hi => ?_, h2⟩
  · rw [map_sub, map_nsmul, h2 i hi, nsmul_eq_mul, ← Int.emod_def]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  · rw [h2 i hi]; exact Int.ediv_nonneg (hlam i hi) (by omega)

/-! ### Modules whose highest weight has all labels zero -/

section Line

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- A simple module whose highest weight is orthogonal to the simple coroots is one-dimensional. -/
theorem finrank_eq_one_of_labels (hρ : IsRational ρ) (hs : NoSub ρ) {lam : CharLattice k I} (h : IsHighest b ρ lam)
    (h0 : ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam = 0) : Module.finrank k V = 1 := by
  obtain ⟨v, hv, hv0, hfix⟩ := h.exists_fixed hρ
  have hline : ∀ g, (∀ c : k, ρ g (c • v) ∈ Submodule.span k {v}) ↔ ρ g v ∈ Submodule.span k {v} := fun g =>
    ⟨fun H => by simpa using H 1, fun H c => by rw [map_smul]; exact Submodule.smul_mem _ _ H⟩
  have hstab : ∀ g, ρ g v ∈ Submodule.span k {v} → ∀ u ∈ Submodule.span k {v}, ρ g u ∈ Submodule.span k {v} := fun g H u hu => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact (hline g).2 H c
  have hself : v ∈ Submodule.span k {v} := Submodule.mem_span_singleton_self v
  have hst : ∀ g, ∀ u ∈ Submodule.span k {v}, ρ g u ∈ Submodule.span k {v} := by
    refine stable_of_simple b (hred := hred) (hT := hT) (fun t ht => hstab t ?_) (fun i hi a => hstab _ ?_) (fun i hi a => hstab _ ?_)
    · rw [hv t ((mem_killSubgroup_iff I t).1 ht)]; exact Submodule.smul_mem _ _ hself
    · rw [hfix i hi]; exact hself
    · obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ (neg_mem_rootSet I hred hT i.2)
      rw [(hX.mono (Nat.le_succ N)).rep_apply, Finset.sum_range_succ', Finset.sum_eq_zero (fun n _ => ?_), hX.zero]
      · simp [hself]
      · have h1 := hX.mem_wt hv (n + 1)
        rw [h.wt_sub_eq_bot hi (by rw [h0 i hi]; omega), Submodule.mem_bot] at h1
        rw [h1, smul_zero]
  have htop : Submodule.span k {v} = ⊤ := (hs _ hst).resolve_left fun H => hv0 (by rwa [H, Submodule.mem_bot] at hself)
  rw [← finrank_top, ← htop, finrank_span_singleton hv0]

omit [IsAlgClosed k] in
/-- An endomorphism of a line is its determinant. -/
theorem eq_det_smul_of_finrank_eq_one (h : Module.finrank k V = 1) (f : Module.End k V) (x : V) : f x = LinearMap.det f • x := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c, hc⟩ := hv (f v)
  have h1 : f = c • LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨d, rfl⟩ := hv y
    rw [map_smul, ← hc, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  have h2 : LinearMap.det f = c := by rw [h1, LinearMap.det_smul, h, pow_one, LinearMap.det_id, mul_one]
  rw [h2, h1]; rfl

/-- A simple module of highest weight `0` is trivial. -/
theorem rep_apply_eq_self_of_isHighest_zero (hρ : IsRational ρ) (hs : NoSub ρ) (h : IsHighest b ρ 0) (g : WithConv (A →ₐ[k] k)) (x : V) : ρ g x = x := by
  have hrat : IsRational (charRep (1 : WithConv (A →ₐ[k] k) →* k)) := fun f v => ⟨f v • 1, fun g => by
    rw [map_smul, map_one, smul_eq_mul, mul_one]
    exact congrArg f (one_mul v)⟩
  have hsimp : NoSub (charRep (1 : WithConv (A →ₐ[k] k) →* k)) := fun N _ => Ideal.eq_bot_or_top N
  have hfix : ∀ g (c : k), charRep (1 : WithConv (A →ₐ[k] k) →* k) g c = c := fun g c => one_mul c
  have htriv : IsHighest b (charRep (1 : WithConv (A →ₐ[k] k) →* k)) 0 :=
    isHighest_of_fixed b hrat hsimp (v := (1 : k)) (fun t _ => by rw [hfix, ofAdd_zero, map_one, one_smul]) one_ne_zero fun _ _ _ => hfix _ _
  obtain ⟨e, he⟩ := exists_equiv_of_isHighest hρ hrat hs hsimp h htriv
  refine e.injective ?_
  rw [he, hfix]

end Line

/-- In a semisimple group a weight orthogonal to the simple coroots is zero. -/
theorem eq_zero_of_labels_of_isSemisimple (hss : IsSemisimpleGroup I hred hT) {lam : CharLattice k I}
    (h0 : ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam = 0) : lam = 0 := by
  have := finite_rootSet_subtype I hT
  refine hss lam fun i => ?_
  have h1 : AddSubmonoid.closure ((reductiveRootDatum I hred hT).coroot '' (b.support : Set (rootSet I hT.isTorus))) ≤
      AddMonoidHom.mker (AddMonoidHom.eval lam) := (AddSubmonoid.closure_le).2 fun _ ⟨j, hj, he⟩ => by
    rw [← he]; exact h0 j hj
  rcases b.coroot_mem_or_neg_mem i with h | h
  · exact h1 h
  · have h2 := h1 h
    rw [AddMonoidHom.mem_mker] at h2
    exact neg_eq_zero.1 h2

/-! ### Modules -/

variable (p : ℕ) [Fact p.Prime] [CharP k p]

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- **A simple module is `L(lam₀) ⊗ L(lam₁)^[1]` with `lam₀` restricted**, if the fundamental weights exist. -/
theorem HasFundamental.exists_equiv_tprod_twist_one (hf : HasFundamental b) (hρ : IsRational ρ) (hs : NoSub ρ) {lam : CharLattice k I}
    (h : IsHighest b ρ lam) : ∃ (lam₀ lam₁ : CharLattice k I) (m n : ℕ) (ρ₀ : Representation k (WithConv (A →ₐ[k] k)) (Fin m → k))
      (ρ₁ : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k)), lam = lam₀ + p • lam₁ ∧
      (IsRational ρ₀ ∧ NoSub ρ₀ ∧ IsHighest b ρ₀ lam₀ ∧ Restricted b p lam₀) ∧ (IsRational ρ₁ ∧ NoSub ρ₁ ∧ IsHighest b ρ₁ lam₁) ∧
      ∃ e : V ≃ₗ[k] (Fin m → k) ⊗[k] FrobTwist k p 1 (Fin n → k), ∀ g x, e (ρ g x) = ρ₀.tprod (twistRep p 1 ρ₁) g (e x) := by
  obtain ⟨lam₀, lam₁, he, h₀, h₁, -⟩ := hf.exists_decomp (Fact.out : p.Prime).pos h.dominant
  obtain ⟨m, n, ρ₀, ρ₁, ⟨a1, a2, a3⟩, ⟨c1, c2, c3⟩, d1, d2, d3⟩ := exists_steinberg p one_ne_zero h₀ h₁
  rw [pow_one, ← he] at d3
  exact ⟨lam₀, lam₁, m, n, ρ₀, ρ₁, he, ⟨a1, a2, a3, h₀⟩, ⟨c1, c2, c3⟩, exists_equiv_of_isHighest hρ d1 hs d2 h d3⟩

/-- A simple module with a nonzero label below `p ^ N` is `R^[s] ⊗ B`; this is the induction step form of `HasFundamental.exists_equiv_twist_tprod`. -/
theorem HasFundamental.exists_twist_tprod_of_lt (hf : HasFundamental b) (N : ℕ) :
    ∀ (lam : CharLattice k I) (d : ℕ) (π : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k)), IsRational π → NoSub π → IsHighest b π lam →
      (∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam < p ^ N) → (∃ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam ≠ 0) →
      ∃ (s : ℕ) (mu : CharLattice k I) (m n : ℕ) (R : Representation k (WithConv (A →ₐ[k] k)) (Fin m → k))
        (B : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k)),
        (IsRational R ∧ NoSub R ∧ IsHighest b R mu ∧ Restricted b p mu ∧ ∃ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 mu ≠ 0) ∧
        (IsRational B ∧ NoSub B) ∧
        ∃ e : (Fin d → k) ≃ₗ[k] FrobTwist k p s (Fin m → k) ⊗[k] (Fin n → k), ∀ g x, e (π g x) = (twistRep p s R).tprod B g (e x) := by
  induction N with
  | zero =>
    rintro lam d π - - h hlt ⟨i, hi, hne⟩
    have h1 := hlt i hi
    have h2 := h.dominant i hi
    rw [pow_zero] at h1
    omega
  | succ N ih =>
    intro lam d π hπ hs h hlt hne
    have hp := (Fact.out : p.Prime)
    obtain ⟨lam₀, lam₁, m, n, ρ₀, ρ₁, he, ⟨a1, a2, a3, a4⟩, ⟨c1, c2, c3⟩, e, hee⟩ := hf.exists_equiv_tprod_twist_one p hπ hs h
    by_cases h0 : ∃ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam₀ ≠ 0
    · -- the first digit is nonzero
      let t : (Fin n → k) ≃ₗ[k] FrobTwist k p 1 (Fin n → k) := LinearEquiv.ofFinrankEq _ _ (finrank_twist p 1).symm
      let B : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k) := (t.symm.conjAlgEquiv k).toMulEquiv.toMonoidHom.comp (twistRep p 1 ρ₁)
      have hB : ∀ g y, B g y = t.symm (twistRep p 1 ρ₁ g (t y)) := fun g y => rfl
      have hBr : IsRational B := fun φ v => by
        obtain ⟨F, hF⟩ := c1.twist (p := p) (r := 1) (φ ∘ₗ t.symm.toLinearMap) (t v)
        exact ⟨F, fun g => hF g⟩
      have hBs : NoSub B := fun U hU => by
        have h1 := (c2.twist (p := p) (r := 1)) (U.comap t.symm.toLinearMap) fun g w hw => by
          have := hU g _ hw
          rw [hB, LinearEquiv.coe_toLinearMap, t.apply_symm_apply] at this
          exact this
        rcases h1 with h1 | h1
        · left
          refine eq_bot_iff.2 fun u hu => ?_
          have h2 : t u ∈ U.comap t.symm.toLinearMap := by simpa using hu
          rw [h1, Submodule.mem_bot] at h2
          exact (Submodule.mem_bot k).2 (t.injective (h2.trans (map_zero t).symm))
        · right
          refine eq_top_iff.2 fun u _ => ?_
          have h2 : t u ∈ U.comap t.symm.toLinearMap := h1 ▸ trivial
          simpa using h2
      let t₀ : (Fin m → k) ≃ₗ[k] FrobTwist k p 0 (Fin m → k) :=
        { toFun := fun v => v
          invFun := fun v => v
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun c v => (toTwist_smul p 0 c v).trans (by rw [pow_zero, pow_one]; rfl) }
      refine ⟨0, lam₀, m, n, ρ₀, B, ⟨a1, a2, a3, a4, h0⟩, ⟨hBr, hBs⟩, e.trans (TensorProduct.congr t₀ t.symm), fun g x => ?_⟩
      have key : ∀ z, TensorProduct.congr t₀ t.symm (ρ₀.tprod (twistRep p 1 ρ₁) g z) =
          (twistRep p 0 ρ₀).tprod B g (TensorProduct.congr t₀ t.symm z) := fun z => by
        induction z with
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y =>
          simp only [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.congr_tmul, hB, t.apply_symm_apply]
          rfl
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hee]
      exact key _
    · push Not at h0
      have hcl : ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam = p * (weylRootDatum I hred hT).coroot i.1 lam₁ := fun i hi => by
        rw [he, map_add, map_nsmul, h0 i hi, zero_add, nsmul_eq_mul]
      obtain ⟨s, mu, m', n', R, B', hR, ⟨hB1, hB2⟩, e', he'⟩ := ih lam₁ n ρ₁ c1 c2 c3
        (fun i hi => by
          have h1 := hlt i hi
          rw [hcl i hi, pow_succ'] at h1
          exact lt_of_mul_lt_mul_left h1 (by positivity))
        (by
          obtain ⟨i, hi, h1⟩ := hne
          exact ⟨i, hi, fun h2 => h1 (by rw [hcl i hi, h2, mul_zero])⟩)
      obtain ⟨t, ht⟩ := exists_twist_tprodEquiv (k := k) (M := FrobTwist k p s (Fin m' → k)) (N := Fin n' → k) p 1
      -- the second factor
      let W := (Fin m → k) ⊗[k] FrobTwist k p 1 (Fin n' → k)
      let C : Representation k (WithConv (A →ₐ[k] k)) W := ρ₀.tprod (twistRep p 1 B')
      let q : (Fin (Module.finrank k W) → k) ≃ₗ[k] W := (Module.finBasis k W).equivFun.symm
      let B : Representation k (WithConv (A →ₐ[k] k)) (Fin (Module.finrank k W) → k) := (q.symm.conjAlgEquiv k).toMulEquiv.toMonoidHom.comp C
      have hB : ∀ g y, B g y = q.symm (C g (q y)) := fun g y => rfl
      have hBr : IsRational B := fun φ v => by
        obtain ⟨F, hF⟩ := (a1.tprod (hB1.twist (p := p) (r := 1))) (φ ∘ₗ q.symm.toLinearMap) (q v)
        exact ⟨F, fun g => hF g⟩
      -- the isomorphism
      let E : (Fin d → k) ≃ₗ[k] FrobTwist k p (s + 1) (Fin m' → k) ⊗[k] W :=
        e.trans <| (TensorProduct.congr (LinearEquiv.refl k (Fin m → k))
          ((show FrobTwist k p 1 (Fin n → k) ≃ₗ[k] FrobTwist k p 1 (FrobTwist k p s (Fin m' → k) ⊗[k] (Fin n' → k)) from
              { toFun := fun v => toTwist k p 1 (e' v)
                invFun := fun v => e'.symm v
                left_inv := fun v => e'.symm_apply_apply v
                right_inv := fun v => e'.apply_symm_apply v
                map_add' := fun x y => map_add e' x y
                map_smul' := fun c v => by
                  obtain ⟨d, rfl⟩ := exists_pow_eq_frob p 1 c
                  exact (congrArg (fun z : Fin n → k => toTwist k p 1 (e' z)) (toTwist_smul p 1 d (show Fin n → k from v)).symm).trans
                    ((congrArg (toTwist k p 1) (map_smul e' d (show Fin n → k from v))).trans (toTwist_smul p 1 d _)) }).trans
            (t.symm.trans (TensorProduct.congr (twistTwistEquiv p s) (LinearEquiv.refl k _))))).trans <|
          TensorProduct.leftComm k (Fin m → k) (FrobTwist k p (s + 1) (Fin m' → k)) (FrobTwist k p 1 (Fin n' → k))
      have hE : ∀ g x, E (π g x) = (twistRep p (s + 1) R).tprod C g (E x) := fun g x => by
        let Ψ : (Fin m → k) ⊗[k] FrobTwist k p 1 (Fin n → k) →ₗ[k] FrobTwist k p (s + 1) (Fin m' → k) ⊗[k] W :=
          E.toLinearMap ∘ₗ e.symm.toLinearMap
        have hΨ : ∀ (a : Fin m → k) (w : FrobTwist k p s (Fin m' → k)) (z : Fin n' → k),
            Ψ (a ⊗ₜ toTwist k p 1 (e'.symm (w ⊗ₜ z))) = twistTwistEquiv p s (toTwist k p 1 w) ⊗ₜ (a ⊗ₜ toTwist k p 1 z) := fun a w z => by
          have h1 : t.symm (toTwist k p 1 (w ⊗ₜ z)) = toTwist k p 1 w ⊗ₜ toTwist k p 1 z := by
            rw [LinearEquiv.symm_apply_eq, ht]
          change E (e.symm _) = _
          simp only [E, LinearEquiv.trans_apply, e.apply_symm_apply, TensorProduct.congr_tmul]
          change TensorProduct.leftComm k _ _ _ (a ⊗ₜ TensorProduct.congr (twistTwistEquiv p s) (LinearEquiv.refl k _)
            (t.symm (toTwist k p 1 (e' (e'.symm (w ⊗ₜ z)))))) = _
          rw [e'.apply_symm_apply, h1]
          rfl
        have key : ∀ y, Ψ (ρ₀.tprod (twistRep p 1 ρ₁) g y) = (twistRep p (s + 1) R).tprod C g (Ψ y) := fun y => by
          induction y with
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul a v =>
            obtain ⟨u, rfl⟩ : ∃ u, v = toTwist k p 1 (e'.symm u) := ⟨e' v, (e'.symm_apply_apply v).symm⟩
            induction u with
            | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
            | tmul w z =>
              have h1 : ρ₁ g (e'.symm (w ⊗ₜ z)) = e'.symm (twistRep p s R g w ⊗ₜ B' g z) := by
                rw [LinearEquiv.eq_symm_apply, he', e'.apply_symm_apply, Representation.tprod_apply, TensorProduct.map_tmul]
              rw [Representation.tprod_apply, TensorProduct.map_tmul, twistRep_apply, h1, hΨ, hΨ]
              rfl
        have h2 := key (e x)
        rw [← hee] at h2
        simpa [Ψ] using h2
      let E' := E.trans (TensorProduct.congr (LinearEquiv.refl k _) q.symm)
      have hE' : ∀ g x, E' (π g x) = (twistRep p (s + 1) R).tprod B g (E' x) := fun g x => by
        have key : ∀ z, TensorProduct.congr (LinearEquiv.refl k _) q.symm ((twistRep p (s + 1) R).tprod C g z) =
            (twistRep p (s + 1) R).tprod B g (TensorProduct.congr (LinearEquiv.refl k _) q.symm z) := fun z => by
          induction z with
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul x y => simp only [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.congr_tmul, hB, q.apply_symm_apply,
              LinearEquiv.refl_apply]
        simp only [E', LinearEquiv.trans_apply, hE]
        exact key _
      have hBs : NoSub B := by
        have : Nontrivial (Fin m' → k) := by
          obtain ⟨v, -, hv0⟩ := (Submodule.ne_bot_iff _).1 hR.2.2.1.ne_bot
          exact ⟨v, 0, hv0⟩
        have : Nontrivial (FrobTwist k p (s + 1) (Fin m' → k)) := inferInstance
        refine noSub_of_noSub_tprod_right (σ := twistRep p (s + 1) R) fun U hU => ?_
        rcases hs (U.comap E'.toLinearMap) (fun g w hw => by
          change E' (π g w) ∈ U
          rw [hE']; exact hU g _ hw) with h1 | h1
        · left
          refine eq_bot_iff.2 fun u hu => ?_
          have h2 : E'.symm u ∈ U.comap E'.toLinearMap := by simpa using hu
          rw [h1, Submodule.mem_bot] at h2
          exact (Submodule.mem_bot k).2 (E'.symm.injective (h2.trans (map_zero E'.symm).symm))
        · right
          refine eq_top_iff.2 fun u _ => ?_
          have h2 : E'.symm u ∈ U.comap E'.toLinearMap := h1 ▸ trivial
          simpa using h2
      exact ⟨s + 1, mu, m', _, R, B, hR, ⟨hBr, hBs⟩, E', hE'⟩

/-- **A simple module with a nonzero label is `R^[s] ⊗ B`** with `R` simple of restricted highest weight `mu`, not orthogonal to all simple coroots, and
`B` simple. The highest weight is `p ^ s • mu + nu` with `nu` that of `B`. -/
theorem HasFundamental.exists_equiv_twist_tprod (hf : HasFundamental b) (hρ : IsRational ρ) (hs : NoSub ρ) {lam : CharLattice k I}
    (h : IsHighest b ρ lam) (hne : ∃ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam ≠ 0) :
    ∃ (s : ℕ) (mu nu : CharLattice k I) (m n : ℕ) (R : Representation k (WithConv (A →ₐ[k] k)) (Fin m → k))
      (B : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k)), lam = p ^ s • mu + nu ∧
      (IsRational R ∧ NoSub R ∧ IsHighest b R mu ∧ Restricted b p mu ∧ ∃ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 mu ≠ 0) ∧
      (IsRational B ∧ NoSub B ∧ IsHighest b B nu) ∧
      ∃ e : V ≃ₗ[k] FrobTwist k p s (Fin m → k) ⊗[k] (Fin n → k), ∀ g x, e (ρ g x) = (twistRep p s R).tprod B g (e x) := by
  have := finite_rootSet_subtype I hT
  obtain ⟨d, π, h1, h2, h3⟩ := hasSimple_iff_dominant.2 h.dominant
  obtain ⟨e₀, he₀⟩ := exists_equiv_of_isHighest hρ h1 hs h2 h h3
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam < p ^ N := by
    refine ⟨b.support.sup fun i => ((weylRootDatum I hred hT).coroot i.1 lam).toNat, fun i hi => ?_⟩
    refine lt_of_le_of_lt (Int.self_le_toNat _) ?_
    exact_mod_cast lt_of_le_of_lt (Finset.le_sup (f := fun i : rootSet I hT.isTorus => ((weylRootDatum I hred hT).coroot i.1 lam).toNat) hi)
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  obtain ⟨s, mu, m, n, R, B, hR, ⟨hB1, hB2⟩, e, he⟩ := hf.exists_twist_tprod_of_lt p N lam d π h1 h2 h3 hN hne
  have : Nontrivial (Fin n → k) := by
    obtain ⟨v, -, hv0⟩ := (Submodule.ne_bot_iff _).1 h3.ne_bot
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hv0 (e.injective (Subsingleton.elim _ _))
  obtain ⟨nu, hnu⟩ := exists_isHighest b hB1 hB2
  have h4 := (hR.2.2.1.twist (p := p) (r := s) hR.1).tprod (hR.1.twist) hB1 hnu
  have hE : ∀ g x, (e₀.trans e) (ρ g x) = (twistRep p s R).tprod B g ((e₀.trans e) x) := fun g x => by
    rw [LinearEquiv.trans_apply, he₀, he, LinearEquiv.trans_apply]
  -- the highest weights agree
  have h5 : IsHighest b ρ (p ^ s • mu + nu) := by
    have hwt : ∀ μ, wt I ((twistRep p s R).tprod B) μ ≠ ⊥ ↔ wt I ρ μ ≠ ⊥ := fun μ => by
      simp only [Submodule.ne_bot_iff]
      constructor
      · rintro ⟨x, hx, hx0⟩
        refine ⟨(e₀.trans e).symm x, fun t ht => ?_, fun h => hx0 ((e₀.trans e).symm.injective (h.trans (map_zero _).symm))⟩
        refine (e₀.trans e).injective ?_
        rw [hE, map_smul, LinearEquiv.apply_symm_apply, hx t ht]
      · rintro ⟨x, hx, hx0⟩
        refine ⟨(e₀.trans e) x, fun t ht => ?_, fun h => hx0 ((e₀.trans e).injective (h.trans (map_zero _).symm))⟩
        rw [← hE, hx t ht, map_smul]
    exact ⟨(hwt _).1 h4.ne_bot, fun ν hν => h4.sub_mem ν ((hwt ν).2 hν)⟩
  exact ⟨s, mu, nu, m, n, R, B, h.unique h5, hR, ⟨hB1, hB2, hnu⟩, e₀.trans e, hE⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- The determinant of a one-dimensional rational representation is regular. -/
theorem IsRational.exists_det_eq {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ) (h1 : Module.finrank k V = 1) :
    ∃ F : A, ∀ g, LinearMap.det (ρ g) = g.ofConv F := by
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V, φ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 h)
  let f : Module.Dual k V := (φ v)⁻¹ • φ
  have hf : f v = 1 := inv_mul_cancel₀ hφ
  obtain ⟨F, hF⟩ := hρ f v
  exact ⟨F, fun g => by rw [← hF, eq_det_smul_of_finrank_eq_one h1 (ρ g) v, map_smul, hf, smul_eq_mul, mul_one]⟩
/-- The `p`-adic decomposition of the simple module with highest weight `lam`, when the labels of `lam` are less than `p ^ n`. -/
theorem HasFundamental.exists_piTensor_of_lt (hf : HasFundamental b) (n : ℕ) :
    ∀ (lam : CharLattice k I) (d : ℕ) (π : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k)), IsRational π → NoSub π → IsHighest b π lam →
      (∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam < p ^ n) →
      ∃ (mu : Fin n → CharLattice k I) (m : Fin n → ℕ) (σ : ∀ i, Representation k (WithConv (A →ₐ[k] k)) (Fin (m i) → k))
        (χ : WithConv (A →ₐ[k] k) →* k),
        (∀ i, IsRational (σ i) ∧ NoSub (σ i) ∧ IsHighest b (σ i) (mu i) ∧ Restricted b p (mu i)) ∧
        (∀ j ∈ b.support, (weylRootDatum I hred hT).coroot j.1 lam = ∑ i : Fin n, (p : ℤ) ^ (i : ℕ) * (weylRootDatum I hred hT).coroot j.1 (mu i)) ∧
        (∃ F : A, IsGroupLikeElem k F ∧ ∀ g, χ g = g.ofConv F) ∧ (IsSemisimpleGroup I hred hT → χ = 1) ∧
        ∃ e : (Fin d → k) ≃ₗ[k] ⨂[k] i : Fin n, FrobTwist k p (i : ℕ) (Fin (m i) → k),
          ∀ g x, e (π g x) = χ g • piRep (fun i : Fin n => twistRep p (i : ℕ) (σ i)) g (e x) := by
  induction n with
  | zero =>
    intro lam d π hπ hs h hlt
    have h0 : ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam = 0 := fun i hi => by
      have h1 := hlt i hi
      have h2 := h.dominant i hi
      rw [pow_zero] at h1
      omega
    have h1 := finrank_eq_one_of_labels hπ hs h h0
    let e : (Fin d → k) ≃ₗ[k] ⨂[k] i : Fin 0, FrobTwist k p (i : ℕ) (Fin ((fun _ : Fin 0 => 0) i) → k) :=
      (LinearEquiv.ofFinrankEq (Fin d → k) k (by rw [h1, Module.finrank_self])).trans (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
    refine ⟨fun i => i.elim0, fun _ => 0, fun i => i.elim0, LinearMap.det.comp π, fun i => i.elim0,
      fun j hj => by rw [h0 j hj]; simp, ?_, fun hss => ?_, e, fun g x => ?_⟩
    · obtain ⟨F, hF⟩ := hπ.exists_det_eq h1
      exact ⟨F, isGroupLikeElem_of_monoidHom (LinearMap.det.comp π) hF, hF⟩
    · refine MonoidHom.ext fun g => ?_
      have hz : lam = 0 := eq_zero_of_labels_of_isSemisimple hss h0
      have h2 : π g = LinearMap.id := LinearMap.ext fun x => rep_apply_eq_self_of_isHighest_zero hπ hs (hz ▸ h) g x
      change LinearMap.det (π g) = 1
      rw [h2, LinearMap.det_id]
    · have h2 : piRep (fun i : Fin 0 => twistRep p (i : ℕ) (i.elim0 : Representation k (WithConv (A →ₐ[k] k)) (Fin ((fun _ : Fin 0 => 0) i) → k))) g =
          LinearMap.id := by
        refine PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)
        rw [LinearMap.compMultilinearMap_apply, piRep_tprod]
        exact congrArg _ (funext fun i => i.elim0)
      rw [h2, LinearMap.id_apply, eq_det_smul_of_finrank_eq_one h1 (π g) x, map_smul]; rfl
  | succ n ih =>
    intro lam d π hπ hs h hlt
    have hp := (Fact.out : p.Prime)
    obtain ⟨lam₀, lam₁, m₀, m₁, ρ₀, ρ₁, he, ⟨a1, a2, a3, a4⟩, ⟨c1, c2, c3⟩, e, hee⟩ := hf.exists_equiv_tprod_twist_one p hπ hs h
    have hcl : ∀ j ∈ b.support, (weylRootDatum I hred hT).coroot j.1 lam =
        (weylRootDatum I hred hT).coroot j.1 lam₀ + p * (weylRootDatum I hred hT).coroot j.1 lam₁ := fun j _ => by
      rw [he, map_add, map_nsmul, nsmul_eq_mul]
    obtain ⟨mu, m, σ, χ, hσ, hsum, ⟨F, -, hF⟩, hss, e', he'⟩ := ih lam₁ m₁ ρ₁ c1 c2 c3 fun i hi => by
      have h1 := hlt i hi
      rw [hcl i hi, pow_succ'] at h1
      exact lt_of_mul_lt_mul_left (by linarith [(a4 i hi).1]) (by positivity : (0 : ℤ) ≤ p)
    let m' : Fin (n + 1) → ℕ := Fin.cons m₀ m
    let σ' : ∀ i : Fin (n + 1), Representation k (WithConv (A →ₐ[k] k)) (Fin (m' i) → k) :=
      Fin.cases (motive := fun i => Representation k (WithConv (A →ₐ[k] k)) (Fin (m' i) → k)) ρ₀ σ
    let mu' : Fin (n + 1) → CharLattice k I := Fin.cons lam₀ mu
    obtain ⟨H, hH⟩ := exists_horner p (fun i => Fin (m' i) → k) σ'
    let T := ⨂[k] i : Fin n, FrobTwist k p (i : ℕ) (Fin (m i) → k)
    let e₁ : FrobTwist k p 1 (Fin m₁ → k) ≃ₗ[k] FrobTwist k p 1 T :=
      { toFun := fun v => toTwist k p 1 (e' v)
        invFun := fun v => e'.symm v
        left_inv := fun v => e'.symm_apply_apply v
        right_inv := fun v => e'.apply_symm_apply v
        map_add' := fun x y => map_add e' x y
        map_smul' := fun c v => by
          obtain ⟨d, rfl⟩ := exists_pow_eq_frob p 1 c
          exact (congrArg (fun z : Fin m₁ → k => toTwist k p 1 (e' z)) (toTwist_smul p 1 d (show Fin m₁ → k from v)).symm).trans
            ((congrArg (toTwist k p 1) (map_smul e' d (show Fin m₁ → k from v))).trans (toTwist_smul p 1 d _)) }
    let E := e.trans ((TensorProduct.congr (LinearEquiv.refl k (Fin m₀ → k)) e₁).trans H)
    have hFp : ∀ g, ((frobenius k p).toMonoidHom.comp χ) g = g.ofConv (F ^ p) := fun g => by
      rw [map_pow, ← hF]; rfl
    refine ⟨mu', m', σ', (frobenius k p).toMonoidHom.comp χ, ?_, fun j hj => ?_,
      ⟨F ^ p, isGroupLikeElem_of_monoidHom ((frobenius k p).toMonoidHom.comp χ) hFp, hFp⟩, fun h => by rw [hss h, MonoidHom.comp_one], E, fun g x => ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨a1, a2, a3, a4⟩
      · exact hσ j
    · rw [hcl j hj, Fin.sum_univ_succ, hsum j hj, Finset.mul_sum]
      congr 1
      · simp [mu']
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, pow_succ', mul_assoc]
        rfl
    · let Φ : (Fin m₀ → k) ⊗[k] FrobTwist k p 1 (Fin m₁ → k) →ₗ[k] ⨂[k] i : Fin (n + 1), FrobTwist k p (i : ℕ) (Fin (m' i) → k) :=
        H.toLinearMap ∘ₗ (TensorProduct.congr (LinearEquiv.refl k (Fin m₀ → k)) e₁).toLinearMap
      have key : ∀ y, Φ (ρ₀.tprod (twistRep p 1 ρ₁) g y) = χ g ^ p • piRep (fun i : Fin (n + 1) => twistRep p (i : ℕ) (σ' i)) g (Φ y) := by
        intro y
        induction y with
        | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
        | tmul a v =>
          have h1 : e₁ (twistRep p 1 ρ₁ g v) = χ g ^ p • twistRep p 1 (piRep fun i : Fin n => twistRep p (i : ℕ) (σ i)) g (e₁ v) := by
            change toTwist k p 1 (e' (ρ₁ g (show Fin m₁ → k from v))) =
              χ g ^ p • toTwist k p 1 (piRep (fun i : Fin n => twistRep p (i : ℕ) (σ i)) g (e' (show Fin m₁ → k from v)))
            rw [he', toTwist_smul, pow_one]
          have h2 : TensorProduct.congr (LinearEquiv.refl k (Fin m₀ → k)) e₁ (ρ₀.tprod (twistRep p 1 ρ₁) g (a ⊗ₜ v)) =
              χ g ^ p • ρ₀.tprod (twistRep p 1 (piRep fun i : Fin n => twistRep p (i : ℕ) (σ i))) g (a ⊗ₜ e₁ v) := by
            rw [Representation.tprod_apply, Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.congr_tmul, h1,
              LinearEquiv.refl_apply, tmul_smul]
          refine (congrArg H h2).trans ((H.map_smul _ _).trans ?_)
          exact congrArg _ (hH g _)
      change Φ (e (π g x)) = χ g ^ p • piRep (fun i : Fin (n + 1) => twistRep p (i : ℕ) (σ' i)) g (Φ (e x))
      rw [hee]
      exact key _

/-- **The `p`-adic form of Steinberg's tensor product theorem.** If the fundamental weights exist, a simple module is the tensor product of a
character `χ` of the algebraic group `G` (given by a group-like element of `A`) and the twists `L(mu_i)^[i]`, `i < n`, with all `mu_i` restricted. The labels of the highest weight are `∑ p ^ i • labels (mu_i)`.
If `G` is semisimple then `χ = 1`. -/
theorem HasFundamental.exists_equiv_piTensor (hf : HasFundamental b) (hρ : IsRational ρ) (hs : NoSub ρ) {lam : CharLattice k I}
    (h : IsHighest b ρ lam) :
    ∃ (n : ℕ) (mu : Fin n → CharLattice k I) (m : Fin n → ℕ) (σ : ∀ i, Representation k (WithConv (A →ₐ[k] k)) (Fin (m i) → k))
      (χ : WithConv (A →ₐ[k] k) →* k),
      (∀ i, IsRational (σ i) ∧ NoSub (σ i) ∧ IsHighest b (σ i) (mu i) ∧ Restricted b p (mu i)) ∧
      (∀ j ∈ b.support, (weylRootDatum I hred hT).coroot j.1 lam = ∑ i : Fin n, (p : ℤ) ^ (i : ℕ) * (weylRootDatum I hred hT).coroot j.1 (mu i)) ∧
      (∃ F : A, IsGroupLikeElem k F ∧ ∀ g, χ g = g.ofConv F) ∧ (IsSemisimpleGroup I hred hT → χ = 1) ∧
      ∃ e : V ≃ₗ[k] ⨂[k] i : Fin n, FrobTwist k p (i : ℕ) (Fin (m i) → k),
        ∀ g x, e (ρ g x) = χ g • piRep (fun i : Fin n => twistRep p (i : ℕ) (σ i)) g (e x) := by
  have := finite_rootSet_subtype I hT
  obtain ⟨d, π, h1, h2, h3⟩ := hasSimple_iff_dominant.2 h.dominant
  obtain ⟨e₀, he₀⟩ := exists_equiv_of_isHighest hρ h1 hs h2 h h3
  obtain ⟨n, hn⟩ : ∃ N : ℕ, ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 lam < p ^ N := by
    refine ⟨b.support.sup fun i => ((weylRootDatum I hred hT).coroot i.1 lam).toNat, fun i hi => ?_⟩
    refine lt_of_le_of_lt (Int.self_le_toNat _) ?_
    exact_mod_cast lt_of_le_of_lt (Finset.le_sup (f := fun i : rootSet I hT.isTorus => ((weylRootDatum I hred hT).coroot i.1 lam).toNat) hi)
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  obtain ⟨mu, m, σ, χ, hσ, hsum, hχ, hss, e, he⟩ := hf.exists_piTensor_of_lt p n lam d π h1 h2 h3 hn
  exact ⟨n, mu, m, σ, χ, hσ, hsum, hχ, hss, e₀.trans e, fun g x => by rw [LinearEquiv.trans_apply, he₀, he, LinearEquiv.trans_apply]⟩

end GroupScheme
end AlgebraicGeometry
