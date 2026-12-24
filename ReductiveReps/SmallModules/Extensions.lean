/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Clifford
import ReductiveReps.ComodulePoints
import ReductiveReps.Isotypic
import ReductiveReps.HighestWeight.DominantCoroot
import ReductiveReps.HighestWeight.RestrictedReduction
import ReductiveReps.Weights.Linearise
import ReductiveReps.Weights.Symplectic
import ReductiveReps.SmallModules.Preliminaries

/-!
# Extensions of simple modules

Let `G = Spec A` be connected reductive over an algebraically closed field `k`. All modules are rational and of finite dimension. The file collects general facts on extensions of
simple modules.

* `Representation.exists_equiv_of_ker`: a simple module which is killed by the kernel of a surjection `k[G] → End L` is isomorphic to `L`.
* `isSemisimple_of_ker_sq`: if `J` is the kernel of `k[G] → End L` and `J² V = 0`, then `V` is semisimple.
* `isSemisimple_of_self_extension`, `IsExt.splits_of_isHighest_eq`: a simple module has no nonsplit extension by itself.
* `IsExt.exists_simple_kernel`: a nonsplit extension of `Q` by `N` has a subquotient which is a nonsplit extension of `Q` by a composition factor of `N`.
* `IsExt.exists_pullback`: an extension of `L ⊗ R` by `N` gives an extension of `L` by a submodule of `Hom(R, N)`, and splits if this extension splits.
* `eq_of_infAct_eq_zero`, `IsExt.exists_wt_of_not_splits`: restricted parts of the highest weights, and a condition on the weights of a nonsplit extension, in
  characteristic `p`.
* `Restricted.eq_of_add_eq`: the decomposition `lam = lam₀ + p k'` with `lam₀` restricted is unique.
* `exists_longest`, `IsHighest.dual`: the longest element of the Weyl group and the highest weight of the dual module.

Compare J. C. Jantzen, *Representations of algebraic groups*, II.2 and II.10, and G. J. McNinch, *Dimensional criteria for semisimplicity of representations*, Proc. London
Math. Soc. (3) 76 (1998), 95-149, Lemmas 2.3.1 and 2.3.3.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic LatticeIntervals

namespace Representation
section Algebra

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- An equivariant map commutes with the group algebra. -/
theorem map_asAlgebraHom (φ : V →ₗ[k] W) (h : ∀ g v, φ (ρ g v) = σ g (φ v)) (a : MonoidAlgebra k G) (v : V) :
    φ (ρ.asAlgebraHom a v) = σ.asAlgebraHom a (φ v) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [asAlgebraHom_of, asAlgebraHom_of, h]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

variable {R L L' Q : Type*} [Ring R] [Algebra k R] [AddCommGroup L] [Module k L] [AddCommGroup L'] [Module k L'] [AddCommGroup Q] [Module k Q]

/-- A simple module which is killed by the kernel of a surjection `R → End L` is isomorphic to `L`. -/
theorem exists_equiv_of_ker [FiniteDimensional k L] [Nontrivial L] [Nontrivial Q] (act : R →ₐ[k] Module.End k L) (h : Function.Surjective act)
    (σ : R →ₐ[k] Module.End k Q) (hs : ∀ N : Submodule k Q, (∀ r, ∀ v ∈ N, σ r v ∈ N) → N = ⊥ ∨ N = ⊤) (hk : ∀ a, act a = 0 → σ a = 0) :
    ∃ e : L ≃ₗ[k] Q, ∀ r l, e (act r l) = σ r (e l) := by
  have hk' : ∀ a b, act a = act b → σ a = σ b := fun a b hab => by
    rw [← sub_eq_zero, ← map_sub]; exact hk _ (by rw [map_sub, hab, sub_self])
  obtain ⟨l0, hl0⟩ := exists_ne (0 : L)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hl0
  choose s hs' using fun l : L => h (φ.smulRight l)
  let b := Module.finBasis k L
  choose t ht using fun i => h ((b.coord i).smulRight l0)
  obtain ⟨q, hq⟩ := exists_ne (0 : Q)
  have h1 : σ (∑ i, s (b i) * t i) = 1 := by
    rw [← map_one σ]
    refine hk' _ _ (LinearMap.ext fun w => ?_)
    rw [map_sum, LinearMap.sum_apply, map_one]
    conv_rhs => rw [one_apply_eq_self, ← b.sum_repr w]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hs', ht, hφ]
  obtain ⟨i, hi⟩ : ∃ i, σ (s (b i)) (σ (t i) q) ≠ 0 := by
    by_contra! h0
    refine hq ?_
    have h2 := LinearMap.congr_fun h1 q
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_zero fun i _ => ?_] at h2
    · exact h2.symm
    · rw [map_mul]; exact h0 i
  obtain ⟨q', hq'⟩ : ∃ q', q' = σ (t i) q := ⟨_, rfl⟩
  rw [← hq'] at hi
  let e : L →ₗ[k] Q :=
    { toFun := fun l => σ (s l) q'
      map_add' := fun l l' => by
        rw [← LinearMap.add_apply, ← map_add]
        exact LinearMap.congr_fun (hk' _ _ (by rw [map_add, hs', hs', hs']; ext; simp)) q'
      map_smul' := fun c l => by
        rw [RingHom.id_apply, ← LinearMap.smul_apply, ← map_smul]
        exact LinearMap.congr_fun (hk' _ _ (by rw [map_smul, hs', hs']; ext x; simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]; exact smul_comm _ _ _)) q' }
  have he : ∀ r l, e (act r l) = σ r (e l) := fun r l => by
    change σ (s _) q' = σ r (σ (s l) q')
    rw [← mul_apply_eq_comp, ← map_mul]
    exact LinearMap.congr_fun (hk' (s (act r l)) (r * s l) (by rw [map_mul, hs' l, hs']; ext; simp)) q'
  have hinj : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).2 fun l hl => ?_
    by_contra hl0
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hl0
    obtain ⟨r, hr⟩ := h (ψ.smulRight (b i))
    have h2 := he r l
    rw [hr, hl, map_zero, LinearMap.smulRight_apply, hψ, one_smul] at h2
    exact hi h2
  have hsurj : LinearMap.range e = ⊤ := by
    refine (hs _ ?_).resolve_left fun h0 => hi ?_
    · rintro r _ ⟨l, rfl⟩
      exact ⟨act r l, he r l⟩
    · exact (Submodule.mem_bot k).1 (h0 ▸ ⟨b i, rfl⟩)
  exact ⟨LinearEquiv.ofBijective e ⟨hinj, LinearMap.range_eq_top.1 hsurj⟩, he⟩

end Algebra

section Isotypic

variable {k G V : Type*} [Field k] [IsAlgClosed k] [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
  {ρ : Representation k G V}

/-- If `V` is simple for `G` together with operators which commute with `G`, then `V = U ⊗ W`, where the group algebra acts on `W` and maps onto `End W`. -/
theorem exists_tensor_of_simple (T : Set (Module.End k V)) (hT : ∀ f ∈ T, ∀ g v, f (ρ g v) = ρ g (f v))
    (hs : ∀ N : Submodule k V, (∀ g, ∀ v ∈ N, ρ g v ∈ N) → (∀ f ∈ T, ∀ v ∈ N, f v ∈ N) → N = ⊥ ∨ N = ⊤) :
    ∃ (m d : ℕ) (_ : 0 < m) (_ : 0 < d) (e : ((Fin m → k) ⊗[k] (Fin d → k)) ≃ₗ[k] V) (act : MonoidAlgebra k G →ₐ[k] Module.End k (Fin d → k)),
      Function.Surjective act ∧ ∀ r t, ρ.asAlgebraHom r (e t) = e (LinearMap.lTensor _ (act r) t) := by
  let _ : Module (MonoidAlgebra k G) V := Module.compHom V ρ.asAlgebraHom.toRingHom
  have hsm : ∀ (r : MonoidAlgebra k G) (v : V), r • v = ρ.asAlgebraHom r v := fun _ _ => rfl
  have : IsScalarTower k (MonoidAlgebra k G) V := ⟨fun c r v => by rw [hsm, map_smul, hsm]; rfl⟩
  have : IsArtinian (MonoidAlgebra k G) V := isArtinian_of_tower k inferInstance
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule (MonoidAlgebra k G) V)
  rw [← isSimpleModule_iff_isAtom] at hS
  have htop : isotypicComponent (MonoidAlgebra k G) V S = ⊤ := by
    rcases hs ((isotypicComponent (MonoidAlgebra k G) V S).restrictScalars k) (fun g v hv => by
      have := (isotypicComponent (MonoidAlgebra k G) V S).smul_mem (MonoidAlgebra.of k G g) hv
      rwa [hsm, asAlgebraHom_of] at this) (fun f hf v hv => by
        let f' : Module.End (MonoidAlgebra k G) V := { f with map_smul' := fun r v => map_asAlgebraHom f (hT f hf) r v }
        exact Submodule.IsFullyInvariant.isotypicComponent (MonoidAlgebra k G) V S f' hv) with h0 | h0
    · have h1 : isotypicComponent (MonoidAlgebra k G) V S = ⊥ := SetLike.ext fun v => SetLike.ext_iff.1 h0 v
      exact absurd h1 (bot_lt_isotypicComponent S).ne'
    · exact SetLike.ext fun v => SetLike.ext_iff.1 h0 v
  have h1 : IsSemisimpleModule (MonoidAlgebra k G) (isotypicComponent (MonoidAlgebra k G) V S) := inferInstance
  have h2 : IsIsotypic (MonoidAlgebra k G) (isotypicComponent (MonoidAlgebra k G) V S) := .isotypicComponent _ _ _
  rw [htop] at h1 h2
  have : IsSemisimpleModule (MonoidAlgebra k G) V := (Submodule.topEquiv (R := MonoidAlgebra k G) (M := V)).isSemisimpleModule_iff.1 h1
  exact ReductiveReps.exists_tensor_equiv_of_isIsotypic (Submodule.topEquiv.isIsotypic_iff.1 h2)

end Isotypic
end Representation

namespace AlgebraicGeometry
namespace GroupScheme

open Representation

section KerSq

variable {k G V L : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup L] [Module k L] [FiniteDimensional k L] [Nontrivial L]
  {ρ : Representation k G V} {act : MonoidAlgebra k G →ₐ[k] Module.End k L}

/-- A simple module which is killed by the square of the kernel of `k[G] → End L` is isomorphic to `L`. -/
theorem exists_equiv_of_ker_sq [Nontrivial V] (h : Function.Surjective act) (hs : NoSub ρ)
    (h2 : ∀ a b, act a = 0 → act b = 0 → ∀ v, ρ.asAlgebraHom a (ρ.asAlgebraHom b v) = 0) :
    ∃ e : L ≃ₗ[k] V, ∀ r l, e (act r l) = ρ.asAlgebraHom r (e l) := by
  refine exists_equiv_of_ker act h ρ.asAlgebraHom (fun N hN => hs N fun g v hv => by rw [← asAlgebraHom_of]; exact hN _ v hv) ?_
  let N : Submodule k V := ⨅ b : {b // act b = 0}, LinearMap.ker (ρ.asAlgebraHom b.1)
  have hmem : ∀ v, v ∈ N ↔ ∀ b, act b = 0 → ρ.asAlgebraHom b v = 0 := fun v => by simp [N]
  have hN : N = ⊤ := by
    refine (hs N fun g v hv => (hmem _).2 fun b hb => ?_).resolve_left fun h0 => ?_
    · rw [← asAlgebraHom_of, ← mul_apply_eq_comp, ← map_mul]
      exact (hmem v).1 hv _ (by rw [map_mul, hb, zero_mul])
    · have h3 : ∀ v, v ∈ N := fun v => (hmem v).2 fun b hb => by
        have h4 : ρ.asAlgebraHom b v ∈ N := (hmem _).2 fun a ha => h2 a b ha hb v
        rwa [h0, Submodule.mem_bot] at h4
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have := h3 v
      rw [h0, Submodule.mem_bot] at this
      exact hv this
  exact fun a ha => LinearMap.ext fun v => (hmem v).1 (hN ▸ Submodule.mem_top) a ha

omit [FiniteDimensional k L] [Nontrivial L] in
/-- The condition of `exists_equiv_of_ker_sq` passes to subquotients. -/
theorem subquot_ker_sq (h2 : ∀ a b, act a = 0 → act b = 0 → ∀ v, ρ.asAlgebraHom a (ρ.asAlgebraHom b v) = 0) (X Y : Subrepresentation ρ) :
    ∀ a b, act a = 0 → act b = 0 → ∀ v, (subquotRep X Y).asAlgebraHom a ((subquotRep X Y).asAlgebraHom b v) = 0 := fun a b ha hb v => by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  have h3 := fun (a : MonoidAlgebra k G) v => map_asAlgebraHom (ρ := subRepOf Y) (σ := subquotRep X Y) (Submodule.mkQ _) (fun _ _ => rfl) a v
  have h4 := fun (a : MonoidAlgebra k G) v => map_asAlgebraHom (ρ := subRepOf Y) (σ := ρ) Y.toSubmodule.subtype (fun _ _ => rfl) a v
  rw [← h3, ← h3, show (subRepOf Y).asAlgebraHom a ((subRepOf Y).asAlgebraHom b v) = 0 from Subtype.ext ?_, map_zero]
  have h5 := h4 a ((subRepOf Y).asAlgebraHom b v)
  rw [h4 b v, h2 a b ha hb] at h5
  exact h5

end KerSq

section Reductive

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {V : Type*} [AddCommGroup V] [Module k V]

omit [IsAlgClosed k] in
/-- Isomorphic modules have the same weight multiplicities. -/
theorem finrank_wt_eq_of_equiv {I : Ideal A} [I.IsHopfIdeal k] {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
    {σ : Representation k (WithConv (A →ₐ[k] k)) W} (e : V ≃ₗ[k] W) (he : ∀ g v, e (ρ g v) = σ g (e v)) (μ : CharLattice k I) :
    Module.finrank k (wt I ρ μ) = Module.finrank k (wt I σ μ) := by
  have h : (wt I ρ μ).map e.toLinearMap = wt I σ μ := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩ t ht
      change σ t (e v) = _ • e v
      rw [← he, hv t ht, map_smul]
    · intro hw
      refine ⟨e.symm w, fun t ht => e.injective ?_, e.apply_symm_apply w⟩
      rw [he, map_smul, e.apply_symm_apply, hw t ht]
  rw [← h]; exact (LinearEquiv.finrank_eq (e.submoduleMap _))

variable [Algebra.FiniteType k A] [IsDomain A] (hred : IsReductive k (Spec[k] A))
  [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

include hred in
/-- **Modules with a single composition factor.** If `V` is killed by the square of the kernel of a surjection `k[G] → End L`, then `V` is semisimple. -/
theorem isSemisimple_of_ker_sq (hρ : IsRational ρ) {L : Type*} [AddCommGroup L] [Module k L] [FiniteDimensional k L] [Nontrivial L]
    {act : MonoidAlgebra k (WithConv (A →ₐ[k] k)) →ₐ[k] Module.End k L} (h : Function.Surjective act)
    (h2 : ∀ a b, act a = 0 → act b = 0 → ∀ v, ρ.asAlgebraHom a (ρ.asAlgebraHom b v) = 0) : ρ.IsSemisimpleRepresentation := by
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  refine isSemisimple_of_compl ?_
  by_contra hc
  obtain ⟨X, Y, Z, -, hXY, hYZ, -, hXZ⟩ := exists_covBy_covBy bot_le hc
  have key : ∀ {X Y : Subrepresentation ρ}, X ⋖ Y → ∃ e : L ≃ₗ[k] Subquot X Y, ∀ r l, e (act r l) = (subquotRep X Y).asAlgebraHom r (e l) := fun {X Y} hXY => by
    have : Nontrivial (Subquot X Y) := by
      obtain ⟨v, hv, hv'⟩ := Set.exists_of_ssubset (show (X.toSubmodule : Set V) ⊂ Y.toSubmodule from hXY.lt)
      exact ⟨⟨Submodule.Quotient.mk ⟨v, hv⟩, 0, fun h0 => hv' (mk_subquot_eq_zero.1 h0)⟩⟩
    exact exists_equiv_of_ker_sq h (simple_subquot hXY) (subquot_ker_sq h2 X Y)
  obtain ⟨e, he⟩ := key hXY
  obtain ⟨e', he'⟩ := key hYZ
  refine hXZ (compl_of_mult hred hT hρ hXY hYZ fun μ => ?_)
  have h3 := finrank_wt_eq_of_equiv (I := I) (ρ := subquotRep X Y) (σ := subquotRep Y Z) (e.symm.trans e') (fun g v => by
    obtain ⟨l, rfl⟩ := e.surjective v
    rw [← asAlgebraHom_of, ← he, ← asAlgebraHom_of]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, he']) μ
  have h4 := finrank_wt_subquot hT hρ hXY.le μ
  have h5 := finrank_wt_subquot hT hρ hYZ.le μ
  omega

include hred in
/-- **Simple modules for a connected reductive group have no nonsplit extensions by themselves.** Here `S` is a simple submodule of `V`, and `φ` induces an
isomorphism of `V / S` with `S`. -/
theorem isSemisimple_of_self_extension (hρ : IsRational ρ) (S : Subrepresentation ρ) (hS : NoSub (subRepOf S)) (φ : V →ₗ[k] S.toSubmodule)
    (hφ : LinearMap.ker φ = S.toSubmodule) (hc : ∀ g v, φ (ρ g v) = subRepOf S g (φ v)) : ρ.IsSemisimpleRepresentation := by
  rcases subsingleton_or_nontrivial S.toSubmodule with h0 | h0
  · refine ⟨fun N => ⟨⊥, ?_⟩⟩
    have h1 : ∀ v : V, v = 0 := fun v => by
      have h2 : v ∈ S.toSubmodule := by rw [← hφ, LinearMap.mem_ker]; exact Subsingleton.elim _ _
      exact congrArg Subtype.val (Subsingleton.elim (⟨v, h2⟩ : S.toSubmodule) 0)
    have h3 : N = ⊥ := Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).2 fun v _ => h1 v)
    have h4 : (⊥ : Subrepresentation ρ) = ⊤ := Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).2 fun v _ => h1 v).symm
    rw [h3]; exact ⟨disjoint_bot_left, codisjoint_iff.2 (by rw [sup_idem, h4])⟩
  · obtain ⟨m, d, hm, hd, e, act, hact, he⟩ := exists_tensor_of_simple (ρ := subRepOf S) ∅ (by simp) fun N hN _ => hS N hN
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have h1 : ∀ a, act a = 0 → ∀ s, (subRepOf S).asAlgebraHom a s = 0 := fun a ha s => by
      obtain ⟨t, rfl⟩ := e.surjective s
      rw [he, ha, LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]
    refine isSemisimple_of_ker_sq hred hρ hact fun a b ha hb v => ?_
    have h2 : ρ.asAlgebraHom b v ∈ S.toSubmodule := by
      rw [← hφ, LinearMap.mem_ker, map_asAlgebraHom (σ := subRepOf S) φ hc, h1 b hb]
    have h3 := map_asAlgebraHom (ρ := subRepOf S) (σ := ρ) S.toSubmodule.subtype (fun _ _ => rfl) a ⟨_, h2⟩
    rw [h1 a ha, map_zero] at h3
    exact h3.symm

end Reductive
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {σ : Representation k (WithConv (A →ₐ[k] k)) W}
  {b : (reductiveRootDatum I hred hT).Base}

/-! ### Transport -/

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem wt_ne_bot_of_equiv (e : V ≃ₗ[k] W) (he : ∀ g v, e (ρ g v) = σ g (e v)) {ν : CharLattice k I} (h : wt I ρ ν ≠ ⊥) : wt I σ ν ≠ ⊥ := by
  rw [Ne, ← Submodule.finrank_eq_zero (R := k)] at h ⊢
  rwa [← finrank_wt_eq_of_equiv e he]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k V] [FiniteDimensional k W] in
theorem equivariant_symm (e : V ≃ₗ[k] W) (he : ∀ g v, e (ρ g v) = σ g (e v)) (g : WithConv (A →ₐ[k] k)) (w : W) : e.symm (σ g w) = ρ g (e.symm w) := by
  rw [LinearEquiv.symm_apply_eq, he, e.apply_symm_apply]

theorem IsHighest.of_equiv (e : V ≃ₗ[k] W) (he : ∀ g v, e (ρ g v) = σ g (e v)) {lam : CharLattice k I} (h : IsHighest b ρ lam) : IsHighest b σ lam :=
  ⟨wt_ne_bot_of_equiv e he h.ne_bot, fun ν hν => h.sub_mem ν (wt_ne_bot_of_equiv e.symm (equivariant_symm e he) hν)⟩

theorem nonempty_rootSet_of_card (h2 : 2 ≤ b.support.card) : Nonempty (rootSet I hT.isTorus) := by
  obtain ⟨i, -⟩ := Finset.card_pos.1 (by omega : 0 < b.support.card)
  exact ⟨i⟩

/-! ### Duals of tensor products, equal highest weights -/

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem exists_dual_tprod_equiv (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (σ : Representation k (WithConv (A →ₐ[k] k)) W) :
    ∃ e : Module.Dual k V ⊗[k] Module.Dual k W ≃ₗ[k] Module.Dual k (V ⊗[k] W), (∀ g t, e (ρ.dual.tprod σ.dual g t) = (ρ.tprod σ).dual g (e t)) ∧
      ∀ g w, e.symm ((ρ.tprod σ).dual g w) = ρ.dual.tprod σ.dual g (e.symm w) := by
  have key : ∀ g t, TensorProduct.dualDistribEquiv k V W (ρ.dual.tprod σ.dual g t) = (ρ.tprod σ).dual g (TensorProduct.dualDistribEquiv k V W t) := fun g t => ?_
  · exact ⟨_, key, fun g w => by rw [LinearEquiv.symm_apply_eq, key, LinearEquiv.apply_symm_apply]⟩
  induction t with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul f f' => exact TensorProduct.ext' fun v w => rfl

omit [IsDomain (A ⧸ I)] in
theorem InfTriv.dual (hρ : IsRational ρ) (h : InfTriv hred hT ρ) : InfTriv hred hT ρ.dual := fun g => LinearMap.ext fun f => LinearMap.ext fun v => by
  rw [rootOp_dual hred hT hρ, h g]; simp

section Ext

variable {N E Q : Type*} [AddCommGroup N] [Module k N] [FiniteDimensional k N] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
  {τ : Representation k (WithConv (A →ₐ[k] k)) N} {ε : Representation k (WithConv (A →ₐ[k] k)) E} {κ : Representation k (WithConv (A →ₐ[k] k)) Q}
  {i : N →ₗ[k] E} {π : E →ₗ[k] Q}

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem compl_of_isCompl_of_covBy {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E] {ε : Representation k (WithConv (A →ₐ[k] k)) E}
    {X Y Z C : Subrepresentation ε} (h1 : X ⋖ Y) (h2 : Y ⋖ Z) (h3 : Y ⊓ C = X) (h4 : Y ⊔ C = Z) : LatticeIntervals.Compl X Z := by
  have h5 : X ⋖ C := by
    rw [← h3]
    exact inf_covBy_of_covBy_sup_left (h4.symm ▸ h2)
  rw [← h4]
  exact (LatticeIntervals.compl_of_covBy h1).sup h1.le h5.le (LatticeIntervals.compl_of_covBy h5)

include hred in
/-- An extension of simple modules with the same highest weight splits. -/
theorem IsExt.splits_of_isHighest_eq [Nontrivial N] [Nontrivial Q] (h : IsExt τ ε κ i π) (hε : IsRational ε) (hN : NoSub τ) (hQ : NoSub κ)
    {lam : CharLattice k I} (h1 : IsHighest b τ lam) (h2 : IsHighest b κ lam) : Splits ε κ π := by
  have hκ : IsRational κ := hε.of_surjective π h.surj h.comm_π
  have hτ : IsRational τ := hε.of_injective i h.inj h.comm_i
  obtain ⟨e, he⟩ := exists_equiv_of_isHighest hκ hτ hQ hN h2 h1
  let j : N ≃ₗ[k] h.sub.toSubmodule := LinearEquiv.ofInjective i h.inj
  have hj : ∀ g v, j (τ g v) = subRepOf h.sub g (j v) := fun g v => Subtype.ext (h.comm_i g v)
  have hss := isSemisimple_of_self_extension hred hε h.sub (noSub_of_equiv hN j hj) (j.toLinearMap ∘ₗ e.toLinearMap ∘ₗ π) (by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, h.ker]; rfl)
    fun g v => by change j (e (π _)) = subRepOf h.sub g (j (e (π v))); rw [h.comm_π, he, hj]
  obtain ⟨C, hC⟩ := hss.exists_isCompl h.sub
  exact h.splits_of_isCompl hC

/-! ### Coordinates -/

/-- Coordinates on an extension of two simple modules. -/
theorem IsExt.exists_fin (h : IsExt τ ε κ i π) (hε : IsRational ε) (hN : NoSub τ) (hQ : NoSub κ) {lam mu : CharLattice k I} (h1 : IsHighest b τ mu)
    (h2 : IsHighest b κ lam) (hs : ¬ Splits ε κ π) :
    ∃ (ε' : Representation k (WithConv (A →ₐ[k] k)) (Fin (Module.finrank k E) → k)) (S : Subrepresentation ε'), IsRational ε' ∧
      NoSub (subRepOf S) ∧ NoSub (ε'.quotient S.toSubmodule fun g => S.apply_mem_toSubmodule g) ∧ IsHighest b (subRepOf S) mu ∧
      IsHighest b (ε'.quotient S.toSubmodule fun g => S.apply_mem_toSubmodule g) lam ∧ ¬ ∃ C, IsCompl S C := by
  let e : E ≃ₗ[k] (Fin (Module.finrank k E) → k) := (Module.finBasis k E).equivFun
  let ε' : Representation k (WithConv (A →ₐ[k] k)) (Fin (Module.finrank k E) → k) := (e.conjAlgEquiv k).toMulEquiv.toMonoidHom.comp ε
  have he : ∀ g v, e (ε g v) = ε' g (e v) := fun g v => by
    change _ = e (ε g (e.symm (e v))); rw [e.symm_apply_apply]
  have h' : IsExt τ ε' κ (e.toLinearMap ∘ₗ i) (π ∘ₗ e.symm.toLinearMap) :=
    { inj := e.injective.comp h.inj
      surj := h.surj.comp e.symm.surjective
      ker := by
        ext v
        rw [LinearMap.mem_ker, LinearMap.range_comp, Submodule.mem_map_equiv, ← h.ker]; rfl
      comm_i := fun g v => by change e (i _) = _; rw [h.comm_i, he]; rfl
      comm_π := fun g v => by change π (e.symm _) = κ g (π (e.symm v)); rw [equivariant_symm e he, h.comm_π] }
  let j : N ≃ₗ[k] h'.sub.toSubmodule := LinearEquiv.ofInjective _ h'.inj
  have hj : ∀ g v, j (τ g v) = subRepOf h'.sub g (j v) := fun g v => Subtype.ext (h'.comm_i g v)
  let q : Q ≃ₗ[k] _ ⧸ h'.sub.toSubmodule := ((Submodule.quotEquivOfEq _ _ (by rw [h'.ker]; rfl)).trans (LinearMap.quotKerEquivOfSurjective _ h'.surj)).symm
  have hq' : ∀ v, q ((π ∘ₗ e.symm.toLinearMap) v) = Submodule.Quotient.mk v := fun v => by
    rw [LinearEquiv.symm_apply_eq]; rfl
  have hq : ∀ g v, q (κ g v) = ε'.quotient h'.sub.toSubmodule (fun g => h'.sub.apply_mem_toSubmodule g) g (q v) := fun g v => by
    obtain ⟨w, rfl⟩ := h'.surj v
    rw [← h'.comm_π, hq', hq']; rfl
  refine ⟨ε', h'.sub, hε.of_surjective e.toLinearMap e.surjective he, noSub_of_equiv hN j hj, noSub_of_equiv hQ q hq, h1.of_equiv j hj,
    h2.of_equiv q hq, fun ⟨C, hC⟩ => hs ?_⟩
  obtain ⟨s, hs1, hs2⟩ := h'.splits_of_isCompl hC
  exact ⟨e.symm.toLinearMap ∘ₗ s, fun g v => by change e.symm (s _) = ε g (e.symm (s v)); rw [hs1, equivariant_symm e he], hs2⟩

end Ext

/-! ### Reduction to a simple submodule -/

section Kernel

variable {N E Q : Type*} [AddCommGroup N] [Module k N] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup Q] [Module k Q]
  {τ : Representation k (WithConv (A →ₐ[k] k)) N} {ε : Representation k (WithConv (A →ₐ[k] k)) E} {κ : Representation k (WithConv (A →ₐ[k] k)) Q}
  {i : N →ₗ[k] E} {π : E →ₗ[k] Q}

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- **A nonsplit extension has a nonsplit subquotient with simple submodule.** Let `E` be a nonsplit extension of `Q` by `N`. There are submodules `X ⊂ Y ⊆ N` and
`C ⊇ Y` such that `Y / X` is simple and `C / X` is a nonsplit extension of `Q` by `Y / X`. -/
theorem IsExt.exists_simple_kernel (h : IsExt τ ε κ i π) (hs : ¬ Splits ε κ π) :
    ∃ (X Y C : Subrepresentation ε) (i' : Subquot X Y →ₗ[k] Subquot X C) (π' : Subquot X C →ₗ[k] Q), X ⋖ Y ∧ (∀ v ∈ Y.toSubmodule, π v = 0) ∧
      IsExt (subquotRep X Y) (subquotRep X C) κ i' π' ∧ ¬ Splits (subquotRep X C) κ π' := by
  let P : Subrepresentation ε → Prop := fun X => X ≤ h.sub ∧ ¬ ∃ D, h.sub ⊓ D = X ∧ h.sub ⊔ D = ⊤
  have h0 : P ⊥ := ⟨bot_le, fun ⟨D, h1, h2⟩ => hs (h.splits_of_isCompl ⟨disjoint_iff.2 h1, codisjoint_iff.2 h2⟩)⟩
  obtain ⟨X, -, ⟨hX1, hX2⟩, hmax⟩ := LatticeIntervals.exists_maximal_mem h0
  have hlt : X < h.sub := lt_of_le_of_ne hX1 fun h1 => hX2 ⟨⊤, by rw [inf_top_eq, h1], sup_top_eq _⟩
  obtain ⟨Y, hXY, hYS⟩ := LatticeIntervals.exists_covBy hlt
  obtain ⟨C, hC1, hC2⟩ : ∃ C, h.sub ⊓ C = Y ∧ h.sub ⊔ C = ⊤ := by
    by_contra h1
    exact hXY.lt.ne' (hmax Y hXY.le ⟨hYS, h1⟩)
  have hYC : Y ≤ C := hC1 ▸ inf_le_right
  have hXC : X ≤ C := hXY.le.trans hYC
  let i' : Subquot X Y →ₗ[k] Subquot X C := Submodule.mapQ _ _ (Submodule.inclusion hYC) fun v hv => hv
  let π' : Subquot X C →ₗ[k] Q := Submodule.liftQ _ (π ∘ₗ C.toSubmodule.subtype) fun v hv => h.mem_sub.1 (hX1 hv)
  have hπ' : ∀ v : C.toSubmodule, π' (Submodule.Quotient.mk v) = π v := fun v => rfl
  have hext : IsExt (subquotRep X Y) (subquotRep X C) κ i' π' :=
    { inj := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        have hv' : (Submodule.Quotient.mk (Submodule.inclusion hYC v) : Subquot X C) = 0 := hv
        exact mk_subquot_eq_zero.2 ((mk_subquot_eq_zero (X := X) (Y := C)).1 hv')
      surj := fun q => by
        obtain ⟨e, rfl⟩ := h.surj q
        have h1 : e ∈ (h.sub ⊔ C).toSubmodule := by rw [hC2]; trivial
        rw [Subrepresentation.toSubmodule_sup] at h1
        obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 h1
        exact ⟨Submodule.Quotient.mk ⟨c, hc⟩, by rw [hπ', map_add, h.mem_sub.1 ha, zero_add]⟩
      ker := by
        ext v
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        rw [LinearMap.mem_ker, hπ']
        constructor
        · intro h1
          have h2 : v.1 ∈ Y.toSubmodule := by rw [← hC1]; exact ⟨h.mem_sub.2 h1, v.2⟩
          exact ⟨Submodule.Quotient.mk ⟨v.1, h2⟩, rfl⟩
        · rintro ⟨w, hw⟩
          obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
          rw [← hπ', ← hw]
          exact h.mem_sub.1 (hYS w.2)
      comm_i := fun g v => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        rfl
      comm_π := fun g v => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        exact h.comm_π g v }
  refine ⟨X, Y, C, i', π', hXY, fun v hv => h.mem_sub.1 (hYS hv), hext, fun ⟨s, h1, h2⟩ => hX2 ?_⟩
  have hst : ∀ g, ∀ w ∈ LinearMap.range s, subquotRep X C g w ∈ LinearMap.range s := by
    rintro g _ ⟨q, rfl⟩; exact ⟨κ g q, h1 g q⟩
  let D := pullSub X C (LinearMap.range s) hst
  have hXD : X ≤ D := le_pullSub hXC _ hst
  refine ⟨D, le_antisymm (fun v hv => ?_) (le_inf hX1 hXD), ?_⟩
  · obtain ⟨hvS, hvD⟩ : v ∈ h.sub.toSubmodule ∧ v ∈ D.toSubmodule := hv
    obtain ⟨hvC, q, hq⟩ := mem_pullSub.1 hvD
    have h3 : q = 0 := by rw [← h2 q, hq, hπ']; exact h.mem_sub.1 hvS
    rw [h3, map_zero] at hq
    exact mk_subquot_eq_zero.1 hq.symm
  · refine eq_top_iff.2 (hC2 ▸ sup_le le_sup_left fun v hv => ?_)
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (s (π v))
    have hwD : w.1 ∈ D.toSubmodule := mem_pullSub.2 ⟨w.2, π v, hw.symm⟩
    have h3 : v - w.1 ∈ h.sub.toSubmodule := h.mem_sub.2 (by rw [map_sub, ← hπ' w, hw, h2, sub_self])
    change v ∈ (h.sub ⊔ D).toSubmodule
    rw [Subrepresentation.toSubmodule_sup]
    exact Submodule.mem_sup.2 ⟨_, h3, _, hwD, sub_add_cancel _ _⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k E] in
/-- The extension given by a surjective map. -/
theorem isExt_of_surjective (q : E →ₗ[k] Q) (hq : Function.Surjective q) (hc : ∀ g v, q (ε g v) = κ g (q v)) :
    ∃ K : Subrepresentation ε, IsExt (subRepOf K) ε κ K.toSubmodule.subtype q :=
  ⟨⟨LinearMap.ker q, fun g v hv => by rw [LinearMap.mem_ker] at hv ⊢; rw [hc, hv, map_zero]⟩,
    { inj := Subtype.val_injective
      surj := hq
      ker := (Submodule.range_subtype _).symm
      comm_i := fun _ _ => rfl
      comm_π := hc }⟩

end Kernel

/-! ### The pullback -/

section Pullback

variable {N R E : Type*} [AddCommGroup N] [Module k N] [AddCommGroup R] [Module k R] [FiniteDimensional k R] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  {τ : Representation k (WithConv (A →ₐ[k] k)) N} {χ : Representation k (WithConv (A →ₐ[k] k)) R} {ε : Representation k (WithConv (A →ₐ[k] k)) E}
  {i : N →ₗ[k] E} {π : E →ₗ[k] V ⊗[k] R}

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k V] [FiniteDimensional k E] in
/-- **The pullback.** Let `E` be an extension of `L ⊗ R` by `N`. The maps `Φ : R → E` with `π (Φ r) = l ⊗ r` for some `l` form a module `P`, which maps onto `L`. If
`P → L` splits, then so does `E`. -/
theorem IsExt.exists_pullback [Nontrivial R] (h : IsExt τ ε (ρ.tprod χ) i π) :
    ∃ (P : Subrepresentation (χ.linHom ε)) (q : P.toSubmodule →ₗ[k] V), Function.Surjective q ∧ (∀ g Φ, q (subRepOf P g Φ) = ρ g (q Φ)) ∧
      (∀ Φ : P.toSubmodule, ∀ r, π (Φ.1 r) = q Φ ⊗ₜ r) ∧ (Splits (subRepOf P) ρ q → Splits ε (ρ.tprod χ) π) := by
  have hact : ∀ g (Φ : R →ₗ[k] E) r, χ.linHom ε g Φ r = ε g (Φ (χ g⁻¹ r)) := fun g Φ r => rfl
  let P : Subrepresentation (χ.linHom ε) := ⟨{ carrier := {Φ | ∃ l, ∀ r, π (Φ r) = l ⊗ₜ r}
                                               add_mem' := by
                                                rintro Φ Ψ ⟨l, hl⟩ ⟨m, hm⟩
                                                exact ⟨l + m, fun r => by rw [LinearMap.add_apply, map_add, hl, hm, add_tmul]⟩
                                               zero_mem' := ⟨0, fun r => by rw [LinearMap.zero_apply, map_zero, zero_tmul]⟩
                                               smul_mem' := by
                                                rintro c Φ ⟨l, hl⟩
                                                exact ⟨c • l, fun r => by rw [LinearMap.smul_apply, map_smul, hl, smul_tmul']⟩ }, by
    rintro g Φ ⟨l, hl⟩
    refine ⟨ρ g l, fun r => ?_⟩
    rw [hact, h.comm_π, hl]
    change ρ g l ⊗ₜ[k] χ g (χ g⁻¹ r) = _
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
  obtain ⟨r0, hr0⟩ := exists_ne (0 : R)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hr0
  let q : P.toSubmodule →ₗ[k] V := ((TensorProduct.rid k V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id f) ∘ₗ π ∘ₗ LinearMap.applyₗ r0 ∘ₗ P.toSubmodule.subtype
  have hq0 : ∀ (Φ : P.toSubmodule) l, (∀ r, π (Φ.1 r) = l ⊗ₜ r) → q Φ = l := fun Φ l hl => by
    change TensorProduct.rid k V (TensorProduct.map LinearMap.id f (π (Φ.1 r0))) = l
    rw [hl, TensorProduct.map_tmul, hf, TensorProduct.rid_tmul, one_smul]; rfl
  have hq : ∀ Φ : P.toSubmodule, ∀ r, π (Φ.1 r) = q Φ ⊗ₜ r := fun Φ r => by
    obtain ⟨l, hl⟩ := Φ.2
    rw [hq0 Φ l hl, hl]
  refine ⟨P, q, fun l => ?_, fun g Φ => hq0 _ _ fun r => ?_, hq, fun ⟨s, h1, h2⟩ => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := Module.projective_lifting_property π (TensorProduct.mk k V R l) h.surj
    have h1 : ∀ r, π (Φ r) = l ⊗ₜ r := fun r => LinearMap.congr_fun hΦ r
    exact ⟨⟨Φ, l, h1⟩, hq0 _ _ h1⟩
  · change π (ε g (Φ.1 (χ g⁻¹ r))) = _
    rw [h.comm_π, hq]
    change ρ g _ ⊗ₜ[k] χ g (χ g⁻¹ r) = _
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  · refine ⟨TensorProduct.lift (P.toSubmodule.subtype ∘ₗ s), fun g t => ?_, fun t => ?_⟩
    · induction t with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul l r =>
        change (s (ρ g l)).1 (χ g r) = ε g ((s l).1 r)
        rw [h1]
        change ε g ((s l).1 (χ g⁻¹ (χ g r))) = _
        rw [← mul_apply_eq_comp (χ g⁻¹), ← map_mul, inv_mul_cancel, map_one]; rfl
    · induction t with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul l r =>
        change π ((s l).1 r) = _
        rw [hq, h2]

end Pullback

/-! ### Different restricted parts -/

section Different

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k V] in
theorem isRational_subRepOf (hρ : IsRational ρ) (S : Subrepresentation ρ) : IsRational (subRepOf S) := hρ.sub _ _

omit [IsDomain (A ⧸ I)] in
/-- The operators for the roots are zero on a Frobenius twist. -/
theorem infTriv_twist (p : ℕ) [Fact p.Prime] [CharP k p] (hρ : IsRational ρ) : InfTriv hred hT (twistRep p 1 ρ) := fun g => by
  rw [rootOp]
  split_ifs with hg
  · exact IsRootOps.twist_one (p := p) (r := 1) hρ (by rw [pow_one]; exact (Fact.out : p.Prime).one_lt) hg.choose_spec.choose_spec.choose_spec
  · rfl

omit [IsDomain (A ⧸ I)] in
theorem infAct_tprod_eq_zero {R : Type*} [AddCommGroup R] [Module k R] [FiniteDimensional k R] {χ : Representation k (WithConv (A →ₐ[k] k)) R}
    (hρ : IsRational ρ) (hχ : IsRational χ) (hR : InfTriv hred hT χ) {a : FreeAlgebra k (CharLattice k I)} (ha : infAct hred hT ρ a = 0) :
    infAct hred hT (ρ.tprod χ) a = 0 := TensorProduct.ext' fun v r => by
  have h1 := map_infAct hred hT hρ (hρ.tprod hχ) (tmul_mem_infHom hρ hχ hR r) a v
  rw [ha, LinearMap.zero_apply, map_zero] at h1
  exact h1.symm

/-- If the kernel of the action on `L(mu)` kills `L(l) ⊗ R`, where `l` and `mu` are restricted, then `l = mu`. -/
theorem eq_of_infAct_eq_zero (p : ℕ) [Fact p.Prime] [CharP k p] (hss : IsSemisimpleGroup I hred hT) {R : Type*} [AddCommGroup R] [Module k R]
    [FiniteDimensional k R] [Nontrivial R] {χ : Representation k (WithConv (A →ₐ[k] k)) R} (hρ : IsRational ρ) (hσ : IsRational σ) (hχ : IsRational χ)
    (hR : InfTriv hred hT χ) (h1 : NoSub ρ) (h2 : NoSub σ) {mu l : CharLattice k I} (hmu : IsHighest b ρ mu) (hl : IsHighest b σ l) (hr : Restricted b p mu)
    (hr' : Restricted b p l) (hk : ∀ a, infAct hred hT ρ a = 0 → infAct hred hT (σ.tprod χ) a = 0) : mu = l := by
  have hV : Nontrivial V := (Submodule.nontrivial_iff k).1 ⟨_, _, hmu.ne_bot⟩
  have hW : Nontrivial W := (Submodule.nontrivial_iff k).1 ⟨_, _, hl.ne_bot⟩
  have hs := infAct_surjective hred hT (adjoin_rootOp_eq_top p hσ h2 hl hr')
  obtain ⟨r, hr0⟩ := exists_ne (0 : R)
  obtain ⟨e, he⟩ := Representation.exists_equiv_of_ker (infAct hred hT ρ) (infAct_surjective hred hT (adjoin_rootOp_eq_top p hρ h1 hmu hr))
    (infAct hred hT σ) (fun N hN => by
      by_cases h0 : N = ⊥
      · exact Or.inl h0
      · obtain ⟨v, hv, hv0⟩ := N.ne_bot_iff.1 h0
        obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv0
        refine Or.inr (eq_top_iff.2 fun w _ => ?_)
        obtain ⟨a, ha⟩ := hs (f.smulRight w)
        have h3 := hN a v hv
        rwa [ha, LinearMap.smulRight_apply, hf, one_smul] at h3) fun a ha => LinearMap.ext fun w => by
      have h3 := map_infAct hred hT hσ (hσ.tprod hχ) (tmul_mem_infHom hσ hχ hR r) a w
      rw [hk a ha, LinearMap.zero_apply] at h3
      by_contra h4
      exact hr0 (eq_zero_of_tmul_eq_zero h4 h3)
  refine eq_of_infHom_ne_zero p hss hρ hσ h1 h2 hmu hl hr hr' (φ := e.toLinearMap) ((mem_infHom hred hT hρ hσ).2 fun g v => ?_) fun h0 => ?_
  · have h3 := he (FreeAlgebra.ι k g) v
    rwa [infAct_ι, infAct_ι] at h3
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (e.injective ((LinearMap.congr_fun h0 v).trans (map_zero e).symm))

end Different

/-! ### Weights of nonsplit extensions -/

section Twisted

variable {R E : Type*} [AddCommGroup R] [Module k R] [FiniteDimensional k R] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  {χ : Representation k (WithConv (A →ₐ[k] k)) R} {ε : Representation k (WithConv (A →ₐ[k] k)) E}

/-- **Weights of a nonsplit extension.** Let `lam ≠ mu` be restricted, and let `E` be a nonsplit extension of `L(lam)` by `L(mu) ⊗ R`, where the operators for the
roots are zero on `R`. For each weight `ξ` of `R^*` there are a weight `ν` of `L(mu)^*` and a root `g` such that `ν + ξ + g` is a weight of `L(lam)^*`. -/
theorem IsExt.exists_wt_of_not_splits (p : ℕ) [Fact p.Prime] [CharP k p] (hss : IsSemisimpleGroup I hred hT) {i : W ⊗[k] R →ₗ[k] E} {π : E →ₗ[k] V}
    (h : IsExt (σ.tprod χ) ε ρ i π) (hρ : IsRational ρ) (hσ : IsRational σ) (hχ : IsRational χ) (hε : IsRational ε) (h1 : NoSub ρ) (h2 : NoSub σ)
    (hN : NoSub (σ.tprod χ)) (hR : InfTriv hred hT χ) {lam mu : CharLattice k I} (hl : IsHighest b ρ lam) (hm : IsHighest b σ mu) (hr : Restricted b p lam)
    (hr' : Restricted b p mu) (hne : lam ≠ mu) (hns : ¬ Splits ε ρ π) {ξ : CharLattice k I} (hξ : wt I χ.dual ξ ≠ ⊥) :
    ∃ ν, wt I σ.dual ν ≠ ⊥ ∧ ∃ g ∈ rootSet I hT.isTorus, wt I ρ.dual (ν + ξ + g) ≠ ⊥ := by
  have hW : Nontrivial W := (Submodule.nontrivial_iff k).1 ⟨_, _, hm.ne_bot⟩
  obtain ⟨e, -, he'⟩ := exists_dual_tprod_equiv σ χ
  have hd := h.dual.congr_right (Q' := Module.Dual k W ⊗[k] Module.Dual k R) (κ' := σ.dual.tprod χ.dual) e.symm he'
  rcases hd.lift_or_weight hσ.dual hχ.dual hε.dual (hR.dual hχ) hξ with ⟨φ, hφ, v, hv⟩ | h3
  · refine absurd (h.splits_of_dual (Splits.of_congr_right (Q' := Module.Dual k W ⊗[k] Module.Dual k R) (κ' := σ.dual.tprod χ.dual) e.symm he' ?_)) hns
    refine hd.splits_of_lift hσ.dual hχ.dual hρ.dual hε.dual (infAct_dual_surjective hσ (infAct_surjective hred hT (adjoin_rootOp_eq_top p hσ h2 hm hr')))
      (noSub_of_equiv (noSub_dual hN) e.symm he') (infHom_dual_eq_zero hρ hσ fun ψ hψ => ?_) hφ hv
    by_contra h0
    exact hne (eq_of_infHom_ne_zero p hss hρ hσ h1 h2 hl hm hr hr' hψ h0)
  · exact h3

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k V] in
theorem noSub_subRepOf {S : Subrepresentation ρ} (h : ⊥ ⋖ S) : NoSub (subRepOf S) := fun U hU => by
  let U' : Subrepresentation ρ := ⟨U.map S.toSubmodule.subtype, fun g => by rintro _ ⟨u, hu, rfl⟩; exact ⟨subRepOf S g u, hU g u hu, rfl⟩⟩
  have h1 : U' ≤ S := by rintro _ ⟨u, -, rfl⟩; exact u.2
  rcases h.eq_or_eq bot_le h1 with h2 | h2
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext ?_)
    have h3 : u.1 ∈ U'.toSubmodule := ⟨u, hu, rfl⟩
    rw [h2] at h3
    exact (Submodule.mem_bot k).1 h3
  · refine Or.inr (eq_top_iff.2 fun u _ => ?_)
    have h3 : u.1 ∈ U'.toSubmodule := by rw [h2]; exact u.2
    obtain ⟨w, hw, hwu⟩ := h3
    exact Subtype.ext hwu ▸ hw

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k V] in
theorem noSub_quotient {S : Subrepresentation ρ} (h : S ⋖ ⊤) : NoSub (ρ.quotient S.toSubmodule fun g => S.apply_mem_toSubmodule g) := fun U hU => by
  let U' : Subrepresentation ρ := ⟨U.comap S.toSubmodule.mkQ, fun g u hu => hU g _ hu⟩
  have h1 : S ≤ U' := fun u hu => by
    change S.toSubmodule.mkQ u ∈ U
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hu]; exact zero_mem _
  rcases h.eq_or_eq h1 le_top with h2 | h2
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun u hu => ?_)
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have h3 : u ∈ U'.toSubmodule := hu
    rw [h2] at h3
    exact (Submodule.Quotient.mk_eq_zero _).2 h3
  · refine Or.inr (eq_top_iff.2 fun u _ => ?_)
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have h3 : u ∈ U'.toSubmodule := by rw [h2]; trivial
    exact h3

/-- The decomposition `lam = lam₀ + p k'` with `lam₀` restricted is unique. -/
theorem Restricted.eq_of_add_eq (hss : IsSemisimpleGroup I hred hT) {p : ℕ} (hp : 0 < p) {l l' k₁ k₂ : CharLattice k I} (hr : Restricted b p l)
    (hr' : Restricted b p l') (h : l + p • k₁ = l' + p • k₂) : l = l' ∧ k₁ = k₂ := by
  have h1 : ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 (l - l') = 0 ∧ (weylRootDatum I hred hT).coroot i.1 (k₁ - k₂) = 0 := fun i hi => by
    have h2 := congrArg ((weylRootDatum I hred hT).coroot i.1) h
    rw [map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h2
    obtain ⟨h3, h4⟩ := hr i hi
    obtain ⟨h5, h6⟩ := hr' i hi
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp
    have h7 : (weylRootDatum I hred hT).coroot i.1 k₁ = (weylRootDatum I hred hT).coroot i.1 k₂ := by
      rcases lt_trichotomy ((weylRootDatum I hred hT).coroot i.1 k₁) ((weylRootDatum I hred hT).coroot i.1 k₂) with h8 | h8 | h8
      · nlinarith
      · exact h8
      · nlinarith
    rw [map_sub, map_sub, h7, sub_self]
    rw [h7] at h2
    exact ⟨by omega, rfl⟩
  exact ⟨sub_eq_zero.1 (eq_zero_of_labels_of_isSemisimple hss fun i hi => (h1 i hi).1), sub_eq_zero.1 (eq_zero_of_labels_of_isSemisimple hss fun i hi => (h1 i hi).2)⟩

end Twisted

include hT in
theorem wt_dual_neg_eq_bot (hρ : IsRational ρ) {ν : CharLattice k I} (hν : wt I ρ ν = ⊥) : wt I ρ.dual (-ν) = ⊥ := by
  by_contra h
  have := wt_dual hT hρ h
  rw [neg_neg] at this
  exact this hν

theorem isHighest_antisymm {lam mu : CharLattice k I} (h1 : lam - mu ∈ posCone b) (h2 : mu - lam ∈ posCone b) : lam = mu := by
  obtain ⟨y, hy⟩ := exists_posOn b
  have h3 := hy.nonneg h1
  have h4 := hy.nonneg h2
  rw [map_sub] at h3 h4
  exact sub_eq_zero.1 (h3.2 (by omega))

/-! ### The longest element of the Weyl group -/

section Star

/-- **The longest element.** There is an element `w` of the Weyl group such that `- w` permutes the simple coroots and maps the cone of the positive roots to itself. -/
theorem exists_longest (b : (reductiveRootDatum I hred hT).Base) : ∃ w : WeylGroup k I, (∀ x ∈ posCone b, -(w • x) ∈ posCone b) ∧
    ∀ i ∈ b.support, ∃ j ∈ b.support, ∀ x, (weylRootDatum I hred hT).coroot i.1 (-(w • x)) = (weylRootDatum I hred hT).coroot j.1 x := by
  classical
  have := finite_rootSet_subtype I hT
  let _ := Fintype.ofFinite (rootSet I hT.isTorus)
  have := finite_weylGroup I hT.isTorus
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨w, hw⟩ := exists_dominant_smul b (-twoRho b)
  let D := weylRootDatum I hred hT
  let f : rootSet I hT.isTorus → rootSet I hT.isTorus := fun i => ⟨-(w • i.1), neg_mem_rootSet I hred hT (D.smul_mem w i.2)⟩
  have hf : ∀ i, b.IsPos i → b.IsPos (f i) := fun i hi => by
    refine (isPos_or_neg (b := b) (⟨w • i.1, D.smul_mem w i.2⟩ : rootSet I hT.isTorus)).resolve_left fun h1 => ?_
    have h2 := coroot_nonneg_of_dominant hw h1
    rw [LatticeReflectionDatum.coroot_smul_eq _ w i.2, inv_smul_smul, map_neg] at h2
    have h3 := coroot_twoRho_pos hi
    omega
  have hinj : Function.Injective f := fun i j h => Subtype.ext (smul_left_cancel w (neg_injective (congrArg Subtype.val h)))
  let P : Finset (rootSet I hT.isTorus) := Finset.univ.filter fun i => b.IsPos i
  have himg : P.image f = P := Finset.eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf i (Finset.mem_filter.1 hi).2⟩) (Finset.card_image_of_injective _ hinj).ge
  have hrho : -(w • twoRho b) = twoRho b := by
    have h1 : twoRho b = ∑ i ∈ P, i.1 := by
      rw [twoRho]
    calc -(w • twoRho b) = ∑ i ∈ P, (f i).1 := by rw [h1, Finset.smul_sum, ← Finset.sum_neg_distrib]
      _ = ∑ i ∈ P.image f, i.1 := (Finset.sum_image fun _ _ _ _ h => hinj h).symm
      _ = twoRho b := by rw [himg, h1]
  refine ⟨w, fun x hx => ?_, fun i hi => ?_⟩
  · induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact mem_posCone_of_isPos (hf i (b.isPos_of_mem_support hi))
    | zero => rw [smul_zero, neg_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add, neg_add]; exact add_mem hx hy
  · obtain ⟨j, hj, hji⟩ : ∃ j, b.IsPos j ∧ f j = i := by
      have h1 : i ∈ P.image f := by rw [himg]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isPos_of_mem_support hi⟩
      obtain ⟨j, h2, h3⟩ := Finset.mem_image.1 h1
      exact ⟨j, (Finset.mem_filter.1 h2).2, h3⟩
    have hc : ∀ x, D.coroot i.1 (-(w • x)) = D.coroot j.1 x := fun x => by
      rw [← hji]
      change D.coroot (-(w • j.1)) (-(w • x)) = _
      rw [coroot_neg_apply (D.smul_mem w j.2), map_neg, neg_neg, LatticeReflectionDatum.coroot_smul_eq _ w j.2, inv_smul_smul]
    obtain ⟨c, hc0, hcs⟩ := exists_coroot_eq_sum (hred := hred) hj
    have h1 : ∑ l, c l = 1 := by
      have h2 := hc (twoRho b)
      rw [hrho, coroot_twoRho hi, hcs, Finset.sum_congr rfl fun l _ => by rw [coroot_twoRho l.2], ← Finset.sum_mul] at h2
      omega
    obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ, 0 < c l := Finset.exists_lt_of_sum_lt (by rw [Finset.sum_const_zero, h1]; exact one_pos)
    have h3 : ∀ m, m ≠ l → c m = 0 := fun m hm => by
      have h4 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ l)
      have h5 := Finset.single_le_sum (f := c) (s := Finset.univ.erase l) (fun a _ => hc0 a) (Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩)
      have h6 := hc0 m
      omega
    have h7 : c l = 1 := by rw [← h1, Finset.sum_eq_single l (fun m _ hm => h3 m hm) fun h => absurd (Finset.mem_univ _) h]
    refine ⟨l.1, l.2, fun x => ?_⟩
    rw [hc, hcs, Finset.sum_eq_single l (fun m _ hm => by rw [h3 m hm, zero_mul]) fun h => absurd (Finset.mem_univ _) h, h7, one_mul]

/-- The highest weight of the dual module. -/
theorem IsHighest.dual (hρ : IsRational ρ) {w : WeylGroup k I} (hw : ∀ x ∈ posCone b, -(w • x) ∈ posCone b) {lam : CharLattice k I} (h : IsHighest b ρ lam) :
    IsHighest b ρ.dual (-(w • lam)) := by
  refine ⟨by rw [← smul_neg]; exact wt_smul_ne_bot w (wt_dual_neg hT hρ h.ne_bot), fun ν hν => ?_⟩
  have h1 := hw _ (h.sub_mem _ (wt_smul_ne_bot w⁻¹ (wt_dual hT hρ hν)))
  rwa [smul_sub, smul_inv_smul, neg_sub, show -ν - w • lam = -(w • lam) - ν by abel] at h1

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k V] in
theorem not_exists_isCompl {ε : Representation k (WithConv (A →ₐ[k] k)) V} {S : Subrepresentation ε} (h : ¬ ∃ C, IsCompl S C) :
    ¬ ∃ N : Submodule k V, (∀ g, ∀ w ∈ N, ε g w ∈ N) ∧ IsCompl S.toSubmodule N := fun ⟨N, hN, hc⟩ => h ⟨⟨N, fun g w hw => hN g w hw⟩, by
  refine ⟨disjoint_iff.2 (Subrepresentation.toSubmodule_injective hc.inf_eq_bot), codisjoint_iff.2 (Subrepresentation.toSubmodule_injective ?_)⟩
  rw [Subrepresentation.toSubmodule_sup]; exact hc.sup_eq_top⟩

end Star

section Types

/-! ### Simply connected groups of a given type -/

variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem card_support_eq_rank (hsc : IsSimplyConnected I hred hT) {t : SimpleDynkinType} (ht : IsOfDynkinType I hred hT t)
    (b : (reductiveRootDatum I hred hT).Base) : b.support.card = t.rank := by
  obtain ⟨b', e, -⟩ := ht
  have h1 := finrank_charLattice_of_hasFundamental (b := b) (.of_isSimplyConnected hsc) hsc.isSemisimpleGroup
  have h2 := finrank_charLattice_of_hasFundamental (b := b') (.of_isSimplyConnected hsc) hsc.isSemisimpleGroup
  have h3 := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_coe] at h3
  omega

end Types
end GroupScheme
end AlgebraicGeometry
