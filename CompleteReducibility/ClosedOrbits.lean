/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.GIT.TupleCoordinates
import ReductiveReps.GIT.OrbitLimit
import CompleteReducibility.DisconnectedKempf
import CompleteReducibility.BorelTits
import AlgGroups.Structure.GIT.Invariants

/-!
# Completely reducible subgroups and closed orbits

Let `G = Spec A` be reductive over `k = k̄`, possibly disconnected, acting on `G^n` by simultaneous conjugation.

* `exists_cochar_of_inOrbitClosure`: a tuple `x` in the closure of the orbit of `v`, but not in the orbit, yields a cocharacter along which some conjugate of
  `v` has a limit outside the orbit of `v`. (Hilbert–Mumford; the unstable locus is the boundary of the orbit.)
* `isGCompletelyReducible_closure_range_iff`: `v` generates a `G`-completely reducible subgroup iff its orbit is closed
  (Bate–Martin–Röhrle, Invent. Math. 161 (2005), Corollary 3.7; Richardson, Duke Math. J. 57 (1988), Theorem 16.4).
* `GCRIffClosedOrbitTuples k A n`: the same statement for `k`-points of `G^n = Spec (A^{⊗n})`; `gcrIffClosedOrbitTuples`: it holds.
-/

set_option linter.unusedSectionVars false

universe u v

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme


open DisconnectedKempf

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

variable [IsAlgClosed k]
variable [Algebra.FiniteType k A]

/-- A point in the closure of the orbit of `v` lies in the closure of the `G°(k)`-orbit of some conjugate of `v`. -/
theorem exists_inClosure_of_inOrbitClosure {Q : Type v} {v x : Q → WithConv (A →ₐ[k] k)} (hx : InOrbitClosure v x) :
    ∃ g, InClosure (killSubgroup (k := k) (identityComponentIdeal k A)) (conjTuples Q g v) x := by
  classical
  let Γ := killSubgroup (k := k) (identityComponentIdeal k A)
  have hidx : Γ.index ≠ 0 := index_killSubgroup_identityComponentIdeal_ne_zero
  have : Γ.FiniteIndex := ⟨hidx⟩
  have : Fintype (WithConv (A →ₐ[k] k) ⧸ Γ) := Fintype.ofFinite _
  let r : WithConv (A →ₐ[k] k) ⧸ Γ → WithConv (A →ₐ[k] k) := Quotient.out
  have hr : ∀ g, ∃ i, ∃ γ ∈ Γ, g = γ * r i := fun g => by
    refine ⟨(g : WithConv (A →ₐ[k] k) ⧸ Γ), g * (r g)⁻¹, ?_, by group⟩
    have h1 : (r g)⁻¹ * g ∈ Γ := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have h2 := (inferInstance : Γ.Normal).conj_mem _ h1 (r g)
    rwa [mul_inv_cancel_left] at h2
  by_contra! h
  unfold InClosure at h
  push Not at h
  choose d hdF hd0 hdx using fun i => h (r i)
  refine Finset.prod_ne_zero_iff.2 (fun i (_ : i ∈ Finset.univ) => hdx i) ?_
  rw [← Finset.prod_apply]
  refine hx _ ((tupleFun k A Q).prod_mem fun i _ => hdF i) fun g => ?_
  obtain ⟨i, γ, hγ, rfl⟩ := hr g
  rw [Finset.prod_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [map_mul]
  exact hd0 i γ hγ

/-- **Hilbert–Mumford for tuples.** If `x` lies in the closure of the orbit of `v` but not in the orbit, some cocharacter `γ` has a limit along some conjugate
of `v`, and this limit is not in the orbit. -/
theorem exists_cochar_of_inOrbitClosure (hred : IsReductive k (Spec[k] A)) {Q : Type} [Finite Q] {v x : Q → WithConv (A →ₐ[k] k)}
    (hx : InOrbitClosure v x) (hne : ∀ g, x ≠ conjTuples Q g v) :
    ∃ (g : WithConv (A →ₐ[k] k)) (γ : Cocharacter k (Spec[k] A)) (hP : ∀ i, conjTuples Q g v i ∈ parSubgroup k k γ),
      ∀ g', (fun i => limitMapPoints γ ⟨_, hP i⟩) ≠ conjTuples Q g' v := by
  classical
  have _ := isReduced_of_isReductive hred
  let J₀ := identityComponentIdeal k A
  let π₀ := Bialgebra.Quotient.mkBialgHom (R := k) J₀
  have hdom : IsDomain (A ⧸ J₀) := (Ideal.Quotient.isDomain_iff_prime _).2 (identityComponentIdeal_mem_minimalPrimes k A).1.1
  have hred₀ := isReductive_quotient_identityComponentIdeal hred
  obtain ⟨g, hg⟩ := exists_inClosure_of_inOrbitClosure hx
  obtain ⟨V₁, _, _, _, ρ₁, ev₁, S, hρ₁, hev₁, hreg₁, hS, hcoord⟩ := exists_rationalRep_coordinates (k := k) (A := A) (Q := Q)
  obtain ⟨V₂, _, _, _, ρ₂, ev₂, hρ₂, hev₂, hreg₂, hev0, hbd⟩ := exists_rationalRep_boundary_disc v
  set w := conjTuples Q g v
  let pull := kPointsPullHom (k := k) π₀
  have hrat : ∀ {V : Type u} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}, IsRational ρ →
      IsRational (MonoidHom.comp ρ pull : Representation k (WithConv ((A ⧸ J₀) →ₐ[k] k)) V) := fun hρ f w => by
    obtain ⟨a, ha⟩ := hρ f w
    exact ⟨π₀ a, fun g => ha _⟩
  obtain ⟨θ, hθ⟩ := exists_orbit_algHom (A := A ⧸ J₀) (tupleFun k A Q) (fun h => conjTuples Q (pull h) w) fun f hf => by
    obtain ⟨a, ha⟩ := exists_regular_orbitMap hf w
    exact ⟨π₀ a, fun h => ha _⟩
  obtain ⟨γ₀, h1, h2⟩ := exists_cochar_of_algHom hred₀ (hrat hρ₁) (hrat hρ₂) (ev₁ w) (ev₂ w) θ
    ((Pi.evalAlgHom k (fun _ => k) x).comp (tupleFun k A Q).val) (fun f hf => hg f.1 f.2 fun h hh => by
      obtain ⟨h', rfl⟩ := exists_kPointsPullHom_mk_eq J₀ ((mem_killSubgroup_iff _ _).1 hh)
      have := hθ f h'
      rw [hf, map_zero] at this
      exact this.symm)
    (fun ψ => ⟨⟨_, hreg₁ ψ⟩, fun h => (hθ _ h).trans (congrArg ψ (hev₁ _ _).symm)⟩)
    (fun ψ => ⟨⟨_, hreg₂ ψ⟩, by change ψ (ev₂ x) = 0; rw [hbd x hx hne, map_zero], fun h => (hθ _ h).trans (congrArg ψ (hev₂ _ _).symm)⟩)
  let γ := cocharPush π₀ γ₀
  have hpush : ∀ t : kˣ, cocharEval (k := k) γ t = pull (cocharEval (k := k) γ₀ t) := fun t => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [cocharEval_apply, cocharAlg_cocharPush]; rfl
  have hP : ∀ i, w i ∈ parSubgroup k k γ := fun i => by
    refine mem_parSubgroup_of_forall_polynomial γ (w i) S hS fun a ha => ?_
    obtain ⟨Λ, hΛ⟩ := hcoord i a ha
    obtain ⟨q, hq⟩ := h1 Λ
    refine ⟨q, fun t => ?_⟩
    have h3 := hq t
    rw [zpow_zero, one_mul] at h3
    rw [← h3]
    change _ = Λ (ρ₁ (pull _) (ev₁ w))
    rw [hev₁, hΛ, ← hpush]; rfl
  refine ⟨g, γ, hP, fun g' hg' => ?_⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Module.Dual k V₂, Λ (ev₂ (conjTuples Q g' v)) ≠ 0 := by
    by_contra! h
    have h3 := (Module.forall_dual_apply_eq_zero_iff k _).1 h
    rw [← hev₂] at h3
    apply hev0
    have h4 : ρ₂ g'⁻¹ (ρ₂ g' (ev₂ v)) = ev₂ v := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [← h4, h3, map_zero]
  obtain ⟨q, hq1, hq2⟩ := exists_polynomial_tupleFun γ (hreg₂ Λ) w hP
  obtain ⟨q', hq'⟩ := h2 Λ
  have h5 : q = Polynomial.X * q' := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun t ht => ?_)
    have h3 := hq1 (Units.mk0 t ht)
    have h4 := hq' (Units.mk0 t ht)
    change Λ (ρ₂ (pull _) (ev₂ w)) = _ at h4
    rw [hev₂, ← hpush, zpow_one] at h4
    rw [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_X]
    exact h3.symm.trans h4
  rw [h5, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hq2
  exact hΛ ((congrArg (fun z => Λ (ev₂ z)) hg'.symm).trans hq2)

/-- **Completely reducible subgroups and closed orbits.** -/
theorem isGCompletelyReducible_closure_range_iff (hred : IsReductive k (Spec[k] A)) {Q : Type} [Finite Q]
    (v : Q → WithConv (A →ₐ[k] k)) :
    IsGCompletelyReducible k A ((Subgroup.closure (Set.range v)).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      ∀ x, InOrbitClosure v x → ∃ g, x = conjTuples Q g v := by
  constructor
  · intro hcr x hx
    by_contra! hne
    obtain ⟨g, γ, hP, hlim⟩ := exists_cochar_of_inOrbitClosure hred hx hne
    -- replace `γ` by `g⁻¹ · γ`
    have hN : ((Subgroup.closure (Set.range v)).map (MulAut.conj g).toMonoidHom) ≤ parSubgroup k k γ := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hP i
    have hcr' : IsGCompletelyReducible k A (((Subgroup.closure (Set.range v)).map (MulAut.conj g).toMonoidHom).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
      have h1 := (isGCompletelyReducible_conj_iff (R := k) (A := A) (Spec.mapMulEquiv (R := k) (S := A) (T := k) g) _).2 hcr
      convert h1 using 1
      ext z
      rw [mem_conjSubgroup_iff]
      constructor
      · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
        refine ⟨m, hm, ?_⟩
        change Spec.mapMulEquiv m = _⁻¹ * Spec.mapMulEquiv (g * m * g⁻¹) * _
        rw [map_mul, map_mul, map_inv]; group
      · rintro ⟨m, hm, hz⟩
        refine ⟨_, ⟨m, hm, rfl⟩, ?_⟩
        change Spec.mapMulEquiv (g * m * g⁻¹) = _
        change Spec.mapMulEquiv m = _ at hz
        rw [map_mul, map_mul, map_inv, hz]; group
    obtain ⟨u, -, hu⟩ := exists_uniSubgroup_conj_eq_limitMapPoints γ hred hN hcr'
    refine hlim (u * g) (funext fun i => ?_)
    exact (hu _ ⟨v i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩).trans (by rw [map_mul]; rfl)
  · intro hcl
    refine isGCompletelyReducible_of_forall_limit_eq_conj hred fun c hNc => ?_
    have hP : ∀ i, conjTuples Q 1 v i ∈ parSubgroup k k c := fun i => by
      rw [map_one]; exact hNc (Subgroup.subset_closure ⟨i, rfl⟩)
    obtain ⟨g, hg⟩ := hcl _ (inOrbitClosure_limit c v 1 hP)
    refine ⟨g, fun n hn => ?_⟩
    let φ₁ : Subgroup.closure (Set.range v) →* WithConv (A →ₐ[k] k) := (limitMapPoints c).comp (Subgroup.inclusion hNc)
    let φ₂ : Subgroup.closure (Set.range v) →* WithConv (A →ₐ[k] k) := (MulAut.conj g).toMonoidHom.comp (Subgroup.subtype _)
    have h1 : φ₁ = φ₂ := by
      refine MonoidHom.eq_of_eqOn_dense (s := (Subgroup.subtype _) ⁻¹' Set.range v) (Subgroup.closure_closure_coe_preimage) ?_
      rintro ⟨_, hm⟩ ⟨i, rfl⟩
      have h2 := congrFun hg i
      change limitMapPoints c ⟨v i, _⟩ = g * v i * g⁻¹
      rw [← show conjTuples Q g v i = g * v i * g⁻¹ from rfl, ← h2]
      congr 1; exact Subtype.ext (by change v i = 1 * v i * 1⁻¹; group)
    have h3 : φ₁ ⟨n, hn⟩ = φ₂ ⟨n, hn⟩ := by rw [h1]
    exact h3

section TupleRing

open scoped TupleConj

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The regular functions on `n`-tuples are the elements of `A^{⊗n}`. -/
theorem mem_tupleFun_iff (f : (n → WithConv (A →ₐ[k] k)) → k) :
    f ∈ tupleFun k A n ↔ ∃ r : TupleRing k A n, ∀ y : TupleRing k A n →ₐ[k] k, f (tuplePointsEquiv y) = y r := by
  constructor
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf => obtain ⟨⟨i, a⟩, rfl⟩ := hf; exact ⟨tupleSingle i a, fun y => tuplePointsEquiv_apply y i a⟩
    | algebraMap r => exact ⟨algebraMap k _ r, fun y => by rw [AlgHom.commutes]; rfl⟩
    | add a b _ _ ha hb => obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hb; exact ⟨r + s, fun y => by rw [Pi.add_apply, hr, hs, map_add]⟩
    | mul a b _ _ ha hb => obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hb; exact ⟨r * s, fun y => by rw [Pi.mul_apply, hr, hs, map_mul]⟩
  · rintro ⟨r, hr⟩
    let Ψ : TupleRing k A n →ₐ[k] tupleFun k A n := tupleLift fun i =>
      { toFun := fun a => ⟨_, coord_mem_tupleFun i a⟩
        map_one' := Subtype.ext (funext fun x => map_one _)
        map_mul' := fun a b => Subtype.ext (funext fun x => map_mul _ a b)
        map_zero' := Subtype.ext (funext fun x => map_zero _)
        map_add' := fun a b => Subtype.ext (funext fun x => map_add _ a b)
        commutes' := fun r => Subtype.ext (funext fun x => AlgHom.commutes _ r) }
    have h1 : ∀ y : TupleRing k A n →ₐ[k] k, ((Pi.evalAlgHom k (fun _ => k) (tuplePointsEquiv y)).comp (tupleFun k A n).val).comp Ψ = y := fun y => by
      refine tupleHom_ext fun i => AlgHom.ext fun a => ?_
      change (Ψ (tupleSingle i a)).1 (tuplePointsEquiv y) = y (tupleSingle i a)
      rw [tupleLift_single]; exact tuplePointsEquiv_apply y i a
    have h2 : f = (Ψ r).1 := by
      funext x
      obtain ⟨y, rfl⟩ := (tuplePointsEquiv (k := k)).surjective x
      rw [hr, ← AlgHom.congr_fun (h1 y) r]; rfl
    rw [h2]; exact (Ψ r).2

/-- The two descriptions of the closure of an orbit agree. -/
theorem mem_ptsClosure_orbit_iff (y y' : TupleRing k A n →ₐ[k] k) :
    y' ∈ ptsClosure (MulAction.orbit (WithConv (A →ₐ[k] k)) y) ↔ InOrbitClosure (tuplePointsEquiv y) (tuplePointsEquiv y') := by
  constructor
  · intro h f hf h0
    obtain ⟨r, hr⟩ := (mem_tupleFun_iff f).1 hf
    rw [hr]
    refine h r ?_
    rintro _ ⟨g, rfl⟩
    change (g • y) r = 0
    rw [← hr, TupleConj.tuplePointsEquiv_smul]; exact h0 g
  · intro h r hr
    have h1 := h (fun x => (tuplePointsEquiv (k := k)).symm x r) ((mem_tupleFun_iff _).2 ⟨r, fun y => by rw [Equiv.symm_apply_apply]⟩) fun g => by
      have h2 := hr _ ⟨g, rfl⟩
      change (g • y) r = 0 at h2
      rw [← h2, show conjTuples n g (tuplePointsEquiv y) = tuplePointsEquiv (g • y) from (TupleConj.tuplePointsEquiv_smul g y).symm, Equiv.symm_apply_apply]
    rwa [Equiv.symm_apply_apply] at h1

/-- An orbit is closed iff it contains every tuple in its closure. -/
theorem isClosedOrbit_iff_inOrbitClosure (y : TupleRing k A n →ₐ[k] k) :
    IsClosedOrbit (WithConv (A →ₐ[k] k)) y ↔ ∀ x, InOrbitClosure (tuplePointsEquiv y) x → ∃ g, x = conjTuples n g (tuplePointsEquiv y) := by
  rw [IsClosedOrbit, isZariskiClosedPts_iff_ptsClosure_eq]
  constructor
  · intro h x hx
    obtain ⟨y', rfl⟩ := (tuplePointsEquiv (k := k)).surjective x
    obtain ⟨g, hg⟩ := h.subset ((mem_ptsClosure_orbit_iff y y').2 hx)
    exact ⟨g, by rw [← hg]; exact TupleConj.tuplePointsEquiv_smul g y⟩
  · intro h
    refine Set.Subset.antisymm (fun y' hy' => ?_) (subset_ptsClosure _)
    obtain ⟨g, hg⟩ := h _ ((mem_ptsClosure_orbit_iff y y').1 hy')
    exact ⟨g, (tuplePointsEquiv (k := k)).injective ((TupleConj.tuplePointsEquiv_smul g y).trans hg.symm)⟩

variable (k A n) in
/-- **Richardson's criterion in the form of Bate–Martin–Röhrle** (Invent. Math. 161 (2005),
Corollary 3.7 and Section 6; Richardson, Duke Math. J. 57 (1988)), for the fixed group `G = Spec A` over `k = k̄`, `A` reduced of
finite type: if `G` is reductive (not necessarily connected), then for every tuple
`y = (y_i) ∈ G(k)^n`, the subgroup generated by the `y_i` is `G`-completely reducible iff the
orbit `G · y` under simultaneous conjugation is Zariski-closed in `G^n`.

BMR state this for the closed subgroup topologically generated by the `y_i` (the Zariski closure
of `Subgroup.closure (range y)`). The two versions agree: an abstract subgroup and its Zariski
closure lie in the same R-parabolic subgroups and the same R-Levi subgroups, since these are
closed. It is proved below (`gcrIffClosedOrbitTuples`). -/
def GCRIffClosedOrbitTuples : Prop :=
  IsReductive k (Spec[k] A) →
    ∀ y : TupleRing k A n →ₐ[k] k,
      IsGCompletelyReducible k A ((Subgroup.closure (Set.range (tuplePointsEquiv y))).map
          (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
        IsClosedOrbit (WithConv (A →ₐ[k] k)) y

/-- **Completely reducible subgroups and closed orbits**: `GCRIffClosedOrbitTuples k A n` holds. -/
theorem gcrIffClosedOrbitTuples [_root_.IsReduced A] : GCRIffClosedOrbitTuples k A n := fun hred y => by
  rw [isGCompletelyReducible_closure_range_iff hred, isClosedOrbit_iff_inOrbitClosure]

end TupleRing

end GroupScheme
end AlgebraicGeometry
