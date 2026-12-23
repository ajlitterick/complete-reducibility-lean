/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Frobenius twists

Let `k` have characteristic `p`. The twist `FrobTwist k p r V` is the group `V` on which `c ∈ k` acts as `c ^ (1 / p ^ r)` does on `V`. If `G(k)` acts
on `V`, then it acts on the twist by the same maps, and the matrix coefficients are raised to the power `p ^ r`; so the twist is the pullback of `V`
under a Frobenius map. No structure of `G` over a finite field is needed.

* `twistRep`, `IsRational.twist`, `NoSub.twist`, `finrank_twist`.
* `IsHighest.twist`: if `lam` is the highest weight of `V`, then `p ^ r • lam` is that of the twist.
* `IsRootOps.twist_one`: the operator `X 1` for a root subgroup is zero on the twist if `r ≠ 0`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

/-- The vector space `V` with the action of `k` twisted by the `r`-th power of the inverse of the Frobenius map. -/
def FrobTwist (k : Type*) (p r : ℕ) (V : Type*) : Type _ := let _ := (k, p, r); V

section Def

variable {k : Type*} [Field k] (p r : ℕ) [ExpChar k p] [PerfectRing k p] {V : Type*} [AddCommGroup V] [Module k V]

instance : AddCommGroup (FrobTwist k p r V) := inferInstanceAs (AddCommGroup V)

noncomputable instance : Module k (FrobTwist k p r V) := Module.compHom V ((iterateFrobeniusEquiv k p r).symm : k →+* k)

/-- The identity map from `V` to its twist. -/
noncomputable def toTwist (k : Type*) [Field k] (p r : ℕ) [ExpChar k p] [PerfectRing k p] {V : Type*} [AddCommGroup V] [Module k V] :
    V →ₛₗ[(iterateFrobeniusEquiv k p r : k →+* k)] FrobTwist k p r V where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' c v := by
    change c • v = (iterateFrobeniusEquiv k p r).symm (iterateFrobeniusEquiv k p r c) • v
    rw [RingEquiv.symm_apply_apply]

theorem toTwist_smul (c : k) (v : V) : toTwist k p r (c • v) = c ^ p ^ r • toTwist k p r v := (toTwist k p r).map_smulₛₗ c v

theorem toTwist_bijective : Function.Bijective (toTwist k p r (V := V)) := Function.bijective_id

theorem toTwist_eq_zero {v : V} : toTwist k p r v = 0 ↔ v = 0 := Iff.rfl

instance [FiniteDimensional k V] : FiniteDimensional k (FrobTwist k p r V) := Module.Finite.of_surjective (toTwist k p r) (toTwist_bijective p r).2

instance [Nontrivial V] : Nontrivial (FrobTwist k p r V) := inferInstanceAs (Nontrivial V)

theorem finrank_twist : Module.finrank k (FrobTwist k p r V) = Module.finrank k V :=
  (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (iterateFrobeniusEquiv k p r)
    (AddEquiv.ofBijective (toTwist k p r (V := V)).toAddMonoidHom (toTwist_bijective p r))
    (iterateFrobeniusEquiv k p r).bijective fun c v => (toTwist k p r).map_smulₛₗ c v)).symm

/-- The twist of a representation. -/
noncomputable def twistRep {G : Type*} [Monoid G] (ρ : Representation k G V) : Representation k G (FrobTwist k p r V) where
  toFun g :=
    { toFun := fun v => toTwist k p r (ρ g v)
      map_add' := fun v w => (congrArg (toTwist k p r) (map_add (ρ g) (show V from v) w)).trans (map_add _ _ _)
      map_smul' := fun c v => (congrArg (toTwist k p r) (map_smul (ρ g) ((iterateFrobeniusEquiv k p r).symm c) (show V from v))) }
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

theorem twistRep_apply {G : Type*} [Monoid G] (ρ : Representation k G V) (g : G) (v : V) : twistRep p r ρ g (toTwist k p r v) = toTwist k p r (ρ g v) := rfl

variable {p r} in
theorem NoSub.twist {G : Type*} [Monoid G] {ρ : Representation k G V} (h : NoSub ρ) : NoSub (twistRep p r ρ) := fun N hN => by
  rcases h (N.comap (toTwist k p r)) fun g v hv => hN g _ hv with h1 | h1
  · left
    refine eq_bot_iff.2 fun v hv => ?_
    have h2 : (show V from v) ∈ N.comap (toTwist k p r) := hv
    rw [h1] at h2; exact h2
  · right
    refine eq_top_iff.2 fun v _ => ?_
    have h2 : (show V from v) ∈ N.comap (toTwist k p r) := h1 ▸ trivial
    exact h2

end Def

variable {k : Type u} [Field k] [IsAlgClosed k] {p r : ℕ} [ExpChar k p] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

theorem IsRational.twist (h : IsRational ρ) : IsRational (twistRep p r ρ) := fun f v => by
  let f' : Module.Dual k V :=
    { toFun := fun v => (iterateFrobeniusEquiv k p r).symm (f (toTwist k p r v))
      map_add' := fun v w => by rw [map_add, map_add, map_add]
      map_smul' := fun c v => by
        rw [toTwist_smul, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_mul]
        congr 1
        exact (iterateFrobeniusEquiv k p r).symm_apply_apply c }
  have hf' : ∀ v, f (toTwist k p r v) = f' v ^ p ^ r := fun v => ((iterateFrobeniusEquiv k p r).apply_symm_apply _).symm
  obtain ⟨F, hF⟩ := h f' v
  exact ⟨F ^ p ^ r, fun g => by rw [map_pow, ← hF]; exact hf' _⟩

variable {I : Ideal A} [I.IsHopfIdeal k]

theorem toTwist_mem_wt {μ : CharLattice k I} {v : V} (hv : v ∈ wt I ρ μ) : toTwist k p r v ∈ wt I (twistRep p r ρ) (p ^ r • μ) := fun t ht => by
  rw [twistRep_apply, hv t ht, toTwist_smul, ofAdd_nsmul, map_pow]

variable [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

include hT in
/-- The weights of the twist are the multiples by `p ^ r` of the weights of `V`. -/
theorem exists_of_wt_twist_ne_bot [FiniteDimensional k V] (hρ : IsRational ρ) {ν : CharLattice k I} (h : wt I (twistRep p r ρ) ν ≠ ⊥) :
    ∃ μ, wt I ρ μ ≠ ⊥ ∧ ν = p ^ r • μ := by
  by_contra hne
  push Not at hne
  have h1 := iSupIndep_wt (ρ := twistRep p r ρ) hT.isTorus ν
  have h2 : (⨆ (j) (_ : j ≠ ν), wt I (twistRep p r ρ) j) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨S, w, hw, hv⟩ := exists_wt_decomp hT.isTorus hρ (show V from v)
    change toTwist k p r (show V from v) ∈ _
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun μ _ => ?_
    by_cases h0 : wt I ρ μ = ⊥
    · have := hw μ
      rw [h0, Submodule.mem_bot] at this
      rw [this, map_zero]; exact zero_mem _
    · exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hne μ h0).symm (toTwist_mem_wt (hw μ)))
  rw [h2, disjoint_top] at h1
  exact h h1

theorem IsHighest.twist {b : (reductiveRootDatum I hred hT).Base} [FiniteDimensional k V] (hρ : IsRational ρ) {lam : CharLattice k I} (h : IsHighest b ρ lam) :
    IsHighest b (twistRep p r ρ) (p ^ r • lam) := by
  obtain ⟨v, hv, hv0⟩ := (wt I ρ lam).ne_bot_iff.1 h.ne_bot
  refine ⟨(Submodule.ne_bot_iff _).2 ⟨_, toTwist_mem_wt hv, hv0⟩, fun ν hν => ?_⟩
  obtain ⟨μ, hμ, rfl⟩ := exists_of_wt_twist_ne_bot (hT := hT) hρ hν
  rw [← nsmul_sub]
  exact AddSubmonoid.nsmul_mem _ (h.sub_mem μ hμ) _

omit [IsDomain (A ⧸ I)] in
/-- The operator `X 1` vanishes on a proper twist. -/
theorem IsRootOps.twist_one [FiniteDimensional k V] (hρ : IsRational ρ) (hr : 1 < p ^ r) {α : CharLattice k I} {hα : α ∈ rootSet I hT.isTorus} {N : ℕ}
    {X : ℕ → Module.End k (FrobTwist k p r V)} (h : IsRootOps hred hT (twistRep p r ρ) hα N X) : X 1 = 0 := by
  obtain ⟨M, Y, hY⟩ := exists_rootOps hred hT hρ hα
  ext v
  have h1 : ∀ a : k, twistRep p r ρ (rootPt I hred hT hα a) v =
      ∑ n ∈ Finset.range (M * p ^ r), a ^ n • (if p ^ r ∣ n then toTwist k p r (Y (n / p ^ r) (show V from v)) else 0) := fun a => by
    change toTwist k p r (ρ (rootPt I hred hT hα a) (show V from v)) = _
    rw [hY.rep_apply, map_sum]
    simp only [toTwist_smul, smul_ite, smul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ => n * p ^ r) (fun n hn => ?_) (fun n _ m _ hnm => ?_) (fun n hn => ?_) (fun n _ => ?_)
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hn) (by omega), Dvd.intro_left _ rfl⟩
    · exact Nat.eq_of_mul_eq_mul_right (by omega) hnm
    · obtain ⟨h2, m, rfl⟩ := Finset.mem_filter.1 hn
      refine ⟨m, Finset.mem_range.2 ?_, mul_comm _ _⟩
      rw [Finset.mem_range, mul_comm] at h2
      exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
    · rw [Nat.mul_div_cancel _ (by omega : 0 < p ^ r), pow_mul]
  rw [h.eq_of_forall h1 1]
  split_ifs with h2 h3
  · exact absurd (Nat.dvd_one.1 h3) (by omega)
  · rfl
  · rfl

end GroupScheme
end AlgebraicGeometry
