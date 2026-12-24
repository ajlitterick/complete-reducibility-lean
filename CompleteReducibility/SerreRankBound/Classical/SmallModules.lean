/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SimpleFactorIrreducible
import ReductiveReps.HighestWeight.Premet
import ReductiveReps.Isomorphism.SimplyConnectedCover
import ReductiveReps.SimpleFactors
import ReductiveReps.SL2.SLComodule
import ReductiveReps.SmallModules.Main
import ReductiveReps.Weights.RankOneSmall
import AlgGroups.Structure.SimpleFactors.FactorSimple

/-!
# Modules of small dimension for connected reductive groups

Let `G = Spec A` be a connected reductive group over an algebraically closed field of characteristic `p > 0`, and `V` a rational module of `G`.

* `Comodule.isSemisimpleRepresentation_of_finrank_le`: if `dim V ≤ p` then `V` is semisimple (J. C. Jantzen, *Low dimensional representations of reductive groups are
  semisimple*, in: Algebraic Groups and Lie Groups, Austral. Math. Soc. Lect. Ser. 9, Cambridge University Press 1997, 255-266, Proposition 3.2).
* `Comodule.isSemisimpleRepresentation_of_form`: if `p` is odd, `dim V < 2 p`, and `V` has a nondegenerate invariant bilinear form which is symmetric or alternating, then `V`
  is semisimple.

The form is necessary: `SL₂` has a module of dimension `p + 1` which is not semisimple.

## The proof

It is enough to prove that `V` is semisimple for each simple factor of `G`, and hence for the simply connected cover of the factor. If its rank is one, the assertions are
`RankOne.allSS` and `RankOne.isSemisimple_of_form`. If its rank is at least two and `p` is odd, all modules of dimension less than `2 p` are semisimple (`allSS_two_mul`).
If `p = 2` then `dim V ≤ 2`, and one uses that the simple factor is a perfect group.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

/-! ### Perfect groups -/

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- If a perfect group acts by commuting operators, the action is trivial. -/
theorem apply_eq_self_of_commute (hG : commutator G = ⊤) (hc : ∀ g h, Commute (ρ g) (ρ h)) (g : G) (v : V) : ρ g v = v := by
  have h1 : commutator G ≤ ρ.toHomUnits.ker := by
    rw [commutator_def]
    refine Subgroup.commutator_le.2 fun x _ y _ => MonoidHom.mem_ker.2 ?_
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Units.ext (hc x y)
  exact LinearMap.congr_fun (congrArg Units.val (MonoidHom.mem_ker.1 (h1 (hG ▸ Subgroup.mem_top g)))) v

/-- A perfect group acts trivially on a space of dimension one. -/
theorem apply_eq_self_of_finrank_eq_one (hG : commutator G = ⊤) (hV : Module.finrank k V = 1) (g : G) (v : V) : ρ g v = v := by
  refine ρ.apply_eq_self_of_commute hG (fun g h => LinearMap.ext fun w => ?_) g v
  obtain ⟨e, -, hsp⟩ := finrank_eq_one_iff'.1 hV
  obtain ⟨a, ha⟩ := hsp (ρ g e)
  obtain ⟨b, hb⟩ := hsp (ρ h e)
  obtain ⟨c, rfl⟩ := hsp w
  simp only [mul_apply_eq_comp, map_smul, ← ha, ← hb, smul_smul]
  congr 1; ring

/-- **Every module of dimension at most two of a perfect group is semisimple.** -/
theorem isSemisimpleRepresentation_of_perfect [FiniteDimensional k V] (hG : commutator G = ⊤) (hd : Module.finrank k V ≤ 2) : ρ.IsSemisimpleRepresentation := by
  refine ⟨fun U => ?_⟩
  set N := U.toSubmodule
  have hN : ∀ g, ∀ v ∈ N, ρ g v ∈ N := fun g v hv => U.apply_mem_toSubmodule g hv
  by_cases h0 : N = ⊥
  · rw [show U = ⊥ from Subrepresentation.toSubmodule_injective h0]; exact ⟨⊤, isCompl_bot_top⟩
  by_cases h1 : N = ⊤
  · rw [show U = ⊤ from Subrepresentation.toSubmodule_injective h1]; exact ⟨⊥, isCompl_top_bot⟩
  -- `N` and `V / N` have dimension one, so the operators commute
  have h2 : 0 < Module.finrank k N := Nat.pos_of_ne_zero fun h => h0 (Submodule.finrank_eq_zero.1 h)
  have h3 := Submodule.finrank_lt h1
  have h4 := Submodule.finrank_quotient_add_finrank N
  have t1 : ∀ g, ∀ v ∈ N, ρ g v = v := fun g v hv =>
    congrArg Subtype.val ((ρ.subrepresentation N hN).apply_eq_self_of_finrank_eq_one hG (by omega) g ⟨v, hv⟩)
  have t2 : ∀ g v, ρ g v - v ∈ N := fun g v => (Submodule.Quotient.eq N).1 ((ρ.quotient N hN).apply_eq_self_of_finrank_eq_one hG (by omega) g (N.mkQ v))
  have t3 := ρ.apply_eq_self_of_commute hG fun g h => LinearMap.ext fun v => by
    have e1 := t1 g _ (t2 h v)
    have e2 := t1 h _ (t2 g v)
    rw [map_sub] at e1 e2
    rw [mul_apply_eq_comp, mul_apply_eq_comp, sub_eq_iff_eq_add.1 e1, sub_eq_iff_eq_add.1 e2]; abel
  obtain ⟨M, hM⟩ := N.exists_isCompl
  refine ⟨⟨M, fun g v hv => (t3 g v).symm ▸ hv⟩, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hM ⊢
  exact ⟨Subrepresentation.toSubmodule_injective hM.1, Subrepresentation.toSubmodule_injective hM.2⟩

end Representation

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-! ### Rank one -/

/-- A semisimple group whose Dynkin type has rank one satisfies `RankOne`. -/
theorem IsSemisimpleGroup.exists_rankOne {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
    (hss : IsSemisimpleGroup I hred hT) {t : SimpleDynkinType} (ht : IsOfDynkinType I hred hT t) (h1 : t.rank = 1) : ∃ α, RankOne hred hT α := by
  obtain ⟨b, e, -⟩ := ht
  let i : b.support := e ⟨0, by omega⟩
  have hi : ∀ j ∈ b.support, j = i.1 := fun j hj => by
    obtain ⟨m, hm⟩ := e.surjective ⟨j, hj⟩
    rw [show m = ⟨0, by omega⟩ from Fin.ext (by omega)] at hm
    exact (congrArg Subtype.val hm).symm
  have hα : i.1.1 ∈ rootSet I hT.isTorus := i.1.2
  have hsub : AddSubmonoid.closure ((reductiveRootDatum I hred hT).root '' b.support) ≤ AddSubmonoid.multiples i.1.1 := by
    rw [AddSubmonoid.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [hi j hj]; exact AddSubmonoid.mem_multiples _
  have hor : ∀ β ∈ rootSet I hT.isTorus, β = i.1.1 ∨ β = -i.1.1 := fun β hβ => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, β = n • i.1.1 := by
      rcases b.root_mem_or_neg_mem ⟨β, hβ⟩ with h | h
      · obtain ⟨n, hn⟩ := hsub h
        exact ⟨n, by rw [natCast_zsmul]; exact hn.symm⟩
      · obtain ⟨n, hn⟩ := hsub h
        exact ⟨-n, by rw [neg_smul, natCast_zsmul]; exact neg_eq_iff_eq_neg.1 hn.symm⟩
    exact eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hα hβ one_ne_zero ((one_smul ℤ β).trans hn)
  refine ⟨i.1.1, hα, hor, fun μ hμ => hss μ fun j => ?_⟩
  have key : ∀ β (_ : β ∈ rootSet I hT.isTorus), (weylRootDatum I hred hT).coroot β μ = 0 := fun β hβ => by
    rcases hor β hβ with rfl | rfl
    · exact hμ
    · rw [coroot_neg_apply hα, hμ, neg_zero]
  exact key j.1 j.2

/-! ### Small modules -/

variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (p : ℕ) [Fact p.Prime] [CharP k p]

include p

/-- The two results of this file in one statement. -/
theorem Comodule.isSemisimpleRepresentation_of_small (hred : IsReductive k (Spec[k] A)) (ρ : Comodule k A V)
    (hV : Module.finrank k V ≤ p ∨ p ≠ 2 ∧ Module.finrank k V < 2 * p ∧
      ∃ f : LinearMap.BilinForm k V, f.Nondegenerate ∧ f.IsRefl ∧ ∀ g v w, f (ρ.rep g v) (ρ.rep g w) = f v w) : ρ.rep.IsSemisimpleRepresentation := by
  have hp : p.Prime := Fact.out
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  have := moduleFinite_charLattice I hT.isTorus
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  obtain ⟨b⟩ : Nonempty (reductiveRootDatum I hred hT).Base := nonempty_base_of_rootDatum _
  refine Comodule.isSemisimpleRepresentation_of_simpleFactors I hred hT ρ fun C => ?_
  -- it is enough to consider a homomorphism onto the simple factor
  have key : ∀ {B : Type u} [CommRing B] [HopfAlgebra k B] (q : (A ⧸ simpleFactorIdeal I hred hT C) →ₐc[k] B), Function.Surjective (kPointsPullHom (k := k) q) →
      ((ρ.push (Bialgebra.Quotient.mkBialgHom (R := k) (simpleFactorIdeal I hred hT C))).push q).rep.IsSemisimpleRepresentation →
      (ρ.rep.restrict (simpleFactorPoints I hred hT C)).IsSemisimpleRepresentation := fun q hq h => by
    refine h.of_same_operators (fun g => ?_) fun g => ?_
    · refine ⟨⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) _) (kPointsPullHom (k := k) q g), ?_⟩, ?_⟩
      · exact (killsIdeal_simpleFactorIdeal_iff I hred hT C _).1 (killsIdeal_kPointsPullHom_mk _ _)
      · rw [Comodule.rep_push, Comodule.rep_push]; rfl
    · obtain ⟨z, hz⟩ := exists_kPointsPullHom_mk_eq _ ((killsIdeal_simpleFactorIdeal_iff I hred hT C _).2 g.2)
      obtain ⟨y, rfl⟩ := hq z
      refine ⟨y, ?_⟩
      rw [Comodule.rep_push, Comodule.rep_push]; exact congrArg ρ.rep hz
  obtain ⟨hredC, T, _, _, hTC, hss, hcan, hty⟩ := exists_isSemisimpleGroup_simpleFactor I hred hT b C
  obtain ⟨B, _, _, _, _, hredB, J, _, _, hJ, q, _, hq⟩ := centralIsogenyFromSimplyConnected k _ hredC T hTC hss
  have hqs := kPointsPullHom_surjective_of_injective (k := k) q hq.2.1
  have hrat := ((ρ.push (Bialgebra.Quotient.mkBialgHom (R := k) (simpleFactorIdeal I hred hT C))).push q).isRational_rep
  rcases Nat.eq_or_lt_of_le (SimpleDynkinType.rank_pos_of_isCanonical hcan) with h1 | h1
  · -- rank one
    obtain ⟨α, hα⟩ := hq.2.2.1.isSemisimpleGroup.exists_rankOne (hq.isOfDynkinType hty) h1.symm
    refine key q hqs ?_
    rcases hV with hV | ⟨-, hV, f, hf, hr, hinv⟩
    · exact hα.allSS p _ _ hrat (by omega)
    · exact hα.isSemisimple_of_form p hrat (fun g v w => by rw [Comodule.rep_push, Comodule.rep_push]; exact hinv _ v w) hf hr hV
  · by_cases hp2 : p = 2
    · refine key (BialgHom.id k _) Function.surjective_id (Representation.isSemisimpleRepresentation_of_perfect _ (derivedPoints_simpleFactor_eq_top I hred hT C) ?_)
      omega
    · exact key q hqs (allSS_two_mul p hp2 hq.2.2.1 (hq.isOfDynkinType hty) hcan h1 _ _ hrat (by have := hp.pos; omega))

/-- **Every module of dimension at most `p` of a connected reductive group is semisimple.** -/
theorem Comodule.isSemisimpleRepresentation_of_finrank_le (hred : IsReductive k (Spec[k] A)) (ρ : Comodule k A V) (hV : Module.finrank k V ≤ p) :
    ρ.rep.IsSemisimpleRepresentation :=
  ρ.isSemisimpleRepresentation_of_small p hred (.inl hV)

/-- **Every module of dimension less than `2 p` with a nondegenerate invariant form is semisimple**, for a connected reductive group in odd characteristic `p`. -/
theorem Comodule.isSemisimpleRepresentation_of_form (hp2 : p ≠ 2) (hred : IsReductive k (Spec[k] A)) (ρ : Comodule k A V) (hV : Module.finrank k V < 2 * p)
    {f : LinearMap.BilinForm k V} (hf : f.Nondegenerate) (hr : f.IsRefl) (hinv : ∀ g v w, f (ρ.rep g v) (ρ.rep g w) = f v w) : ρ.rep.IsSemisimpleRepresentation :=
  ρ.isSemisimpleRepresentation_of_small p hred (.inr ⟨hp2, hV, f, hf, hr, hinv⟩)

end GroupScheme
end AlgebraicGeometry
