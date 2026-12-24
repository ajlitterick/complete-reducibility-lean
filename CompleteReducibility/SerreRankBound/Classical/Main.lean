/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.ClassicalCommutingCR
import CompleteReducibility.SerreRankBound.Classical.Isogeny
import CompleteReducibility.SerreRankBound.Classical.SmallModules

/-!
# Connected reductive subgroups of classical groups, in characteristic larger than the rank

* `isGCompletelyReducible_of_isClassical_of_rank_lt`: **let `G` be a connected reductive group of type `A_r`, `B_r`, `C_r` or `D_r` over an algebraically closed field of
  characteristic `p`. If `p > r`, then every connected reductive subgroup of `G` is `G`-completely reducible.** The group `G` need not be simply connected, and it may have a
  central torus.
* `isGCompletelyReducible_imagePoints_of_isClassical_of_rank_lt`: the same for a subgroup which is given by a closed immersion.
* `reductiveSubgroupsGCR_of_simpleFactorType`: the same for connected reductive groups `G` with several simple factors, if all are of classical type and of rank less than `p`.

This is the case of connected subgroups of classical groups in J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki, Exposé 932, Astérisque 299 (2005), Théorème 4.4. Serre
attributes it to J. C. Jantzen for type `A` and to G. J. McNinch for the types `B`, `C` and `D`, where it is a statement on self-dual modules of dimension less than `2 p`. For the
images of `SL₂` in groups of exceptional type see `CompleteReducibility.SerreRankBound.Main`.

## The proof

By `CompleteReducibility.SerreRankBound.Classical.Isogeny` one can replace `G` by any semisimple group of the same type, so let `G` be `SL(V)`, `Sp(V)` or `SO(V)`. For `p ≠ 2`,
and for `SL(V)` in every characteristic, a closed subgroup of `G` is `G`-completely reducible if and only if `V` is a semisimple module for it
(M. Bate, B. Martin and G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005), Example 3.23). Let `Y` be a connected reductive subgroup of `G`.

* In type `A_r`, `dim V = r + 1 ≤ p`. All modules of dimension at most `p` of `Y` are semisimple.
* In the types `B_r`, `C_r`, `D_r`, `p` is odd and `dim V ≤ 2 r + 1 < 2 p`. As `V` has a nondegenerate form which is invariant under `Y`, it is semisimple.

The statements on modules are in `CompleteReducibility.SerreRankBound.Classical.SmallModules`.
-/

open CategoryTheory AlgebraicGeometry WithConv ClassicalForms
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound

variable {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p

/-! ### `SL(V)`, `Sp(V)` and `SO(V)` -/

section Natural

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Let `G` be a closed subgroup of `GL_n` in which complete reducibility is semisimplicity on `k^n`. If `n ≤ p`, or if `p` is odd, `n < 2 p`, and `G` preserves a nondegenerate
form, then all connected reductive subgroups of `G` are completely reducible. -/
theorem reductiveSubgroupsGCR_of_isSemisimple_iff (I : Ideal (GLHopf k n)) [I.IsHopfIdeal k]
    (h : ∀ (K' : Ideal (GLHopf k n ⧸ I)) [K'.IsHopfIdeal k],
      IsCRInClosed k n I K' ↔ (GL.representation k (pullMatrixGroup k n I K')).IsSemisimpleRepresentation)
    (hn : Fintype.card n ≤ p ∨ p ≠ 2 ∧ Fintype.card n < 2 * p ∧ ∃ f : LinearMap.BilinForm k (n → k), f.Nondegenerate ∧ f.IsRefl ∧
      ∀ x : WithConv (GLHopf k n →ₐ[k] k), KillsIdeal k (GLHopf k n) I x → FormsCR.Isom f (pointMatrix x)) :
    ReductiveSubgroupsGCR k (GLHopf k n ⧸ I) := by
  intro K' _ _ hK'
  have : IsDomain ((GLHopf k n ⧸ I) ⧸ K') := Ideal.Quotient.isDomain K'
  refine (h K').2 ?_
  let q : GLHopf k n →ₐc[k] ((GLHopf k n ⧸ I) ⧸ K') := (Bialgebra.Quotient.mkBialgHom (R := k) K').comp (Bialgebra.Quotient.mkBialgHom (R := k) I)
  have hss : (stdRep q).IsSemisimpleRepresentation := by
    refine (stdComodule q).isSemisimpleRepresentation_of_small p hK' ?_
    rw [Module.finrank_fintype_fun_eq_card]
    refine hn.imp_right fun ⟨h1, h2, f, hf, hr, hinv⟩ => ⟨h1, h2, f, hf, hr, fun g v w => ?_⟩
    rw [stdRep_eq_mulVec, stdRep_eq_mulVec]
    exact hinv (kPointsPullHom (k := k) q g) (killsIdeal_kPointsPullHom_mk I (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K') g)) v w
  refine hss.of_same_operators (fun g => ?_) ?_
  · exact ⟨⟨_, ⟨_, ⟨_, (mem_killSubgroup_iff _ _).2 (killsIdeal_kPointsPullHom_mk K' g), rfl⟩, rfl⟩⟩, LinearMap.ext fun v => (stdRep_eq_mulVec q g v).symm⟩
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
    obtain ⟨g, rfl⟩ := exists_kPointsPullHom_mk_eq K' ((mem_killSubgroup_iff _ _).1 hy)
    exact ⟨g, LinearMap.ext fun v => stdRep_eq_mulVec q g v⟩

/-- `SL_n`, `n ≤ p`. -/
theorem reductiveSubgroupsGCR_sl {n : ℕ} (hn : n ≤ p) : ReductiveSubgroupsGCR k (GLHopf k (Fin n) ⧸ slGroupIdeal k (Fin n)) :=
  reductiveSubgroupsGCR_of_isSemisimple_iff p _ (fun K' _ => SpecialLinear.isCRInClosed_slGroupIdeal_iff K') (.inl (by rwa [Fintype.card_fin]))

/-- `Sp(V)`, `p` odd and `dim V < 2 p`. -/
theorem reductiveSubgroupsGCR_sp (hp2 : p ≠ 2) (hn : Fintype.card n < 2 * p) {ω : LinearMap.BilinForm k (n → k)} (hω : ω.IsAlt) (hnd : ω.Nondegenerate) :
    ReductiveSubgroupsGCR k (GLHopf k n ⧸ spIdeal k n ω) :=
  reductiveSubgroupsGCR_of_isSemisimple_iff p _
    (fun K' _ => FormsCR.isCRInClosed_spIdeal_iff (FormsCR.two_ne_zero_of_ringChar (by rwa [ringChar.eq k p])) ω hω hnd K')
    (.inr ⟨hp2, hn, ω, hnd, hω.isRefl, FormsCR.isom_of_kills_spIdeal ω⟩)

/-- `SO(V)`, `p` odd and `dim V < 2 p`. -/
theorem reductiveSubgroupsGCR_so (hp2 : p ≠ 2) (hn : Fintype.card n < 2 * p) {q : QuadraticForm k (n → k)} (hnd : q.polarBilin.Nondegenerate) :
    ReductiveSubgroupsGCR k (GLHopf k n ⧸ soIdeal k n q) :=
  reductiveSubgroupsGCR_of_isSemisimple_iff p _
    (fun K' _ => FormsCR.isCRInClosed_soIdeal_iff (FormsCR.two_ne_zero_of_ringChar (by rwa [ringChar.eq k p])) q hnd K')
    (.inr ⟨hp2, hn, q.polarBilin, hnd, fun x y h => (QuadraticMap.polar_comm q y x).trans h, FormsCR.isom_of_kills_soIdeal q⟩)

end Natural

/-! ### Semisimple groups of classical type -/

section Models

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I} (hss : IsSemisimpleGroup I hred hT) {r : ℕ}

include hss

/-- Type `A_r`: the group `SL_{r + 1}`. -/
theorem reductiveSubgroupsGCR_of_typeA (hr : r < p) (ht : IsOfDynkinType I hred hT (.A r)) : ReductiveSubgroupsGCR k A :=
  .of_sameType (isSimplyConnected_sl k r).isSemisimpleGroup (isOfDynkinType_sl k r) hss ht (reductiveSubgroupsGCR_sl p hr)

/-- Type `B_r`: the group `SO_{2 r + 1}`. -/
theorem reductiveSubgroupsGCR_of_typeB (hr2 : 2 ≤ r) (hr : r < p) (ht : IsOfDynkinType I hred hT (.B r)) : ReductiveSubgroupsGCR k A := by
  have hq := qB_nonsingular (Fin r) k
  have h2 : (2 : k) ≠ 0 := FormsCR.two_ne_zero_of_ringChar (by rw [ringChar.eq k p]; omega)
  have hc : Fintype.card (Option (Fin r ⊕ Fin r)) = 2 * r + 1 := by simp; omega
  obtain ⟨J, hJ⟩ := exists_isMaxTorusIdeal (k := k) (GLHopf k _ ⧸ soIdeal k _ (qB (Fin r) k))
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  obtain ⟨φ, -⟩ := exists_charLattice_equiv_so_odd hq hc hJ
  have h3 := isOfDynkinType_so_odd hq hc (by omega) hJ
  exact .of_sameType (isSemisimpleGroup_of_finrank h3 φ) h3 hss ht
    (reductiveSubgroupsGCR_so p (by omega) (by omega) (polarBilin_nondegenerate_of_isNonsingular h2 hq))

/-- Type `C_r`: the group `Sp_{2 r}`. -/
theorem reductiveSubgroupsGCR_of_typeC (hr2 : 2 ≤ r) (hr : r < p) (ht : IsOfDynkinType I hred hT (.C r)) : ReductiveSubgroupsGCR k A := by
  have hω : (ωStd (Fin r) k).IsAlt := ωStd_isAlt r
  have hnd : (ωStd (Fin r) k).Nondegenerate := ⟨fun x hx => ωStd_separating r hx, fun x hx => ωStd_separating r fun y => hω.isRefl _ _ (hx y)⟩
  have hc : Fintype.card (Fin r ⊕ Fin r) = 2 * r := by simp; omega
  have := isDomain_sp hω hnd
  obtain ⟨J, hJ⟩ := exists_isMaxTorusIdeal (k := k) (GLHopf k _ ⧸ spIdeal k _ (ωStd (Fin r) k))
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  exact .of_sameType (isSimplyConnected_sp_of_card hω hnd hc (by omega) hJ).isSemisimpleGroup (isOfDynkinType_sp_of_card hω hnd hc (by omega) hJ) hss ht
    (reductiveSubgroupsGCR_sp p (by omega) (by omega) hω hnd)

/-- Type `D_r`: the group `SO_{2 r}`. -/
theorem reductiveSubgroupsGCR_of_typeD (hr2 : 2 ≤ r) (hr : r < p) (ht : IsOfDynkinType I hred hT (.D r)) : ReductiveSubgroupsGCR k A := by
  have hq := qD_nonsingular (Fin r) k
  have h2 : (2 : k) ≠ 0 := FormsCR.two_ne_zero_of_ringChar (by rw [ringChar.eq k p]; omega)
  have hc : Fintype.card (Fin r ⊕ Fin r) = 2 * r := by simp; omega
  obtain ⟨J, hJ⟩ := exists_isMaxTorusIdeal (k := k) (GLHopf k _ ⧸ soIdeal k _ (qD (Fin r) k))
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  obtain ⟨φ, -⟩ := exists_charLattice_equiv_so_even hq hc hJ
  have h3 := isOfDynkinType_so_even hq hc hr2 hJ
  exact .of_sameType (isSemisimpleGroup_of_finrank h3 φ) h3 hss ht
    (reductiveSubgroupsGCR_so p (by omega) (by omega) (polarBilin_nondegenerate_of_isNonsingular h2 hq))

/-- **Semisimple groups with irreducible root system of classical type**, of rank less than `p`. -/
theorem reductiveSubgroupsGCR_of_isClassical {t : SimpleDynkinType} (ht : IsOfDynkinType I hred hT t) (hcan : t.IsCanonical) (hcl : t.IsClassical)
    (hp : t.rank < p) : ReductiveSubgroupsGCR k A := by
  cases t with
  | A r => exact reductiveSubgroupsGCR_of_typeA p hss hp ht
  | B r => exact reductiveSubgroupsGCR_of_typeB p hss hcan hp ht
  | C r => exact reductiveSubgroupsGCR_of_typeC p hss (le_trans (by norm_num) (show 3 ≤ r from hcan)) hp ht
  | D r => exact reductiveSubgroupsGCR_of_typeD p hss (le_trans (by norm_num) (show 4 ≤ r from hcan)) hp ht
  | G2 | F4 | E6 | E7 | E8 => exact hcl.elim

end Models

/-! ### Connected reductive groups -/

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)

/-- **Connected reductive groups whose simple factors are of classical type and of rank less than `p`**: all connected reductive subgroups are completely reducible. -/
theorem reductiveSubgroupsGCR_of_simpleFactorType (b : (reductiveRootDatum I hred hT).Base)
    (h : ∀ C, (simpleFactorType I hred hT b C).IsClassical ∧ (simpleFactorType I hred hT b C).rank < p) : ReductiveSubgroupsGCR k A := by
  refine .of_simpleFactors I hred hT fun C => ?_
  obtain ⟨_, T, _, _, _, hss, hcan, hty⟩ := exists_isSemisimpleGroup_simpleFactor I hred hT b C
  exact reductiveSubgroupsGCR_of_isClassical p hss hty hcan (h C).1 (h C).2

variable {p} {t : SimpleDynkinType} (ht : t.IsCanonical) (hcl : t.IsClassical) (hp : t.rank < p)

include ht hcl hp

/-- **Connected reductive subgroups of classical groups** (J.-P. Serre, *Complète réductibilité*, Astérisque 299 (2005), Théorème 4.4, for connected subgroups of classical groups).
Let `G = Spec A` be a connected reductive group of type `t`, one of `A_r` (`r ≥ 1`), `B_r` (`r ≥ 2`), `C_r` (`r ≥ 3`), `D_r` (`r ≥ 4`), over an algebraically closed field of
characteristic `p`, and suppose that `p > r`. Then every connected reductive subgroup `Y` of `G` is `G`-completely reducible.

The natural module of the corresponding group `SL(V)`, `Sp(V)` or `SO(V)` has dimension at most `p`, or it has dimension less than `2 p` and a nondegenerate form. Such a module is
semisimple for every connected reductive subgroup. -/
theorem isGCompletelyReducible_of_isClassical_of_rank_lt (hty : IsOfDynkinType I hred hT t) {Y : Subgroup (WithConv (A →ₐ[k] k))}
    (hY : IsConnectedClosedPoints Y) (hYr : IsReductive k (Spec[k] (A ⧸ vanishingIdeal k A Y))) :
    IsGCompletelyReducible k A (Y.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  obtain ⟨b, -, hb⟩ := hty.exists_base_simpleFactorType_eq ht
  exact (reductiveSubgroupsGCR_of_simpleFactorType p hred I hT b fun C => by rw [hb]; exact ⟨hcl, hp⟩).apply_points hY hYr

omit [IsDomain A] in
/-- The same for a subgroup `Spec C` of `Spec A` which is given by a surjective map `f : A → C`. -/
theorem isGCompletelyReducible_imagePoints_of_isClassical_of_rank_lt (hA : IsConnectedReductiveOfType k A t) {C : Type u} [CommRing C] [HopfAlgebra k C]
    [IsDomain C] {f : A →ₐc[k] C} (hf : Function.Surjective f) (hC : IsReductive k (Spec[k] C)) : IsGCompletelyReducible k A (imagePoints k f ⊤) := by
  obtain ⟨_, hred, I, _, _, hT, hty⟩ := hA
  obtain ⟨b, -, hb⟩ := hty.exists_base_simpleFactorType_eq ht
  exact (reductiveSubgroupsGCR_of_simpleFactorType p hred I hT b fun C => by rw [hb]; exact ⟨hcl, hp⟩).apply_imagePoints hf hC

end SerreRankBound
end GroupScheme
end AlgebraicGeometry
