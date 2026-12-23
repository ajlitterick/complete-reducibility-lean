/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.DimRootBound
import AlgGroups.Structure.Tori.TorusIndependenceSemisimple
import AlgGroups.Structure.Levi.LeviRootDatum

/-!
# Reductive subgroups of rank two of the groups of type `A₂` and `B₂`

Let `M` be a semisimple group of type `A₂` or `B₂`, in any characteristic, and let `K ≤ M` be a
closed connected reductive subgroup. If the root system of `K` contains two roots which are neither
proportional nor orthogonal, then `K = M`.

The two roots are linearly independent, so `K` contains a maximal torus `T` of `M`, and `Φ(K, T)` is
a subset of `Φ(M, T)` stable under the reflections in its members. In types `A₂` and `B₂` two roots
which are neither proportional nor orthogonal generate the whole root system under reflections: two
non-proportional roots of the same length in type `B₂` are orthogonal, so one is long and the other
is short. (This fails in type `G₂`, where the long roots form a subsystem of type `A₂`.)

* `RootPairing.Base.mem_of_reflection_closed_of_rankTwo`: the statement on root data.
* `eq_bot_of_rankTwo_of_maxTorus_le`: `T ≤ K ≤ M` with `T` a maximal torus of `M`.
* `eq_bot_of_rankTwo_of_roots`: `K ≤ M` with `M` semisimple, `T` not mentioned.
* `eq_bot_of_rankTwo_of_simpleFactorType_rank`: `K ≤ M` with a simple factor of rank at least `2`.
-/

open CategoryTheory AlgebraicGeometry RootPairing

universe u

/-! ### Root data of type `A₂` and `B₂` -/

namespace RootPairing.Base

/-- `(x, y, p, q)` stands for a root `α = x a + y b` with `⟨a, α^∨⟩ = p` and `⟨b, α^∨⟩ = q`, where
`a, b` are the simple roots. -/
private abbrev Vec := ℤ × ℤ × ℤ × ℤ

/-- The pairing `⟨v, w^∨⟩`. -/
private def vpair (v w : Vec) : ℤ := v.1 * w.2.2.1 + v.2.1 * w.2.2.2

/-- The reflection `s_w v`. -/
private def vrefl (w v : Vec) : Vec :=
  (v.1 - vpair v w * w.1, v.2.1 - vpair v w * w.2.1,
    v.2.2.1 - w.2.2.1 * vpair w v, v.2.2.2 - w.2.2.2 * vpair w v)

/-- One step of the closure under reflections. -/
private def vstep (S : Finset Vec) : Finset Vec := S ∪ (S ×ˢ S).image fun x => vrefl x.1 x.2

/-- The roots of `A₂`. -/
private def rootsA2 : Finset Vec :=
  {(1, 0, 2, -1), (0, 1, -1, 2), (1, 1, 1, 1), (-1, 0, -2, 1), (0, -1, 1, -2), (-1, -1, -1, -1)}

/-- The roots of `B₂` (`a` long, `b` short). -/
private def rootsB2 : Finset Vec :=
  {(1, 0, 2, -1), (0, 1, -2, 2), (1, 1, 2, 0), (1, 2, 0, 1),
    (-1, 0, -2, 1), (0, -1, 2, -2), (-1, -1, -2, 0), (-1, -2, 0, -1)}

private lemma rootsA2_spec :
    (∀ v ∈ rootsA2, ∀ w ∈ rootsA2, vrefl w v ∈ rootsA2) ∧
    ∀ v ∈ rootsA2, ∀ w ∈ rootsA2, vpair v w ≠ 0 → ¬ (v.1 = w.1 ∧ v.2.1 = w.2.1) →
      ¬ (v.1 = -w.1 ∧ v.2.1 = -w.2.1) → rootsA2 ⊆ vstep (vstep (vstep {v, w})) := by
  constructor <;> decide +kernel

private lemma rootsB2_spec :
    (∀ v ∈ rootsB2, ∀ w ∈ rootsB2, vrefl w v ∈ rootsB2) ∧
    ∀ v ∈ rootsB2, ∀ w ∈ rootsB2, vpair v w ≠ 0 → ¬ (v.1 = w.1 ∧ v.2.1 = w.2.1) →
      ¬ (v.1 = -w.1 ∧ v.2.1 = -w.2.1) → rootsB2 ⊆ vstep (vstep (vstep {v, w})) := by
  constructor <;> decide +kernel

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- `v` describes the root `i` in terms of the roots `a, b`. -/
private def IsVec (P : RootDatum ι X Y) (a b : ι) (v : Vec) (i : ι) : Prop :=
  P.root i = v.1 • P.root a + v.2.1 • P.root b ∧ P.pairing a i = v.2.2.1 ∧ P.pairing b i = v.2.2.2

private lemma IsVec.pairing {P : RootDatum ι X Y} {a b i j : ι} {v w : Vec}
    (hi : IsVec P a b v i) (hj : IsVec P a b w j) : P.pairing i j = vpair v w := by
  rw [← root_coroot_eq_pairing, hi.1, map_add, map_zsmul, map_zsmul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, root_coroot_eq_pairing, root_coroot_eq_pairing,
    hj.2.1, hj.2.2, smul_eq_mul, smul_eq_mul]
  rfl

/-- The pairing of `a` with the reflection `s_j(i)`. -/
lemma pairing_reflectionPerm_right {P : RootDatum ι X Y} (a i j : ι) :
    P.pairing a (P.reflectionPerm j i) = P.pairing a i - P.pairing a j * P.pairing j i := by
  rw [pairing_reflectionPerm, ← root_coroot_eq_pairing, root_reflectionPerm, reflection_apply_root,
    map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, root_coroot_eq_pairing,
    root_coroot_eq_pairing, smul_eq_mul]

private lemma IsVec.refl {P : RootDatum ι X Y} {a b i j : ι} {v w : Vec}
    (hi : IsVec P a b v i) (hj : IsVec P a b w j) :
    IsVec P a b (vrefl w v) (P.reflectionPerm j i) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [root_reflectionPerm, reflection_apply_root, hi.pairing hj, hi.1, hj.1]
    simp only [vrefl]
    module
  · rw [pairing_reflectionPerm_right, hj.pairing hi, hi.2.1, hj.2.1]
    rfl
  · rw [pairing_reflectionPerm_right, hj.pairing hi, hi.2.2, hj.2.2]
    rfl

private lemma forall_mem_vstep {P : RootDatum ι X Y} {a b : ι} {Ψ : Set ι}
    (hcl : ∀ i ∈ Ψ, ∀ j ∈ Ψ, P.reflectionPerm j i ∈ Ψ) {S : Finset Vec}
    (hS : ∀ v ∈ S, ∃ i ∈ Ψ, IsVec P a b v i) : ∀ v ∈ vstep S, ∃ i ∈ Ψ, IsVec P a b v i := by
  intro v hv
  rw [vstep, Finset.mem_union, Finset.mem_image] at hv
  rcases hv with hv | ⟨⟨w, v'⟩, h, rfl⟩
  · exact hS v hv
  · rw [Finset.mem_product] at h
    obtain ⟨j, hj, hjv⟩ := hS _ h.1
    obtain ⟨i, hi, hiv⟩ := hS _ h.2
    exact ⟨_, hcl i hi j hj, hiv.refl hjv⟩

private lemma mem_of_closed_of_table [Finite ι] {P : RootDatum ι X Y} [P.IsReduced] (b : P.Base)
    (e : Fin 2 ≃ b.support) (T : Finset Vec)
    {p q : ℤ} (hp : P.pairing (e 1) (e 0) = p) (hq : P.pairing (e 0) (e 1) = q)
    (h0 : (1, 0, 2, p) ∈ T) (h1 : (0, 1, q, 2) ∈ T)
    (hT : ∀ v ∈ T, ∀ w ∈ T, vrefl w v ∈ T)
    (hgen : ∀ v ∈ T, ∀ w ∈ T, vpair v w ≠ 0 → ¬ (v.1 = w.1 ∧ v.2.1 = w.2.1) →
      ¬ (v.1 = -w.1 ∧ v.2.1 = -w.2.1) → T ⊆ vstep (vstep (vstep {v, w})))
    (Ψ : Set ι) (hcl : ∀ i ∈ Ψ, ∀ j ∈ Ψ, P.reflectionPerm j i ∈ Ψ) {i j : ι} (hi : i ∈ Ψ)
    (hj : j ∈ Ψ) (hij : P.pairing i j ≠ 0) (hne : P.root i ≠ P.root j)
    (hne' : P.root i ≠ -P.root j) (l : ι) : l ∈ Ψ := by
  set x : ι := ((e 0 : b.support) : ι)
  set y : ι := ((e 1 : b.support) : ι)
  have hx : IsVec P x y (1, 0, 2, p) x := ⟨by simp, by simp, hp⟩
  have hy : IsVec P x y (0, 1, q, 2) y := ⟨by simp, hq, by simp⟩
  have hsimple : ∀ m ∈ b.support, ∃ v ∈ T, IsVec P x y v m := by
    intro m hm
    obtain ⟨s, hs⟩ := e.surjective ⟨m, hm⟩
    have hs' : m = e s := by rw [hs]
    subst hs'
    fin_cases s
    · exact ⟨_, h0, hx⟩
    · exact ⟨_, h1, hy⟩
  have hall : ∀ m, ∃ v ∈ T, IsVec P x y v m := by
    intro m
    refine b.induction_reflect m ?_ hsimple ?_
    · rintro m ⟨v, hv, hm⟩
      exact ⟨_, hT v hv v hv, hm.refl hm⟩
    · rintro m n ⟨v, hv, hm⟩ hn
      obtain ⟨w, hw, hn⟩ := hsimple n hn
      exact ⟨_, hT v hv w hw, hm.refl hn⟩
  obtain ⟨v, hv, hiv⟩ := hall i
  obtain ⟨w, hw, hjw⟩ := hall j
  obtain ⟨z, hz, hlz⟩ := hall l
  have hsub := hgen v hv w hw (by rwa [← hiv.pairing hjw])
    (fun h => hne (by rw [hiv.1, hjw.1, h.1, h.2]))
    (fun h => hne' (by rw [hiv.1, hjw.1, h.1, h.2]; module)) hz
  have hbase : ∀ u ∈ ({v, w} : Finset Vec), ∃ m ∈ Ψ, IsVec P x y u m := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨i, hi, hiv⟩
    · exact ⟨j, hj, hjw⟩
  obtain ⟨m, hm, hmz⟩ := forall_mem_vstep hcl
    (forall_mem_vstep hcl (forall_mem_vstep hcl hbase)) z hsub
  have : l = m := P.root.injective (by rw [hlz.1, hmz.1])
  rwa [this]

/-- **Two roots generate `A₂` and `B₂`.** Let `P` be a root datum of type `A₂` or `B₂` and `Ψ` a set
of roots stable under the reflections in its members. If `Ψ` contains two roots which are neither
proportional nor orthogonal, then `Ψ` consists of all roots. -/
theorem mem_of_reflection_closed_of_rankTwo [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) {t : AlgebraicGeometry.GroupScheme.SimpleDynkinType} (ht : t = .A 2 ∨ t = .B 2)
    (e : Fin t.rank ≃ b.support) (he : b.cartanMatrix.submatrix e e = t.cartanMatrix)
    (Ψ : Set ι) (hcl : ∀ i ∈ Ψ, ∀ j ∈ Ψ, P.reflectionPerm j i ∈ Ψ) {i j : ι} (hi : i ∈ Ψ)
    (hj : j ∈ Ψ) (hij : P.pairing i j ≠ 0) (hne : P.root i ≠ P.root j)
    (hne' : P.root i ≠ -P.root j) (l : ι) : l ∈ Ψ := by
  have hp : ∀ s u, P.pairing (e s) (e u) = t.cartanMatrix s u := fun s u => by
    rw [← he]; exact (P.algebraMap_pairingIn ℤ _ _).symm
  rcases ht with rfl | rfl
  · exact mem_of_closed_of_table (p := -1) (q := -1) b e rootsA2
      ((hp _ _).trans (by decide +kernel)) ((hp _ _).trans (by decide +kernel)) (by decide)
      (by decide) rootsA2_spec.1 rootsA2_spec.2 Ψ hcl hi hj hij hne hne' l
  · exact mem_of_closed_of_table (p := -1) (q := -2) b e rootsB2
      ((hp _ _).trans (by decide +kernel)) ((hp _ _).trans (by decide +kernel)) (by decide)
      (by decide) rootsB2_spec.1 rootsB2_spec.2 Ψ hcl hi hj hij hne hne' l

end RootPairing.Base

/-! ### Subgroups -/

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
variable (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]

/-- `dim G ≤ dim T + |Φ(G, T)|` for `G` connected reductive. -/
theorem algDim_le_add_ncard_rootSet (hred : IsReductive k (Spec[k] A))
    (hT : IsMaxTorusIdeal k A I) :
    algDim A ≤ algDim (A ⧸ I) + (rootSet I hT.isTorus).ncard := by
  classical
  have hfin := finite_rootSet I hT.isTorus
  have : Module.Finite k (PointDerivation k A) := inferInstance
  have htop : (⊤ : Submodule k (PointDerivation k A)) ≤ pdWeightSpace I hT.isTorus 0 ⊔
      hfin.toFinset.sup (fun α => pdWeightSpace I hT.isTorus α) := by
    rw [← iSup_pdWeightSpace I hT.isTorus]
    refine iSup_le fun α => ?_
    by_cases h0 : α = 0
    · subst h0; exact le_sup_left
    by_cases hb : pdWeightSpace I hT.isTorus α = ⊥
    · rw [hb]; exact bot_le
    · exact le_sup_of_le_right (Finset.le_sup (f := fun α => pdWeightSpace I hT.isTorus α)
        (hfin.mem_toFinset.mpr ⟨h0, hb⟩))
  have h1 : ∀ s : Finset (CharLattice k I), Module.finrank k
      ↥(s.sup (fun α => pdWeightSpace I hT.isTorus α)) ≤
        ∑ α ∈ s, Module.finrank k (pdWeightSpace I hT.isTorus α) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)
  have h2 : ∑ α ∈ hfin.toFinset, Module.finrank k (pdWeightSpace I hT.isTorus α) =
      (rootSet I hT.isTorus).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun α hα =>
      finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT α (hfin.mem_toFinset.mp hα)
  have h0 : Module.finrank k (pdWeightSpace I hT.isTorus 0) = algDim (A ⧸ I) := by
    rw [pdWeightSpace_zero_of_isReductive I hred hT,
      ← algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I),
      (pointDerivationQuotEquiv (k := k) I).finrank_eq]
  have h3 := Submodule.finrank_mono htop
  rw [finrank_top, algDim_eq_finrank_pointDerivation (k := k) (A := A)] at h3
  have h4 := Submodule.finrank_add_le_finrank_add_finrank (pdWeightSpace I hT.isTorus 0)
    (hfin.toFinset.sup (fun α => pdWeightSpace I hT.isTorus α))
  have h5 := h1 hfin.toFinset
  omega

/-- **Reductive subgroups containing a maximal torus, types `A₂` and `B₂`.** Let `M` be connected
reductive of type `A₂` or `B₂` with maximal torus `T`, and `K = Spec (A ⧸ J)` a closed connected
reductive subgroup containing `T`. If `Φ(K, T)` contains two roots `γ, δ` which are neither
proportional nor orthogonal, then `K = M`. (Here `S` is the ideal of `T` in `k[K]`.) -/
theorem eq_bot_of_rankTwo_of_maxTorus_le {t : SimpleDynkinType} (ht : t = .A 2 ∨ t = .B 2)
    (hty : IsOfDynkinType I hred hT t) (hJI : J ≤ I)
    (hredJ : IsReductive k (Spec[k] (A ⧸ J)))
    (S : Ideal (A ⧸ J)) [S.IsHopfIdeal k] [IsDomain ((A ⧸ J) ⧸ S)]
    (hS : IsMaxTorusIdeal k (A ⧸ J) S) (hSI : S = I.map (Ideal.Quotient.mk J))
    {γ δ : CharLattice k S} (hγ : γ ∈ rootSet S hS.isTorus) (hδ : δ ∈ rootSet S hS.isTorus)
    (h0 : (weylRootDatum S hredJ hS).coroot δ γ ≠ 0) (hne : γ ≠ δ) (hne' : γ ≠ -δ) : J = ⊥ := by
  subst hSI
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  let eChar := subquotCharEquiv (k := k) J I hJI
  have hprops := (subquotWeylIncl_properties (k := k) J I hJI hred hredJ hT hS).2.2.2.1
  have hmem : ∀ {ν}, ν ∈ rootSet _ hS.isTorus → eChar ν ∈ rootSet I hT.isTorus :=
    fun {ν} hν => (hprops ν hν).choose
  have hcor : ∀ {ν}, ν ∈ rootSet _ hS.isTorus → ∀ x,
      (weylRootDatum I hred hT).coroot (eChar ν) (eChar x) =
        (weylRootDatum _ hredJ hS).coroot ν x := by
    intro ν hν x
    obtain ⟨-, -, h⟩ := hprops ν hν
    have h' := DFunLike.congr_fun h (eChar x)
    refine h'.symm.trans ?_
    change (weylRootDatum _ hredJ hS).coroot ν (eChar.symm (eChar x)) = _
    rw [eChar.symm_apply_apply]
  -- `Φ(K, T)` as a set of roots of `M`
  let Ψ : Set (rootSet I hT.isTorus) := {i | eChar.symm i.1 ∈ rootSet _ hS.isTorus}
  have hcl : ∀ i ∈ Ψ, ∀ j ∈ Ψ, (reductiveRootDatum I hred hT).reflectionPerm j i ∈ Ψ := by
    intro i hi j hj
    have h1 : ((reductiveRootDatum I hred hT).reflectionPerm j i).1 =
        i.1 - (weylRootDatum I hred hT).coroot j.1 i.1 • j.1 := by
      have := RootPairing.root_reflectionPerm (reductiveRootDatum I hred hT) j i
      rw [RootPairing.reflection_apply_root] at this
      exact this
    have h2 := RootPairing.root_reflectionPerm (reductiveRootDatum _ hredJ hS) ⟨_, hj⟩ ⟨_, hi⟩
    rw [RootPairing.reflection_apply_root] at h2
    have h3 : (((reductiveRootDatum _ hredJ hS).reflectionPerm ⟨_, hj⟩ ⟨_, hi⟩).1 :
        CharLattice k _) = eChar.symm i.1 -
          (weylRootDatum _ hredJ hS).coroot (eChar.symm j.1) (eChar.symm i.1) • eChar.symm j.1 := h2
    change eChar.symm _ ∈ rootSet _ hS.isTorus
    have h4 := hcor hj (eChar.symm i.1)
    rw [eChar.apply_symm_apply, eChar.apply_symm_apply] at h4
    rw [h1, map_sub, map_zsmul, h4, ← h3]
    exact ((reductiveRootDatum _ hredJ hS).reflectionPerm ⟨_, hj⟩ ⟨_, hi⟩).2
  obtain ⟨b, e, he⟩ := hty
  have hsymm : ∀ ν, eChar.symm (eChar ν) = ν := eChar.symm_apply_apply
  have hall := RootPairing.Base.mem_of_reflection_closed_of_rankTwo b ht e he Ψ hcl
    (i := ⟨_, hmem hγ⟩) (j := ⟨_, hmem hδ⟩)
    (by change eChar.symm (eChar γ) ∈ rootSet _ hS.isTorus; rwa [hsymm])
    (by change eChar.symm (eChar δ) ∈ rootSet _ hS.isTorus; rwa [hsymm])
    (fun h => h0 ((hcor hδ γ).symm.trans h))
    (fun h => hne (eChar.injective h))
    (fun h => hne' (eChar.injective (h.trans (map_neg eChar δ).symm)))
  -- compare dimensions
  have hfinK := finite_rootSet (I.map (Ideal.Quotient.mk J)) hS.isTorus
  have hcard : (rootSet I hT.isTorus).ncard ≤ (rootSet _ hS.isTorus).ncard :=
    Set.ncard_le_ncard_of_injOn eChar.symm (fun α hα => hall ⟨α, hα⟩)
      eChar.symm.injective.injOn hfinK
  have h1 := algDim_le_add_ncard_rootSet I hred hT
  have h2 := algDim_add_ncard_rootSet_le (I.map (Ideal.Quotient.mk J)) hredJ hS
  have h3 : algDim ((A ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) = algDim (A ⧸ I) := by
    rw [← algDim_quotient_comap_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective (I.map (Ideal.Quotient.mk J))]
    rw [comap_map_mk_of_le hJI]
  have hJtop : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  by_contra hbot
  have := algDim_quotient_lt_of_ne_bot (k := k) hbot hJtop
  omega

/-- A semisimple group of Dynkin type `t` has rank at most `rank t`. -/
lemma algDim_torus_le_rank {t : SimpleDynkinType} (hss : IsSemisimpleGroup I hred hT)
    (hty : IsOfDynkinType I hred hT t) : algDim (A ⧸ I) ≤ t.rank := by
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  set P := reductiveRootDatum I hred hT
  obtain ⟨b, e, -⟩ : ∃ (b : P.Base) (e : Fin t.rank ≃ b.support),
    b.cartanMatrix.submatrix e e = t.cartanMatrix := hty
  let f : CharLattice k I →ₗ[ℤ] (Fin t.rank → ℤ) :=
    LinearMap.pi fun s => (P.coroot (e s)).toIntLinearMap
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    refine hss x fun i => ?_
    have hi : P.coroot i ∈ Submodule.span ℤ (P.coroot '' b.support) := by
      rw [b.span_int_coroot_support]; exact Submodule.subset_span ⟨i, rfl⟩
    have key : ∀ y ∈ Submodule.span ℤ (P.coroot '' b.support), y x = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y h =>
        obtain ⟨j, hj, rfl⟩ := h
        obtain ⟨s, hs⟩ := e.surjective ⟨j, hj⟩
        have := congrFun (LinearMap.mem_ker.mp hx) s
        have h' : P.coroot (e s) x = 0 := this
        rwa [hs] at h'
      | zero => rfl
      | add y z _ _ h1 h2 => rw [AddMonoidHom.add_apply, h1, h2, add_zero]
      | smul c y _ h1 => rw [AddMonoidHom.smul_apply, h1, smul_zero]
    exact key _ hi
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fin_fun, finrank_charLattice_eq_algDim I hT.isTorus] at h
  exact h

include hred in
/-- A maximal torus with two non-proportional roots has dimension at least `2`. -/
lemma two_le_algDim_torus {γ δ : CharLattice k I} (hγ : γ ∈ rootSet I hT.isTorus)
    (hδ : δ ∈ rootSet I hT.isTorus) (hne : γ ≠ δ) (hne' : γ ≠ -δ) : 2 ≤ algDim (A ⧸ I) := by
  have := isReduced_reductiveRootDatum I hred hT
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have hli : LinearIndependent ℤ ![(reductiveRootDatum I hred hT).root ⟨γ, hγ⟩,
      (reductiveRootDatum I hred hT).root ⟨δ, hδ⟩] := by
    by_contra h
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := reductiveRootDatum I hred hT)
      ⟨γ, hγ⟩ ⟨δ, hδ⟩ h with h | h
    · exact hne h
    · exact hne' h
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin, finrank_charLattice_eq_algDim I hT.isTorus] at this

/-- **Reductive subgroups of rank two in types `A₂` and `B₂`.** Let `M` be semisimple of type `A₂` or
`B₂` (any characteristic) and `K = Spec (A ⧸ J)` a closed connected reductive subgroup, with maximal
torus `S`. If `Φ(K, S)` contains two roots `γ, δ` which are neither proportional nor orthogonal,
then `K = M`. -/
theorem eq_bot_of_rankTwo_of_roots {t : SimpleDynkinType} (ht : t = .A 2 ∨ t = .B 2)
    (hss : IsSemisimpleGroup I hred hT) (hty : IsOfDynkinType I hred hT t)
    (hredJ : IsReductive k (Spec[k] (A ⧸ J)))
    (S : Ideal (A ⧸ J)) [S.IsHopfIdeal k] [IsDomain ((A ⧸ J) ⧸ S)]
    (hS : IsMaxTorusIdeal k (A ⧸ J) S)
    {γ δ : CharLattice k S} (hγ : γ ∈ rootSet S hS.isTorus) (hδ : δ ∈ rootSet S hS.isTorus)
    (h0 : (weylRootDatum S hredJ hS).coroot δ γ ≠ 0) (hne : γ ≠ δ) (hne' : γ ≠ -δ) : J = ⊥ := by
  -- `dim S ≥ 2`
  have hr2 : 2 ≤ algDim ((A ⧸ J) ⧸ S) := two_le_algDim_torus S hredJ hS hγ hδ hne hne'
  -- hence `S` is a maximal torus of `M`
  obtain ⟨I₁, hI₁, hle⟩ := exists_isMaxTorusIdeal_le_of_isTorusIdeal
    (IsTorusIdeal.comap_mk J hS.toIsTorusIdeal)
  have := hI₁.isHopfIdeal
  have := hI₁.isDomain
  have hss₁ := isSemisimpleGroup_of_maxTorus hred hT hI₁ hss
  have hty₁ := isOfDynkinType_of_isMaxTorus hI₁ hty
  have hr : algDim (A ⧸ I₁) ≤ 2 := by
    refine (algDim_torus_le_rank I₁ hred hI₁ hss₁ hty₁).trans (le_of_eq ?_)
    rcases ht with rfl | rfl <;> rfl
  have hS' : algDim (A ⧸ S.comap (Ideal.Quotient.mk J)) = algDim ((A ⧸ J) ⧸ S) :=
    algDim_quotient_comap_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective S
  have hdom := (IsTorusIdeal.comap_mk J hS.toIsTorusIdeal).isDomain
  have hge := le_of_le_of_algDim_le (k := k) hle
    (Ideal.Quotient.nontrivial_iff.mp inferInstance) (by omega)
  have heq : I₁ = S.comap (Ideal.Quotient.mk J) := le_antisymm hle hge
  have hJI : J ≤ I₁ := fun a ha => by
    rw [heq, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact S.zero_mem
  refine eq_bot_of_rankTwo_of_maxTorus_le I₁ hred hI₁ J ht hty₁ hJI hredJ S hS ?_ hγ hδ h0 hne hne'
  rw [heq, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

/-- **Subgroups with a factor of rank two in types `A₂` and `B₂`.** Let `M` be semisimple of type `A₂`
or `B₂` and `K = Spec (A ⧸ J)` a closed connected reductive subgroup. If some simple factor of `K`
has rank at least `2`, then `K = M`. In particular a group of type `B₂` has no reductive subgroup
of type `A₂`. -/
theorem eq_bot_of_rankTwo_of_simpleFactorType_rank {t : SimpleDynkinType}
    (ht : t = .A 2 ∨ t = .B 2) (hss : IsSemisimpleGroup I hred hT)
    (hty : IsOfDynkinType I hred hT t)
    (hredJ : IsReductive k (Spec[k] (A ⧸ J)))
    (S : Ideal (A ⧸ J)) [S.IsHopfIdeal k] [IsDomain ((A ⧸ J) ⧸ S)]
    (hS : IsMaxTorusIdeal k (A ⧸ J) S) (b : (reductiveRootDatum S hredJ hS).Base)
    (C : GroupRootComponent S hredJ hS) (h2 : 2 ≤ (simpleFactorType S hredJ hS b C).rank) :
    J = ⊥ := by
  have := finite_rootSet_subtype S hS
  obtain ⟨D, hD⟩ := exists_simpleFactorType_eq_compDynkinType S hredJ hS b C
  rw [hD] at h2
  obtain ⟨u, v, huv, hc⟩ := exists_ne_cartanMatrix_ne_zero_of_two_le_rank b D h2
  rw [Ne, RootPairing.Base.cartanMatrix_apply_eq_zero_iff_pairing] at hc
  have hli := b.linearIndependent_pair_of_ne huv
  refine eq_bot_of_rankTwo_of_roots I hred hT J ht hss hty hredJ S hS u.1.2 v.1.2 hc
    (fun h => huv (Subtype.ext (Subtype.ext h))) (fun h => ?_)
  have h' : (1 : ℤ) • (reductiveRootDatum S hredJ hS).root u +
      (1 : ℤ) • (reductiveRootDatum S hredJ hS).root v = 0 := by
    refine (congrArg₂ (· + ·) (one_zsmul u.1.1) (one_zsmul v.1.1)).trans ?_
    exact (congrArg (· + v.1.1) h).trans (neg_add_cancel (G := CharLattice k S) v.1.1)
  exact one_ne_zero (LinearIndependent.pair_iff.mp hli 1 1 h').1

end GroupScheme
end AlgebraicGeometry
