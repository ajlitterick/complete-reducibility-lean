/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.SimplyConnected
import AlgGroups.Structure.RootDatum.RootDatumBridge

/-!
# A central isogeny from a simply connected group (statement)

For a connected semisimple group `G = Spec A` with maximal torus `T = Spec (A ⧸ I)`, a simply
connected group `G̃ = Spec A'` with a central isogeny `π : G̃ → G` carrying a maximal torus `T̃`
onto `T` and each root subgroup of `G̃` isomorphically onto a root subgroup of `G`.

* `IsSemisimpleGroup I hred hT`: no nonzero character of `T` is orthogonal to all coroots
  (equivalently, `G` is semisimple: the roots span `X(T) ⊗ ℚ`).
* `IsCentralIsogenyData f I I' hred hred' hT hT' hle`: the conditions on `π`, in the form used in
  this development.
* `CentralIsogenyFromSimplyConnected k`: the statement (a `Prop`). It is proved as `centralIsogenyFromSimplyConnected` in
  `ReductiveReps.Isomorphism.SimplyConnectedCover`.
* `IsCentralIsogenyData.bijOn_dynWeightSpace`, `.bijOn_lieUnipotent`: for `ω̃ ∈ Y(T̃)` and
  `ω = π ∘ ω̃`, `dπ` identifies the level-`m` pieces (`m ≠ 0`) of `Lie G̃` and `Lie G` and
  identifies `Lie U_ω̃(G̃)` with `Lie U_ω(G)`.
-/

open CategoryTheory AlgebraicGeometry RootPairing WithConv
open scoped MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section Defs

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']

/-- The connected reductive group `G = Spec A` with maximal torus `T = Spec (A ⧸ I)` is
*semisimple*: no nonzero character of `T` pairs to zero with every coroot. (The coroots then span
`Y(T) ⊗ ℚ`, i.e. there is no central torus; for `G₂ × 𝔾ₘ` this fails.) -/
def IsSemisimpleGroup (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) : Prop :=
  ∀ x : CharLattice k I, (∀ i, (reductiveRootDatum I hred hT).coroot i x = 0) → x = 0

/-- A simply connected group is semisimple. -/
theorem IsSimplyConnected.isSemisimpleGroup {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I} (hsc : IsSimplyConnected I hred hT) :
    IsSemisimpleGroup I hred hT :=
  eq_zero_of_coroot_eq_zero_of_isSimplyConnected I hred hT hsc

/-- The data of a central isogeny `π : G̃ = Spec A' → G = Spec A` (comorphism the bialgebra map
`f : A →ₐc[k] A'`) from a simply connected group, with `π(T̃) = T`:
* `π(T̃) = T` (`I'.comap f = I`) and `π` is dominant (`f` injective);
* `G̃` is simply connected;
* `res : X(T) → X(T̃)`, `χ ↦ χ ∘ π`, maps the roots of `G` bijectively onto the roots of `G̃`;
* for a root `α` of `G` with `res α = α̃`: `π ∘ α̃^∨ = α^∨` (`α̃^∨ ∘ res = α^∨`), and `dπ` maps the
  root space `Lie(G̃)_α̃` bijectively onto `Lie(G)_α` (so `π` is an isomorphism `U_α̃ → U_α`
  of root groups: it is `x ↦ c x^q` with `q = 1` precisely when `dπ` is nonzero on the root space,
  Springer 9.6.3). -/
def IsCentralIsogenyData (f : A →ₐc[k] A') (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (I' : Ideal A') [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
    (hred : IsReductive k (Spec[k] A))
    (hred' : IsReductive k (Spec[k] A'))
    (hT : IsMaxTorusIdeal k A I) (hT' : IsMaxTorusIdeal k A' I') (hle : I ≤ I'.comap f) : Prop :=
  I'.comap f = I ∧ Function.Injective f ∧ IsSimplyConnected I' hred' hT' ∧
    Set.BijOn (charLatticeRes f I I' hle) (rootSet I hT.isTorus) (rootSet I' hT'.isTorus) ∧
    ∀ (i : rootSet I hT.isTorus) (i' : rootSet I' hT'.isTorus),
      charLatticeRes f I I' hle i.1 = i'.1 →
      ((reductiveRootDatum I' hred' hT').coroot i').comp (charLatticeRes f I I' hle) =
          (reductiveRootDatum I hred hT).coroot i ∧
        Set.BijOn (PointDerivation.map f) (pdWeightSpace I' hT'.isTorus i'.1)
          (pdWeightSpace I hT.isTorus i.1)

variable (k) in
/-- **Central isogeny from a simply connected group (cited, Springer 9.6.5 and 10.1.1).**
For every connected semisimple group `G = Spec A` over the algebraically closed field `k`, with
maximal torus `T`, there are a simply connected group `G̃ = Spec A'`, a maximal torus `T̃` and a
central isogeny `π : G̃ → G` with `π(T̃) = T`, mapping each root group of `G̃` isomorphically onto a
root group of `G` (see `IsCentralIsogenyData`).

Source: T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhauser 1998 (Progress in Math.
9), Theorem 10.1.1 (Existence Theorem: for a root datum `Ψ` there is a connected reductive `G`
with maximal torus `T` and `Ψ(G, T) ≅ Ψ`, p. 175), applied to the simply connected root datum
`(P, R, Q^∨, R^∨)` with `P` the weight lattice, and Theorem 9.6.5 (Isogeny theorem: for a
`p`-morphism `μ = (f, b, q)` of `Ψ₁` to `Ψ` there is an isogeny `φ : G → G₁` with `φ T = T₁` and
`μ = μ(φ)`, pp. 172-173), applied to the inclusion `X(T) ⊆ P` as the `p`-morphism with all
`q(α) = 1`, which by 9.6.3 (formula (44), p. 171) gives a central isogeny that is an isomorphism
`U_α̃ → U_α` of root groups. (Springer's text for the existence step records the same data:
"there is a central isogeny (9.6.3) `G → G'` mapping `T` onto `T'`", "the isogeny defines an
isomorphism onto a group `U_α` of the realisation", proof of Proposition 10.1.3, a step in the proof of 10.1.1.) A central isogeny from a
simply connected group is the standard simply connected cover of a semisimple group. Page numbers
are those of the printed book; this is a faithful encoding, not stronger than the source (the
extra data `I'.comap f = I` and `f` injective say only that `π` is a surjective homomorphism
onto `G` and `π(T̃) = T`).

Semisimplicity of `G` is required: for `G₂ × 𝔾ₘ` no simply connected `G̃` maps by an isogeny onto
it: the image of a simply connected (hence semisimple) group is semisimple, so it has no central
torus. Numbering verified against the
book: 9.6.5 is on printed pp. 172-173, 10.1.1 on p. 175. -/
def CentralIsogenyFromSimplyConnected : Prop :=
  ∀ (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hred : IsReductive k (Spec[k] A))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I),
    IsSemisimpleGroup I hred hT →
  ∃ (A' : Type u) (_ : CommRing A') (_ : HopfAlgebra k A') (_ : Algebra.FiniteType k A')
    (_ : IsDomain A') (hred' : IsReductive k (Spec[k] A'))
    (I' : Ideal A') (_ : I'.IsHopfIdeal k) (_ : IsDomain (A' ⧸ I'))
    (hT' : IsMaxTorusIdeal k A' I') (f : A →ₐc[k] A') (hle : I ≤ I'.comap f),
    IsCentralIsogenyData f I I' hred hred' hT hT' hle

end Defs

/-! ### Consequences: levels and `Lie U_λ` -/

section Derived

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']
variable {f : A →ₐc[k] A'} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  {hred : IsReductive k (Spec[k] A)}
  {hred' : IsReductive k (Spec[k] A')}
  {hT : IsMaxTorusIdeal k A I} {hT' : IsMaxTorusIdeal k A' I'} {hle : I ≤ I'.comap f}

/-- For `ω̃ ∈ Y(T̃)` and `ω = π ∘ ω̃`, the pairing of `α ∈ X(T)` with `ω` is that of `res α` with
`ω̃`. -/
lemma cocharLatticeOf_map_apply {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']
    {f : A →ₐc[k] A'} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')] {hle : I ≤ I'.comap f}
    {ω : Cocharacter k (Spec[k] A')}
    (hω : CocharFactorsThrough I' ω) (α : CharLattice k I) :
    cocharLatticeOf I (Cocharacter.map k (ofBialgHom f) ω) (cocharFactorsThrough_map hle hω) α =
      cocharLatticeOf I' ω hω (charLatticeRes f I I' hle α) := by
  rw [cocharLatticeOf_map hle hω]; rfl

/-- **`dπ` identifies the level-`m` pieces of `Lie G̃` and `Lie G`** (`m ≠ 0`): for
`ω̃ ∈ Y(T̃)` and `ω = π ∘ ω̃`, `dπ` is a bijection from the `ω̃`-weight-`m` space of `Lie G̃` onto the
`ω`-weight-`m` space of `Lie G`. -/
theorem IsCentralIsogenyData.bijOn_dynWeightSpace
    (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle)
    {ω : Cocharacter k (Spec[k] A')} (hω : CocharFactorsThrough I' ω)
    {m : ℤ} (hm : m ≠ 0) :
    Set.BijOn (PointDerivation.map f) (dynWeightSpace ω m)
      (dynWeightSpace (Cocharacter.map k (ofBialgHom f) ω) m) := by
  classical
  obtain ⟨_, _, _, hbij, hcomp⟩ := h
  have hmaps : ∀ x ∈ dynWeightSpace ω m,
      PointDerivation.map f x ∈ dynWeightSpace (Cocharacter.map k (ofBialgHom f) ω) m := by
    intro x hx
    rw [mem_dynWeightSpace_iff] at hx ⊢
    rw [← pdWeightProj_map, hx]
  refine ⟨hmaps, ?_, ?_⟩
  · -- injectivity
    choose φ hφ using fun i' : rootSet I' hT'.isTorus => hbij.surjOn i'.2
    let φ' : rootSet I' hT'.isTorus → rootSet I hT.isTorus := fun i' => ⟨φ i', (hφ i').1⟩
    have hφ' : ∀ i', charLatticeRes f I I' hle (φ' i').1 = i'.1 := fun i' => (hφ i').2
    have hinjφ : Function.Injective φ' := fun a b hab => by
      apply Subtype.ext
      rw [← hφ' a, ← hφ' b, hab]
    have hB := fun i' => (hcomp (φ' i') i' (hφ' i')).2
    have hz : ∀ x ∈ dynWeightSpace ω m, PointDerivation.map f x = 0 → x = 0 := fun x hx h0 =>
      eq_zero_of_map_eq_zero_of_mem_dynWeightSpace φ' hinjφ
        (fun i' => (hB i').mapsTo) (fun i' => (hB i').injOn) ω hω hm hx h0
    intro x hx y hy hxy
    have := hz (x - y) (Submodule.sub_mem _ hx hy) (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.mp this
  · -- surjectivity
    intro y hy
    obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus (A := A)
    have hy' := (mem_dynWeightSpace_iff _ _ _).mp hy
    set ω' := Cocharacter.map k (ofBialgHom f) ω
    have hω' : CocharFactorsThrough I ω' := cocharFactorsThrough_map hle hω
    have hcomp_α : ∀ α : CharLattice k I, ∃ x ∈ dynWeightSpace ω m,
        PointDerivation.map f x = pdWeightProj ω' m (torusWeightProj I hT.isTorus α y) := by
      intro α
      by_cases hαm : m = cocharLatticeOf I ω' hω' α
      · have hmem := torusWeightProj_mem_pdWeightSpace I hT.isTorus α y
        have hy2 : pdWeightProj ω' m (torusWeightProj I hT.isTorus α y) =
            torusWeightProj I hT.isTorus α y := by
          have hle2 : pdWeightSpace I hT.isTorus α ≤
              dynWeightSpace ω' (cocharLatticeOf I ω' hω' α) := by
            rw [pdWeightSpace_eq_iInf_dynWeightSpace]
            exact iInf₂_le ω' hω'
          rw [pdWeightProj_of_mem_dynWeightSpace (hle2 hmem), ite_eq_left hαm]
        rw [hy2]
        by_cases hbot : pdWeightSpace I hT.isTorus α = ⊥
        · rw [hbot, Submodule.mem_bot] at hmem
          exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hmem]⟩
        · have hα0 : α ≠ 0 := by
            rintro rfl
            rw [cocharLatticeOf_map_apply (hle := hle) hω, map_zero, map_zero] at hαm
            exact hm hαm
          have hαr : α ∈ rootSet I hT.isTorus := ⟨hα0, hbot⟩
          obtain ⟨x, hx, hxy⟩ :=
            (hcomp ⟨α, hαr⟩ ⟨_, hbij.mapsTo hαr⟩ rfl).2.surjOn hmem
          refine ⟨x, ?_, hxy⟩
          have hle3 : pdWeightSpace I' hT'.isTorus (charLatticeRes f I I' hle α) ≤
              dynWeightSpace ω (cocharLatticeOf I' ω hω (charLatticeRes f I I' hle α)) := by
            rw [pdWeightSpace_eq_iInf_dynWeightSpace]
            exact iInf₂_le ω hω
          have hpair : cocharLatticeOf I' ω hω (charLatticeRes f I I' hle α) = m := by
            rw [← cocharLatticeOf_map_apply (hle := hle) hω]; exact hαm.symm
          have := hle3 hx
          rwa [hpair] at this
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        have hle2 : pdWeightSpace I hT.isTorus α ≤
            dynWeightSpace ω' (cocharLatticeOf I ω' hω' α) := by
          rw [pdWeightSpace_eq_iInf_dynWeightSpace]
          exact iInf₂_le ω' hω'
        rw [pdWeightProj_of_mem_dynWeightSpace
          (hle2 (torusWeightProj_mem_pdWeightSpace I hT.isTorus α y)), ite_eq_right hαm, map_zero]
    choose x hxm hxy using hcomp_α
    refine ⟨∑ α ∈ S, x α, Submodule.sum_mem _ fun α _ => hxm α, ?_⟩
    rw [map_sum]
    simp_rw [hxy]
    rw [← map_sum, torusWeightProj_sum I hT.isTorus hS y, hy']

/-- **`dπ` identifies `Lie U_ω̃(G̃)` with `Lie U_ω(G)`**, where `ω̃ ∈ Y(T̃)` and `ω = π ∘ ω̃`:
`dπ` is a bijection of `Lie U_ω̃ = ⨁_{n > 0}` (level `n` of `Lie G̃`) onto `Lie U_ω`. -/
theorem IsCentralIsogenyData.bijOn_lieUnipotent
    (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle)
    {ω : Cocharacter k (Spec[k] A')} (hω : CocharFactorsThrough I' ω) :
    Set.BijOn (PointDerivation.map f)
      (pointDerivationKill (k := k) (dynamicUnipotentIdeal k A' ω))
      (pointDerivationKill (k := k)
        (dynamicUnipotentIdeal k A (Cocharacter.map k (ofBialgHom f) ω))) := by
  have hlev := fun {m : ℤ} (hm : m ≠ 0) => h.bijOn_dynWeightSpace hω hm
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [SetLike.mem_coe, mem_pointDerivationKill_dynamicUnipotent_iff] at hx ⊢
    intro n hn
    rw [← pdWeightProj_map, hx n hn, map_zero]
  · intro x hx y hy hxy
    have hxy' : x - y ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A' ω) :=
      Submodule.sub_mem _ hx hy
    have h0 : PointDerivation.map f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [mem_pointDerivationKill_dynamicUnipotent_iff] at hxy'
    refine sub_eq_zero.mp (eq_zero_of_forall_pdWeightProj_eq_zero ω fun n => ?_)
    rcases le_or_gt n 0 with hn | hn
    · exact hxy' n hn
    · have hmem : pdWeightProj ω n (x - y) ∈ dynWeightSpace ω n := ⟨_, rfl⟩
      have hmem' : pdWeightProj ω n (x - y) ∈ dynWeightSpace ω n := hmem
      refine (hlev hn.ne').injOn hmem' (Submodule.zero_mem _) ?_
      rw [pdWeightProj_map, h0, map_zero, map_zero]
  · intro y hy
    rw [SetLike.mem_coe, pointDerivationKill_dynamicUnipotent_eq] at hy
    have hle' : (⨆ (n : ℤ) (_ : 0 < n), dynWeightSpace (Cocharacter.map k (ofBialgHom f) ω) n) ≤
        (pointDerivationKill (k := k) (dynamicUnipotentIdeal k A' ω)).map
          (PointDerivation.map f) := by
      refine iSup_le fun n => iSup_le fun hn => fun z hz => ?_
      obtain ⟨x, hx, hxz⟩ := (hlev hn.ne').surjOn hz
      refine ⟨x, ?_, hxz⟩
      rw [SetLike.mem_coe, pointDerivationKill_dynamicUnipotent_eq]
      exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn hx)
    obtain ⟨x, hx, hxy⟩ := hle' hy
    exact ⟨x, hx, hxy⟩

end Derived

end GroupScheme
end AlgebraicGeometry
