/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Isotypic
import ReductiveReps.Projection
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-!
# Semisimplicity for commuting sets of operators

Let `V` be a finite-dimensional vector space over an algebraically closed field. If `V` is semisimple for each of two sets of operators
which commute with one another, then it is semisimple for their union.

* `IsSemisimpleFor.union`: the statement for two sets;
* `IsSemisimpleFor.iUnion`: the statement for a finite family.
-/

namespace ReductiveReps

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A stable subspace with no proper nonzero stable subspaces. The zero subspace is allowed. -/
def IsAtomFor (S : Set (Module.End k V)) (M : Submodule k V) : Prop :=
  (∀ f ∈ S, ∀ v ∈ M, f v ∈ M) ∧ ∀ N ≤ M, (∀ f ∈ S, ∀ v ∈ N, f v ∈ N) → N = ⊥ ∨ N = M

/-- If the minimal stable subspaces span `V`, then `V` is semisimple. -/
theorem isSemisimpleFor_of_atoms (S : Set (Module.End k V)) (h : sSup {M | IsAtomFor S M} = ⊤) : IsSemisimpleFor S := by
  refine isSemisimpleFor_of_sSup_eq_top S {M | IsAtomFor S M} (fun M (hM : IsAtomFor S M) => ⟨hM.1, fun N hN hst => ?_⟩) h
  rcases hM.2 N hN hst with rfl | rfl
  · exact ⟨M, le_rfl, hM.1, bot_inf_eq _, bot_sup_eq _⟩
  · exact ⟨⊥, bot_le, fun f _ v hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero], inf_bot_eq _, sup_bot_eq _⟩

variable [IsAlgClosed k] [FiniteDimensional k V]

/-- **Two commuting sets of operators.** -/
theorem IsSemisimpleFor.union {S T : Set (Module.End k V)} (hS : IsSemisimpleFor S) (hT : IsSemisimpleFor T)
    (hc : ∀ f ∈ S, ∀ g ∈ T, ∀ v, f (g v) = g (f v)) : IsSemisimpleFor (S ∪ T) := by
  apply isSemisimpleFor_of_atoms
  have hSs := (isSemisimpleFor_iff S).1 hS
  have hTs := (isSemisimpleFor_iff T).1 hT
  let R := Algebra.adjoin k S
  -- the operators in `T` are `R`-linear
  have hcR : ∀ g ∈ T, ∀ (r : R) v, g (r • v) = r • g v := by
    intro g hg r v
    have : ∀ r ∈ Algebra.adjoin k S, ∀ v, g (r v) = r (g v) := by
      intro r hr
      induction hr using Algebra.adjoin_induction with
      | mem f hf => exact fun v => (hc f hf g hg v).symm
      | algebraMap c => intro v; simp [Algebra.algebraMap_eq_smul_one]
      | add a b _ _ ha hb => intro v; simp [ha, hb]
      | mul a b _ _ ha hb => intro v; simp [ha, hb]
    exact this r.1 r.2 v
  let gR : ∀ g ∈ T, V →ₗ[R] V := fun g hg => { toFun := g, map_add' := g.map_add, map_smul' := hcR g hg }
  set Soc := sSup {M | IsAtomFor (S ∪ T) M} with hSoc
  -- it is enough to treat an element `s` of a simple `R`-submodule `M`
  suffices key : ∀ M : Submodule R V, IsSimpleModule R M → ∀ s ∈ M, s ∈ Soc by
    rw [eq_top_iff]
    intro v _
    have h1 : v ∈ sSup {M : Submodule R V | IsSimpleModule R M} := by
      rw [IsSemisimpleModule.sSup_simples_eq_top]; trivial
    exact mem_of_mem_sSup (k := k) _ Soc.toAddSubgroup (fun M hM v hv => key M hM v hv) v h1
  intro M hM s hs
  by_cases hs0 : s = 0
  · rw [hs0]; exact zero_mem _
  let s' : M := ⟨s, hs⟩
  have hs' : s' ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
  have : FiniteDimensional k M := FiniteDimensional.finiteDimensional_submodule (M.restrictScalars k)
  have : Module.Free k M := Module.Free.of_divisionRing k M
  let ev : (M →ₗ[R] V) →ₗ[k] V := { toFun := fun φ => φ s', map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  -- the values at `s` of the homomorphisms `M → V`
  let P := LinearMap.range ev
  have hP : ∀ g ∈ T, ∀ v ∈ P, g v ∈ P := by
    rintro g hg _ ⟨φ, rfl⟩
    exact ⟨(gR g hg).comp φ, rfl⟩
  let P' := toAdjoinSubmodule T P hP
  have hsP : s ∈ P' := ⟨M.subtype, rfl⟩
  have hsup : sSup {Q : Submodule (Algebra.adjoin k T) V | IsSimpleModule _ Q ∧ Q ≤ P'} = P' :=
    IsSemisimpleModule.sSup_simples_le P'
  rw [← hsup] at hsP
  refine mem_of_mem_sSup (k := k) _ Soc.toAddSubgroup ?_ s hsP
  rintro Q ⟨hQ, hQP⟩ q hq
  -- the sum of the images of the `φ` with `φ s ∈ Q`
  let H : Submodule k (M →ₗ[R] V) := (Q.restrictScalars k).comap ev
  let Z : Submodule k V := ⨆ φ : H, LinearMap.range (φ.1.restrictScalars k)
  have hZ : ∀ φ ∈ H, ∀ m, φ m ∈ Z := fun φ hφ m =>
    (le_iSup (fun φ : H => LinearMap.range (φ.1.restrictScalars k)) ⟨φ, hφ⟩) ⟨m, rfl⟩
  have hQT : ∀ g ∈ T, ∀ v ∈ Q, g v ∈ Q := stable_restrictScalars T Q
  have hstab : ∀ f ∈ S ∪ T, ∀ v ∈ Z, f v ∈ Z := by
    intro f hf
    suffices Z ≤ Z.comap f from fun v hv => this hv
    refine iSup_le ?_
    rintro ⟨φ, hφ⟩ _ ⟨m, rfl⟩
    rcases hf with hf | hf
    · have : f (φ m) = φ ((⟨f, Algebra.subset_adjoin hf⟩ : R) • m) := by rw [map_smul]; rfl
      change f (φ m) ∈ Z
      rw [this]; exact hZ φ hφ _
    · exact hZ ((gR f hf).comp φ) (hQT f hf _ hφ) m
  let b := Module.finBasis k M
  have hrep : ∀ z ∈ Z, ∃ ψ : Fin (Module.finrank k M) → H, z = ∑ i, (ψ i).1 (b i) := by
    intro z hz
    induction hz using Submodule.iSup_induction' with
    | mem φ z hz =>
      obtain ⟨m, rfl⟩ := hz
      refine ⟨fun i => b.repr m i • φ, ?_⟩
      conv_lhs => rw [← b.sum_repr m]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (φ.1.restrictScalars k).map_smul _ _
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨ψ, rfl⟩ := hx; obtain ⟨ψ', rfl⟩ := hy
      exact ⟨ψ + ψ', by simp [Finset.sum_add_distrib]⟩
  have hatom : IsAtomFor (S ∪ T) Z := by
    refine ⟨hstab, fun N hN hst => ?_⟩
    by_cases h0 : N = ⊥
    · exact Or.inl h0
    right
    obtain ⟨z, hzN, hz0⟩ := N.ne_bot_iff.1 h0
    obtain ⟨ψ, hψ⟩ := hrep z (hN hzN)
    obtain ⟨i, hi⟩ : ∃ i, (ψ i).1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hz0 (by rw [hψ]; exact Finset.sum_eq_zero fun i _ => by rw [hall i]; rfl)
    have hNR : ∀ (r : R), ∀ v ∈ N, r • v ∈ N := fun r v hv =>
      stable_adjoin S N (fun f hf => hst f (Or.inl hf)) r.1 r.2 v hv
    -- by Burnside some `r` maps `b i` to `s` and the other basis vectors to `0`
    obtain ⟨r, hr⟩ := IsSimpleModule.lsmul_surjective_of_isAlgClosed (A := R) (V := M) k
      (b.constr k fun j => if j = i then s' else 0)
    have hr' : ∀ j, r • b j = if j = i then s' else 0 := fun j => by
      have := LinearMap.congr_fun hr (b j)
      rwa [Module.Basis.constr_basis] at this
    have hrz : r • z = (ψ i).1 s' := by
      rw [hψ, Finset.smul_sum, Finset.sum_eq_single i]
      · rw [← map_smul, hr', ite_eq_left rfl]
      · intro j _ hj; rw [← map_smul, hr', ite_eq_right hj, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hinj : Function.Injective (ψ i).1 := LinearMap.injective_of_ne_zero (R := R) (M := M) (N := V) (f := (ψ i).1) hi
    have hne : r • z ≠ 0 := fun h => hs' (hinj (by rw [← hrz, h, map_zero]))
    -- `N ∩ Q` is stable under `T` and nonzero
    let NQ : Submodule (Algebra.adjoin k T) V := toAdjoinSubmodule T N fun f hf => hst f (Or.inr hf)
    have hQN : Q ≤ NQ := by
      have hat := isSimpleModule_iff_isAtom.1 hQ
      rcases hat.le_iff.1 (inf_le_left : Q ⊓ NQ ≤ Q) with h | h
      · have hmem : r • z ∈ Q ⊓ NQ := ⟨hrz ▸ (ψ i).2, hNR r z hzN⟩
        rw [h] at hmem
        exact absurd ((Submodule.mem_bot _).1 hmem) hne
      · exact h ▸ inf_le_right
    refine le_antisymm hN (iSup_le ?_)
    rintro ⟨φ, hφ⟩ _ ⟨m, rfl⟩
    obtain ⟨r', hr'⟩ := (IsSimpleModule.toSpanSingleton_surjective R hs') m
    have : φ m = r' • φ s' := by rw [← hr', LinearMap.toSpanSingleton_apply, map_smul]
    change φ m ∈ N
    rw [this]
    exact hNR r' _ (hQN hφ)
  have hZS : Z ≤ Soc := le_sSup hatom
  obtain ⟨φ, rfl⟩ := hQP hq
  exact hZS (hZ φ hq s')

/-- **A finite family of commuting sets of operators.** -/
theorem IsSemisimpleFor.iUnion {ι : Type*} [Finite ι] (S : ι → Set (Module.End k V)) (hS : ∀ i, IsSemisimpleFor (S i))
    (hc : ∀ i j, i ≠ j → ∀ f ∈ S i, ∀ g ∈ S j, ∀ v, f (g v) = g (f v)) : IsSemisimpleFor (⋃ i, S i) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ F : Finset ι, IsSemisimpleFor (⋃ i ∈ F, S i) by simpa using h Finset.univ
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro N _
    obtain ⟨N', hN'⟩ := Submodule.exists_isCompl N
    exact ⟨N', by simp, hN'⟩
  | insert a F ha ih =>
    rw [Finset.set_biUnion_insert]
    refine (hS a).union ih fun f hf g hg v => ?_
    simp only [Set.mem_iUnion] at hg
    obtain ⟨j, hj, hg⟩ := hg
    exact hc a j (fun h => ha (h ▸ hj)) f hf g hg v

end ReductiveReps
