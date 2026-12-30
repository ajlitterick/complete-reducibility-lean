import Papers.OnRelativeCompleteReducibility.GL.Weights.CharacterRows

/-! # Paired diagonal weights in dimension four -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL».FourRows

open FlagParabolics

/-- diag(t,s,s⁻¹,t⁻¹) and the two projections, each extended by the identity. -/
def paired : Fin 4 → Fin 2 → ℤ := ![![1,0], ![0,1], ![0,-1], ![-1,0]]
def left : Fin 4 → Fin 2 → ℤ := ![![1,0], ![0,1], ![0,0], ![0,0]]
def right : Fin 4 → Fin 2 → ℤ := ![![0,0], ![0,0], ![0,-1], ![-1,0]]

/-- diag(t,s,r,sr/t), allowing all scalar cocharacters. -/
def balanced : Fin 4 → Fin 3 → ℤ := ![![1,0,0], ![0,1,0], ![0,0,1], ![-1,1,1]]

def plane : Fin 4 → ℤ := ![-1,1,-1,1]
def line : Fin 4 → ℤ := ![1,0,0,0]
def hyper : Fin 4 → ℤ := ![1,1,1,0]
def outer : Fin 4 → ℤ := ![1,0,0,-1]

variable (k : Type u) [Field k]

lemma spans_of_axes {r : ℕ} {w : Fin 4 → Fin r → ℤ}
    (h : ∀ i, ∃ j, w j = Pi.single i 1 ∨ w j = -Pi.single i 1) :
    AddSubgroup.closure (Set.range w) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  apply AddSubgroup.sum_mem
  intro i _
  have hi : (Pi.single i 1 : Fin r → ℤ) ∈ AddSubgroup.closure (Set.range w) := by
    obtain ⟨j, hj|hj⟩ := h i
    · exact AddSubgroup.subset_closure ⟨j, hj⟩
    · exact neg_mem_iff.mp (AddSubgroup.subset_closure ⟨j, hj⟩)
  simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
    AddSubgroup.zsmul_mem _ hi (v i)

lemma reductive [IsAlgClosed k] :
    (rowTorus k paired).IsReductive k ∧ (rowTorus k left).IsReductive k ∧
    (rowTorus k right).IsReductive k ∧ (rowTorus k balanced).IsReductive k := by
  refine ⟨rowTorus_reductive k (spans_of_axes ?_), rowTorus_reductive k (spans_of_axes ?_),
    rowTorus_reductive k (spans_of_axes ?_), rowTorus_reductive k (spans_of_axes ?_)⟩
  all_goals decide

lemma paired_outer : outer ∈ allowedWeights (rowTorus k paired) :=
  rowTorus_lift k ![1,0] (by decide)

lemma paired_plane : plane ∈ allowedWeights (rowTorus k paired) :=
  rowTorus_lift k ![-1,1] (by decide)

lemma left_line : line ∈ allowedWeights (rowTorus k left) :=
  rowTorus_lift k ![1,0] (by decide)

lemma balanced_outer : outer ∈ allowedWeights (rowTorus k balanced) :=
  rowTorus_lift k ![1,0,0] (by decide)

lemma hyper_steps :
    steps (dynamicParabolic k _ (cocharOfWeights k hyper)) = {levelGE k outer 0} := by
  have hp := level_proper (k := k) (w := outer) (i := 3) (j := 0) (m := 0)
    (by decide) (by decide)
  exact steps_binary (a := 0) (b := 1) (by decide) (by decide) hp.1 hp.2

lemma hyper_irred {r : ℕ} {w : Fin 4 → Fin r → ℤ} (h : w 0 + w 3 = w 1 + w 2) :
    IsRelativelyGIrreducible k _ (rowTorus k w)
      (dynamicParabolic k _ (cocharOfWeights k hyper)) := by
  apply irred_of_coarsenings (rowTorus_le k w)
  intro v hv hle i j
  have hb := rowTorus_balance hv h
  have he (a : Fin 4) (ha : a ≠ 3) : v a = v 0 := by
    have he' : hyper a = hyper 0 := by fin_cases a <;> first | rfl | contradiction
    exact le_antisymm (hle _ _ he'.le) (hle _ _ he'.ge)
  have ha := he 1 (by decide)
  have hc := he 2 (by decide)
  have hall (a : Fin 4) : v a = v 0 := by
    by_cases hz : a = 3
    · subst a; omega
    · exact he a hz
  rw [hall i, hall j]

/-- Example 4.3 for the paired torus, or any balanced set of
rows admitting the same cut. The stabiliser fixes no complement. -/
theorem hyper_example {r : ℕ} {w : Fin 4 → Fin r → ℤ} (h : w 0 + w 3 = w 1 + w 2)
    (ho : outer ∈ allowedWeights (rowTorus k w)) :
    let U := levelGE k outer 0
    let H := flagStab {U}
    Appears (rowTorus k w) U ∧ Stable H {U} ∧
      IsRelativelyGIrreducible k _ (rowTorus k w) H ∧
      IsRelativelyGCompletelyReducible k _ (rowTorus k w) H ∧
      (∀ W, Stable H {W} → ¬ IsCompl U W) ∧ ¬ ComplementTest (rowTorus k w) H := by
  intro U H
  have hp := level_proper (k := k) (w := outer) (i := 3) (j := 0) (m := 0)
    (by decide) (by decide)
  have hu : Appears (rowTorus k w) U :=
    (diagonal_appears (rowTorus_le k w)).mpr ⟨hp.1, hp.2, outer, ho, 0, rfl⟩
  have he : H = dynamicParabolic k _ (cocharOfWeights k hyper) := by
    unfold H U
    rw [← hyper_steps k, flagStab_steps_weights]
  have hi := hyper_irred k h
  rw [← he] at hi
  have hs : Stable H {U} := stable_iff.mpr le_rfl
  have hn : ∀ W, Stable H {W} → ¬ IsCompl U W := by
    intro W hw hc
    have hb : W ≠ ⊥ := fun hz => hp.2 (by simpa only [hz, sup_bot_eq] using hc.sup_eq_top)
    have ht : W ≠ ⊤ := fun hz => hp.1 (by simpa only [hz, inf_top_eq] using hc.inf_eq_bot)
    have hm : W ∈ steps H := ⟨hb, ht, hw W rfl⟩
    rw [he, hyper_steps, Set.mem_singleton_iff] at hm
    exact hp.1 (by simpa only [hm, U, inf_idem] using hc.inf_eq_bot)
  refine ⟨hu, hs, hi, hi.isRelativelyGCompletelyReducible, hn, ?_⟩
  intro ht
  obtain ⟨W, -, hw, hc⟩ := ht U hu hs
  exact hn W hw hc

theorem example_4_3 :
    let U := levelGE k outer 0
    let H := flagStab {U}
    Appears (rowTorus k paired) U ∧ Stable H {U} ∧
      IsRelativelyGIrreducible k _ (rowTorus k paired) H ∧
      IsRelativelyGCompletelyReducible k _ (rowTorus k paired) H ∧
      (∀ W, Stable H {W} → ¬ IsCompl U W) ∧ ¬ ComplementTest (rowTorus k paired) H :=
  hyper_example k (by decide) (paired_outer k)

/-- Remark 4.4 needs the proper-parabolic qualification even for a
split torus. The all-one cocharacter survives the missing singleton. -/
theorem remark_4_4_scalar :
    let K := rowTorus k balanced
    let U := levelGE k outer 0
    Appears K U ∧ ¬ Allowed K {U} ∧ IsRelativelyGIrreducible k _ K (flagStab {U}) ∧
      ∃ c : Cocharacter k K.carrier, c ≠ trivialCocharacter k K.carrier ∧
        dynamicParabolic k _ (K.cocharacter k c) = ⊤ := by
  intro K U
  obtain ⟨hu, -, hi, -, -, -⟩ := hyper_example k (by decide) (balanced_outer k)
  have hw : (fun _ : Fin 4 => (1 : ℤ)) ∈ allowedWeights K :=
    rowTorus_lift k ![1,1,1] (by decide)
  obtain ⟨c, hc⟩ := (mem_allowedWeights_iff K _).mp hw
  refine ⟨hu, ?_, hi, c, ?_, by rw [hc, parabolic_eq_top_iff_weights]; exact fun _ _ => le_rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, he⟩
    have hf : flagStab {U} = dynamicParabolic k _ (K.cocharacter k a) := by
      rw [← he]
      obtain ⟨v, -, hv⟩ := diagonalSubgroup_weights (rowTorus_le k balanced) a
      rw [hv, flagStab_steps_weights]
    have ht := hf.trans (hi a hf.le)
    unfold U at ht
    rw [← hyper_steps, flagStab_steps_weights, parabolic_eq_top_iff_weights] at ht
    exact (show ¬hyper 0 ≤ hyper 3 by decide) (ht 0 3)
  · intro he
    rw [he, K.cocharacter_trivial] at hc
    have hz : cocharOfWeights k (0 : Fin 4 → ℤ) = trivialCocharacter k (GLScheme k (Fin 4)) := by
      apply Cocharacter.ext
      exact cocharOfWeights_hom_zero (n := Fin 4) k
    exact zero_ne_one (α := ℤ) (congrFun (cocharOfWeights_inj k (hz.trans hc)) 0)

end AlgebraicGeometry.GroupScheme.«GL».FourRows
