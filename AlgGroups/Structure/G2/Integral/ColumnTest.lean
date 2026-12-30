import AlgGroups.Structure.G2.Integral.LocalPivot

/-! # A finite test for preservation of the two forms over any ring -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R] {S : Subgroup (Transform R)}
  {x y : V R} {g : Transform R}

lemma unitAxis_induction {P : V R → Prop} (h : ∀ i, P (unitAxis R i))
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ r : R, ∀ x, P x → P (r • x)) (z : V R) :
    P z := by
  have h0 : P 0 := by simpa using mul 0 _ (h 0)
  have hs (s : Finset (Fin 7)) : P (∑ i ∈ s, z i • unitAxis R i) := by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact add _ _ (mul _ _ (h i)) ih
  have he : ∑ i, z i • unitAxis R i = z := by
    ext j
    simp [Finset.sum_apply,unitAxis,Pi.single_apply]
  exact he ▸ hs Finset.univ

/-- Values on the seven columns, their 21 distinct pairs, and their
35 distinct triples suffice over every commutative ring. -/
structure ColumnTest (g : Transform R) : Prop where
  quad : ∀ i, q (g (unitAxis R i)) = q (unitAxis R i)
  pair : ∀ i j, i < j →
    B (g (unitAxis R i)) (g (unitAxis R j)) = B (unitAxis R i) (unitAxis R j)
  tri : ∀ i j l, i < j → j < l →
    f (g (unitAxis R i)) (g (unitAxis R j)) (g (unitAxis R l)) =
      f (unitAxis R i) (unitAxis R j) (unitAxis R l)

namespace ColumnTest

lemma pair_basis (h : ColumnTest g) (i j : Fin 7) :
    B (g (unitAxis R i)) (g (unitAxis R j)) = B (unitAxis R i) (unitAxis R j) := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact h.pair i j hij
  · have he (x : V R) : B x x = 2*q x := by unfold B q; ring
    rw [he,he,h.quad]
  · rw [B_comm,h.pair _ _ hji,B_comm]

lemma pair_extend (x : V R)
    (h : ∀ i, B (g x) (g (unitAxis R i)) = B x (unitAxis R i)) (y : V R) :
    B (g x) (g y) = B x y := by
  refine unitAxis_induction (P := fun y => B (g x) (g y) = B x y) h ?_ ?_ y
  · intro a b ha hb
    rw [map_add,B_add,B_add,ha,hb]
  · intro r a ha
    rw [map_smul,B_smul,B_smul,ha]

lemma pair_all (h : ColumnTest g) (x y : V R) : B (g x) (g y) = B x y := by
  refine pair_extend _ (fun i => ?_) _
  rw [B_comm, pair_extend _ (h.pair_basis i) x, B_comm]

lemma quad_all (h : ColumnTest g) (x : V R) : q (g x) = q x := by
  refine unitAxis_induction (P := fun z => q (g z) = q z) h.quad ?_ ?_ x
  · intro a b ha hb
    rw [map_add]
    have he := h.pair_all a b
    rw [polar,polar,ha,hb] at he
    linear_combination he
  · intro r a ha
    rw [map_smul,q_smul,q_smul,ha]

lemma tri_basis (h : ColumnTest g) (i j l : Fin 7) :
    f (g (unitAxis R i)) (g (unitAxis R j)) (g (unitAxis R l)) =
      f (unitAxis R i) (unitAxis R j) (unitAxis R l) := by
  let P (a b c : Fin 7) := f (g (unitAxis R a)) (g (unitAxis R b)) (g (unitAxis R c)) =
    f (unitAxis R a) (unitAxis R b) (unitAxis R c)
  have cyc {a b c} (hp : P b c a) : P a b c := by
    unfold P
    rw [f_cycle, hp, f_cycle (unitAxis R a)]
  have sw {a b c} (hp : P b a c) : P a b c := by
    unfold P
    rw [f_swap, hp, f_swap (unitAxis R b)]
  have eq (a b : Fin 7) : P a a b := by unfold P; rw [f_repeat,f_repeat]
  have first {a b c} (hab : a < b) : P a b c := by
    rcases lt_trichotomy b c with hbc|rfl|hcb
    · exact h.tri _ _ _ hab hbc
    · exact cyc (eq _ _)
    rcases lt_trichotomy a c with hac|rfl|hca
    · exact sw (cyc (h.tri _ _ _ hac hcb))
    · exact cyc (cyc (eq _ _))
    · exact cyc (cyc (h.tri _ _ _ hca hab))
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact first hij
  · exact eq _ _
  · exact sw (first hji)

lemma tri_extend (x z : V R)
    (h : ∀ i, f (g x) (g (unitAxis R i)) (g z) = f x (unitAxis R i) z) (y : V R) :
    f (g x) (g y) (g z) = f x y z := by
  refine unitAxis_induction (P := fun y => f (g x) (g y) (g z) = f x y z) h ?_ ?_ y
  · intro a b ha hb
    rw [map_add,f_add,f_add,ha,hb]
  · intro r a ha
    rw [map_smul,f_smul,f_smul,ha]

lemma tri_all (h : ColumnTest g) (x y z : V R) : f (g x) (g y) (g z) = f x y z := by
  refine tri_extend _ _ (fun i => ?_) _
  rw [f_cycle,f_cycle x]
  refine tri_extend _ _ (fun j => ?_) _
  rw [f_cycle,f_cycle (unitAxis R i)]
  exact tri_extend _ _ (fun l => h.tri_basis j l i) _

end ColumnTest

theorem preserves_iff_columnTest (g : Transform R) : Preserves g ↔ ColumnTest g :=
  ⟨fun h => ⟨fun _ => h.quad _,fun _ _ _ => h.pair _ _,fun _ _ _ _ _ => h.tri _ _ _⟩,
    fun h => ⟨h.quad_all,h.tri_all⟩⟩

end SplitG2
