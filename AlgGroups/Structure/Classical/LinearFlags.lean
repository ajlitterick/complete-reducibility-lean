import AlgGroups.Structure.Classical.TransvectionFlags
import AlgGroups.Structure.Classical.DiagonaliseCocharacters
import AlgGroups.Structure.Levi.LeviConjugacy

/-! # The flag of a point subgroup and its stabiliser -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

abbrev Pt (k : Type u) [Field k] (n : Type) [Fintype n] [DecidableEq n] :=
  Points (Spec[k] (GLHopf k n)) (baseSpec k)

noncomputable def act : Pt k n ≃* ((n → k) ≃ₗ[k] (n → k)) :=
  (ofMatrix k).symm.trans (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k _))

lemma act_matrix (g : Matrix.GeneralLinearGroup n k) (v : n → k) :
    act (ofMatrix k g) v = g.val.mulVec v := by
  simp only [act, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

noncomputable def move (g : Pt k n) : Submodule k (n → k) ≃o Submodule k (n → k) :=
  Submodule.orderIsoMapComap (act g)

variable {x y : Pt k n} {U W : Submodule k (n → k)}
  {F D : Set (Submodule k (n → k))} {H P Q : Subgroup (Pt k n)}

lemma mem_move (v : n → k) : v ∈ move x W ↔ act x⁻¹ v ∈ W := by
  rw [move, Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv, map_inv]
  rfl

lemma move_mul (x y : Pt k n) (W : Submodule k (n → k)) :
    move (x * y) W = move x (move y W) := by
  ext v
  simp only [mem_move, mul_inv_rev, map_mul, mul_apply_eq_comp]

@[simp] lemma move_one (W : Submodule k (n → k)) : move (1 : Pt k n) W = W := by
  ext v
  simp [mem_move]

/-- Preservation is stepwise, including for a family that is not a chain. -/
def Stable (H : Subgroup (Pt k n)) (F : Set (Submodule k (n → k))) : Prop :=
  ∀ W ∈ F, ∀ x ∈ H, ∀ v ∈ W, act x v ∈ W

def flagStab (F : Set (Submodule k (n → k))) : Subgroup (Pt k n) where
  carrier := {x | ∀ W ∈ F, move x W = W}
  one_mem' := fun W _ => move_one W
  mul_mem' := by
    intro a b ha hb W hw
    rw [move_mul, hb W hw, ha W hw]
  inv_mem' := by
    intro a ha W hw
    apply (move a).injective
    rw [← move_mul, mul_inv_cancel, move_one, ha W hw]

lemma stable_iff : Stable H F ↔ H ≤ flagStab F := by
  constructor
  · intro h x hx W hw
    ext v
    rw [mem_move]
    exact ⟨fun hv => by simpa only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
      map_one, one_apply_eq_self] using h W hw x hx _ hv,
      h W hw _ (H.inv_mem hx) v⟩
  · intro h W hw x hx v hv
    rw [← h hx W hw, mem_move, map_inv]
    change (act x).symm (act x v) ∈ W
    rwa [LinearEquiv.symm_apply_apply]

/-- The nonzero proper invariant subspaces. For a parabolic this is a flag. -/
def steps (P : Subgroup (Pt k n)) : Set (Submodule k (n → k)) :=
  {W | W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ x ∈ P, ∀ v ∈ W, act x v ∈ W}

lemma steps_anti (h : P ≤ Q) : steps Q ⊆ steps P :=
  fun _ hw => ⟨hw.1, hw.2.1, fun x hx => hw.2.2 x (h hx)⟩

lemma flagStab_anti (h : F ⊆ D) : flagStab D ≤ flagStab F :=
  fun _ hx W hw => hx W (h hw)

lemma le_flagStab_steps (P : Subgroup (Pt k n)) : P ≤ flagStab (steps P) :=
  stable_iff.mp fun _ hw => hw.2.2

lemma steps_weights (w : n → ℤ) :
    W ∈ steps (dynamicParabolic k _ (cocharOfWeights k w)) ↔
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∃ m, W = levelGE k w m := by
  rw [← invariant_iff_level]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h g hg v hv
    rw [← act_matrix]
    exact h _ hg v hv
  · intro h x hx v hv
    obtain ⟨g, rfl⟩ := (ofMatrix k (n := n)).surjective x
    rw [act_matrix]
    exact h g hx v hv

lemma flagStab_steps_weights (w : n → ℤ) :
    flagStab (steps (dynamicParabolic k _ (cocharOfWeights k w))) =
      dynamicParabolic k _ (cocharOfWeights k w) := by
  refine le_antisymm ?_ (le_flagStab_steps _)
  intro x hx
  obtain ⟨g, rfl⟩ := (ofMatrix k (n := n)).surjective x
  rw [mem_dynamicParabolic_cocharOfWeights_iff,
    ← mulVec_levelGE_iff w Set.univ (by simp) g.val]
  intro m _ v hv
  by_cases hb : levelGE k w m = ⊥
  · simp [hb] at hv ⊢
    simp [hv]
  by_cases ht : levelGE k w m = ⊤
  · simp [ht]
  rw [← act_matrix]
  exact stable_iff.mpr le_rfl _ ((steps_weights w).mpr ⟨hb, ht, m, rfl⟩) _ hx v hv


lemma mem_steps_iff : W ∈ steps P ↔ W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ x ∈ P, move x W = W := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h x hx
    have hs : Stable P {W} := by rintro _ rfl; exact h
    exact stable_iff.mp hs hx W rfl
  · intro h
    have hs : P ≤ flagStab {W} := by rintro x hx _ rfl; exact h x hx
    exact stable_iff.mpr hs W rfl

lemma move_mem_steps (g : Pt k n) :
    move g W ∈ steps (P.map (MulAut.conj g).toMonoidHom) ↔ W ∈ steps P := by
  rw [mem_steps_iff, mem_steps_iff, ← (move g).map_bot, ← (move g).map_top]
  simp only [ne_eq, (move g).injective.eq_iff]
  rw [(move g).map_bot, (move g).map_top]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have he (x : Pt k n) : move (MulAut.conj g x) (move g W) = move g (move x W) := by
    rw [← move_mul, MulAut.conj_apply, inv_mul_cancel_right, move_mul]
  constructor
  · intro h x hx
    apply (move g).injective
    rw [← he]
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, he, h x hx]

lemma flagStab_steps_map (g : Pt k n) (h : flagStab (steps (P.map (MulAut.conj g).toMonoidHom)) =
    P.map (MulAut.conj g).toMonoidHom) : flagStab (steps P) = P := by
  refine le_antisymm ?_ (le_flagStab_steps _)
  intro x hx
  have hm : MulAut.conj g x ∈ flagStab (steps (P.map (MulAut.conj g).toMonoidHom)) := by
    intro U hu
    obtain ⟨W, rfl⟩ := (move g).surjective U
    rw [← move_mul, MulAut.conj_apply, inv_mul_cancel_right, move_mul,
      hx W ((move_mem_steps g).mp hu)]
  rw [h] at hm
  obtain ⟨y, hy, he⟩ := hm
  exact (MulAut.conj g).injective he ▸ hy

lemma parabolic_conj (c : Cocharacter k (Spec[k] (GLHopf k n)))
    (g : WithConv (GLHopf k n →ₐ[k] k)) :
    (dynamicParabolic k _ c).map (MulAut.conj (Spec.mapMulEquiv g)).toMonoidHom =
      dynamicParabolic k _ (cocharConj g c) := by
  ext x
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := k)).surjective x
  rw [← killsIdeal_parabolic_iff_mem, killsIdeal_dynamicParabolicIdeal_cocharConj_iff,
    killsIdeal_parabolic_iff_mem, map_mul, map_mul, map_inv]
  constructor
  · rintro ⟨x, hx, he⟩
    rw [← he, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel,
      one_mul, inv_mul_cancel_right]
    exact hx
  · intro h
    exact ⟨_, h, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩

variable {R S : Subgroup (Pt k n)}

/-- A rational change of basis suffices over any field, even a finite field. -/
lemma diagonalize (c : Cocharacter k (Spec[k] (GLHopf k n))) :
    ∃ g w, cocharConj g c = cocharOfWeights k w := by
  obtain ⟨g,w,rfl⟩ := exists_conj_cocharOfWeights k c
  obtain ⟨p,hp⟩ := (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := k)).surjective (ofMatrix k g)
  rw [← hp]
  refine ⟨p⁻¹,w,?_⟩
  let c := cocharOfWeights k w
  apply Cocharacter.ext
  change (c.hom ≫ conjBy ((baseSpecIsoUnit k).inv ≫ Spec.mapMulEquiv p)) ≫
    conjBy ((baseSpecIsoUnit k).inv ≫ Spec.mapMulEquiv p⁻¹) = c.hom
  rw [comp_conjBy, comp_conjBy, map_inv, GrpObj.comp_inv, GrpObj.comp_inv]
  group

lemma flagStab_steps (h : IsRParabolic k _ R) : flagStab (steps R) = R := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨g, w, he⟩ := diagonalize c
  apply flagStab_steps_map (Spec.mapMulEquiv g)
  rw [parabolic_conj, he, flagStab_steps_weights]

lemma stable_steps_iff (h : IsRParabolic k _ R) : Stable S (steps R) ↔ S ≤ R := by
  rw [stable_iff, flagStab_steps h]

lemma steps_subset_iff (h : IsRParabolic k _ R) : steps R ⊆ steps S ↔ S ≤ R := by
  refine ⟨fun hs => ?_, steps_anti⟩
  exact (le_flagStab_steps S).trans ((flagStab_anti hs).trans (flagStab_steps h).le)

lemma steps_eq_iff (h : IsRParabolic k _ R) (h' : IsRParabolic k _ S) :
    steps R = steps S ↔ R = S := by
  rw [Set.Subset.antisymm_iff, steps_subset_iff h, steps_subset_iff h', and_comm,
    le_antisymm_iff.symm]


open Submodule

variable {d : ℕ} {U : Submodule k (Fin d → k)} {x : Pt k (Fin d)}

lemma move_eq_of_mem (h : ∀ v ∈ U, act x v ∈ U) : move x U = U := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [move, orderIsoMapComap_apply, map_le_iff_le_comap]; exact fun _ => h _
  · rw [move, orderIsoMapComap_apply, LinearEquiv.finrank_map_eq]

end AlgebraicGeometry.GroupScheme.«GL»
