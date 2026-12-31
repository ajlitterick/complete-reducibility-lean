import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-! # Stabilisers of tuples modulo the action kernel

S is the connected semisimple component of T. The proof uses that S
is perfect and that it meets the kernel in a finite central subgroup. -/
open Subgroup
universe u
namespace AlgebraicGeometry.GroupScheme
variable {N G Q : Type u} [Group N] [Group G] [Group Q]
  {S T : Subgroup N} (p : N →* Q) {n : ℕ}

def tupleFix (T : Subgroup G) (v : Fin n → G) : Subgroup G :=
  T ⊓ centralizer (Set.range v)

theorem mem_tupleFix {v : Fin n → G} {U : Subgroup G} {x : G} :
    x ∈ tupleFix U v ↔ x ∈ U ∧ ∀ i, v i * x = x * v i := by
  rw [tupleFix,mem_inf,mem_centralizer_iff,Set.forall_mem_range]

theorem finite_of_finite_inter {D : Subgroup N} (hi : S.relIndex T ≠ 0)
    (hd : D ≤ T) (hf : Finite (S ⊓ D : Subgroup N)) : Finite D := by
  apply Nat.finite_of_card_ne_zero
  rw [← relIndex_bot_left]
  apply relIndex_ne_zero_trans (K := S ⊓ D)
  · rw [relIndex_bot_left]
    exact Nat.card_pos.ne'
  · rw [inf_relIndex_right]
    exact mt (relIndex_eq_zero_of_le_right hd) hi

theorem finite_of_finite_map (D : Subgroup N)
    (hk : Finite (D ⊓ p.ker : Subgroup N)) (hm : Finite (D.map p)) : Finite D := by
  apply Nat.finite_of_card_ne_zero
  rw [← relIndex_bot_left]
  apply relIndex_ne_zero_trans (K := D ⊓ p.ker)
  · rw [relIndex_bot_left]
    exact Nat.card_pos.ne'
  · rw [inf_relIndex_left,← MonoidHom.comap_bot,relIndex_comap,relIndex_bot_left]
    exact Nat.card_pos.ne'

theorem map_tupleFix_le (T : Subgroup N) (v : Fin n → N) :
    (tupleFix T v).map p ≤ tupleFix (T.map p) (p ∘ v) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨ht,he⟩ := mem_tupleFix.mp hx
  exact mem_tupleFix.mpr ⟨⟨_,ht,rfl⟩,fun i => by
    simp only [Function.comp_apply,← map_mul,he i]⟩

theorem map_tupleFix_eq (hp : Function.Injective p) (T : Subgroup N) (v : Fin n → N) :
    (tupleFix T v).map p = tupleFix (T.map p) (p ∘ v) := by
  refine le_antisymm (map_tupleFix_le p T v) ?_
  intro x hx
  obtain ⟨⟨a,ha,rfl⟩,h⟩ := mem_tupleFix.mp hx
  exact ⟨a,mem_tupleFix.mpr ⟨ha,fun i => hp (by rw [map_mul,map_mul]; exact h i)⟩,rfl⟩

/-- Projecting the tuple cannot create an infinite stabiliser. On S
the discrepancy is measured by a tuple in the finite central kernel. -/
theorem finite_tupleFix_map [S.Normal] (hi : S.relIndex T ≠ 0) (hs : S ≤ T)
    (hf : Finite (S ⊓ p.ker : Subgroup N)) (v : Fin n → N)
    (h : Finite (tupleFix T v)) : Finite (tupleFix (T.map p) (p ∘ v)) := by
  let E := tupleFix (T.map p) (p ∘ v)
  let D := T ⊓ E.comap p
  have hd : D.map p = E := by
    refine le_antisymm (map_le_iff_le_comap.mpr inf_le_right) ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (mem_tupleFix.mp hx).1
    exact ⟨_,⟨hy,hx⟩,rfl⟩
  suffices Finite D by
    change Finite E
    rw [← hd]
    exact Set.finite_coe_iff.mpr ((Set.toFinite (D : Set N)).image p)
  apply finite_of_finite_inter hi (show D ≤ T from inf_le_left)
  let c (x : N) (i : Fin n) := x * v i * x⁻¹ * (v i)⁻¹
  let Z := S ⊓ p.ker
  apply Set.finite_coe_iff.mpr
  apply Set.Finite.of_finite_fibers c
  · refine (Set.finite_range (fun z : Fin n → Z => fun i => (z i : N))).subset ?_
    rintro _ ⟨x,⟨hx,_,hx'⟩,rfl⟩
    refine ⟨fun i => ⟨c x i,?_,?_⟩,rfl⟩
    · rw [show c x i = x * (v i * x⁻¹ * (v i)⁻¹) by simp only [c,mul_assoc]]
      exact S.mul_mem hx ((inferInstance : S.Normal).conj_mem _ (S.inv_mem hx) _)
    · have e : p (v i) * p x = p x * p (v i) := (mem_tupleFix.mp (mem_comap.mp hx')).2 i
      change p (c x i) = 1
      simp only [c,map_mul,map_inv,← e,mul_inv_cancel_right,mul_inv_cancel]
  · rintro _ ⟨a,ha,rfl⟩
    refine ((Set.toFinite (tupleFix T v : Set N)).image (fun b => a*b)).subset ?_
    rintro x ⟨hx,he⟩
    refine ⟨a⁻¹*x,mem_tupleFix.mpr ⟨T.mul_mem (T.inv_mem (hs ha.1)) (hs hx.1),?_⟩,
      mul_inv_cancel_left _ _⟩
    intro i
    have ee : c x i = c a i := congrFun (show c x = c a from he) i
    have eq : x * v i * x⁻¹ = a * v i * a⁻¹ := mul_right_cancel ee
    calc
      v i * (a⁻¹*x) = a⁻¹ * (a * v i * a⁻¹) * x := by group
      _ = a⁻¹ * (x * v i * x⁻¹) * x := by rw [eq]
      _ = a⁻¹*x * v i := by group

theorem finite_tupleFix_of_map (hk : Finite (T ⊓ p.ker : Subgroup N))
    (v : Fin n → N) (h : Finite (tupleFix (T.map p) (p ∘ v))) :
    Finite (tupleFix T v) :=
  finite_of_finite_map p _
    (Set.finite_coe_iff.mpr ((Set.toFinite (↑(T ⊓ p.ker : Subgroup N) : Set N)).subset
      (show tupleFix T v ⊓ p.ker ≤ T ⊓ p.ker from inf_le_inf_right _ inf_le_left)))
    (Set.finite_coe_iff.mpr ((Set.toFinite (tupleFix (T.map p) (p ∘ v) : Set Q)).subset
      (map_tupleFix_le p T v)))

/-- The action of the image actor on Q has trivial kernel. The
three-subgroups lemma applies because S is perfect. -/
theorem image_action_kernel (hperf : ⁅S,S⁆ = S) (hk : p.ker = centralizer (S : Set N)) :
    T.map p ⊓ center Q = ⊥ := by
  let D := T ⊓ (center Q).comap p
  have hc : ⁅S,D⁆ ≤ p.ker := by
    refine commutator_le.mpr fun x _ y hy => MonoidHom.mem_ker.mpr ?_
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp (mem_comap.mp hy.2)) _
  have h₁ : ⁅⁅S,D⁆,S⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr (hc.trans hk.le)
  have h₂ : ⁅⁅D,S⁆,S⁆ = ⊥ := by rw [commutator_comm D S,h₁]
  have hd : D ≤ p.ker := by
    rw [hk,← commutator_eq_bot_iff_le_centralizer,commutator_comm,← hperf]
    exact commutator_commutator_eq_bot_of_rotate h₁ h₂
  apply eq_bot_iff.mpr
  rintro x ⟨⟨a,ha,rfl⟩,hx⟩
  exact mem_bot.mpr (MonoidHom.mem_ker.mp (hd ⟨ha,hx⟩))

end AlgebraicGeometry.GroupScheme
