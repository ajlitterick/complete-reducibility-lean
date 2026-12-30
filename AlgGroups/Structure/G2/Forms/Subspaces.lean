import AlgGroups.Structure.G2.Forms.SingularLines
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Transporting split singular subspaces -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {U W : Space k} {x : V k} {g h : Transform k}

open Submodule

abbrev send (g : Transform k) : Space k ≃o Space k := orderIsoMapComap g

lemma mem_send : x ∈ send g U ↔ g.symm x ∈ U := by
  rw [send, orderIsoMapComap_apply, mem_map_equiv]

@[simp] lemma send_mem : g x ∈ send g U ↔ x ∈ U :=
  mem_send.trans (by rw [g.symm_apply_apply])

lemma send_le_iff : send g U ≤ W ↔ ∀ x ∈ U, g x ∈ W := by
  exact ⟨fun he _ hx => he (send_mem.mpr hx), by
    rintro ht _ ⟨x, hx, rfl⟩
    exact ht x hx⟩

lemma send_trans (g h : Transform k) (U : Space k) : send (g.trans h) U = send h (send g U) := by
  ext x
  rw [mem_send, mem_send, mem_send]
  rfl

@[simp] lemma finrank_send (g : Transform k) (U : Space k) :
    Module.finrank k (send g U) = Module.finrank k U :=
  g.finrank_map_eq U

lemma Preserves.send_singular (hg : Preserves g) (hu : Singular U) : Singular (send g U) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact (hg.quad _).trans (hu.quad _ hx)
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩ z
    obtain ⟨w, rfl⟩ := g.surjective z
    exact (hg.tri _ _ _).trans (hu.tri hy _ hx _)

lemma Preserves.send_perp (hg : Preserves g) (U : Space k) :
    send g (perp U) = perp (send g U) := by
  ext y
  obtain ⟨z, rfl⟩ := g.surjective y
  rw [send_mem]
  constructor
  · rintro hz _ ⟨x, hx, rfl⟩
    exact (hg.pair _ _).trans (hz x hx)
  · intro hz x hx
    exact (hg.pair _ _).symm.trans (hz _ (send_mem.mpr hx))

lemma Preserves.send_delta (hg : Preserves g) (U : Space k) :
    send g (delta U) = delta (send g U) := by
  ext y
  obtain ⟨z, rfl⟩ := g.surjective y
  rw [send_mem]
  constructor
  · rintro hz _ ⟨x, hx, rfl⟩ w
    obtain ⟨v, rfl⟩ := g.surjective w
    exact (hg.tri _ _ _).trans (hz x hx v)
  · intro hz x hx v
    exact (hg.tri _ _ _).symm.trans (hz _ (send_mem.mpr hx) (g v))

lemma singular_iff_send (hg : Preserves g) : Singular (send g U) ↔ Singular U := by
  refine ⟨fun h => ?_, hg.send_singular⟩
  have he := hg.symm.send_singular h
  rw [← send_trans, LinearEquiv.self_trans_symm] at he
  simpa [send] using he

lemma send_perp_disjoint (hg : Preserves g) :
    Disjoint (send g W) (perp (send g U)) ↔ Disjoint W (perp U) := by
  rw [← hg.send_perp, disjoint_iff, disjoint_iff, ← (send g).map_inf, ← (send g).map_bot,
    (send g).injective.eq_iff, (send g).map_bot]

lemma exists_nonzero_of_dim {d : ℕ} (hu : Module.finrank k U = d + 1) :
    ∃ x ∈ U, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (by
    rintro rfl
    rw [finrank_bot] at hu
    omega)

/-- A single nonzero generator determines the contraction radical
of a line. -/
lemma mem_delta_of_line (hu : Module.finrank k U = 1) (hx : x ∈ U) (hn : x ≠ 0)
    (y : V k) : y ∈ delta U ↔ ∀ z, f x y z = 0 := by
  refine ⟨fun hh => hh _ hx, ?_⟩
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
    ((finrank_span_singleton hn).trans hu.symm)
  intro hh t ht z
  rw [← he, mem_span_singleton] at ht
  obtain ⟨r, rfl⟩ := ht
  rw [f_swap, f_smul, f_swap x, hh, neg_zero, mul_zero, neg_zero]

end SplitG2
