import Papers.OnRelativeCompleteReducibility.GL.Levis.BlockInvariant

/-! # The three blocks of two complementary two-step flags -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open DirectSum Submodule

variable {k : Type u} [Field k] {d : ℕ}
  {U M W N : Submodule k (Fin d → k)} {H : Subgroup (Pt k (Fin d))}

structure TwoStepPair (U M W N : Submodule k (Fin d → k)) : Prop where
  left : U ≤ M
  right : W ≤ N
  first : IsCompl U N
  second : IsCompl W M

namespace TwoStepPair

variable (h : TwoStepPair U M W N)
include h

lemma split_left : U ⊔ (M ⊓ N) = M := by
  rw [inf_comm, ← sup_inf_assoc_of_le N h.left, h.first.sup_eq_top, top_inf_eq]

lemma split_right : (M ⊓ N) ⊔ W = N := by
  rw [sup_comm, ← sup_inf_assoc_of_le M h.right, h.second.sup_eq_top, top_inf_eq]

lemma internal : IsInternal ![U,M ⊓ N,W] := by
  rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, iSupIndep_fin_three, iSup_fin_three]
  change (Disjoint U ((M ⊓ N) ⊔ W) ∧ Disjoint (M ⊓ N) (W ⊔ U) ∧ Disjoint W (U ⊔ M ⊓ N)) ∧
    U ⊔ M ⊓ N ⊔ W = ⊤
  rw [h.split_left, h.split_right, h.second.symm.sup_eq_top]
  refine ⟨⟨h.first.disjoint,?_,h.second.disjoint⟩,rfl⟩
  rw [disjoint_iff, inf_assoc, inf_comm N, sup_inf_assoc_of_le U h.right, h.first.inf_eq_bot,
    sup_bot_eq, h.second.symm.inf_eq_bot]

lemma middle_dim :
    Module.finrank k (M ⊓ N : Submodule k (Fin d → k)) + Module.finrank k U =
      Module.finrank k M := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq U (M ⊓ N)
  rw [h.split_left, (h.first.disjoint.mono_right (show M ⊓ N ≤ N from inf_le_right)).eq_bot,
    finrank_bot, add_zero] at he
  exact (add_comm _ _).trans he.symm

theorem stabilizer :
    flagStab {U,M} ⊓ flagStab {W,N} = flagStab (Set.range ![U,M ⊓ N,W]) := by
  ext g
  constructor
  · rintro ⟨hu,hw⟩ _ ⟨i,rfl⟩
    have hm : move g M = M := hu M (Set.mem_insert_of_mem _ rfl)
    have hn : move g N = N := hw N (Set.mem_insert_of_mem _ rfl)
    fin_cases i
    · exact hu _ (Set.mem_insert _ _)
    · change move g (M ⊓ N) = _
      rw [(move g).map_inf, hm, hn]
      rfl
    · exact hw _ (Set.mem_insert _ _)
  · intro hf
    have hu : move g U = U := hf _ (Set.mem_range_self 0)
    have hw : move g W = W := hf _ (Set.mem_range_self 2)
    have hm : move g (M ⊓ N) = M ⊓ N := hf _ (Set.mem_range_self 1)
    have ha : move g M = M := by
      conv_lhs => rw [← h.split_left]
      rw [(move g).map_sup,hu,hm,h.split_left]
    have hb : move g N = N := by
      conv_lhs => rw [← h.split_right]
      rw [(move g).map_sup,hm,hw,h.split_right]
    constructor
    · rintro L (rfl|he)
      · exact hu
      · exact (show L = M from he).symm ▸ ha
    · rintro L (rfl|he)
      · exact hw
      · exact (show L = N from he).symm ▸ hb

end TwoStepPair

end AlgebraicGeometry.GroupScheme.«GL»
