import Papers.OnRelativeCompleteReducibility.GL.Levis.StableOpposite
import Papers.OnRelativeCompleteReducibility.GL.Levis.TwoStepProduct

/-! # Opposites of two-step flags and the criterion for a Levi -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open DirectSum Submodule

variable {k : Type u} [Field k] {d : ℕ}
  {U M W N : Submodule k (Fin d → k)} {H : Subgroup (Pt k (Fin d))}
  {D F : Set (Submodule k (Fin d → k))}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}

lemma IsStepFlag.eq_of_dim (h : IsStepFlag D) (hu : U ∈ D) (hw : W ∈ D)
    (he : Module.finrank k U = Module.finrank k W) : U = W := by
  rcases h.1.total hu hw with h|h
  · exact eq_of_le_of_finrank_eq h he
  · exact (eq_of_le_of_finrank_eq h he.symm).symm

/-- Every opposite flag is obtained by a splitting with three blocks.
The two given steps may even coincide. -/
theorem IsStepFlag.opposite_pair (hd : IsStepFlag D) (ho : Opposite {U,M} D) (hle : U ≤ M) :
    ∃ W N, D = {W,N} ∧ TwoStepPair U M W N := by
  obtain ⟨N,hN,hUN⟩ := ho.1 U (Set.mem_insert _ _)
  obtain ⟨W,hW,hMW⟩ := ho.1 M (Set.mem_insert_of_mem _ rfl)
  have hu := finrank_add_eq_of_isCompl hUN
  have hm := finrank_add_eq_of_isCompl hMW
  have hr : W ≤ N := by
    rcases hd.1.total hW hN with h|h
    · exact h
    · have := finrank_mono hle
      exact (eq_of_le_of_finrank_le h (by omega)).ge
  refine ⟨W,N,?_,hle,hr,hUN,hMW.symm⟩
  ext Z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro hz
    obtain ⟨T,ht,hc⟩ := ho.2 Z hz
    have hs := finrank_add_eq_of_isCompl hc
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact .inr (hd.eq_of_dim hz hN (by omega))
    · exact .inl (hd.eq_of_dim hz hW (by omega))
  · rintro (rfl|rfl)
    · exact hW
    · exact hN

lemma SignedFlags.right (h : SignedFlags K F D) : Allowed K D := by
  obtain ⟨c,-,hd⟩ := h
  exact ⟨_,⟨c.neg,rfl⟩,by rw [K.cocharacter_neg,hd]⟩

/-- For arbitrary reductive K, relative complete reducibility of an
ambient Levi means precisely that its complementary flag is allowed. -/
theorem StableOpposite.relativeCR_iff_allowed [IsAlgClosed k] (hk : K.IsReductive k)
    (hf : Allowed K F) (hl : IsRLeviOf k _ H (flagStab F))
    (hd : StableOpposite H F D) :
    IsRelativelyGCompletelyReducible k _ K H ↔ Allowed K D := by
  refine ⟨fun h => ((hd.relativeCR_iff hf hl).mp h).right,fun h => ?_⟩
  have ho := hd.2.1
  rw [← hf.flag.stabilizer.2, ← hd.1.stabilizer.2] at ho
  have hp := (opposite_iff_partner hk hf.stab h.stab).mp ho
  rw [← hd.inf_eq hf.flag hl]
  exact hp.relativeCR_inf (glHopf_isReductive k d)

end AlgebraicGeometry.GroupScheme.«GL»
