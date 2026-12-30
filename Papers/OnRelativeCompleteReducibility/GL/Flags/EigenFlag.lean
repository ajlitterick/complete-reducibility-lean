import Papers.OnRelativeCompleteReducibility.GL.Flags.Profiles
import Papers.OnRelativeCompleteReducibility.Parabolics.Units.UnitSeparation

/-! # Recovering simultaneous eigenspaces from an ambient Levi -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
variable {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

variable {S : Subgroup (Pt k n)} {w : n → ℤ}

noncomputable def inBasis (S : Subgroup (Pt k n)) (g : Pt k n) (s : S) :
    Matrix.GeneralLinearGroup n k :=
  (ofMatrix k).symm (MulAut.conj g s.val)

lemma inBasis_centralizer (c : Cocharacter k (Spec[k] (GLHopf k n)))
    (hc : Subgroup.centralizer (S : Set _) = dynamicLevi k _ c)
    {g : WithConv (GLHopf k n →ₐ[k] k)} (hg : cocharConj g c = cocharOfWeights k w) :
    BlockCentralizer (inBasis S (Spec.mapMulEquiv g)) w := by
  let x := Spec.mapMulEquiv g
  intro b
  rw [← hg, show dynamicLevi k _ (cocharConj g c) =
    dynamicLevi k _ (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ x) c) from rfl,
    mem_dynamicLevi_conj_iff, ← hc, Subgroup.mem_centralizer_iff]
  have he (s : S) : inBasis S x s * b = b * inBasis S x s ↔
      s.val * (x⁻¹ * ofMatrix k b * x) = (x⁻¹ * ofMatrix k b * x) * s.val := by
    rw [← (ofMatrix k).injective.eq_iff, map_mul, map_mul, inBasis,
      MulEquiv.apply_symm_apply, ← (MulAut.conj x).injective.eq_iff
        (a := s.val * _) (b := _ * s.val), map_mul, map_mul]
    simp [MulAut.conj_apply, mul_assoc]
  exact ⟨fun h s hs => (he ⟨s, hs⟩).mp (h _), fun h s => (he s).mpr (h _ s.property)⟩

lemma move_joint_iff (g : Pt k n) (χ : S → k) (v : n → k) :
    v ∈ move g (jointSpace S χ) ↔ ∀ s : S, (inBasis S g s).val.mulVec v = χ s • v := by
  rw [mem_move]
  change (∀ s : S, act s.val (act g⁻¹ v) = χ s • act g⁻¹ v) ↔ _
  apply forall_congr'
  intro s
  rw [← (act g).injective.eq_iff, map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel,
    map_one, one_apply_eq_self, ← act_matrix, inBasis, MulEquiv.apply_symm_apply,
    MulAut.conj_apply, mul_assoc]

lemma jointSpace_index [Nontrivial kˣ] (g : Pt k n) (h : BlockCentralizer (inBasis S g) w)
    (i : n) :
    move g (jointSpace S fun s => (inBasis S g s).val i i) = levelEq k w (w i) := by
  ext x
  rw [move_joint_iff, h.eigen_iff]

lemma eigenBlocks_iff [Nontrivial kˣ] (g : Pt k n) (h : BlockCentralizer (inBasis S g) w) :
    W ∈ eigenBlocks S ↔ W ≠ ⊥ ∧ ∃ m, W = (move g).symm (levelEq k w m) := by
  constructor
  · rintro ⟨hn, χ, rfl⟩
    have hb : move g (jointSpace S χ) ≠ ⊥ := by
      rw [← (move g).map_bot]
      exact (move g).injective.ne hn
    obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv'
    have he : χ = fun s => (inBasis S g s).val i i := by
      funext s
      have he := congrFun ((move_joint_iff g χ v).mp hv s) i
      rw [h.diagonal s, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at he
      exact (mul_right_cancel₀ (show v i ≠ 0 from hi) he).symm
    rw [he] at hn ⊢
    exact ⟨hn, w i, by rw [← jointSpace_index g h i, OrderIso.symm_apply_apply]⟩
  · rintro ⟨hn, m, rfl⟩
    have hb : levelEq k w m ≠ ⊥ := fun he => hn (by rw [he, OrderIso.map_bot])
    obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv'
    have he : w i = m := Classical.byContradiction fun hne => hi (mem_levelEq.mp hv i hne)
    subst m
    exact ⟨hn, _, by rw [← jointSpace_index g h i, OrderIso.symm_apply_apply]⟩

/-- No torus hypothesis. It is enough that the centraliser is the Levi
for the chosen representative of the flag. -/
theorem givesFlag_of_centralizer [IsAlgClosed k] {d : ℕ} {T : Subgroup (Pt k (Fin d))}
    (c : Cocharacter k (Spec[k] (GLHopf k (Fin d))))
    (h : Subgroup.centralizer (T : Set _) = dynamicLevi k _ c) :
    GivesFlag (eigenBlocks T) (steps (dynamicParabolic k _ c)) := by
  obtain ⟨g, w, hg⟩ := diagonalize c
  have : Infinite kˣ := infinite_units_of_infinite_field
  let x := Spec.mapMulEquiv g
  let e := move x
  have hc := inBasis_centralizer c h hg
  refine ⟨_, internal_map e.symm (levelEq_internal w), fun _ => eigenBlocks_iff x hc, ?_⟩
  intro W
  rw [← move_mem_steps x, show x = Spec.mapMulEquiv g from rfl, parabolic_conj, hg, steps_weights]
  have hb : e W = ⊥ ↔ W = ⊥ := by rw [← e.map_bot, e.injective.eq_iff, e.map_bot]
  have ht : e W = ⊤ ↔ W = ⊤ := by rw [← e.map_top, e.injective.eq_iff, e.map_top]
  change (e W ≠ ⊥ ∧ e W ≠ ⊤ ∧ ∃ m, e W = levelGE k w m) ↔ _
  simp only [ne_eq, hb, ht]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun m => ?_
  rw [← tailSpace_levelEq, ← e.eq_symm_apply, tailSpace, tailSpace]
  simp only [OrderIso.map_iSup]

end AlgebraicGeometry.GroupScheme.«GL»
