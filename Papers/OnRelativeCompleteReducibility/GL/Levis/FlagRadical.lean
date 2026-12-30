import Papers.OnRelativeCompleteReducibility.GL.Levis.IsolatedWeights
import Papers.OnRelativeCompleteReducibility.GL.Flags.Decomposition
import Papers.OnRelativeCompleteReducibility.GL.Weights.Unitriangular
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LimitOn

/-! # Reading the dynamic unipotent subgroup from the point flag -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

/-- Every nonzero vector is changed by a vector strictly higher in the filtration. -/
def Raises (F : Set (Submodule k (n → k))) (g : Pt k n) : Prop :=
  ∀ x, x ≠ 0 → ∃ U ∈ insert ⊥ F, x ∉ U ∧ act g x - x ∈ U

lemma Raises.mono {g : Pt k n} (h : Raises F g) (hle : F ⊆ D) : Raises D g := by
  intro x hx
  obtain ⟨U,hu,hx',hv⟩ := h x hx
  exact ⟨U,Set.insert_subset_insert hle hu,hx',hv⟩

lemma raises_weights (w : n → ℤ) (g : Pt k n) :
    g ∈ dynamicUnipotent k _ (cocharOfWeights k w) ↔
      Raises (steps (dynamicParabolic k _ (cocharOfWeights k w))) g := by
  classical
  obtain ⟨a,rfl⟩ := (ofMatrix k).surjective g
  rw [mem_dynamicUnipotent_cocharOfWeights_iff]
  constructor
  · intro h x hx
    let s := Finset.univ.filter fun j => x j ≠ 0
    have hs (j) : j ∈ s ↔ x j ≠ 0 := by simp [s]
    obtain ⟨j,hj,hmin⟩ := s.exists_min_image w
      (show s.Nonempty by
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
        exact ⟨i,(hs i).mpr hi⟩)
    let U := levelGE k w (w j + 1)
    have hn : x ∉ U := fun hu => (hs j).mp hj (mem_levelGE.mp hu j (by omega))
    refine ⟨U,?_,hn,?_⟩
    · by_cases hb : U = ⊥
      · exact .inl hb
      · exact .inr ((steps_weights w).mpr ⟨hb,fun ht => hn (by rw [ht];trivial),_,rfl⟩)
    · rw [act_matrix]
      have he : a.val.mulVec x - x = (a.val - 1).mulVec x := by
        rw [Matrix.sub_mulVec,Matrix.one_mulVec]
      rw [he]
      apply mem_levelGE.mpr
      intro i hi
      apply Finset.sum_eq_zero
      intro l _
      change (a.val - 1) i l * x l = 0
      by_cases hl : x l = 0
      · rw [hl,mul_zero]
      · have hle := hmin l ((hs l).mpr hl)
        rw [Matrix.sub_apply,Matrix.one_apply,h i l (by omega),sub_self,zero_mul]
  · intro h i j hij
    have hn : (Pi.single j (1 : k) : n → k) ≠ 0 := fun he =>
      one_ne_zero (α := k) (by simpa using congrFun he j)
    obtain ⟨U,hu,hx,hy⟩ := h _ hn
    have hz : (act (ofMatrix k a) (Pi.single j 1) - (Pi.single j 1 : n → k)) i = 0 := by
      rcases hu with rfl | hu
      · change _ = (0 : n → k) at hy
        exact congrFun hy i
      · obtain ⟨_,_,m,rfl⟩ := (steps_weights _).mp hu
        have hlt := lt_of_not_ge (mt (single_mem_level_iff _ _ _).mpr hx)
        exact mem_levelGE.mp hy i (lt_of_le_of_lt hij hlt)
    rw [act_matrix,Matrix.mulVec_single_one,Pi.sub_apply,sub_eq_zero] at hz
    simpa [Pi.single_apply,eq_comm] using hz

lemma raises_map (g x : Pt k n) :
    Raises (steps (P.map (MulAut.conj g).toMonoidHom)) (MulAut.conj g x) ↔
      Raises (steps P) x := by
  have dir (g x : Pt k n) (P : Subgroup (Pt k n)) (h : Raises (steps P) x) :
      Raises (steps (P.map (MulAut.conj g).toMonoidHom)) (MulAut.conj g x) := by
    intro y hy
    obtain ⟨z,rfl⟩ := (act g).surjective y
    obtain ⟨U,hu,hz,he⟩ := h z (by rintro rfl;exact hy (map_zero _))
    have hm (v : n → k) : act g v ∈ move g U ↔ v ∈ U := by
      rw [mem_move,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    refine ⟨move g U,?_,mt (hm z).mp hz,?_⟩
    · rcases hu with rfl|hu
      · exact .inl (move g).map_bot
      · exact .inr ((move_mem_steps g).mpr hu)
    · rw [← mul_apply_eq_comp,← map_mul,MulAut.conj_apply,inv_mul_cancel_right,
        map_mul,mul_apply_eq_comp,← map_sub]
      exact (hm _).mpr he
  refine ⟨fun h => ?_,dir g x P⟩
  simpa only [map_conj_cancel,MulAut.conj_apply,inv_inv,← mul_assoc,
    inv_mul_cancel,one_mul,inv_mul_cancel_right] using dir g⁻¹ _ _ h

theorem mem_unipotent_iff_raises (c : Cocharacter k (Spec[k] (GLHopf k n))) (x : Pt k n) :
    x ∈ dynamicUnipotent k _ c ↔ Raises (steps (dynamicParabolic k _ c)) x := by
  obtain ⟨p,w,he⟩ := diagonalize c
  let g := Spec.mapMulEquiv p
  have hu : (dynamicUnipotent k _ c).map (MulAut.conj g).toMonoidHom =
      dynamicUnipotent k _ (cocharConj p c) := conjSubgroup_dynamicUnipotent g c
  rw [← raises_map g,show g = Spec.mapMulEquiv p from rfl,parabolic_conj,he,← raises_weights,← he,← hu]
  simp only [Subgroup.mem_map_equiv,g,MulEquiv.symm_apply_apply]

variable {c d : Cocharacter k (Spec[k] (GLHopf k n))}

theorem unipotent_anti (h : dynamicParabolic k _ c ≤ dynamicParabolic k _ d) :
    dynamicUnipotent k _ d ≤ dynamicUnipotent k _ c := by
  intro g hg
  rw [mem_unipotent_iff_raises] at hg ⊢
  exact hg.mono (steps_anti h)

theorem unipotent_eq_of_parabolic_eq (h : dynamicParabolic k _ c = dynamicParabolic k _ d) :
    dynamicUnipotent k _ c = dynamicUnipotent k _ d :=
  le_antisymm (unipotent_anti h.ge) (unipotent_anti h.le)

/-- Inside a fixed GL parabolic the Levis are an antichain, on rational
points even for small fields. -/
theorem levi_eq_of_le (hl : IsRLeviOf k _ H (dynamicParabolic k _ c))
    (hle : H ≤ dynamicLevi k _ c) : H = dynamicLevi k _ c := by
  obtain ⟨d,hp,rfl⟩ := hl
  refine le_antisymm hle ?_
  intro x hx
  obtain ⟨⟨l,u⟩,he,-⟩ :=
    dynamicParabolic_decomp k _ d (hp.le (dynamicLevi_le_dynamicParabolic k _ c hx))
  change x = l.val * u.val at he
  have h1 : u.val ∈ dynamicLevi k _ c ⊓ dynamicUnipotent k _ c := by
    refine ⟨?_,(unipotent_eq_of_parabolic_eq hp).ge u.property⟩
    rw [← inv_mul_eq_iff_eq_mul.mpr he]
    exact (dynamicLevi k _ c).mul_mem ((dynamicLevi k _ c).inv_mem (hle l.property)) hx
  rw [dynamicLevi_inf_dynamicUnipotent,Subgroup.mem_bot] at h1
  rw [he,h1,mul_one]
  exact l.property

end AlgebraicGeometry.GroupScheme.«GL»
