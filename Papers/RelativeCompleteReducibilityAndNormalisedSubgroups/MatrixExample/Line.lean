import AlgGroups.Structure.Classical.LinearFlags

/-! # The line stabiliser in Example 4.10

The only proper nonzero step stable under this maximal parabolic is the
line itself. This excludes all conjugates of a weight parabolic with a
proper step containing two distinct coordinate vectors. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open FlagParabolics «GL»

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

def lineWeight (a : n) (i : n) : ℤ := if i = a then 1 else 0

variable (k) in
noncomputable def line (a : n) : Submodule k (n → k) := k ∙ Pi.single a (1 : k)

variable (k) in
noncomputable def stabiliser (a : n) : Subgroup (Pt k n) :=
  dynamicParabolic k _ (cocharOfWeights k (lineWeight a))

omit [Fintype n] in
theorem line_eq (a : n) : line k a = levelGE k (lineWeight a) 1 := by
  ext x
  rw [line,Submodule.mem_span_singleton,mem_levelGE]
  constructor
  · rintro ⟨r,rfl⟩ i hi
    have h : i ≠ a := by rintro rfl; simp [lineWeight] at hi
    simp [h]
  · intro h
    refine ⟨x a,funext fun i => ?_⟩
    by_cases hi : i = a
    · subst i
      simp
    · simp [hi,h i (by simp [lineWeight,hi])]

private theorem only_step {a : n} {W : Submodule k (n → k)}
    (h : W ∈ steps (stabiliser k a)) : W = line k a := by
  obtain ⟨hb,ht,m,rfl⟩ := (steps_weights _).mp h
  by_cases hm : m ≤ 0
  · exact (ht (top_unique (fun y _ => mem_levelGE.mpr fun i hi => by
      unfold lineWeight at hi
      split_ifs at hi <;> omega))).elim
  by_cases hm' : 1 < m
  · apply (hb _).elim
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    exact (funext fun i => mem_levelGE.mp hy i (by
      unfold lineWeight
      split_ifs <;> omega))
  rw [line_eq,show m = 1 by omega]

theorem line_stabiliser (a : n) : stabiliser k a = flagStab {line k a} := by
  apply le_antisymm
  · rw [← stable_iff]
    rintro _ rfl x hx y hy
    obtain ⟨g,rfl⟩ := (ofMatrix k).surjective x
    rw [stabiliser,mem_dynamicParabolic_cocharOfWeights_iff] at hx
    rw [act_matrix,line_eq]
    rw [line_eq] at hy
    exact (mulVec_levelGE_iff (lineWeight a) Set.univ (by simp) g.val).mpr hx 1 trivial y hy
  · unfold stabiliser
    rw [← flagStab_steps_weights (lineWeight a)]
    exact flagStab_anti fun _ h => Set.mem_singleton_iff.mpr (only_step h)

/-- If the line stabiliser is in a conjugate diagonal parabolic, at most
one coordinate can have weight strictly greater than the minimum. -/
theorem no_two (a : n) (g : Pt k n) (w : n → ℤ)
    (hp : (stabiliser k a).map (MulAut.conj g).toMonoidHom ≤
      dynamicParabolic k _ (cocharOfWeights k w))
    {i j s : n} (hne : i ≠ j) (hi : w s < w i) (hj : w s < w j) : False := by
  let W := levelGE k w (w s + 1)
  have hs (l : n) (hl : w s < w l) : Pi.single l (1 : k) ∈ W := by
    refine mem_levelGE.mpr fun z hz => ?_
    exact Pi.single_eq_of_ne (show z ≠ l from fun he => by subst z; omega) _
  have hb : W ≠ ⊥ := by
    intro h
    have hh := hs i hi
    rw [h,Submodule.mem_bot] at hh
    simpa using congrFun hh i
  have ht : W ≠ ⊤ := by
    intro h
    have hh : Pi.single s (1 : k) ∈ W := h.ge trivial
    simpa using mem_levelGE.mp hh s (by omega)
  have hw := steps_anti hp ((steps_weights w).mpr ⟨hb,ht,_,rfl⟩)
  obtain ⟨U,he⟩ := (move g).surjective W
  rw [← he,move_mem_steps] at hw
  rw [only_step hw,line,move,Submodule.orderIsoMapComap_apply,
    Submodule.map_span,Set.image_singleton] at he
  have hx := hs i hi
  have hy := hs j hj
  rw [← he,Submodule.mem_span_singleton] at hx hy
  obtain ⟨r,hr⟩ := hx
  obtain ⟨t,ht⟩ := hy
  have h := congrArg (fun z : n → k => t • z) hr
  rw [smul_comm,ht] at h
  have ht0 : t = 0 := by simpa [hne] using (congrFun h i).symm
  rw [ht0,zero_smul] at ht
  simpa using congrFun ht j

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
