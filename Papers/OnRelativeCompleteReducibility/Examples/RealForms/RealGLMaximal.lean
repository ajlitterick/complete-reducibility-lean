import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealGLRational

/-! # Maximality need not be preserved by extension of scalars -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.WeilGL

variable {n : ℕ}

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R] {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] Coord n}
  {P Q : Subgroup (Pt n)} {U V : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ))}

variable [Algebra.FiniteType ℝ R]

/-- A real parabolic is specified by one complex parabolic, preserving
and reflecting the order, including the whole group. -/
noncomputable def parabolicOrderIso (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    {P : Subgroup (Pt n) // IsRParabolic ℂ (D n) P} ≃o
      {U : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)) // IsRationalParabolic ℝ (ambient R) U} where
  toEquiv := Equiv.ofBijective
    (fun P => ⟨descend e P.1, rational_descend ht P.2⟩)
    ⟨by
      intro P Q h
      have hh : descend e P.1 = descend e Q.1 := congrArg Subtype.val h
      exact Subtype.ext (le_antisymm ((descend_le_iff (e := e)).mp hh.le) ((descend_le_iff (e := e)).mp hh.ge)), by
      intro U
      obtain ⟨P, hp, he⟩ := (rational_iff ht).mp U.property
      exact ⟨⟨P, hp⟩, Subtype.ext he.symm⟩⟩
  map_rel_iff' := descend_le_iff

/-- Maximal proper objects transfer through a top-preserving order
embedding whose image on a specified family is the target family. -/
theorem maximal_transfer {α β : Type*} [PartialOrder α] [PartialOrder β]
    [OrderTop α] [OrderTop β] (f : α → β) (hf : ∀ {x y}, f x ≤ f y ↔ x ≤ y)
    (ht : ∀ {x}, f x = ⊤ ↔ x = ⊤) {p : α → Prop} {q : β → Prop}
    (hq : ∀ y, q y ↔ ∃ x, p x ∧ y = f x) {x : α} (hx : p x) :
    Maximal (fun y => q y ∧ y ≠ ⊤) (f x) ↔ Maximal (fun z => p z ∧ z ≠ ⊤) x := by
  constructor
  · intro h
    refine ⟨⟨hx, mt ht.mpr h.1.2⟩, ?_⟩
    rintro z ⟨hz, hn⟩ hle
    exact hf.mp (h.le_of_ge (y := f z)
      ⟨(hq _).mpr ⟨_, hz, rfl⟩, mt ht.mp hn⟩ (hf.mpr hle))
  · intro h
    refine ⟨⟨(hq _).mpr ⟨_, hx, rfl⟩, mt ht.mp h.1.2⟩, ?_⟩
    rintro y ⟨hy, hn⟩ hle
    obtain ⟨z, hz, rfl⟩ := (hq _).mp hy
    exact hf.mpr (h.le_of_ge (y := z) ⟨hz, mt ht.mpr hn⟩ (hf.mp hle))

theorem maximal_iff (ht : ∀ x, Paired e.toBialgHom x (twist x))
    (hp : IsRParabolic ℂ (D n) P) :
    IsMaximalRationalParabolic ℝ (ambient R) (descend e P) ↔
      IsMaximalRelativeRParabolic ℂ (D n) (ClosedSubgroupScheme.top _) P := by
  apply maximal_transfer (descend e) descend_le_iff descend_eq_top_iff _
    (isRelativeRParabolic_top_iff.mpr hp)
  intro U
  rw [rational_iff ht]
  exact exists_congr fun P => and_congr isRelativeRParabolic_top_iff.symm Iff.rfl

/-- All proper real parabolics of this form fail geometric maximality. -/
theorem strict_overgroup (ht : ∀ x, Paired e.toBialgHom x (twist x))
    (hu : IsRationalParabolic ℝ (ambient R) U) (hn : U ≠ ⊤) :
    ∃ V, IsRParabolic ℂ (ℂ ⊗[ℝ] R) V ∧ U < V ∧ V < ⊤ := by
  obtain ⟨P, hp, rfl⟩ := (rational_iff ht).mp hu
  have hP : P ≠ ⊤ := mt (descend_eq_top_iff (e := e)).mpr hn
  have hT : IsRParabolic ℂ (D n) ⊤ :=
    ⟨_, (dynamicParabolic_trivial ℂ (D n)).symm⟩
  refine ⟨product e P ⊤, (geometric_iff e).mpr ⟨_, _, hp, hT, rfl⟩,
    lt_of_le_not_ge (product_le_iff.mpr ⟨le_rfl, le_top⟩) ?_,
    lt_top_iff_ne_top.mpr (fun h => hP (product_eq_top_iff.mp h).1)⟩
  intro h
  apply hP
  apply top_unique
  intro x _
  have hy : conjugate n (conjugate n x) ∈ P :=
    (product_le_iff.mp h).2 (Subgroup.mem_top (conjugate n x))
  rwa [conjugate_twice] at hy

theorem not_geometric_maximal (ht : ∀ x, Paired e.toBialgHom x (twist x))
    (hu : IsRationalParabolic ℝ (ambient R) U) :
    ¬ IsMaximalRelativeRParabolic ℂ (ℂ ⊗[ℝ] R) (ambient R) U := by
  intro h
  obtain ⟨V, hv, hlt, hn⟩ := strict_overgroup ht hu h.ne_top
  exact hlt.not_ge (h.le_of_ge ⟨isRelativeRParabolic_top_iff.mpr hv, hn.ne⟩ hlt.le)

end AlgebraicGeometry.GroupScheme.RealForm.WeilGL
