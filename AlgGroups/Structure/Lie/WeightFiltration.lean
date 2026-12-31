import AlgGroups.Structure.Lie.Weights

/-! # Comparing dimensions using the associated graded Lie algebra

Compare two subspaces by projecting the pieces of the decreasing
cocharacter filtration onto their corresponding weight spaces. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
local notation:max "D₀" => PointDerivation k A
local notation:max "P" c:max i:max => pdWeightProj c i

-- The decreasing filtration on a given Lie subspace.
noncomputable def part (c : Cocharacter k (Spec[k] A))
    (W : Submodule k D₀) (i : ℤ) : Submodule k D₀ where
  carrier := {D | D ∈ W ∧ ∀ j < i, P c j D = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨W.add_mem hx hy,fun j hj => by rw [map_add,hx' j hj,hy' j hj,add_zero]⟩
  smul_mem' := by
    rintro r x ⟨hx,hx'⟩
    exact ⟨W.smul_mem r hx,fun j hj => by rw [map_smul,hx' j hj,smul_zero]⟩

variable (c : Cocharacter k (Spec[k] A))

theorem part_succ (W : Submodule k D₀) (i : ℤ) :
    part c W (i+1) = part c W i ⊓ LinearMap.ker (P c i) := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx,fun j hj => h j (by omega)⟩,h i (by omega)⟩
  · rintro ⟨⟨hx,h⟩,hi⟩
    refine ⟨hx,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j
      exact hi
    exact h j (by omega)

variable [Algebra.FiniteType k A]

theorem part_dim (W : Submodule k D₀) (i : ℤ) :
    Module.finrank k ((part c W i).map (P c i)) +
      Module.finrank k (part c W (i+1)) = Module.finrank k (part c W i) := by
  let S := part c W i
  have h := ((P c i).domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective S.subtype S.injective_subtype _).finrank_eq,
    Submodule.map_comap_subtype] at h
  rw [part_succ]
  exact h

theorem compare_parts (V W : Submodule k D₀)
    (h : ∀ i, (part c V i).map (P c i) ≤ (part c W i).map (P c i)) :
    Module.finrank k V ≤ Module.finrank k W := by
  obtain ⟨S,hS⟩ := exists_finset_pdWeightProj_eq_zero c
  obtain ⟨lo,hlo⟩ := S.finite_toSet.bddBelow
  obtain ⟨hi,hhi⟩ := S.finite_toSet.bddAbove
  have low (U : Submodule k D₀) : part c U lo = U := by
    refine le_antisymm (fun _ hx => hx.1) fun x hx => ⟨hx,fun j hj => ?_⟩
    exact hS x j (fun hmem => hj.not_ge (hlo hmem))
  have high (U : Submodule k D₀) (i : ℤ) (hi' : hi < i) : part c U i = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨_,hx⟩
    apply (Submodule.mem_bot k).mpr
    apply eq_zero_of_forall_pdWeightProj_eq_zero c
    intro j
    by_cases hj : j ∈ S
    · exact hx j (lt_of_le_of_lt (hhi hj) hi')
    · exact hS x j hj
  have bound (n : ℕ) (i : ℤ) (hi' : hi < i+n) :
      Module.finrank k (part c V i) ≤ Module.finrank k (part c W i) := by
    induction n generalizing i with
    | zero => rw [high V i (by omega),high W i (by omega)]
    | succ n ih =>
      rw [← part_dim c V i,← part_dim c W i]
      exact Nat.add_le_add (Submodule.finrank_mono (h i)) (ih (i+1) (by omega))
  have hfinal := bound (hi+1-lo).toNat lo (by omega)
  rw [low V,low W] at hfinal
  exact hfinal

end AlgebraicGeometry.GroupScheme
