import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Group

/-! # The subgroups K, U = 𝔾ₐ, H and M in the example of Remark 3.2 -/

open AlgebraicGeometry WithConv Subgroup
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] (a : k)
local notation:max "N" => WithConv (Coords a →ₐ[k] k)

noncomputable def embed : SL k →* N where
  toFun m := g a (false,m,0)
  map_one' := g_one a
  map_mul' m n := by rw [g_mul]; simp [op,twist]

noncomputable def translate : Multiplicative k →* N where
  toFun x := g a (false,1,x.toAdd)
  map_one' := g_one a
  map_mul' x y := by rw [g_mul]; simp [op,twist_one]

noncomputable abbrev K := (embed a).range
noncomputable abbrev U := (translate a).range
noncomputable abbrev C := centralizer (K a : Set N)

noncomputable def H : Subgroup N where
  carrier := {x | ∃ i z, g a (i,1,z) = x}
  one_mem' := ⟨false,0,g_one _⟩
  mul_mem' := by
    rintro _ _ ⟨i,x,rfl⟩ ⟨j,y,rfl⟩
    rw [g_mul]
    simp only [op,twist_one,mul_one]
    exact ⟨_,_,rfl⟩
  inv_mem' := by
    rintro _ ⟨i,x,rfl⟩
    rw [g_inv]
    simp only [rev,inv_one,twist_one]
    exact ⟨_,_,rfl⟩

theorem g_K (i : Bool) (m : SL k) (z : k) :
    g a (i,m,z) ∈ K a ↔ i = false ∧ z = 0 := by
  constructor
  · rintro ⟨n,h⟩
    have he : (false,n,(0 : k)) = (i,m,z) := g_inj a h
    cases he
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨m,rfl⟩

theorem g_U (i : Bool) (m : SL k) (z : k) :
    g a (i,m,z) ∈ U a ↔ i = false ∧ m = 1 := by
  constructor
  · rintro ⟨x,h⟩
    have he : (false,(1 : SL k),x.toAdd) = (i,m,z) := g_inj a h
    cases he
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨Multiplicative.ofAdd z,rfl⟩

theorem g_H (i : Bool) (m : SL k) (z : k) :
    g a (i,m,z) ∈ H a ↔ m = 1 := by
  constructor
  · rintro ⟨j,x,h⟩
    exact (congrArg (fun p : Data k => p.2.1) (g_inj a h)).symm
  · rintro rfl
    exact ⟨i,z,rfl⟩

theorem U_central : U a ≤ center N := by
  rintro _ ⟨x,rfl⟩
  rw [mem_center_iff]
  intro y
  obtain ⟨p,rfl⟩ := g_surj a y
  change g a p * g a (false,1,x.toAdd) = g a (false,1,x.toAdd) * g a p
  rw [g_mul,g_mul]
  simp [op,twist_one,show ∀ m : SL k, twist false m = m from fun _ => rfl,add_comm]

instance : (U a).Normal := normal_of_le_center (U_central a)

theorem g_conj (i : Bool) (m n : SL k) (z : k) :
    g a (i,m,z) * g a (false,n,0) * (g a (i,m,z))⁻¹ =
      g a (false,m * twist i n * m⁻¹,0) := by
  rw [mul_inv_eq_iff_eq_mul,g_mul,g_mul]
  simp [op,show ∀ t : SL k, twist false t = t from fun _ => rfl]

instance : (K a).Normal where
  conj_mem := by
    rintro _ ⟨m,rfl⟩ x
    obtain ⟨⟨i,n,z⟩,rfl⟩ := g_surj a x
    change g a (i,n,z) * g a (false,m,0) * (g a (i,n,z))⁻¹ ∈ _
    rw [g_conj]
    exact ⟨_,rfl⟩

variable [CharP k 2]

noncomputable def M : Subgroup N where
  carrier := {x | ∃ i m z, (z = 0 ∨ z = a) ∧ g a (i,m,z) = x}
  one_mem' := ⟨false,1,0,.inl rfl,g_one _⟩
  mul_mem' := by
    rintro _ _ ⟨i,m,z,hz,rfl⟩ ⟨j,n,w,hw,rfl⟩
    rw [g_mul]
    refine ⟨_,_,_,?_,rfl⟩
    simp only
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;>
      split <;> simp [CharTwo.add_self_eq_zero]
  inv_mem' := by
    rintro _ ⟨i,m,z,hz,rfl⟩
    rw [g_inv]
    refine ⟨_,_,_,?_,rfl⟩
    simp only
    rcases hz with rfl|rfl <;> split <;> simp [sub_eq_add_neg,CharTwo.neg_eq]

theorem g_M (i : Bool) (m : SL k) (z : k) :
    g a (i,m,z) ∈ M a ↔ z = 0 ∨ z = a := by
  constructor
  · rintro ⟨j,n,w,hw,h⟩
    have he : w = z := congrArg (fun p : Data k => p.2.2) (g_inj a h)
    exact he ▸ hw
  · exact fun h => ⟨i,m,z,h,rfl⟩

theorem K_le_M : K a ≤ M a :=
  by rintro _ ⟨m,rfl⟩; exact (g_M a false m 0).mpr (.inl rfl)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
