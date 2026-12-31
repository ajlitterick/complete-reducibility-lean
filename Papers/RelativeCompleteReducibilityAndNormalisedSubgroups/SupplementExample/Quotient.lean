import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Supplement

/-! # The split quotients and the obstruction to lifting in Remark 3.2

We can use either the quotient by the additive subgroup or the actual
normaliser quotient. In both cases the image of the outer lift generates
a complement, and it has no involutory preimage.
-/

open AlgebraicGeometry WithConv Subgroup
open scoped Pointwise
universe u v
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2] (a : k)
local notation:max "N" => WithConv (Coords a →ₐ[k] k)

variable {Q : Type v} [Group Q] (π : WithConv (Coords a →ₐ[k] k) →* Q)
  (hu : U a ≤ π.ker) (hc : π.ker ≤ C a)

include hu hc in
theorem image_K (i : Bool) (m : SL k) (z : k) :
    π (g a (i,m,z)) ∈ (K a).map π ↔ i = false := by
  constructor
  · rintro ⟨_,⟨n,rfl⟩,hn⟩
    have h : (embed a n)⁻¹ * g a (i,m,z) ∈ π.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hn,inv_mul_cancel]
    have he := hc h
    rw [← map_inv] at he
    change g a (false,n⁻¹,0) * g a (i,m,z) ∈ C a at he
    rw [g_mul,g_C] at he
    simpa [op] using he.1
  · rintro rfl
    have he : g a (false,m,z) = embed a m * g a (false,1,z) := by
      change _ = g a (false,m,0) * _
      rw [g_mul]
      simp [op,twist_one]
    rw [he,map_mul,MonoidHom.mem_ker.mp (hu ((g_U a false 1 z).mpr ⟨rfl,rfl⟩)),mul_one]
    exact ⟨_,⟨m,rfl⟩,rfl⟩

include hu hc in
theorem quotient_order : orderOf (π (lift a)) = 2 :=
  orderOf_eq_prime (by rw [← map_pow]; exact hu (lift_sq_mem a))
    (fun h => Bool.false_ne_true ((g_C a true 1 0).mp (hc h)).1.symm)

include hu hc in
theorem quotient_split (hs : Function.Surjective π) :
    IsCompl ((K a).map π) (zpowers (π (lift a))) := by
  have hh : zpowers (π (lift a)) ≤ (H a).map π :=
    zpowers_le.mpr ⟨_,(lift_mem a).1,rfl⟩
  constructor
  · rw [Subgroup.disjoint_def]
    intro x hx hy
    obtain ⟨_,⟨i,z,rfl⟩,rfl⟩ := hh hy
    obtain rfl := (image_K a π hu hc i 1 z).mp hx
    exact hu ((g_U a false 1 z).mpr ⟨rfl,rfl⟩)
  · rw [codisjoint_iff]
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨t,rfl⟩ := hs x
    obtain ⟨⟨i,m,z⟩,rfl⟩ := g_surj a t
    have h := mem_sup_left ((image_K a π hu hc false m z).mpr rfl)
      (T := zpowers (π (lift a)))
    cases i
    · exact h
    · have he : g a (true,m,z) = g a (false,m,z) * lift a := by
        rw [lift,g_mul]
        simp [op,twist_one]
      rw [he,map_mul]
      exact mul_mem h (mem_sup_right (mem_zpowers _))

theorem outside_square (ha : a ≠ 0) (m : SL k) (z : k) :
    (g a (true,m,z))^2 ≠ 1 := by
  intro h
  rw [sq,g_mul,← g_one a] at h
  have he := congrArg (fun p : Data k => p.2.2) (g_inj a h)
  exact ha (by simpa [op,CharTwo.add_self_eq_zero] using he)

include hc in
theorem no_involutory_lift (ha : a ≠ 0) {y : N} (hy : π y = π (lift a)) :
    y ^ 2 ≠ 1 := by
  obtain ⟨⟨i,m,z⟩,rfl⟩ := g_surj a y
  have h : (lift a)⁻¹ * g a (i,m,z) ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hy,inv_mul_cancel]
  have he := hc h
  rw [lift,g_inv,g_mul,g_C] at he
  cases i
  · exact (Bool.false_ne_true he.1.symm).elim
  exact outside_square a ha m z

include hu hc in
theorem nonsplit (ha : a ≠ 0) :
    ¬ ∃ s : Q →* N, Function.RightInverse s π := by
  rintro ⟨s,hs⟩
  apply no_involutory_lift a π hc ha (hs (π (lift a)))
  rw [← map_pow,← quotient_order a π hu hc,pow_orderOf_eq_one,map_one]

include hu hc in
/-- Restricting either quotient to the four-component supplement gives a
surjection with kernel the corresponding intersection. A section would give
a section before restriction, hence an involution lifting the outer class. -/
theorem nonsplit_restriction (ha : a ≠ 0) (hs : Function.Surjective π) :
    let f := π.comp (M a).subtype
    Function.Surjective f ∧
    f.ker.map (M a).subtype = M a ⊓ π.ker ∧
    ¬ ∃ s : Q →* (M a), Function.RightInverse s f := by
  refine ⟨?_,le_antisymm ?_ ?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨m,hm,z,hz,rfl⟩ := show x ∈ (M a : Set N) * (U a : Set N) from
      (M_cover a).symm ▸ Set.mem_univ _
    exact ⟨⟨m,hm⟩,by
      change π m = π (m * z)
      rw [map_mul,MonoidHom.mem_ker.mp (hu hz),mul_one]⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩
  · rintro x ⟨hm,hx⟩
    exact ⟨⟨x,hm⟩,hx,rfl⟩
  · rintro ⟨s,h⟩
    exact nonsplit a π hu hc ha ⟨(M a).subtype.comp s,h⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
