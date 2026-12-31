import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Reduction

/-! # Example 3.10(2) and the hyperbolic plane -/

open AlgebraicGeometry
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {m d : ℕ}

private def hyperbolicQ (k : Type u) [Field k] : QuadraticForm k (k × k) :=
  QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k)

private lemma polar (x y : k × k) :
    (hyperbolicQ k).polarBilin x y = x.1 * y.2 + x.2 * y.1 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  change (x.1+y.1)*(x.2+y.2) - x.1*x.2 - y.1*y.2 = _
  ring

private lemma left_regular (x : k × k)
    (h : ∀ y, (hyperbolicQ k).polarBilin x y = 0) : x = 0 := by
  simp_rw [polar] at h
  exact Prod.ext (by simpa using h (0,1)) (by simpa using h (1,0))

/-- The regular hyperbolic plane, with quadratic form xy. -/
def hyperbolicPlane (k : Type u) [Field k] : ClassicalForm k (k × k) where
  B := (hyperbolicQ k).polarBilin
  Q := hyperbolicQ k
  kind := .inr rfl
  regular := fun x _ => left_regular x

local notation "H" => hyperbolicPlane k

lemma plane_B (x y : k × k) : (H).B x y = x.1 * y.2 + x.2 * y.1 := polar x y

lemma plane_Q (x : k × k) : (H).Q x = x.1 * x.2 := rfl

lemma plane_nd : (H).B.Nondegenerate := by
  refine ⟨left_regular, fun x hx => ?_⟩
  exact Prod.ext (by simpa [plane_B] using hx (0,1)) (by simpa [plane_B] using hx (1,0))

lemma plane_scale (t : kˣ) : scale k t ∈ isometries H := by
  constructor
  · intro x y
    simp only [LinearEquiv.coe_toLinearMap, scale_apply, plane_B, smul_eq_mul]
    congr 1
    · rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
    · rw [mul_mul_mul_comm, Units.inv_mul, one_mul]
  · intro x
    simp only [LinearEquiv.coe_toLinearMap, scale_apply, plane_Q, smul_eq_mul]
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]

private lemma plane_diagonal {f : (k × k) ≃ₗ[k] (k × k)} (hf : f ∈ isometries H)
    (h : (f (1,0)).2 = 0) : f ∈ (scale k).range := by
  have hab : (f (1,0)).1 * (f (0,1)).2 = 1 := by
    simpa [plane_B,h] using hf.1 (1,0) (0,1)
  have h' : (f (0,1)).1 = 0 := by
    have hq : (f (0,1)).1 * (f (0,1)).2 = 0 := hf.2 (0,1) |>.trans (zero_mul _)
    exact (mul_eq_zero.mp hq).resolve_right (right_ne_zero_of_mul_eq_one hab)
  let t : kˣ := ⟨_,_,hab,(mul_comm _ _).trans hab⟩
  refine ⟨t,LinearEquiv.ext ?_⟩
  rintro ⟨x,y⟩
  conv_rhs => rw [show (x,y) = x • ((1,0):k × k) + y • ((0,1):k × k) by simp,
    map_add, map_smul, map_smul]
  change ((f (1,0)).1 * x, (f (0,1)).2 * y) = _
  simp [Prod.ext_iff,h,h',mul_comm]

variable [IsAlgClosed k] (b : (k × k) ≃ₗ[k] (Fin m → k))

/-- On the hyperbolic plane the identity component is just the split torus.
The other coset interchanges the null axes. -/
theorem special_orthogonal_plane : classical H b = (scale k).range := by
  have hle : (scale k).range ≤ isometries H := by
    rintro _ ⟨t,rfl⟩
    exact plane_scale t
  let s := LinearEquiv.prodComm k k k
  have hs : s ∈ isometries H := by
    constructor
    · intro x y
      simp [s,plane_B,add_comm]
    · intro x
      simp [s,plane_Q,mul_comm]
  have ht : component b (scale k).range = (scale k).range :=
    torus_component b (LinearEquiv.refl k (k × k))
  refine (component_of_cover b hle ((Set.finite_singleton s).insert 1) ?_).trans ht
  intro f hf
  have hq : (f (1,0)).1 * (f (1,0)).2 = 0 := hf.2 (1,0) |>.trans (mul_zero _)
  rcases mul_eq_zero.mp hq with hx|hx
  · exact ⟨s,.inr rfl,plane_diagonal ((isometries _).mul_mem ((isometries _).inv_mem hs) hf) hx⟩
  · exact ⟨1,.inl rfl,by rw [inv_one,one_mul]; exact plane_diagonal hf hx⟩

/-- The doubled plane, a regular orthogonal space of dimension four. -/
abbrev doubledPlane (k : Type u) [Field k] := orthSum plane_nd plane_nd (same (hyperbolicPlane k))

local notation "V" => doubledPlane k
local notation "ρ" => natural H b
local notation "σ" => Representation.prod ρ ρ

/-- In characteristic two the diagonal null subspace is not unique.
The sum of the second axes is another invariant totally isotropic plane. -/
theorem two_null_planes (h₂ : (2:k) = 0) :
    ∃ U Z, (V).Null U ∧ Stable σ U ∧ U ≠ ⊥ ∧
      (V).Null Z ∧ Stable σ Z ∧ Z ≠ ⊥ ∧ U ≠ Z := by
  let Z := (vertical k k k).prod (vertical k k k)
  have hv : Stable ρ (vertical k k k) := by
    intro g x hx
    have hg := (natural_range H b).le (show action ρ g ∈ _ from ⟨g,rfl⟩)
    rw [special_orthogonal_plane] at hg
    obtain ⟨t,ht⟩ := hg
    change action ρ g x ∈ _
    rw [← ht,mem_vertical,scale_apply,mem_vertical.mp hx,smul_zero]
  have hn : (H).Null (vertical k k k) := by
    constructor
    · intro x hx y hy
      rw [plane_B,mem_vertical.mp hx, mem_vertical.mp hy,zero_mul,mul_zero,zero_add]
    · intro x hx
      rw [plane_Q,mem_vertical.mp hx,zero_mul]
  have hx : (((0,1),0) : (k × k) × k × k) ∈ Z := ⟨rfl,(vertical k k k).zero_mem⟩
  refine ⟨_,Z,slope_one_null plane_nd h₂,stable_slope ρ _,slope_ne_bot _,?_,?_,?_,?_⟩
  · constructor
    · intro x hx y hy
      exact (congrArg₂ (· + ·) (hn.1 hx.1 _ hy.1) (hn.1 hx.2 _ hy.2)).trans (zero_add _)
    · intro x hx
      exact (congrArg₂ (· + ·) (hn.2 _ hx.1) (hn.2 _ hx.2)).trans (zero_add _)
  · exact fun g x h => ⟨hv g _ h.1,hv g _ h.2⟩
  · intro he
    rw [he,Submodule.mem_bot] at hx
    simp at hx
  · intro he
    rw [← he,mem_slope,one_smul] at hx
    exact zero_ne_one (congrArg Prod.snd hx)

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary
