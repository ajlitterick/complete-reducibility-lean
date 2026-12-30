import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviRetractions

/-! # Simultaneous conjugacy of two limit homomorphisms -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {c d : Cocharacter R (Spec[R] A)}
  {H Q : Subgroup (Points (Spec[R] A) (baseSpec R))}
  {e : Cocharacter R (Spec[R] A)} {S : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- Both limits exist on H and one element of S conjugates one
homomorphism to the other on the whole subgroup. -/
def ConjugateLimits (S H : Subgroup (Points (Spec[R] A) (baseSpec R)))
    (c d : Cocharacter R (Spec[R] A)) : Prop :=
  ∃ (hc : H ≤ dynamicParabolic R A c) (hd : H ≤ dynamicParabolic R A d),
    ∃ g ∈ S, ∀ x, ∀ hx : x ∈ H,
      limitMap R A d ⟨x, hd hx⟩ = g⁻¹ * limitMap R A c ⟨x, hc hx⟩ * g

theorem ConjugateLimits.of_eq (hc : H ≤ dynamicParabolic R A c) (hd : H ≤ dynamicParabolic R A d)
    (he : ∀ x, ∀ hx : x ∈ H, limitMap R A c ⟨x, hc hx⟩ = limitMap R A d ⟨x, hd hx⟩) :
    ConjugateLimits S H c d :=
  ⟨hc, hd, 1, S.one_mem, fun x hx => by rw [inv_one, one_mul, mul_one, he x hx]⟩

theorem ConjugateLimits.symm (h : ConjugateLimits S H c d) : ConjugateLimits S H d c := by
  obtain ⟨hc, hd, g, hg, he⟩ := h
  refine ⟨hd, hc, g⁻¹, S.inv_mem hg, fun x hx => ?_⟩
  rw [he x hx, inv_inv, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]

theorem ConjugateLimits.trans (h : ConjugateLimits S H c d) (h' : ConjugateLimits S H d e) :
    ConjugateLimits S H c e := by
  obtain ⟨hc, hd, a, ha, he⟩ := h
  obtain ⟨hd', he', b, hb, hf⟩ := h'
  refine ⟨hc, he', a * b, S.mul_mem ha hb, fun x hx => ?_⟩
  rw [hf x hx, he x hx, mul_inv_rev]
  simp only [mul_assoc]

theorem ConjugateLimits.mono (h : ConjugateLimits S H c d) (hQ : Q ≤ H) :
    ConjugateLimits S Q c d := by
  obtain ⟨hc, hd, a, ha, he⟩ := h
  exact ⟨hQ.trans hc, hQ.trans hd, a, ha, fun x hx => he x (hQ hx)⟩

theorem ConjugateLimits.images (h : ConjugateLimits S H c d) :
    ∃ g ∈ S, leviImage d H = conjSubgroup g (leviImage c H) := by
  obtain ⟨hc, hd, g, hg, he⟩ := h
  refine ⟨g⁻¹, S.inv_mem hg, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := (mem_leviImage_iff hd).mp hz
    refine ⟨_, (mem_leviImage_iff hc).mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [he x hx, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_leviImage_iff hc).mp hy
    refine (mem_leviImage_iff hd).mpr ⟨x, hx, ?_⟩
    rw [he x hx, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

/-- Pointwise conjugacy forces exactly the same kernel on H. -/
theorem ConjugateLimits.kernels (h : ConjugateLimits S H c d) :
    H ⊓ dynamicUnipotent R A c = H ⊓ dynamicUnipotent R A d := by
  suffices hle : ∀ {c d}, ConjugateLimits S H c d →
      H ⊓ dynamicUnipotent R A c ≤ H ⊓ dynamicUnipotent R A d from
    le_antisymm (hle h) (hle h.symm)
  rintro c d ⟨hc, hd, g, -, he⟩ x ⟨hx, hu⟩
  obtain ⟨_, hu'⟩ := (mem_dynamicUnipotent_iff R A c x).mp hu
  refine ⟨hx, (mem_dynamicUnipotent_iff R A d x).mpr ⟨hd hx, ?_⟩⟩
  rw [he x hx, hu', mul_one, inv_mul_cancel]

end AlgebraicGeometry.GroupScheme
