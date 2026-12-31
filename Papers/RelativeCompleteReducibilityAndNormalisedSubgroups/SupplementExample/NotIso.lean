import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Quotient

/-! # Distinguishing the supplement from its image in Remark 3.2

The centre of the supplement contains an involution. The quotient by
the unipotent radical of the centraliser has no central involutions.
-/

open AlgebraicGeometry WithConv Subgroup
universe u v
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2] (a : k)
local notation:max "N" => WithConv (Coords a →ₐ[k] k)

variable {Q : Type v} [Group Q] (π : WithConv (Coords a →ₐ[k] k) →* Q)
    (hk : π.ker = U a)

omit [CharP k 2] in
include hk in
private theorem central_preimage (x : N) (hx : π x ∈ center Q) : x ∈ C a := by
  apply mem_centralizer_iff.mpr
  intro y hy
  have hK : y⁻¹ * (x*y*x⁻¹) ∈ K a :=
    (K a).mul_mem ((K a).inv_mem hy) (Normal.conj_mem (H := K a) y hy x)
  have hu : y⁻¹ * (x*y*x⁻¹) ∈ U a := by
    rw [← hk,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_inv,map_mul,
      ← mem_center_iff.mp hx (π y),mul_inv_cancel_right,inv_mul_cancel]
  have he := disjoint_def.mp (semidirect a).1 hK (U_le_H a hu)
  exact (eq_mul_inv_iff_mul_eq.mp (inv_mul_eq_one.mp he))

include hk in
private theorem central_square (x : N) (hx : π x ∈ center Q) (h2 : π x ^ 2 = 1) :
    π x = 1 := by
  obtain ⟨⟨i,m,z⟩,rfl⟩ := g_surj a x
  obtain ⟨rfl,hm⟩ := (g_C a _ _ _).mp (central_preimage a π hk _ hx)
  have h : (g a (false,m,z))^2 ∈ U a := by rw [← hk,MonoidHom.mem_ker,map_pow,h2]
  rw [sq,g_mul,g_U] at h
  have hsq : m * m = 1 := h.2
  have hz : m ^ 3 = 1 := by
    have hh := pow_card_eq_one' (G := center (SL k)) (x := ⟨m,hm⟩)
    rw [centre_card] at hh
    exact congrArg Subtype.val hh
  rw [pow_succ,sq,hsq,one_mul] at hz
  rw [← MonoidHom.mem_ker,hk,g_U]
  exact ⟨rfl,hz⟩

include hk in
theorem no_isomorphism (ha : a ≠ 0) (hs : Function.Surjective π) :
    IsEmpty (M a ≃* Q) := by
  constructor
  intro e
  let t : M a := ⟨(lift a)^2,pow_mem (lift_mem a).2 _⟩
  have ht : t^2 = 1 := Subtype.ext (lift_four a)
  have hc : e t ∈ center Q := by
    rw [mem_center_iff]
    intro y
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [← map_mul,← map_mul]
    apply congrArg e
    exact Subtype.ext (mem_center_iff.mp (U_central a (lift_sq_mem a)) v.val)
  obtain ⟨x,hx⟩ := hs (e t)
  have he : e t = 1 := by
    rw [← hx]
    apply central_square a π hk
    · rwa [hx]
    · rw [hx,← map_pow,ht,map_one]
  exact lift_sq_ne a ha (congrArg Subtype.val (e.injective (he.trans (map_one e).symm)))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
