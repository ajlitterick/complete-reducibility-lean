import AlgGroups.Structure.Dynamic.LeviTensor
import AlgGroups.Structure.Morphisms.NormaliserPoints
import AlgGroups.Structure.Rationality.Cell

/-! # Ground-field morphisms and lifting a rational contracting element

The reducedness of the scheme kernel matters over an imperfect field.
It promotes centralisation on geometric points to centralisation over
the tensor square, where uniqueness of a lift implies descent.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Kernel

variable {k A B T : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing T] [Algebra k T]


/-- Extend a Levi containment of the kernel from geometric points to
all test rings. -/
theorem kernel_in_levi [IsAlgClosed k] [Algebra.FiniteType k A]
    {f : B →ₐc[k] A} [_root_.IsReduced (A ⧸ kerIdeal f)]
    {c : Cocharacter k (Spec[k] A)}
    (hl : (kPointsPullHom (k := k) f).ker ≤ leviSubgroup k k c) :
    (pointsPullHom (k := k) f T).ker ≤ leviSubgroup k T c := by
  have hle : dynamicLeviIdeal k A c ≤ kerIdeal f := by
    apply le_of_forall_killsIdeal (k := k)
    intro x hx
    apply (killsIdeal_levi_iff k x).mpr
    apply hl
    apply MonoidHom.mem_ker.mpr
    apply eq_one_of_killsIdeal_ker_counit
    exact fun b hb => hx _ (Ideal.mem_map_of_mem _ hb)
  intro x hx
  have hker : kerIdeal f ≤ RingHom.ker x.ofConv.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    have he := AlgHom.congr_fun (congrArg WithConv.ofConv (MonoidHom.mem_ker.mp hx)) b
    change x.ofConv (f b) = algebraMap k T (Coalgebra.counit (R := k) b) at he
    change Coalgebra.counit (R := k) b = 0 at hb
    change x.ofConv (f b) = 0
    rw [he, hb, map_zero]
  exact (killsIdeal_levi_iff T x).mp fun _ ha => hker (hle ha)

end Kernel

variable {F k A B : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra F B]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable (F) in
/-- A geometric comorphism defined over F sends ground coordinates
to ground coordinates. -/
def DefinedMap (f : Geo B →ₐc[k] Geo A) : Prop :=
  ∀ b : B, ∃ a : A, f (1 ⊗ₜ[F] b) = 1 ⊗ₜ[F] a

variable {f : (k ⊗[F] B) →ₐc[k] (k ⊗[F] A)} {c : Cocharacter k (Spec[k] ((k ⊗[F] A)))}

theorem DefinedMap.point (hf : DefinedMap F f) {x : Pt (Geo A)}
    (hx : Spec.mapMulEquiv x ∈ rationalPoints F k A) :
    Spec.mapMulEquiv (pull f x) ∈ rationalPoints F k B := by
  apply (mapMulEquiv_mem_rationalPoints_iff _).mpr
  intro b
  obtain ⟨a, ha⟩ := hf b
  change ∃ r : F, x.ofConv (f (1 ⊗ₜ[F] b)) = algebraMap F k r
  rw [ha]
  exact (mapMulEquiv_mem_rationalPoints_iff _).mp hx a

theorem DefinedMap.cochar (hf : DefinedMap F f) (hc : RationalCochar F c) :
    RationalCochar (A₀ := B) (k := k) F (cocharPush f c) := by
  obtain ⟨a, rfl⟩ := hc
  apply WeightFiltration.exists_cocharExt_eq_of_coeff
  intro b n
  obtain ⟨y, hy⟩ := hf b
  rw [cocharAlg_cocharPush, hy, cocharAlg_cocharExt_one_tmul, laurentMap_coeff]
  exact ⟨_, rfl⟩

theorem DefinedMap.transport (hf : DefinedMap F f)
    {T : Type u} [CommRing T] [Algebra F T] [Algebra k T] [IsScalarTower F k T]
    (φ : k →ₐ[F] T) (x : Pt (Geo A)) :
    pointsPullHom (k := k) f T (transportPoint φ x) = transportPoint φ (pull f x) := by
  apply (extPts F k B T).injective
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro b
  obtain ⟨a, ha⟩ := hf b
  rw [extPts_transportPoint, convPost_ofConv_apply, extPts_apply, extPts_apply,
    pointsPullHom_ofConv_apply, ha, ← extPts_apply, extPts_transportPoint,
    convPost_ofConv_apply, extPts_apply]
  change φ (x.ofConv (1 ⊗ₜ[F] a)) = φ (x.ofConv (f (1 ⊗ₜ[F] b)))
  rw [ha]

/-- A contracting element lifting a rational point descends if the
scheme kernel is reduced and lies in the Levi on geometric points. -/
theorem DefinedMap.descend_uni [IsAlgClosed k] [Algebra.FiniteType F A]
    [_root_.IsReduced (Geo A ⧸ kerIdeal f)] (hf : DefinedMap F f)
    (hl : (pull f).ker ≤ leviSubgroup k k c) (hc : RationalCochar F c)
    {u : Pt (Geo A)} (hu : u ∈ uniSubgroup k k c)
    (hr : Spec.mapMulEquiv (pull f u) ∈ rationalPoints F k B) :
    Spec.mapMulEquiv u ∈ rationalPoints F k A := by
  let φ : k →ₐ[F] k ⊗[F] k := Algebra.TensorProduct.includeLeft
  let ψ : k →ₐ[F] k ⊗[F] k := Algebra.TensorProduct.includeRight
  have hk : transportPoint φ u * (transportPoint ψ u)⁻¹ ∈
      (pointsPullHom (k := k) f (k ⊗[F] k)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hf.transport, hf.transport,
      transportPoint_eq_of_rational φ ψ hr, mul_inv_cancel]
  have hu' := (mem_dynamicUnipotent_mapMulEquiv_iff k (Geo A) c u).mpr hu
  have he := eq_one_of_mem_leviSubgroup_inf_uniSubgroup (kernel_in_levi hl hk)
    (mul_mem (transportPoint_mem_uni φ hc hu') (inv_mem (transportPoint_mem_uni ψ hc hu')))
  apply mem_rationalPoints_of_tensor
  have h := congrArg (extPts F k A (k ⊗[F] k)) (mul_inv_eq_one.mp he)
  rwa [extPts_transportPoint, extPts_transportPoint] at h

end AlgebraicGeometry.GroupScheme
