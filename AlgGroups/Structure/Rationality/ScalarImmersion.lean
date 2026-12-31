import AlgGroups.Structure.Rationality.ClosedImmersion

/-! # Ground immersions under restriction to closed subgroups -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme

variable {F k A B D : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra F B]
  [CommRing D] [HopfAlgebra F D]
local notation:max "Geo" Y:max => (k ⊗[F] Y)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable (L : Ideal D) [L.IsHopfIdeal F]
local notation "m" => scalarQuotient F k L

theorem scalar_immersion : GroundImmersion F m :=
  groundImmersion_extendMap (f := Bialgebra.Quotient.mkBialgHom (R := F) L) Ideal.Quotient.mk_surjective

theorem defined_restriction {π : Geo B →ₐc[k] Geo D} (h : DefinedMap F π) :
    DefinedMap F ((m).comp π) := by
  intro b
  obtain ⟨d,hd⟩ := h b
  refine ⟨Ideal.Quotient.mk L d,?_⟩
  rw [BialgHom.comp_apply,hd,scalarQuotient_tmul]

theorem immersion_restriction {j : Geo A →ₐc[k] Geo D} (h : GroundImmersion F j) :
    GroundImmersion F ((m).comp j) := by
  refine ⟨defined_restriction L h.defined,(scalarQuotient_surjective _ _ _).comp h.surj,?_⟩
  intro d
  obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨a,ha⟩ := h.lift d
  exact ⟨a,by rw [BialgHom.comp_apply,ha,scalarQuotient_tmul]⟩

theorem scalar_image [Ideal.IsHopfIdeal k (extendIdeal F k L)] :
    (pull (m)).range = V (extendIdeal F k L) := by
  ext x
  rw [mem_killSubgroup_iff,← scalarQuotient_ker]
  constructor
  · rintro ⟨y,rfl⟩ a ha
    change scalarQuotient F k L a = 0 at ha
    change y.ofConv (scalarQuotient F k L a) = 0
    rw [ha,map_zero]
  intro h
  let f := scalarQuotient F k L
  have hf := scalarQuotient_surjective F k L
  exact ⟨toConv (AlgHom.liftOfSurjective f.toAlgHom hf x.ofConv h),
    WithConv.ofConv_injective (AlgHom.liftOfSurjective_comp f.toAlgHom hf x.ofConv h)⟩

end AlgebraicGeometry.GroupScheme
