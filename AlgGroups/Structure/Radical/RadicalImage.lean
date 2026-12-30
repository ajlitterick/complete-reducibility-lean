import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-! # The image of the unipotent radical

A morphism surjective on geometric points maps the unipotent radical
into the unipotent radical. No connectedness assumption is needed.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

/-- Image ideal of an affine closed subgroup under a homomorphism. -/
noncomputable def imageHopfIdeal (f : B →ₐc[k] A) (I : Ideal A) [I.IsHopfIdeal k] : Ideal B :=
  RingHom.ker (((Bialgebra.Quotient.mkBialgHom (R := k) I).comp f).toAlgHom.toRingHom)

instance imageHopfIdeal_hopf (f : B →ₐc[k] A) (I : Ideal A) [I.IsHopfIdeal k] :
    (imageHopfIdeal f I).IsHopfIdeal k :=
  isHopfIdeal_ker_bialgHom _

instance imageHopfIdeal_prime (f : B →ₐc[k] A) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] :
    (imageHopfIdeal f I).IsPrime := RingHom.ker_isPrime _

theorem killsIdeal_imageHopfIdeal_iff (f : B →ₐc[k] A) (I : Ideal A) [I.IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ I)] (y : WithConv (B →ₐ[k] k)) :
    KillsIdeal k B (imageHopfIdeal f I) y ↔
      ∃ x, KillsIdeal k A I x ∧ kPointsPullHom (k := k) f x = y := by
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker
      ((Bialgebra.Quotient.mkBialgHom (R := k) I).comp f) hy
    exact ⟨_, killsIdeal_kPointsPullHom_mk I x, rfl⟩
  · rintro ⟨x, hx, rfl⟩ a ha
    exact hx (f a) (Ideal.Quotient.eq_zero_iff_mem.mp ha)

theorem isUnipotent_imageHopfIdeal (f : B →ₐc[k] A) (I : Ideal A) [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] (hu : IsUnipotent k (Spec[k] (A ⧸ I))) :
    IsUnipotent k (Spec[k] (B ⧸ imageHopfIdeal f I)) := by
  rw [isUnipotent_iff_forall_isUnipotentPoint] at hu ⊢
  intro y
  apply isUnipotentPoint_of_kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k)
    (imageHopfIdeal f I)) Ideal.Quotient.mk_surjective
  obtain ⟨x, hx, he⟩ := (killsIdeal_imageHopfIdeal_iff f I _).mp
    (killsIdeal_kPointsPullHom_mk _ y)
  obtain ⟨z, rfl⟩ := exists_kPointsPullHom_mk_eq I hx
  rw [← he]
  exact isUnipotentPoint_kPointsPullHom f (isUnipotentPoint_kPointsPullHom _ (hu z))

variable [_root_.IsReduced B]

theorem isNormal_imageHopfIdeal (f : B →ₐc[k] A)
    (hs : Function.Surjective (kPointsPullHom (k := k) f))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hn : (ClosedSubgroupScheme.ofHopfIdeal k A I).IsNormal) :
    (ClosedSubgroupScheme.ofHopfIdeal k B (imageHopfIdeal f I)).IsNormal := by
  apply isNormal_ofHopfIdeal_of_conj
  intro y z hz
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨w, hw, rfl⟩ := (killsIdeal_imageHopfIdeal_iff f I _).mp hz
  exact (killsIdeal_imageHopfIdeal_iff f I _).mpr
    ⟨_, killsIdeal_conj_of_isNormal I hn x hw, by rw [map_mul, map_mul, map_inv]⟩

theorem map_unipotentRadicalPoints_le [_root_.IsReduced A] (f : B →ₐc[k] A)
    (hs : Function.Surjective (kPointsPullHom (k := k) f)) :
    (unipotentRadicalPoints k A).map (kPointsPullHom (k := k) f) ≤
      unipotentRadicalPoints k B := by
  obtain ⟨hd, hn, hu, -⟩ := unipotentRadical_spec (k := k) (A := A)
  let U := unipotentRadicalIdeal k A
  have hle := (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp
    ((unipotentRadical_spec (k := k) (A := B)).2.2.2 (imageHopfIdeal f U)
      (Ideal.Quotient.isDomain _) (isNormal_imageHopfIdeal f hs U hn)
      (isUnipotent_imageHopfIdeal f U hu))
  rintro _ ⟨x, hx, rfl⟩
  have h := (killsIdeal_imageHopfIdeal_iff f U _).mpr
    ⟨x, (killsIdeal_unipotentRadicalIdeal_iff _).mpr hx, rfl⟩
  exact (killsIdeal_unipotentRadicalIdeal_iff _).mp fun a ha => h a (hle ha)

end AlgebraicGeometry.GroupScheme
