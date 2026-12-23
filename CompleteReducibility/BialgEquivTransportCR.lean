/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.CitedSubgroupStructure
import AlgGroups.Structure.RootDatum.BialgEquivTransport

/-!
# Transport of complete reducibility along a bialgebra isomorphism

For a bialgebra isomorphism `e : A ≃ₐc[k] B` (so `Spec A ≅ Spec B` as group schemes):

* `isGIrreducible_map_kPointsPullHom_iff`: `G`-irreducibility of a subgroup of `k`-points is
  invariant (the analogue of `isGCompletelyReducible_map_kPointsPullHom_iff`).
* `quotBialgEquivOfMap`: `B ⧸ J.map e ≃ₐc A ⧸ J` for a Hopf ideal `J` of `A`
  (`J.map e` is a Hopf ideal by `isHopfIdeal_map_bialgEquiv`).
* `killSubgroup_map_bialgEquiv`: the `k`-points of `Spec (B ⧸ J.map e)` are the images of those of
  `Spec (A ⧸ J)`.
* `isGCompletelyReducible_killSubgroup_map_iff`, `isGIrreducible_killSubgroup_map_iff`: the closed
  subgroup `Spec (A ⧸ J)` is `Spec A`-cr (resp. `Spec A`-irreducible) iff `Spec (B ⧸ J.map e)` is
  `Spec B`-cr (resp. `Spec B`-irreducible).
* `isConnectedReductiveOfType_iff_of_bialgEquiv`, `isSimplyConnectedOfType_iff_of_bialgEquiv`:
  being connected reductive (resp. simply connected) of Dynkin type `t` is invariant (from the
  transport of maximal tori, root data and coroots in `AlgGroups.Structure.RootDatum.BialgEquivTransport`).
* `isGCompletelyReducible_imagePoints_comp_iff`, `isGIrreducible_imagePoints_comp_iff`: the same for
  the image of `X ≤ C(k)` along `f : A → C` versus `f ∘ e⁻¹ : B → C`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section Transport

variable {k : Type u} [Field k] [IsAlgClosed k]

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

omit [IsAlgClosed k] in
/-- The orbit map commutes with pulling back points along a bialgebra map `f : B → A`, for
cocharacters `c` of `Spec A` and `c'` of `Spec B` with `c' = π_f ∘ c`. -/
lemma orbitHom_pointsPullHom_of_bialgHom (f : B →ₐc[k] A)
    (c : Cocharacter k (Spec[k] A))
    (c' : Cocharacter k (Spec[k] B))
    (hcc : ∀ b, cocharAlg k c' b = cocharAlg k c (f b))
    (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)) :
    orbitHom k T c' (pointsPullHom f T g) = pointsPullHom f (GmHopf T) (orbitHom k T c g) := by
  have h1 : pointsPullHom f (GmHopf T) (cocharT k T c) = cocharT k T c' := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    change (laurentMap k (Algebra.ofId k T)) (cocharAlg k c (f b)) =
      (laurentMap k (Algebra.ofId k T)) (cocharAlg k c' b)
    rw [hcc]
  dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv, h1, convPost_pointsPullHom]

omit [IsAlgClosed k] in
lemma pointsPullHom_mem_parSubgroup_of_bialgHom (f : B →ₐc[k] A)
    (c : Cocharacter k (Spec[k] A))
    (c' : Cocharacter k (Spec[k] B))
    (hcc : ∀ b, cocharAlg k c' b = cocharAlg k c (f b))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k c) :
    pointsPullHom f k g ∈ parSubgroup k k c' := by
  obtain ⟨ψ, hψ⟩ := hg
  refine ⟨pointsPullHom f _ ψ, ?_⟩
  rw [orbitHom_pointsPullHom_of_bialgHom f c c' hcc, ← hψ, convPost_pointsPullHom]

omit [IsAlgClosed k] in
lemma pointsPullHom_mem_leviSubgroup_of_bialgHom (f : B →ₐc[k] A)
    (c : Cocharacter k (Spec[k] A))
    (c' : Cocharacter k (Spec[k] B))
    (hcc : ∀ b, cocharAlg k c' b = cocharAlg k c (f b))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) :
    pointsPullHom f k g ∈ leviSubgroup k k c' := by
  change orbitHom k k c' (pointsPullHom f k g) = convPost k B (laurentConst k k) (pointsPullHom f k g)
  rw [orbitHom_pointsPullHom_of_bialgHom f c c' hcc,
    show orbitHom k k c g = convPost k A (laurentConst k k) g from hg, convPost_pointsPullHom]

omit [IsAlgClosed k] in
lemma pointsPullHom_symm_pointsPullHom (e : B ≃ₐc[k] A) (g : WithConv (A →ₐ[k] k)) :
    pointsPullHom e.symm.toBialgHom k (pointsPullHom e.toBialgHom k g) = g := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  change g.ofConv (e (e.symm a)) = g.ofConv a
  rw [e.apply_symm_apply]

omit [IsAlgClosed k] in
lemma pointsPullHom_mem_parSubgroup_iff_of_bialgEquiv (e : B ≃ₐc[k] A)
    (c : Cocharacter k (Spec[k] A))
    (c' : Cocharacter k (Spec[k] B))
    (hcc : ∀ b, cocharAlg k c' b = cocharAlg k c (e b)) (g : WithConv (A →ₐ[k] k)) :
    pointsPullHom e.toBialgHom k g ∈ parSubgroup k k c' ↔ g ∈ parSubgroup k k c := by
  refine ⟨fun h => ?_, pointsPullHom_mem_parSubgroup_of_bialgHom e.toBialgHom c c' hcc⟩
  have hcc' : ∀ a, cocharAlg k c a = cocharAlg k c' (e.symm a) := fun a => by
    rw [hcc, e.apply_symm_apply]
  have := pointsPullHom_mem_parSubgroup_of_bialgHom e.symm.toBialgHom c' c hcc' h
  rwa [pointsPullHom_symm_pointsPullHom] at this

omit [IsAlgClosed k] in
lemma pointsPullHom_mem_leviSubgroup_iff_of_bialgEquiv (e : B ≃ₐc[k] A)
    (c : Cocharacter k (Spec[k] A))
    (c' : Cocharacter k (Spec[k] B))
    (hcc : ∀ b, cocharAlg k c' b = cocharAlg k c (e b)) (g : WithConv (A →ₐ[k] k)) :
    pointsPullHom e.toBialgHom k g ∈ leviSubgroup k k c' ↔ g ∈ leviSubgroup k k c := by
  refine ⟨fun h => ?_, pointsPullHom_mem_leviSubgroup_of_bialgHom e.toBialgHom c c' hcc⟩
  have hcc' : ∀ a, cocharAlg k c a = cocharAlg k c' (e.symm a) := fun a => by
    rw [hcc, e.apply_symm_apply]
  have := pointsPullHom_mem_leviSubgroup_of_bialgHom e.symm.toBialgHom c' c hcc' h
  rwa [pointsPullHom_symm_pointsPullHom] at this

omit [IsAlgClosed k] in
lemma kPointsPullHom_surjective_of_bialgEquiv (e : B ≃ₐc[k] A) :
    Function.Surjective (kPointsPullHom (k := k) e.toBialgHom) := fun g =>
  ⟨kPointsPullHom (k := k) e.symm.toBialgHom g, by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    change g.ofConv (e.symm (e b)) = g.ofConv b
    rw [e.symm_apply_apply]⟩

omit [IsAlgClosed k] in
private lemma isGCompletelyReducible_of_map_kPointsPullHom (e : B ≃ₐc[k] A)
    (X : Subgroup (WithConv (A →ₐ[k] k)))
    (h : IsGCompletelyReducible k B ((X.map (kPointsPullHom (k := k) e.toBialgHom)).map
      (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  intro c hc
  let c' : Cocharacter k (Spec[k] B) := Cocharacter.map k (ofBialgHom e.toBialgHom) c
  have hcc' : ∀ b, cocharAlg k c' b = cocharAlg k c (e b) := fun b =>
    AlgHom.congr_fun (cocharAlg_map e.toBialgHom c) b
  have hXP : (X.map (kPointsPullHom (k := k) e.toBialgHom)).map
      (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom ≤ dynamicParabolic k B c' := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, mem_dynamicParabolic_mapMulEquiv_iff]
    refine (pointsPullHom_mem_parSubgroup_iff_of_bialgEquiv e c c' hcc' x).mpr ?_
    rw [← mem_dynamicParabolic_mapMulEquiv_iff]
    exact hc ⟨x, hx, rfl⟩
  obtain ⟨L', ⟨ν', hP', hL'⟩, hXL'⟩ := h c' hXP
  let ν : Cocharacter k (Spec[k] A) :=
    Cocharacter.map k (ofBialgHom e.symm.toBialgHom) ν'
  have hν' : ∀ b, cocharAlg k ν' b = cocharAlg k ν (e b) := fun b => by
    rw [show cocharAlg k ν (e b) = cocharAlg k ν' (e.symm (e b)) from
      AlgHom.congr_fun (cocharAlg_map e.symm.toBialgHom ν') (e b), e.symm_apply_apply]
  refine ⟨dynamicLevi k A ν, ⟨ν, ?_, rfl⟩, ?_⟩
  · ext p
    obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective p
    rw [mem_dynamicParabolic_mapMulEquiv_iff, mem_dynamicParabolic_mapMulEquiv_iff,
      ← pointsPullHom_mem_parSubgroup_iff_of_bialgEquiv e c c' hcc', ← pointsPullHom_mem_parSubgroup_iff_of_bialgEquiv e ν ν' hν',
      ← mem_dynamicParabolic_mapMulEquiv_iff, ← mem_dynamicParabolic_mapMulEquiv_iff, hP']
  · rintro _ ⟨x, hx, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, mem_dynamicLevi_mapMulEquiv_iff,
      ← pointsPullHom_mem_leviSubgroup_iff_of_bialgEquiv e ν ν' hν', ← mem_dynamicLevi_mapMulEquiv_iff, ← hL']
    exact hXL' ⟨_, ⟨x, hx, rfl⟩, rfl⟩

omit [IsAlgClosed k] in
/-- **Complete reducibility is invariant under isomorphisms.** For a bialgebra isomorphism
`e : B ≃ A` (so `Spec A ≅ Spec B` as group schemes) and `X ≤ (Spec A)(k)`, the image of `X` in
`(Spec B)(k)` is `Spec B`-completely reducible iff `X` is `Spec A`-completely reducible. -/
theorem isGCompletelyReducible_map_kPointsPullHom_iff (e : B ≃ₐc[k] A)
    (X : Subgroup (WithConv (A →ₐ[k] k))) :
    IsGCompletelyReducible k B ((X.map (kPointsPullHom (k := k) e.toBialgHom)).map
      (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom) ↔
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine ⟨isGCompletelyReducible_of_map_kPointsPullHom e X, fun h => ?_⟩
  apply isGCompletelyReducible_of_map_kPointsPullHom e.symm
  have hX : (X.map (kPointsPullHom (k := k) e.toBialgHom)).map
      (kPointsPullHom (k := k) e.symm.toBialgHom) = X := by
    rw [Subgroup.map_map]
    conv_rhs => rw [← Subgroup.map_id X]
    congr 1
    ext g : 1
    exact pointsPullHom_symm_pointsPullHom e g
  rw [hX]
  exact h

end Transport

variable {k : Type u} [Field k]

section Irreducible

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

private lemma isGIrreducible_of_map_kPointsPullHom (e : B ≃ₐc[k] A)
    (X : Subgroup (WithConv (A →ₐ[k] k)))
    (h : IsGIrreducible k B ((X.map (kPointsPullHom (k := k) e.toBialgHom)).map
      (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom)) :
    IsGIrreducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  intro c hc
  let c' : Cocharacter k (Spec[k] B) :=
    Cocharacter.map k (ofBialgHom e.toBialgHom) c
  have hcc' : ∀ b, cocharAlg k c' b = cocharAlg k c (e b) := fun b =>
    AlgHom.congr_fun (cocharAlg_map e.toBialgHom c) b
  have hXP : (X.map (kPointsPullHom (k := k) e.toBialgHom)).map
      (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom ≤ dynamicParabolic k B c' := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, mem_dynamicParabolic_mapMulEquiv_iff]
    refine (pointsPullHom_mem_parSubgroup_iff_of_bialgEquiv e c c' hcc' x).mpr ?_
    rw [← mem_dynamicParabolic_mapMulEquiv_iff]
    exact hc ⟨x, hx, rfl⟩
  have htop := h c' hXP
  rw [eq_top_iff]
  intro p _
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective p
  rw [mem_dynamicParabolic_mapMulEquiv_iff,
    ← pointsPullHom_mem_parSubgroup_iff_of_bialgEquiv e c c' hcc', ← mem_dynamicParabolic_mapMulEquiv_iff,
    htop]
  exact Subgroup.mem_top _

/-- **`G`-irreducibility is invariant under isomorphisms.** For a bialgebra isomorphism
`e : B ≃ A` and `X ≤ (Spec A)(k)`, the image of `X` in `(Spec B)(k)` is `Spec B`-irreducible iff
`X` is `Spec A`-irreducible. -/
theorem isGIrreducible_map_kPointsPullHom_iff (e : B ≃ₐc[k] A)
    (X : Subgroup (WithConv (A →ₐ[k] k))) :
    IsGIrreducible k B ((X.map (kPointsPullHom (k := k) e.toBialgHom)).map
      (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom) ↔
    IsGIrreducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine ⟨isGIrreducible_of_map_kPointsPullHom e X, fun h => ?_⟩
  apply isGIrreducible_of_map_kPointsPullHom e.symm
  have hX : (X.map (kPointsPullHom (k := k) e.toBialgHom)).map
      (kPointsPullHom (k := k) e.symm.toBialgHom) = X := by
    rw [Subgroup.map_map]
    conv_rhs => rw [← Subgroup.map_id X]
    congr 1
    ext g : 1
    exact pointsPullHom_symm_pointsPullHom e g
  rw [hX]
  exact h

end Irreducible

section Ideals

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- `B ⧸ J.map e ≃ A ⧸ J` as bialgebras. -/
noncomputable def quotBialgEquivOfMap (e : A ≃ₐc[k] B) (J : Ideal A) [J.IsHopfIdeal k] :
    haveI := isHopfIdeal_map_bialgEquiv e J
    (B ⧸ J.map (e : A →+* B)) ≃ₐc[k] (A ⧸ J) :=
  haveI := isHopfIdeal_map_bialgEquiv e J
  quotBialgEquivOfKerEq ((Bialgebra.Quotient.mkBialgHom (R := k) J).comp e.symm.toBialgHom)
    (Ideal.Quotient.mk_surjective.comp e.symm.surjective) _ (by
      ext b
      rw [mem_map_bialgEquiv_iff]
      exact Ideal.Quotient.eq_zero_iff_mem)

lemma quotBialgEquivOfMap_mk (e : A ≃ₐc[k] B) (J : Ideal A) [J.IsHopfIdeal k] (b : B) :
    haveI := isHopfIdeal_map_bialgEquiv e J
    quotBialgEquivOfMap e J (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk J (e.symm b) := rfl

/-- The `k`-points of `Spec (B ⧸ J.map e)` are the images of the `k`-points of `Spec (A ⧸ J)`. -/
lemma killSubgroup_map_bialgEquiv (e : A ≃ₐc[k] B) (J : Ideal A) [J.IsHopfIdeal k] :
    haveI := isHopfIdeal_map_bialgEquiv e J
    killSubgroup (k := k) (J.map (e : A →+* B)) =
      (killSubgroup (k := k) J).map (kPointsPullHom (k := k) e.symm.toBialgHom) := by
  have := isHopfIdeal_map_bialgEquiv e J
  ext y
  rw [mem_killSubgroup_iff, Subgroup.mem_map]
  constructor
  · intro hy
    refine ⟨kPointsPullHom (k := k) e.toBialgHom y, ?_, ?_⟩
    · rw [mem_killSubgroup_iff]
      intro a ha
      exact hy _ (Ideal.mem_map_of_mem _ ha)
    · apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
      change y.ofConv (e (e.symm b)) = y.ofConv b
      rw [e.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩ b hb
    rw [mem_map_bialgEquiv_iff] at hb
    exact (mem_killSubgroup_iff J x).mp hx _ hb

end Ideals

section ClosedSubgroups

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- **Complete reducibility of a closed subgroup is invariant under isomorphisms.** For
`e : A ≃ₐc[k] B` and a Hopf ideal `J` of `A`, `Spec (B ⧸ J.map e)` is `Spec B`-completely reducible
iff `Spec (A ⧸ J)` is `Spec A`-completely reducible. -/
theorem isGCompletelyReducible_killSubgroup_map_iff (e : A ≃ₐc[k] B) (J : Ideal A)
    [J.IsHopfIdeal k] :
    haveI := isHopfIdeal_map_bialgEquiv e J
    IsGCompletelyReducible k B ((killSubgroup (k := k) (J.map (e : A →+* B))).map
        (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A ((killSubgroup (k := k) J).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have := isHopfIdeal_map_bialgEquiv e J
  rw [killSubgroup_map_bialgEquiv e J]
  exact isGCompletelyReducible_map_kPointsPullHom_iff e.symm _

/-- **`G`-irreducibility of a closed subgroup is invariant under isomorphisms.** -/
theorem isGIrreducible_killSubgroup_map_iff (e : A ≃ₐc[k] B) (J : Ideal A) [J.IsHopfIdeal k] :
    haveI := isHopfIdeal_map_bialgEquiv e J
    IsGIrreducible k B ((killSubgroup (k := k) (J.map (e : A →+* B))).map
        (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom) ↔
      IsGIrreducible k A ((killSubgroup (k := k) J).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have := isHopfIdeal_map_bialgEquiv e J
  rw [killSubgroup_map_bialgEquiv e J]
  exact isGIrreducible_map_kPointsPullHom_iff e.symm _

/-- **Images of subgroups of a closed subgroup.** For `f : A → C`, `e : A ≃ₐc[k] B` and
`X ≤ C(k)`, the image of `X` in `(Spec B)(k)` along `f ∘ e⁻¹` is `Spec B`-cr iff its image in
`(Spec A)(k)` along `f` is `Spec A`-cr. -/
theorem isGCompletelyReducible_imagePoints_comp_iff {C : Type u} [CommRing C] [HopfAlgebra k C]
    (e : A ≃ₐc[k] B) (f : A →ₐc[k] C) (X : Subgroup (WithConv (C →ₐ[k] k))) :
    IsGCompletelyReducible k B (imagePoints k (f.comp e.symm.toBialgHom) X) ↔
      IsGCompletelyReducible k A (imagePoints k f X) := by
  unfold imagePoints
  rw [kPointsPullHom_comp', ← Subgroup.map_map]
  exact isGCompletelyReducible_map_kPointsPullHom_iff e.symm _

/-- `G`-irreducibility version of `isGCompletelyReducible_imagePoints_comp_iff`. -/
theorem isGIrreducible_imagePoints_comp_iff {C : Type u} [CommRing C] [HopfAlgebra k C]
    (e : A ≃ₐc[k] B) (f : A →ₐc[k] C) (X : Subgroup (WithConv (C →ₐ[k] k))) :
    IsGIrreducible k B (imagePoints k (f.comp e.symm.toBialgHom) X) ↔
      IsGIrreducible k A (imagePoints k f X) := by
  unfold imagePoints
  rw [kPointsPullHom_comp', ← Subgroup.map_map]
  exact isGIrreducible_map_kPointsPullHom_iff e.symm _

end ClosedSubgroups

section OfType

variable [IsAlgClosed k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]

lemma IsConnectedReductiveOfType.of_bialgEquiv {t : SimpleDynkinType} (e : A ≃ₐc[k] B)
    (h : IsConnectedReductiveOfType k A t) : IsConnectedReductiveOfType k B t := by
  obtain ⟨_, hred, IT, _, _, hT, hty⟩ := h
  have := isDomain_of_bialgEquiv (k := k) e.symm
  have := isHopfIdeal_map_bialgEquiv e IT
  have hII' := mem_map_bialgEquiv_iff' e IT
  have := isDomain_quotient_of_iff e IT _ hII'
  have hred' := isReductive_of_bialgEquiv e.symm hred
  have hT' := isMaxTorusIdeal_of_iff e IT _ hII' hT
  exact ⟨inferInstance, hred', IT.map (e : A →+* B), inferInstance, inferInstance, hT',
    isOfDynkinType_of_iff e IT _ hII' hred hT hred' hT' hty⟩

/-- **Being connected reductive of type `t` is invariant under bialgebra isomorphism.** -/
theorem isConnectedReductiveOfType_iff_of_bialgEquiv {t : SimpleDynkinType} (e : A ≃ₐc[k] B) :
    IsConnectedReductiveOfType k A t ↔ IsConnectedReductiveOfType k B t :=
  ⟨IsConnectedReductiveOfType.of_bialgEquiv e, IsConnectedReductiveOfType.of_bialgEquiv e.symm⟩

lemma IsSimplyConnectedOfType.of_bialgEquiv {t : SimpleDynkinType} (e : A ≃ₐc[k] B)
    (h : IsSimplyConnectedOfType k A t) : IsSimplyConnectedOfType k B t := by
  refine ⟨h.1.of_bialgEquiv e, fun _ hred' I' _ _ hT' => ?_⟩
  have := isDomain_of_bialgEquiv (k := k) e
  have := isHopfIdeal_map_bialgEquiv e.symm I'
  have hI'I := mem_map_bialgEquiv_iff' e.symm I'
  have := isDomain_quotient_of_iff e.symm I' _ hI'I
  have hred := isReductive_of_bialgEquiv e hred'
  have hT := isMaxTorusIdeal_of_iff e.symm I' _ hI'I hT'
  have hII' : ∀ a, a ∈ I'.map (e.symm : B →+* A) ↔ e a ∈ I' := fun a => by
    rw [mem_map_bialgEquiv_iff]; exact Iff.rfl
  obtain ⟨h1, h2⟩ := h.2 inferInstance hred _ inferInstance inferInstance hT
  exact ⟨isOfDynkinType_of_iff e _ I' hII' hred hT hred' hT' h1,
    isSimplyConnected_of_iff e _ I' hII' hred hT hred' hT' h2⟩

/-- **Being simply connected of type `t` is invariant under bialgebra isomorphism.** -/
theorem isSimplyConnectedOfType_iff_of_bialgEquiv {t : SimpleDynkinType} (e : A ≃ₐc[k] B) :
    IsSimplyConnectedOfType k A t ↔ IsSimplyConnectedOfType k B t :=
  ⟨IsSimplyConnectedOfType.of_bialgEquiv e, IsSimplyConnectedOfType.of_bialgEquiv e.symm⟩

end OfType

end GroupScheme
end AlgebraicGeometry
