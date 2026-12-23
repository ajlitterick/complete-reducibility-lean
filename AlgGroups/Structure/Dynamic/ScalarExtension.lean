/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootSubgroups.Graded

/-!
# The dynamic subgroups under extension of the base field

Let `F → k` be a homomorphism of fields, `A₀` a commutative Hopf algebra over `F` and
`A = k ⊗[F] A₀`, so that `Spec A` is the base change `G_k` of `G = Spec A₀`. Let `c₀ : 𝔾ₘ ⟶ G` be a
cocharacter over `F`. This file constructs its base change `c : 𝔾ₘ ⟶ G_k` and shows that the
constructions `P_G(c)`, `L_G(c)`, `U_G(c)` commute with the extension `F → k`.

## Main definitions

When a cocharacter of `Spec (k ⊗[F] A₀)` is passed to `dynCoeff`, `uniSubgroup`, etc., the
coordinate ring is given explicitly, `(A := k ⊗[F] A₀)`, since inferring it by unification is slow.

* `extPts F k A₀ T : G_k(T) ≃* G(T)` for a commutative `k`-algebra `T`: restriction along
  `a ↦ 1 ⊗ a`.
* `cocharExt k c₀`: the base change of `c₀`, a cocharacter of `Spec (k ⊗[F] A₀)`.
* `pointExt k u`: the image in `G_k(k)` of `u ∈ G(F)`.
* `uniQuotExt k c₀ : F[U_G(c₀)] →ₐ[F] k[U_{G_k}(c)]`: the map induced by `a ↦ 1 ⊗ a`.

## Main statements

* `cocharAlg_cocharExt_one_tmul`: the comorphism of `cocharExt k c₀` on `1 ⊗ a`.
* `extPts_orbitHom`: `extPts` intertwines the orbit maps of `cocharExt k c₀` and `c₀`.
* `dynCoeff_cocharExt_tmul`: `γₙ(r ⊗ a) = r ⊗ γₙ(a)`.
* `dynamicParabolicIdeal_cocharExt`, `dynamicLeviIdeal_cocharExt`,
  `dynamicUnipotentIdeal_cocharExt`: the ideals of `P`, `L`, `U` over `k` are extended from `F`.
* `extPts_mem_parSubgroup_iff`, `extPts_mem_leviSubgroup_iff`, `extPts_mem_uniSubgroup_iff`.
* `uniGradeSubmodule_cocharExt`: the graded pieces of `k[U]` are spanned by those of `F[U]`.
* `cocharExt_conj`: base change of `u · c₀` is the conjugate of the base change of `c₀` by the image
  of `u ∈ G(F)`.
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section ScalarExtension

variable {F : Type u} (k : Type u) [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

/-! ### Points -/

section Points

variable (F A₀) (T : Type u) [CommRing T] [Algebra F T] [Algebra k T] [IsScalarTower F k T]

/-- `G_k(T) ≃* G(T)` for a commutative `k`-algebra `T`: restriction along `a ↦ 1 ⊗ a`. -/
noncomputable def extPts : WithConv (k ⊗[F] A₀ →ₐ[k] T) ≃* WithConv (A₀ →ₐ[F] T) :=
  affineBaseChangePointsEquiv F k A₀ T

variable {F A₀ T}

@[simp]
lemma extPts_apply (g : WithConv (k ⊗[F] A₀ →ₐ[k] T)) (a : A₀) :
    (extPts F k A₀ T g).ofConv a = g.ofConv (1 ⊗ₜ[F] a) := rfl

@[simp]
lemma extPts_symm_apply_tmul (g : WithConv (A₀ →ₐ[F] T)) (r : k) (a : A₀) :
    ((extPts F k A₀ T).symm g).ofConv (r ⊗ₜ[F] a) = algebraMap k T r * g.ofConv a :=
  by
  change Algebra.TensorProduct.lift (Algebra.ofId k T) g.ofConv
    (fun _ _ => Commute.all _ _) (r ⊗ₜ[F] a) = _
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

lemma extPts_symm_apply_one_tmul (g : WithConv (A₀ →ₐ[F] T)) (a : A₀) :
    ((extPts F k A₀ T).symm g).ofConv (1 ⊗ₜ[F] a) = g.ofConv a := by
  rw [extPts_symm_apply_tmul, map_one, one_mul]

lemma ofConv_tmul_eq_extPts (g : WithConv (k ⊗[F] A₀ →ₐ[k] T)) (r : k) (a : A₀) :
    g.ofConv (r ⊗ₜ[F] a) = algebraMap k T r * (extPts F k A₀ T g).ofConv a := by
  rw [← extPts_symm_apply_tmul, MulEquiv.symm_apply_apply]

/-- `extPts` is natural in the `k`-algebra `T`. -/
lemma extPts_convPost {T' : Type u} [CommRing T'] [Algebra F T'] [Algebra k T']
    [IsScalarTower F k T'] (ψ : T →ₐ[k] T') (g : WithConv (k ⊗[F] A₀ →ₐ[k] T)) :
    extPts F k A₀ T' (convPost k (k ⊗[F] A₀) ψ g) =
      convPost F A₀ (ψ.restrictScalars F) (extPts F k A₀ T g) := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rw [extPts_apply, convPost_ofConv_apply, convPost_ofConv_apply, extPts_apply]
  rfl

/-- A point of `G_k` kills the extension of an ideal `I₀` of `A₀` iff the corresponding point of `G`
kills `I₀`. -/
lemma killsIdeal_map_includeRight_iff (I₀ : Ideal A₀) (g : WithConv (k ⊗[F] A₀ →ₐ[k] T)) :
    KillsIdeal k (k ⊗[F] A₀)
        (I₀.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀)) g ↔
      KillsIdeal F A₀ I₀ (extPts F k A₀ T g) := by
  rw [Ideal.map, killsIdeal_span_iff]
  constructor
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

end Points

/-- The image in `G_k(k)` of a rational point `u ∈ G(F)`. -/
noncomputable def pointExt : WithConv (A₀ →ₐ[F] F) →* WithConv (k ⊗[F] A₀ →ₐ[k] k) :=
  (extPts F k A₀ k).symm.toMonoidHom.comp (convPost F A₀ (Algebra.ofId F k))

lemma extPts_pointExt (u : WithConv (A₀ →ₐ[F] F)) :
    extPts F k A₀ k (pointExt k u) = convPost F A₀ (Algebra.ofId F k) u :=
  (extPts F k A₀ k).apply_symm_apply _

lemma pointExt_apply_tmul (u : WithConv (A₀ →ₐ[F] F)) (r : k) (a : A₀) :
    (pointExt k u).ofConv (r ⊗ₜ[F] a) = r * algebraMap F k (u.ofConv a) := by
  change ((extPts F k A₀ k).symm (convPost F A₀ (Algebra.ofId F k) u)).ofConv _ = _
  rw [extPts_symm_apply_tmul, convPost_ofConv_apply]
  rfl

/-! ### The base change of a cocharacter -/

/-- The base change to `k` of a cocharacter `c₀` of `Spec A₀`: the cocharacter of
`Spec (k ⊗[F] A₀)` with comorphism `k ⊗[F] A₀ → k ⊗[F] F[t, t⁻¹] = k[t, t⁻¹]`. -/
noncomputable def cocharExt (c₀ : Cocharacter F (Spec[F] A₀)) :
    Cocharacter k (Spec[k] (k ⊗[F] A₀)) :=
  ⟨hopfSpecHom k (CommHopfAlgCat.ofHom ((GmHopf.baseChangeToBialgHom F k).comp
    (Bialgebra.TensorProduct.map (BialgHom.id k k) (cocharBialgHom c₀))))⟩

private lemma baseChangeToBialgHom_one_tmul (x : GmHopf F) :
    GmHopf.baseChangeToBialgHom F k (1 ⊗ₜ[F] x) = laurentMap F (Algebra.ofId F k) x := by
  have h : ((GmHopf.baseChangeToBialgHom F k).toAlgHom.restrictScalars F).comp
      (Algebra.TensorProduct.includeRight : GmHopf F →ₐ[F] k ⊗[F] GmHopf F) =
      laurentMap F (Algebra.ofId F k) := by
    apply GmHopf.algHom_ext F
    change GmHopf.baseChangeToBialgHom F k (1 ⊗ₜ[F] AddMonoidAlgebra.single (1 : ℤ) (1 : F)) =
      AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId F k) (AddMonoidAlgebra.single (1 : ℤ) (1 : F))
    rw [AddMonoidAlgebra.mapAlgHom_single, map_one]
    change (Algebra.TensorProduct.lift (Algebra.ofId k (GmHopf k)) _ (fun _ _ => Commute.all _ _))
      ((1 : k) ⊗ₜ[F] AddMonoidAlgebra.single (1 : ℤ) (1 : F)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  exact AlgHom.congr_fun h x

variable (c₀ : Cocharacter F (Spec[F] A₀))

/-- The comorphism of `cocharExt k c₀` on `1 ⊗ a` is that of `c₀` on `a`, with coefficients
mapped to `k`. -/
lemma cocharAlg_cocharExt_one_tmul (a : A₀) :
    cocharAlg (A := k ⊗[F] A₀) k (cocharExt k c₀) (1 ⊗ₜ[F] a) =
      laurentMap F (Algebra.ofId F k) (cocharAlg F c₀ a) := by
  have h1 : cocharAlg (A := k ⊗[F] A₀) k (cocharExt k c₀) = ((GmHopf.baseChangeToBialgHom F k).comp
      (Bialgebra.TensorProduct.map (BialgHom.id k k) (cocharBialgHom c₀))).toAlgHom := by
    apply WithConv.toConv_injective
    apply (Spec.mapMulEquiv (R := k) (S := k ⊗[F] A₀) (T := GmHopf k)).injective
    rw [mapMulEquiv_cocharAlg]
    ext1; rfl
  rw [h1, ← baseChangeToBialgHom_one_tmul, ← cocharBialgHom_toAlgHom c₀]
  rfl

/-- A cocharacter of `Spec (k ⊗[F] A₀)` is determined by its comorphism on the elements `1 ⊗ a`. -/
lemma cocharExt_unique {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
    (h : ∀ a : A₀, cocharAlg (A := k ⊗[F] A₀) k c (1 ⊗ₜ[F] a) =
      laurentMap F (Algebra.ofId F k) (cocharAlg F c₀ a)) : c = cocharExt k c₀ := by
  have h1 : cocharAlg (A := k ⊗[F] A₀) k c = cocharAlg (A := k ⊗[F] A₀) k (cocharExt k c₀) := by
    apply WithConv.toConv_injective
    apply (extPts F k A₀ (GmHopf k)).injective
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    exact (h a).trans (cocharAlg_cocharExt_one_tmul k c₀ a).symm
  apply Cocharacter.ext k
  rw [← mapMulEquiv_cocharAlg (A := k ⊗[F] A₀) k c, h1, mapMulEquiv_cocharAlg]

/-! ### The orbit map and its coefficients -/

section Orbit

variable (T : Type u) [CommRing T] [Algebra F T] [Algebra k T] [IsScalarTower F k T]

private lemma extPts_cocharT :
    extPts F k A₀ (GmHopf T) (cocharT (A := k ⊗[F] A₀) k T (cocharExt k c₀)) = cocharT F T c₀ := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  change laurentMap k (Algebra.ofId k T)
      (cocharAlg (A := k ⊗[F] A₀) k (cocharExt k c₀) (1 ⊗ₜ[F] a)) =
    laurentMap F (Algebra.ofId F T) (cocharAlg F c₀ a)
  rw [cocharAlg_cocharExt_one_tmul]
  ext n
  rw [laurentMap_coeff, laurentMap_coeff, laurentMap_coeff]
  exact (IsScalarTower.algebraMap_apply F k T _).symm

/-- `extPts` intertwines the conjugation orbit maps `g ↦ c(t) g c(t)⁻¹` of the base change of `c₀`
and of `c₀`. -/
lemma extPts_orbitHom (g : WithConv (k ⊗[F] A₀ →ₐ[k] T)) :
    extPts F k A₀ (GmHopf T) (orbitHom (A := k ⊗[F] A₀) k T (cocharExt k c₀) g) =
      orbitHom F T c₀ (extPts F k A₀ T g) := by
  change extPts F k A₀ (GmHopf T) (cocharT (A := k ⊗[F] A₀) k T (cocharExt k c₀) *
      convPost k (k ⊗[F] A₀) (laurentConst k T) g *
        (cocharT (A := k ⊗[F] A₀) k T (cocharExt k c₀))⁻¹) =
    cocharT F T c₀ * convPost F A₀ (laurentConst F T) (extPts F k A₀ T g) * (cocharT F T c₀)⁻¹
  rw [map_mul, map_mul, map_inv, extPts_cocharT, extPts_convPost]
  rfl

end Orbit

/-- `γₙ(1 ⊗ a) = 1 ⊗ γₙ(a)`. -/
lemma dynCoeff_cocharExt_one_tmul (n : ℤ) (a : A₀) :
    dynCoeff (A := k ⊗[F] A₀) k (cocharExt k c₀) n (1 ⊗ₜ[F] a) = 1 ⊗ₜ[F] dynCoeff F c₀ n a := by
  have h := extPts_orbitHom k c₀ (k ⊗[F] A₀) (WithConv.toConv (AlgHom.id k (k ⊗[F] A₀)))
  have h1 := congrArg (fun φ => (φ.ofConv a).coeff n) h
  simp only [orbitHom_coeff] at h1
  exact h1

/-- `γₙ(r ⊗ a) = r ⊗ γₙ(a)`: the weight components for the base change of `c₀` are the `k`-linear
extensions of those for `c₀`. -/
lemma dynCoeff_cocharExt_tmul (n : ℤ) (r : k) (a : A₀) :
    dynCoeff (A := k ⊗[F] A₀) k (cocharExt k c₀) n (r ⊗ₜ[F] a) = r ⊗ₜ[F] dynCoeff F c₀ n a := by
  have h : ∀ b : A₀, r ⊗ₜ[F] b = r • ((1 : k) ⊗ₜ[F] b) := fun b => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h a, dynCoeff_smul, dynCoeff_cocharExt_one_tmul, ← h]

/-! ### The ideals -/

section Ideals

section Generators

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  (c : Cocharacter R (Spec[R] A))

private lemma dynCoeff_mem_parIdeal {n : ℤ} (hn : n < 0) (a : A) :
    dynCoeff R c n a ∈ dynamicParabolicIdeal R A c := Ideal.subset_span ⟨a, n, hn, rfl⟩

private lemma dynCoeff_mem_leviIdeal {n : ℤ} (hn : n ≠ 0) (a : A) :
    dynCoeff R c n a ∈ dynamicLeviIdeal R A c := Ideal.subset_span ⟨a, n, hn, rfl⟩

private lemma dynCoeff_mem_uniIdeal {n : ℤ} (hn : n < 0) (a : A) :
    dynCoeff R c n a ∈ dynamicUnipotentIdeal R A c :=
  Ideal.subset_span (Or.inl ⟨a, n, hn, rfl⟩)

private lemma dynCoeff_zero_sub_mem_uniIdeal (a : A) :
    dynCoeff R c 0 a - algebraMap R A (Coalgebra.counit (R := R) a) ∈
      dynamicUnipotentIdeal R A c := Ideal.subset_span (Or.inr ⟨a, rfl⟩)

end Generators

local notation "inclA" => (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀)

private lemma one_tmul_mem_map {I : Ideal A₀} {a : A₀} (ha : a ∈ I) :
    (1 : k) ⊗ₜ[F] a ∈ I.map inclA :=
  Ideal.subset_span ⟨a, ha, rfl⟩

/-- If an ideal `J` of `k ⊗[F] A₀` contains `γₙ(1 ⊗ a)` for all `a`, it contains `γₙ(x)` for
all `x`. -/
private lemma dynCoeff_cocharExt_mem {J : Ideal (k ⊗[F] A₀)} {n : ℤ}
    (h : ∀ a : A₀, (1 : k) ⊗ₜ[F] dynCoeff F c₀ n a ∈ J) (x : k ⊗[F] A₀) :
    dynCoeff (A := k ⊗[F] A₀) k (cocharExt k c₀) n x ∈ J := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    rw [dynCoeff_cocharExt_tmul, show r ⊗ₜ[F] dynCoeff F c₀ n a =
      (r ⊗ₜ[F] (1 : A₀)) * ((1 : k) ⊗ₜ[F] dynCoeff F c₀ n a) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    exact J.mul_mem_left _ (h a)
  | add x y hx hy =>
    rw [← dynCoeffLin_apply, map_add]
    exact J.add_mem hx hy

/-- The ideal of `P_{G_k}(c)` is the extension of the ideal of `P_G(c₀)`. -/
theorem dynamicParabolicIdeal_cocharExt :
    dynamicParabolicIdeal k (k ⊗[F] A₀) (cocharExt k c₀) =
      (dynamicParabolicIdeal F A₀ c₀).map inclA := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, n, hn, rfl⟩
    have h (a : A₀) := one_tmul_mem_map (F := F) (A₀ := A₀) k (dynCoeff_mem_parIdeal c₀ hn a)
    exact dynCoeff_cocharExt_mem k c₀ h x
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨a, n, hn, rfl⟩
    have h := dynCoeff_mem_parIdeal (A := k ⊗[F] A₀) (cocharExt k c₀) hn (1 ⊗ₜ[F] a)
    rw [dynCoeff_cocharExt_one_tmul] at h
    exact h

/-- The ideal of `L_{G_k}(c)` is the extension of the ideal of `L_G(c₀)`. -/
theorem dynamicLeviIdeal_cocharExt :
    dynamicLeviIdeal k (k ⊗[F] A₀) (cocharExt k c₀) = (dynamicLeviIdeal F A₀ c₀).map inclA := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, n, hn, rfl⟩
    have h (a : A₀) := one_tmul_mem_map (F := F) (A₀ := A₀) k (dynCoeff_mem_leviIdeal c₀ hn a)
    exact dynCoeff_cocharExt_mem k c₀ h x
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨a, n, hn, rfl⟩
    have h := dynCoeff_mem_leviIdeal (A := k ⊗[F] A₀) (cocharExt k c₀) hn (1 ⊗ₜ[F] a)
    rw [dynCoeff_cocharExt_one_tmul] at h
    exact h

private lemma includeRight_zeroGen (a : A₀) :
    inclA (dynCoeff F c₀ 0 a - algebraMap F A₀ (Coalgebra.counit (R := F) a)) =
      dynCoeff (A := k ⊗[F] A₀) k (cocharExt k c₀) 0 (1 ⊗ₜ[F] a) -
        algebraMap k (k ⊗[F] A₀) (Coalgebra.counit (R := k) ((1 : k) ⊗ₜ[F] a)) := by
  rw [map_sub, dynCoeff_cocharExt_one_tmul, AlgHom.commutes, TensorProduct.counit_tmul,
    CommSemiring.counit_apply, Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply]
  rfl

/-- The ideal of `U_{G_k}(c)` is the extension of the ideal of `U_G(c₀)`. -/
theorem dynamicUnipotentIdeal_cocharExt :
    dynamicUnipotentIdeal k (k ⊗[F] A₀) (cocharExt k c₀) =
      (dynamicUnipotentIdeal F A₀ c₀).map inclA := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ (⟨x, n, hn, rfl⟩ | ⟨x, rfl⟩)
    · have h (a : A₀) := one_tmul_mem_map (F := F) (A₀ := A₀) k (dynCoeff_mem_uniIdeal c₀ hn a)
      exact dynCoeff_cocharExt_mem k c₀ h x
    · induction x using TensorProduct.inductionOn with
      | tmul r a =>
        have h : dynCoeff (A := k ⊗[F] A₀) k (cocharExt k c₀) 0 (r ⊗ₜ[F] a) -
            algebraMap k (k ⊗[F] A₀) (Coalgebra.counit (R := k) (r ⊗ₜ[F] a)) =
            r • inclA (dynCoeff F c₀ 0 a - algebraMap F A₀ (Coalgebra.counit (R := F) a)) := by
          have hr : r ⊗ₜ[F] a = r • ((1 : k) ⊗ₜ[F] a) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [includeRight_zeroGen, hr, dynCoeff_smul, map_smul, smul_eq_mul, map_mul, smul_sub,
            Algebra.smul_def r (algebraMap k (k ⊗[F] A₀) _)]
        rw [SetLike.mem_coe, h]
        have h' := one_tmul_mem_map (F := F) (A₀ := A₀) k (dynCoeff_zero_sub_mem_uniIdeal c₀ a)
        exact Submodule.smul_of_tower_mem _ r h'
      | add x y hx hy =>
        rw [SetLike.mem_coe] at hx hy ⊢
        rw [← dynCoeffLin_apply, map_add, map_add, map_add, add_sub_add_comm]
        exact add_mem hx hy
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro _ (⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩)
    · have h := dynCoeff_mem_uniIdeal (A := k ⊗[F] A₀) (cocharExt k c₀) hn (1 ⊗ₜ[F] a)
      rw [dynCoeff_cocharExt_one_tmul] at h
      exact h
    · have h := dynCoeff_zero_sub_mem_uniIdeal (A := k ⊗[F] A₀) (cocharExt k c₀) (1 ⊗ₜ[F] a)
      rw [← includeRight_zeroGen] at h
      exact h

end Ideals

/-! ### The subgroups of points -/

section Subgroups

variable {T : Type u} [CommRing T] [Algebra F T] [Algebra k T] [IsScalarTower F k T]

/-- `P_{G_k}(c)(T) = P_G(c₀)(T)` for a `k`-algebra `T`. -/
theorem extPts_mem_parSubgroup_iff (g : WithConv (k ⊗[F] A₀ →ₐ[k] T)) :
    extPts F k A₀ T g ∈ parSubgroup F T c₀ ↔
      g ∈ parSubgroup (A := k ⊗[F] A₀) k T (cocharExt k c₀) := by
  rw [← killsIdeal_parabolic_iff, ← killsIdeal_parabolic_iff, dynamicParabolicIdeal_cocharExt,
    killsIdeal_map_includeRight_iff]

/-- `L_{G_k}(c)(T) = L_G(c₀)(T)` for a `k`-algebra `T`. -/
theorem extPts_mem_leviSubgroup_iff (g : WithConv (k ⊗[F] A₀ →ₐ[k] T)) :
    extPts F k A₀ T g ∈ leviSubgroup F T c₀ ↔
      g ∈ leviSubgroup (A := k ⊗[F] A₀) k T (cocharExt k c₀) := by
  rw [← killsIdeal_levi_iff, ← killsIdeal_levi_iff, dynamicLeviIdeal_cocharExt,
    killsIdeal_map_includeRight_iff]

/-- `U_{G_k}(c)(T) = U_G(c₀)(T)` for a `k`-algebra `T`. -/
theorem extPts_mem_uniSubgroup_iff (g : WithConv (k ⊗[F] A₀ →ₐ[k] T)) :
    extPts F k A₀ T g ∈ uniSubgroup F T c₀ ↔
      g ∈ uniSubgroup (A := k ⊗[F] A₀) k T (cocharExt k c₀) := by
  rw [← killsIdeal_unipotent_iff, ← killsIdeal_unipotent_iff, dynamicUnipotentIdeal_cocharExt,
    killsIdeal_map_includeRight_iff]

end Subgroups

/-! ### The grading of the coordinate ring of `U` -/

section Grading

/-- The map `F[U_G(c₀)] → k[U_{G_k}(c)]` induced by `a ↦ 1 ⊗ a`. -/
noncomputable def uniQuotExt :
    (A₀ ⧸ dynamicUnipotentIdeal F A₀ c₀) →ₐ[F]
      ((k ⊗[F] A₀) ⧸ dynamicUnipotentIdeal k (k ⊗[F] A₀) (cocharExt k c₀)) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ F _).comp Algebra.TensorProduct.includeRight)
    fun a ha => by
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      rw [dynamicUnipotentIdeal_cocharExt]
      exact Ideal.subset_span ⟨a, ha, rfl⟩

@[simp]
lemma uniQuotExt_mk (a : A₀) :
    uniQuotExt k c₀ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ ((1 : k) ⊗ₜ[F] a) := rfl

/-- `uniQuotExt` commutes with the projections onto the graded pieces. -/
lemma uniGrade_uniQuotExt (n : ℤ) (b : A₀ ⧸ dynamicUnipotentIdeal F A₀ c₀) :
    uniGrade (A := k ⊗[F] A₀) (cocharExt k c₀) n (uniQuotExt k c₀ b) =
      uniQuotExt k c₀ (uniGrade c₀ n b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [uniQuotExt_mk, uniGrade_mk, uniGrade_mk, uniQuotExt_mk, dynCoeff_cocharExt_one_tmul]

lemma uniQuotExt_mem_uniGradeSubmodule {n : ℕ} {b : A₀ ⧸ dynamicUnipotentIdeal F A₀ c₀}
    (hb : b ∈ uniGradeSubmodule c₀ n) :
    uniQuotExt k c₀ b ∈ uniGradeSubmodule (A := k ⊗[F] A₀) (cocharExt k c₀) n := by
  rw [mem_uniGradeSubmodule_iff, uniGrade_uniQuotExt, (mem_uniGradeSubmodule_iff c₀).mp hb]

/-- The degree-`n` piece of `k[U_{G_k}(c)]` is the `k`-span of the image of the degree-`n` piece of
`F[U_G(c₀)]`. -/
theorem uniGradeSubmodule_cocharExt (n : ℕ) :
    uniGradeSubmodule (A := k ⊗[F] A₀) (cocharExt k c₀) n =
      Submodule.span k (uniQuotExt k c₀ '' (uniGradeSubmodule c₀ n : Set _)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      have hr : Ideal.Quotient.mk (dynamicUnipotentIdeal k (k ⊗[F] A₀) (cocharExt k c₀))
          (r ⊗ₜ[F] a) = r • uniQuotExt k c₀ (Ideal.Quotient.mk _ a) := by
        rw [uniQuotExt_mk, ← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      rw [hr, map_smul, uniGrade_uniQuotExt]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩)
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
  · rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact uniQuotExt_mem_uniGradeSubmodule k c₀ hb

end Grading

/-! ### Conjugation by rational points -/

section Conj

/-- The comorphism of the conjugate `g · c : t ↦ g c(t) g⁻¹`, as a product in the convolution group
`G(R[t, t⁻¹])`. -/
lemma toConv_cocharAlg_conj {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (g : WithConv (A →ₐ[R] R)) (c : Cocharacter R (Spec[R] A)) :
    WithConv.toConv (cocharAlg R
        (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ Spec.mapMulEquiv g) c)) =
      convPost R A (laurentConst R R) g * WithConv.toConv (cocharAlg R c) *
        (convPost R A (laurentConst R R) g)⁻¹ := by
  have hg : gmProjPointsHom R A (Spec.mapMulEquiv g) =
      CartesianMonoidalCategory.toUnit (Gm R) ≫
        ((baseSpecIsoUnit R).inv ≫ Spec.mapMulEquiv g) := by
    ext1
    change (Gm R).hom ≫ (Spec.mapMulEquiv g).left =
      (Gm R).hom ≫ (𝟙 (Spec ↧R) ≫ (Spec.mapMulEquiv g).left)
    congr 1
  apply (Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).injective
  rw [mapMulEquiv_cocharAlg, map_mul, map_mul, map_inv, mapMulEquiv_cocharAlg,
    ← gmProjPointsHom_specMap']
  change c.hom ≫ conjBy ((baseSpecIsoUnit R).inv ≫ Spec.mapMulEquiv g) = _
  rw [comp_conjBy, hg]

/-- Base change commutes with conjugation by a rational point: the base change of `u · c₀`, for
`u ∈ G(F)`, is the conjugate of the base change of `c₀` by the image of `u` in `G(k)`. -/
theorem cocharExt_conj (u : WithConv (A₀ →ₐ[F] F)) :
    cocharExt k (Cocharacter.conj F ((baseSpecIsoUnit F).inv ≫ Spec.mapMulEquiv u) c₀) =
      Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ Spec.mapMulEquiv (pointExt k u))
        (cocharExt k c₀) := by
  symm
  apply cocharExt_unique
  have hc : extPts F k A₀ (GmHopf k)
      (WithConv.toConv (cocharAlg (A := k ⊗[F] A₀) k (cocharExt k c₀))) =
      convPost F A₀ (laurentMap F (Algebra.ofId F k)) (WithConv.toConv (cocharAlg F c₀)) := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    exact cocharAlg_cocharExt_one_tmul k c₀ a
  have hu : extPts F k A₀ (GmHopf k)
      (convPost k (k ⊗[F] A₀) (laurentConst k k) (pointExt k u)) =
      convPost F A₀ (laurentMap F (Algebra.ofId F k)) (convPost F A₀ (laurentConst F F) u) := by
    rw [extPts_convPost, extPts_pointExt, convPost_comp, convPost_comp, laurentMap_comp_const]
    rfl
  have key : extPts F k A₀ (GmHopf k) (WithConv.toConv (cocharAlg (A := k ⊗[F] A₀) k
      (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ Spec.mapMulEquiv (pointExt k u))
        (cocharExt k c₀)))) =
      convPost F A₀ (laurentMap F (Algebra.ofId F k)) (WithConv.toConv (cocharAlg F
        (Cocharacter.conj F ((baseSpecIsoUnit F).inv ≫ Spec.mapMulEquiv u) c₀))) := by
    rw [toConv_cocharAlg_conj, toConv_cocharAlg_conj, map_mul, map_mul, map_inv, hc, hu, map_mul,
      map_mul, map_inv]
  intro a
  have h := congrArg (fun φ => φ.ofConv a) key
  simp only [convPost_ofConv_apply] at h
  exact h

end Conj

end ScalarExtension

end GroupScheme

end AlgebraicGeometry
