/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.CentralProduct
import AlgGroups.Structure.SimpleFactors.Factors

/-!
# Isogenies and the central product `Z° × ∏_C H_C → H`

* `IsIsogeny f` / `IsCentralIsogenyOnPoints f` for a bialgebra map `f : B →ₐc[k] A'` (the comorphism of a
  homomorphism `Spec A' → Spec B`): surjective on `k`-points with finite kernel (BMR 2008, p. 214:
  "an epimorphism with finite kernel"; groups are reduced, so this is read on `k`-points), and,
  for a central isogeny, kernel contained in the centre.
* Generic criteria for the multiplication map of a commuting family `Γ` (`CentralProduct.lean`):
  `surjective_kPointsPullHom_productMul`, `isCentralIsogeny_productMul`.
* For a connected reductive `H = Spec A` with maximal torus `T = Spec (A ⧸ I)`: the
  family `Z(H)° = R(H)`, `H_C` (`C` running over the components of `Φ(H, T)`), indexed by
  `Option (GroupRootComponent I hred hT)` and transported to `Fin n` along `factorEquiv` (because
  `TupleRing` takes index types in `Type`): `centralProductFamily`, the coordinate ring
  `CentralProductRing` of `H~ = Z° × ∏_C H_C`, its projections `centralProductProjFactor C`,
  `centralProductProjRadical` (bialgebra maps), the multiplication map `centralProductMul`
  (a bialgebra map; `kPointsPullHom_centralProductMul`: `φ(z, (h_C)) = ∏` of the coordinates), and
  `isCentralIsogeny_centralProductMul`: `φ` is a central isogeny.

Background: Springer, *Linear Algebraic Groups*, 2nd ed., 8.1.10–8.1.13; BMR 2008, p. 214.
-/

open CategoryTheory AlgebraicGeometry

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Isogenies -/

section Isogeny

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B A' : Type u} [CommRing B] [HopfAlgebra k B] [CommRing A'] [HopfAlgebra k A']

/-- `f : B →ₐc[k] A'` (the comorphism of a homomorphism `Spec A' → Spec B`) is an
**isogeny** on `k`-points: the induced map on `k`-points is surjective with finite kernel. -/
def IsIsogeny (f : B →ₐc[k] A') : Prop :=
  Function.Surjective (kPointsPullHom f) ∧
    ((kPointsPullHom f).ker : Set (WithConv (A' →ₐ[k] k))).Finite

/-- A **central isogeny** on `k`-points: an isogeny whose kernel on `k`-points is central. This is weaker than the usual
scheme-theoretic notion: a Frobenius endomorphism satisfies it, as its kernel has only one `k`-point. For the stronger notion, with
isomorphisms of root spaces, see `IsCentralIsogenyData`. -/
def IsCentralIsogenyOnPoints (f : B →ₐc[k] A') : Prop :=
  IsIsogeny f ∧ (kPointsPullHom f).ker ≤ Subgroup.center (WithConv (A' →ₐ[k] k))

end Isogeny

/-! ### Generic criteria for products of commuting subgroups -/

section ProductCriteria

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {κ : Type} [Fintype κ] [DecidableEq κ]
  (Γ : κ → Subgroup (WithConv (A →ₐ[k] k)))
  (hcomm : Pairwise fun i j => ∀ x ∈ Γ i, ∀ y ∈ Γ j, Commute x y)
  (hΓ : ∀ i g, KillsIdeal k A (vanishingIdeal k A (Γ i)) g → g ∈ Γ i)

lemma tupleProd_mulSingle {G : Type*} [Group G] (i : κ) (g : G) :
    tupleProd (Pi.mulSingle i g) = g :=
  list_prod_map_mulSingle (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ i)) g

/-- If the `Γ_i` generate `G(k)`, the multiplication map is surjective on `k`-points. -/
theorem surjective_kPointsPullHom_productMul (htop : ∀ g, g ∈ ⨆ i, Γ i) :
    Function.Surjective (kPointsPullHom (productMul Γ hcomm hΓ)) := by
  have hle : (⨆ i, Γ i) ≤ (kPointsPullHom (productMul Γ hcomm hΓ)).range := by
    refine iSup_le fun i g hg => ?_
    have hf : ∀ j, (Pi.mulSingle i g : κ → WithConv (A →ₐ[k] k)) j ∈ Γ j := by
      intro j
      by_cases hji : j = i
      · subst hji
        simpa using hg
      · rw [Pi.mulSingle_eq_of_ne hji]
        exact one_mem _
    obtain ⟨x, hx⟩ := exists_productPointsHom_eq Γ hf
    exact ⟨x, by rw [kPointsPullHom_productMul, hx, tupleProd_mulSingle]⟩
  intro g
  exact hle (htop g)

/-- A point of `G~` all of whose coordinates are central in `G(k)` is central in `G~(k)`. -/
lemma mem_centre_of_productPointsHom {x : WithConv (ProductRing Γ →ₐ[k] k)}
    (h : ∀ i, productPointsHom Γ x i ∈ Subgroup.center (WithConv (A →ₐ[k] k))) :
    x ∈ Subgroup.center (WithConv (ProductRing Γ →ₐ[k] k)) := by
  rw [Subgroup.mem_center_iff]
  intro y
  apply productPointsHom_injective Γ
  rw [map_mul, map_mul]
  funext i
  exact Subgroup.mem_center_iff.mp (h i) _

/-- **Criterion for a central isogeny**: if the `Γ_i` generate `G(k)`, the tuples in `∏_i Γ_i`
with product `1` form a finite set, and their entries are central, then the multiplication map
`G~ → G` is a central isogeny. -/
theorem isCentralIsogeny_productMul (htop : ∀ g, g ∈ ⨆ i, Γ i)
    (hfin : {f : κ → WithConv (A →ₐ[k] k) | (∀ i, f i ∈ Γ i) ∧ tupleProd f = 1}.Finite)
    (hcen : ∀ f : κ → WithConv (A →ₐ[k] k), (∀ i, f i ∈ Γ i) → tupleProd f = 1 →
      ∀ i, f i ∈ Subgroup.center (WithConv (A →ₐ[k] k))) :
    IsCentralIsogenyOnPoints (productMul Γ hcomm hΓ) := by
  have hker : ∀ x ∈ (kPointsPullHom (productMul Γ hcomm hΓ)).ker,
      (∀ i, productPointsHom Γ x i ∈ Γ i) ∧ tupleProd (productPointsHom Γ x) = 1 := by
    intro x hx
    refine ⟨productPointsHom_mem Γ hΓ x, ?_⟩
    rw [← kPointsPullHom_productMul Γ hcomm hΓ]
    exact hx
  refine ⟨⟨surjective_kPointsPullHom_productMul Γ hcomm hΓ htop, ?_⟩, ?_⟩
  · refine Set.Finite.of_injOn (f := productPointsHom Γ) (fun x hx => hker x hx) ?_ hfin
    exact (productPointsHom_injective Γ).injOn
  · intro x hx
    exact mem_centre_of_productPointsHom Γ fun i =>
      hcen _ (hker x hx).1 (hker x hx).2 i

end ProductCriteria

/-! ### `Z° × ∏_C H_C → H` -/

section CentralProduct

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- The number of factors of `H~ = Z° × ∏_C H_C` (one more than the number of components). -/
noncomputable abbrev factorCount : ℕ := Nat.card (Option (GroupRootComponent I hred hT))

/-- The factors of `H~` indexed by `Fin (factorCount …)`: `none ↦ Z°`, `some C ↦ H_C`. -/
noncomputable def factorEquiv : Option (GroupRootComponent I hred hT) ≃ Fin (factorCount I hred hT) :=
  Finite.equivFin _

/-- The factors `Z(H)° = R(H)` and `H_C`, indexed by `Option` of the components. -/
noncomputable def factorFamily :
    Option (GroupRootComponent I hred hT) → Subgroup (WithConv (A →ₐ[k] k))
  | none => radicalPoints k A
  | some C => simpleFactorPoints I hred hT C

/-- The factors of `H~`, reindexed by `Fin (factorCount …)`. -/
noncomputable def centralProductFamily (j : Fin (factorCount I hred hT)) :
    Subgroup (WithConv (A →ₐ[k] k)) :=
  factorFamily I hred hT ((factorEquiv I hred hT).symm j)

lemma centralProductFamily_none :
    centralProductFamily I hred hT (factorEquiv I hred hT none) = radicalPoints k A := by
  simp [centralProductFamily, factorFamily]

lemma centralProductFamily_some (C : GroupRootComponent I hred hT) :
    centralProductFamily I hred hT (factorEquiv I hred hT (some C)) =
      simpleFactorPoints I hred hT C := by
  simp [centralProductFamily, factorFamily]

lemma simpleFactorPoints_le_complementPoints {C D : GroupRootComponent I hred hT} (hne : D ≠ C) :
    simpleFactorPoints I hred hT D ≤ complementPoints I hred hT C := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨α, hα, a, hD, rfl⟩
  exact rootPt_mem_complementPoints I hred hT hα (hD ▸ hne) a

lemma factorFamily_commute :
    Pairwise fun o o' : Option (GroupRootComponent I hred hT) =>
      ∀ x ∈ factorFamily I hred hT o, ∀ y ∈ factorFamily I hred hT o', Commute x y := by
  intro o o' hne x hx y hy
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl hne
    | some C' => exact (radicalPoints_central hred y hx).symm
  | some C =>
    cases o' with
    | none => exact radicalPoints_central hred x hy
    | some C' =>
      exact commute_of_mem_simpleFactorPoints I hred hT (fun h => hne (congrArg some h)) hx hy

lemma centralProductFamily_commute :
    Pairwise fun i j => ∀ x ∈ centralProductFamily I hred hT i,
      ∀ y ∈ centralProductFamily I hred hT j, Commute x y :=
  fun _ _ hne => factorFamily_commute I hred hT
    (fun h => hne ((factorEquiv I hred hT).symm.injective h))

lemma centralProductFamily_closed (j : Fin (factorCount I hred hT)) (g : WithConv (A →ₐ[k] k))
    (hg : KillsIdeal k A (vanishingIdeal k A (centralProductFamily I hred hT j)) g) :
    g ∈ centralProductFamily I hred hT j := by
  unfold centralProductFamily at hg ⊢
  generalize (factorEquiv I hred hT).symm j = o at hg ⊢
  cases o with
  | none => exact (killsIdeal_radicalIdeal_iff g).mp hg
  | some C => exact (killsIdeal_simpleFactorIdeal_iff I hred hT C g).mp hg

/-- The coordinate ring of `H~ = Z° × ∏_C H_C`, a reduced closed subgroup of
`H^{n}` (`n = factorCount`). -/
abbrev CentralProductRing : Type u := ProductRing (centralProductFamily I hred hT)

/-- The projection `H~ → H_C ⊆ H` (comorphism, a bialgebra map). -/
noncomputable def centralProductProjFactor (C : GroupRootComponent I hred hT) :
    A →ₐc[k] CentralProductRing I hred hT :=
  productProj _ (factorEquiv I hred hT (some C))

/-- The projection `H~ → Z° ⊆ H` (comorphism, a bialgebra map). -/
noncomputable def centralProductProjRadical : A →ₐc[k] CentralProductRing I hred hT :=
  productProj _ (factorEquiv I hred hT none)

/-- The `k`-points of `H~` are the families `(z, (h_C)_C)` with `z ∈ Z°(k)`,
`h_C ∈ H_C(k)`. -/
lemma kPointsPullHom_centralProductProjFactor_mem (C : GroupRootComponent I hred hT)
    (x : WithConv (CentralProductRing I hred hT →ₐ[k] k)) :
    kPointsPullHom (centralProductProjFactor I hred hT C) x ∈ simpleFactorPoints I hred hT C := by
  rw [← centralProductFamily_some]
  exact productPointsHom_mem _ (centralProductFamily_closed I hred hT) x _

lemma kPointsPullHom_centralProductProjRadical_mem
    (x : WithConv (CentralProductRing I hred hT →ₐ[k] k)) :
    kPointsPullHom (centralProductProjRadical I hred hT) x ∈ radicalPoints k A := by
  rw [← centralProductFamily_none I hred hT]
  exact productPointsHom_mem _ (centralProductFamily_closed I hred hT) x _

lemma exists_centralProductPoint {z : WithConv (A →ₐ[k] k)} (hz : z ∈ radicalPoints k A)
    {h : GroupRootComponent I hred hT → WithConv (A →ₐ[k] k)}
    (hh : ∀ C, h C ∈ simpleFactorPoints I hred hT C) :
    ∃ x : WithConv (CentralProductRing I hred hT →ₐ[k] k),
      kPointsPullHom (centralProductProjRadical I hred hT) x = z ∧
        ∀ C, kPointsPullHom (centralProductProjFactor I hred hT C) x = h C := by
  let f : Fin (factorCount I hred hT) → WithConv (A →ₐ[k] k) := fun j =>
    match (factorEquiv I hred hT).symm j with
    | none => z
    | some C => h C
  have hf : ∀ j, f j ∈ centralProductFamily I hred hT j := by
    intro j
    simp only [f, centralProductFamily]
    generalize (factorEquiv I hred hT).symm j = o
    cases o with
    | none => exact hz
    | some C => exact hh C
  obtain ⟨x, hx⟩ := exists_productPointsHom_eq _ hf
  refine ⟨x, ?_, fun C => ?_⟩
  · change productPointsHom _ x _ = z
    rw [hx]
    simp [f]
  · change productPointsHom _ x _ = h C
    rw [hx]
    simp [f]

/-- The comorphism of the multiplication map `φ : H~ = Z° × ∏_C H_C → H`, a bialgebra
map. -/
noncomputable def centralProductMul : A →ₐc[k] CentralProductRing I hred hT :=
  productMul _ (centralProductFamily_commute I hred hT) (centralProductFamily_closed I hred hT)

/-- `φ` is a homomorphism of group schemes. -/
instance isMonHom_centralProductMul :
    IsMonHom (ofBialgHom (centralProductMul I hred hT)) := inferInstance

/-- On `k`-points `φ(x)` is the product of the coordinates of `x` (in the order of
`Finset.univ.toList` on `Fin n`; the factors commute, so the order is irrelevant). -/
theorem kPointsPullHom_centralProductMul (x : WithConv (CentralProductRing I hred hT →ₐ[k] k)) :
    kPointsPullHom (centralProductMul I hred hT) x =
      tupleProd (productPointsHom (centralProductFamily I hred hT) x) :=
  kPointsPullHom_productMul _ _ _ x

/-- `φ(z, (h_C)) = z · ∏_C h_C` (any order): the image of a point of `H~` with radical
coordinate `z` and factor coordinates `h_C` is `z` times the product of the `h_C`. -/
theorem kPointsPullHom_centralProductMul_eq (x : WithConv (CentralProductRing I hred hT →ₐ[k] k)) :
    kPointsPullHom (centralProductMul I hred hT) x =
      kPointsPullHom (centralProductProjRadical I hred hT) x *
        ((((Finset.univ : Finset (Fin (factorCount I hred hT))).toList.erase
          (factorEquiv I hred hT none)).map
            (productPointsHom (centralProductFamily I hred hT) x)).prod) := by
  rw [kPointsPullHom_centralProductMul]
  exact list_prod_map_eq_mul_erase (Finset.nodup_toList _) _
    (fun i _ j _ => by
      by_cases hij : i = j
      · subst hij; exact Commute.refl _
      · exact centralProductFamily_commute I hred hT hij _
          (productPointsHom_mem _ (centralProductFamily_closed I hred hT) x i) _
          (productPointsHom_mem _ (centralProductFamily_closed I hred hT) x j))
    (Finset.mem_toList.mpr (Finset.mem_univ _))

/-- `H(k)` is generated by `Z°(k)` and the `H_C(k)`. -/
lemma mem_iSup_centralProductFamily (g : WithConv (A →ₐ[k] k)) :
    g ∈ ⨆ j, centralProductFamily I hred hT j := by
  obtain ⟨z, hz, d, hd, rfl⟩ := exists_radical_mul_derived hred g
  refine mul_mem (Subgroup.mem_iSup_of_mem (factorEquiv I hred hT none) ?_) ?_
  · rwa [centralProductFamily_none]
  · rw [derivedPoints_eq_iSup_simpleFactorPoints I hred hT] at hd
    refine (iSup_le fun C => ?_ : (⨆ C, simpleFactorPoints I hred hT C) ≤ _) hd
    refine le_iSup_of_le (factorEquiv I hred hT (some C)) ?_
    rw [centralProductFamily_some]

/-- Kernel analysis: in a tuple `f ∈ ∏ Γ_j` with `∏ f = 1`, each coordinate equals the inverse of
the product of the others. -/
lemma eq_inv_prod_erase_of_tupleProd_eq_one {f : Fin (factorCount I hred hT) → WithConv (A →ₐ[k] k)}
    (hf : ∀ j, f j ∈ centralProductFamily I hred hT j) (h1 : tupleProd f = 1)
    (j : Fin (factorCount I hred hT)) :
    f j = ((((Finset.univ : Finset (Fin (factorCount I hred hT))).toList.erase j).map f).prod)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h1]
  exact (list_prod_map_eq_mul_erase (Finset.nodup_toList _) f
    (fun i _ l _ => by
      by_cases hil : i = l
      · subst hil; exact Commute.refl _
      · exact centralProductFamily_commute I hred hT hil _ (hf i) _ (hf l))
    (Finset.mem_toList.mpr (Finset.mem_univ j))).symm

lemma mem_complementPoints_of_tupleProd_eq_one
    {f : Fin (factorCount I hred hT) → WithConv (A →ₐ[k] k)}
    (hf : ∀ j, f j ∈ centralProductFamily I hred hT j) (h1 : tupleProd f = 1)
    (C : GroupRootComponent I hred hT) :
    f (factorEquiv I hred hT (some C)) ∈ complementPoints I hred hT C := by
  rw [eq_inv_prod_erase_of_tupleProd_eq_one I hred hT hf h1]
  refine inv_mem (list_prod_mem fun y hy => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  have hne := ((List.Nodup.mem_erase_iff (Finset.nodup_toList _)).mp hi).1
  have hfi := hf i
  unfold centralProductFamily at hfi
  have hne' : (factorEquiv I hred hT).symm i ≠ some C := fun h =>
    hne (by rw [← h, Equiv.apply_symm_apply])
  generalize (factorEquiv I hred hT).symm i = o at hfi hne'
  cases o with
  | none => exact radicalPoints_le_complementPoints I hred hT C hfi
  | some D =>
    exact simpleFactorPoints_le_complementPoints I hred hT (fun h => hne' (congrArg some h)) hfi

lemma mem_centre_of_tupleProd_eq_one {f : Fin (factorCount I hred hT) → WithConv (A →ₐ[k] k)}
    (hf : ∀ j, f j ∈ centralProductFamily I hred hT j) (h1 : tupleProd f = 1)
    (j : Fin (factorCount I hred hT)) :
    f j ∈ Subgroup.center (WithConv (A →ₐ[k] k)) := by
  rw [← (factorEquiv I hred hT).apply_symm_apply j]
  have hfj := hf ((factorEquiv I hred hT) ((factorEquiv I hred hT).symm j))
  generalize (factorEquiv I hred hT).symm j = o at hfj ⊢
  cases o with
  | none =>
    rw [centralProductFamily_none] at hfj
    exact Subgroup.mem_center_iff.mpr fun g => radicalPoints_central hred g hfj
  | some C =>
    rw [centralProductFamily_some] at hfj
    exact inf_complementPoints_le_centre I hred hT C
      ⟨hfj, mem_complementPoints_of_tupleProd_eq_one I hred hT hf h1 C⟩

lemma finite_tupleProd_eq_one :
    {f : Fin (factorCount I hred hT) → WithConv (A →ₐ[k] k) |
      (∀ j, f j ∈ centralProductFamily I hred hT j) ∧ tupleProd f = 1}.Finite := by
  classical
  let r : (Fin (factorCount I hred hT) → WithConv (A →ₐ[k] k)) →
      (GroupRootComponent I hred hT → WithConv (A →ₐ[k] k)) :=
    fun f C => f (factorEquiv I hred hT (some C))
  refine Set.Finite.of_injOn (f := r)
    (t := Set.pi Set.univ fun C => ((simpleFactorPoints I hred hT C ⊓
      complementPoints I hred hT C : Subgroup _) : Set (WithConv (A →ₐ[k] k)))) ?_ ?_
    (Set.Finite.pi fun C => finite_simpleFactor_inf_complement I hred hT C)
  · rintro f ⟨hf, h1⟩ C -
    refine ⟨?_, mem_complementPoints_of_tupleProd_eq_one I hred hT hf h1 C⟩
    have := hf (factorEquiv I hred hT (some C))
    rwa [centralProductFamily_some] at this
  · rintro f ⟨hf, h1⟩ f' ⟨hf', h1'⟩ hr
    have hsome : ∀ j, j ≠ factorEquiv I hred hT none → f j = f' j := by
      intro j hj
      rw [← (factorEquiv I hred hT).apply_symm_apply j] at hj ⊢
      generalize (factorEquiv I hred hT).symm j = o at hj ⊢
      cases o with
      | none => exact absurd rfl hj
      | some C => exact congrFun hr C
    funext j
    by_cases hj : j = factorEquiv I hred hT none
    · rw [eq_inv_prod_erase_of_tupleProd_eq_one I hred hT hf h1 j,
        eq_inv_prod_erase_of_tupleProd_eq_one I hred hT hf' h1' j]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
      exact hsome i (hj ▸ ((List.Nodup.mem_erase_iff (Finset.nodup_toList _)).mp hi).1)
    · exact hsome j hj

/-- The multiplication map `φ : Z° × ∏_C H_C → H` is a central isogeny. -/
theorem isCentralIsogeny_centralProductMul :
    IsCentralIsogenyOnPoints (centralProductMul I hred hT) :=
  isCentralIsogeny_productMul _ _ _ (mem_iSup_centralProductFamily I hred hT)
    (finite_tupleProd_eq_one I hred hT)
    (fun _ hf h1 j => mem_centre_of_tupleProd_eq_one I hred hT hf h1 j)

end CentralProduct

end GroupScheme

end AlgebraicGeometry
