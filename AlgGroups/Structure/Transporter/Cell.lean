/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Transporter.Basic
import AlgGroups.Structure.Transporter.Graded
import AlgGroups.Structure.RootSubgroups.Polynomial
import AlgGroups.Structure.RootSubgroups.Basic

/-!
# The `J`-fixed locus of the opposite cell (chart form)

Let `G = Spec A` (a commutative Hopf algebra over a field `k`), `λ = c` a cocharacter,
`Q = U_G(λ)` (ideal `I_Q = dynamicUnipotentIdeal k A c`), `L = L_λ` (ideal
`I_L = dynamicLeviIdeal k A c`), and `J ≤ L_λ(k)`.

This file concerns the fixed-point scheme `(G/P)^J` of a flag variety. At the base point `x`
of `G/P_{-λ}`, the orbit map `u ↦ u x` identifies `Q = U_G(λ)` with the opposite cell
`Q P_{-λ}/P_{-λ}`, `J`-equivariantly for conjugation. This file formalises the remark **restricted
to that chart**: the `J`-fixed locus of the cell is the scheme `Q^J`, and

* it is smooth (indeed an affine space) iff `dim Q^J = dim Lie(Q)^J`;
* in that case `k[Q^J]` is a polynomial ring on homogeneous generators.

The global statement on the scheme `G/P` is in `CompleteReducibility.FlagVariety`.

## Main definitions

* `levelTransporterIdeal c J = I_Q ⊔ span {τ_j f | j ∈ J, f ∈ I_L}`: the ideal of
  `{u ∈ Q : u⁻¹ j u j⁻¹ ∈ L_λ ∀ j ∈ J}`. For `j ∈ L_λ` this is the condition `u⁻¹ J u ⊆ L_λ`, i.e.
  that `u · x` is fixed by `J` (the stabiliser of `x` meets `Q` in `L_λ`-conjugates).

## Main results

* `killsIdeal_centraliserPtsIdeal_iff`: a `T`-point `u` kills `centraliserPtsIdeal J` iff
  `j_T u j_T⁻¹ = u` for every `j ∈ J`; `isHopfIdeal_centraliserPtsIdeal`.
* `eq_one_of_mem_leviSubgroup_inf_uniSubgroup` (`L_λ(T) ∩ U_λ(T) = 1`) and
  `conj_mem_uniSubgroup_of_mem_leviSubgroup` (`L_λ(T)` normalises `U_λ(T)`), over any `T`.
* `killsIdeal_levelTransporterIdeal_iff`, `levelTransporterIdeal_eq` (**fixed locus of the cell**):
  `levelTransporterIdeal c J = I_Q ⊔ centraliserPtsIdeal J`, i.e. `{u ∈ Q : u⁻¹Ju ≤ L} = Q^J`
  scheme-theoretically.
* `dynStable_centraliserPtsIdeal`: for `J ≤ L_λ(k)` the ideal of `C_G(J)` is `λ`-homogeneous.
* `finrank_pointDerivationKill_cellFixedIdeal`: `dim Lie(Q^J) = dim (Lie G)^J ∩ Lie Q`.
* `exists_aeval_bijective_cellFixed` (**`Q^J` is an affine space**): if
  `dim Q^J = dim (Lie G)^J ∩ Lie Q`, then `k[Q^J] ≅ k[X₁, …, X_d]` via homogeneous generators.
* `algDim_cellFixed_eq_iff_isReduced`: over `k = k̄`,
  `dim Q^J = dim (Lie G)^J ∩ Lie Q` iff `Q^J` is reduced (and then it is smooth).
-/

open CategoryTheory AlgebraicGeometry WithConv MvPolynomial

universe u

namespace AlgebraicGeometry

namespace GroupScheme

open CommutingCocharacters

/-! ### Points of the centraliser and of `L_λ`, `U_λ` over an arbitrary `T` -/

section Points

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- **Points of `C_G(J)`**: a `T`-point `u` kills `centraliserPtsIdeal J` iff it commutes with
every `j_T`, `j ∈ J`. -/
lemma killsIdeal_centraliserPtsIdeal_iff (J : Subgroup (WithConv (A →ₐ[k] k)))
    {T : Type u} [CommRing T] [Algebra k T] (u : WithConv (A →ₐ[k] T)) :
    KillsIdeal k A (centraliserPtsIdeal J) u ↔ ∀ g ∈ J, ptT T g * u * (ptT T g)⁻¹ = u := by
  rw [centraliserPtsIdeal, killsIdeal_span_iff]
  constructor
  · intro h g hg
    apply WithConv.ofConv_injective
    rw [← comp_conjAlgEquiv_of_algebra]
    ext a
    have := h _ ⟨g, hg, a, rfl⟩
    rw [map_sub, sub_eq_zero] at this
    exact this
  · rintro h _ ⟨g, hg, a, rfl⟩
    rw [map_sub, sub_eq_zero]
    have := AlgHom.congr_fun (comp_conjAlgEquiv_of_algebra u g) a
    rw [h g hg] at this
    exact this

/-- The `T`-points of `C_G(J)`, as a subgroup of `G(T)`. -/
noncomputable def centraliserPtsSubgroup (J : Subgroup (WithConv (A →ₐ[k] k)))
    (T : Type u) [CommRing T] [Algebra k T] : Subgroup (WithConv (A →ₐ[k] T)) :=
  Subgroup.centralizer ((J.map (convPost k A (Algebra.ofId k T)) : Set _))

lemma mem_centraliserPtsSubgroup_iff (J : Subgroup (WithConv (A →ₐ[k] k)))
    {T : Type u} [CommRing T] [Algebra k T] (u : WithConv (A →ₐ[k] T)) :
    u ∈ centraliserPtsSubgroup J T ↔ KillsIdeal k A (centraliserPtsIdeal J) u := by
  rw [killsIdeal_centraliserPtsIdeal_iff, centraliserPtsSubgroup, Subgroup.mem_centralizer_iff]
  constructor
  · intro h g hg
    rw [mul_inv_eq_iff_eq_mul]
    exact h _ ⟨g, hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    exact (mul_inv_eq_iff_eq_mul.1 (h g hg))

instance isHopfIdeal_centraliserPtsIdeal (J : Subgroup (WithConv (A →ₐ[k] k))) :
    (centraliserPtsIdeal J).IsHopfIdeal k :=
  isHopfIdeal_of_forall_subgroup k A _ fun T _ _ =>
    ⟨centraliserPtsSubgroup J T, mem_centraliserPtsSubgroup_iff J⟩

variable (c : Cocharacter k (Spec[k] A))

/-- The scheme `Q^J = U_G(λ) ∩ C_G(J)` is a closed subgroup scheme. -/
instance isHopfIdeal_cellFixed (J : Subgroup (WithConv (A →ₐ[k] k))) :
    (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J).IsHopfIdeal k :=
  isHopfIdeal_of_forall_subgroup k A _ fun T _ _ =>
    ⟨uniSubgroup k T c ⊓ centraliserPtsSubgroup J T, fun u => by
      rw [CommutingCocharacters.killsIdeal_sup_iff, killsIdeal_unipotent_iff, ← mem_centraliserPtsSubgroup_iff]
      rfl⟩

variable {c}

/-- `L_λ(T) ∩ U_λ(T) = 1` for every `k`-algebra `T`. -/
lemma eq_one_of_mem_leviSubgroup_inf_uniSubgroup {T : Type u} [CommRing T] [Algebra k T]
    {g : WithConv (A →ₐ[k] T)} (hl : g ∈ leviSubgroup k T c) (hu : g ∈ uniSubgroup k T c) :
    g = 1 := by
  have hl' := (mem_leviSubgroup_iff k T c g).1 hl
  obtain ⟨-, hu0⟩ := (mem_uniSubgroup_iff k T c g).1 hu
  apply WithConv.ofConv_injective
  ext a
  change g.ofConv a = algebraMap k T (Coalgebra.counit (R := k) a)
  conv_lhs => rw [← sum_dynSupport_dynCoeff c a]
  rw [map_sum, Finset.sum_eq_single 0 (fun n _ hn => hl' a n hn)
    (fun h => by rw [dynCoeff_eq_zero_of_notMem h, map_zero])]
  exact hu0 a

/-- `L_λ(T)` normalises `U_λ(T)` for every `k`-algebra `T`. -/
lemma conj_mem_uniSubgroup_of_mem_leviSubgroup {T : Type u} [CommRing T] [Algebra k T]
    {l u : WithConv (A →ₐ[k] T)} (hl : l ∈ leviSubgroup k T c) (hu : u ∈ uniSubgroup k T c) :
    l * u * l⁻¹ ∈ uniSubgroup k T c := by
  obtain ⟨ψ, hψ_zero, hψ_poly⟩ := hu
  let Ck : T →ₐ[k] Polynomial T := Polynomial.CAlgHom (R := k) (A := T)
  let ψ' : WithConv (A →ₐ[k] Polynomial T) :=
    convPost k A Ck l * ψ * (convPost k A Ck l)⁻¹
  refine ⟨ψ', ?_, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker] at hψ_zero ⊢
    dsimp only [ψ']
    rw [map_mul, map_mul, map_inv, hψ_zero, mul_one, mul_inv_cancel]
  · dsimp only [ψ']
    have hC_poly : convPost k A (polyT k T) (convPost k A Ck l) =
        convPost k A (laurentConst k T) l := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
      change polyToLaurent T (Polynomial.C (l.ofConv a)) = algebraMap T (GmHopf T) (l.ofConv a)
      exact Polynomial.aeval_C _ _
    rw [map_mul, map_mul, map_inv, hC_poly, hψ_poly, map_mul, map_mul, map_inv]
    change _ = orbitHom k T c l * _ * (orbitHom k T c l)⁻¹
    rw [show orbitHom k T c l = convPost k A (laurentConst k T) l from hl]

end Points

/-! ### Two ideals with the same points are equal -/

section IdealPoints

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Two ideals of `A` killed by the same `T`-points, for every `T`, are equal (take `T = A ⧸ I`). -/
lemma ideal_eq_of_forall_killsIdeal_iff {I I' : Ideal A}
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T] (u : WithConv (A →ₐ[k] T)),
      KillsIdeal k A I u ↔ KillsIdeal k A I' u) : I = I' := by
  have key : ∀ I I' : Ideal A, (∀ (T : Type u) [CommRing T] [Algebra k T]
      (u : WithConv (A →ₐ[k] T)), KillsIdeal k A I u → KillsIdeal k A I' u) → I' ≤ I := by
    intro I I' h x hx
    have hπ : KillsIdeal k A I (toConv (Ideal.Quotient.mkₐ k I)) := fun y hy =>
      Ideal.Quotient.eq_zero_iff_mem.mpr hy
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h _ _ hπ x hx)
  exact le_antisymm (key I' I fun T _ _ u => (h T u).2) (key I I' fun T _ _ u => (h T u).1)

end IdealPoints

/-! ### The fixed locus of the cell -/

section LevelTransporter

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k (Spec[k] A))

/-- The ideal of `{u ∈ Q : u⁻¹ j u j⁻¹ ∈ L_λ for all j ∈ J}`, the `J`-fixed locus of the opposite
cell `Q ≅ Q P_{-λ}/P_{-λ}` (for `j ∈ L_λ`, `u⁻¹ j u j⁻¹ ∈ L_λ` iff `u⁻¹ j u ∈ L_λ`). -/
noncomputable def levelTransporterIdeal (J : Subgroup (WithConv (A →ₐ[k] k))) : Ideal A :=
  transporterIdeal (dynamicUnipotentIdeal k A c) (dynamicLeviIdeal k A c)
    (J : Set (WithConv (A →ₐ[k] k)))

variable {c}

/-- **Points of the fixed locus of the cell**: for `J ≤ L_λ(k)` and a `T`-point `u`, `u ∈ Q(T)` with
`u⁻¹ j u j⁻¹ ∈ L_λ(T)` for all `j ∈ J` iff `u ∈ Q(T)` centralises `J`. -/
theorem killsIdeal_levelTransporterIdeal_iff {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) {T : Type u} [CommRing T] [Algebra k T]
    (u : WithConv (A →ₐ[k] T)) :
    KillsIdeal k A (levelTransporterIdeal c J) u ↔
      KillsIdeal k A (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J) u := by
  rw [levelTransporterIdeal, killsIdeal_transporterIdeal_iff, CommutingCocharacters.killsIdeal_sup_iff,
    killsIdeal_centraliserPtsIdeal_iff, killsIdeal_unipotent_iff]
  refine and_congr_right fun hu => ⟨fun h g hg => ?_, fun h g hg => ?_⟩
  · have hl := (killsIdeal_levi_iff T _).1 (h g hg)
    have hjl := ptT_mem_leviSubgroup T (hJ hg)
    have hq : u⁻¹ * ptT T g * u * (ptT T g)⁻¹ ∈ uniSubgroup k T c := by
      rw [show u⁻¹ * ptT T g * u * (ptT T g)⁻¹ = u⁻¹ * (ptT T g * u * (ptT T g)⁻¹) by group]
      exact mul_mem (inv_mem hu) (conj_mem_uniSubgroup_of_mem_leviSubgroup hjl hu)
    have h1 := eq_one_of_mem_leviSubgroup_inf_uniSubgroup hl hq
    rw [show u⁻¹ * ptT T g * u * (ptT T g)⁻¹ = u⁻¹ * (ptT T g * u * (ptT T g)⁻¹) by group]
      at h1
    exact (inv_mul_eq_one.1 h1).symm
  · rw [killsIdeal_levi_iff,
      show u⁻¹ * ptT T g * u * (ptT T g)⁻¹ = u⁻¹ * (ptT T g * u * (ptT T g)⁻¹) by group,
      h g hg, inv_mul_cancel]
    exact one_mem _

/-- **The fixed locus of the cell is `Q^J`** (scheme-theoretically): for `J ≤ L_λ(k)`,
`levelTransporterIdeal c J = I_Q ⊔ centraliserPtsIdeal J`. -/
theorem levelTransporterIdeal_eq {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) :
    levelTransporterIdeal c J = dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J :=
  ideal_eq_of_forall_killsIdeal_iff fun _ _ _ u => killsIdeal_levelTransporterIdeal_iff hJ u

end LevelTransporter

/-! ### Homogeneity of the centraliser -/

section Homogeneity

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c : Cocharacter k (Spec[k] A)}

/-- **Homogeneity of `C_G(J)`**: for `J ≤ L_λ(k)`, `centraliserPtsIdeal J` is `γₙ`-stable. -/
theorem dynStable_centraliserPtsIdeal {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) : DynStable c (centraliserPtsIdeal J) := by
  refine dynStable_span _ ?_
  rintro _ ⟨g, hg, a, rfl⟩ n
  have hsub : dynCoeff k c n (conjAlgEquiv g a - a) =
      dynCoeff k c n (conjAlgEquiv g a) - dynCoeff k c n a :=
    map_sub (dynCoeffLin c n) _ _
  rw [hsub, dynCoeff_conjAlgEquiv (hJ hg)]
  exact Ideal.subset_span ⟨g, hg, _, rfl⟩

end Homogeneity

/-! ### `Q^J` inside `k[Q]` -/

section CellFixed

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k (Spec[k] A)) (J : Subgroup (WithConv (A →ₐ[k] k)))

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- The ideal of `Q^J` inside `k[Q] = A ⧸ I_Q`: the image of `centraliserPtsIdeal J`. -/
noncomputable abbrev cellFixedIdeal : Ideal (A ⧸ I_Q) :=
  (centraliserPtsIdeal J).map (Ideal.Quotient.mkₐ k I_Q : A →+* A ⧸ I_Q)

variable {c J} in
lemma exists_of_mem_cellFixedIdeal {x : A ⧸ I_Q} (hx : x ∈ cellFixedIdeal c J) :
    ∃ a ∈ centraliserPtsIdeal J, Ideal.Quotient.mk I_Q a = x :=
  (Ideal.mem_map_iff_of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)).1 hx

/-- For `J ≤ L_λ(k)`, the ideal of `Q^J` in `k[Q]` is homogeneous for the grading of `k[Q]`. -/
theorem isHomogeneous_cellFixedIdeal (hJ : J ≤ leviSubgroup k k c) :
    (cellFixedIdeal c J).IsHomogeneous (uniGradeSubmodule c) := by
  intro i r hr
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_cellFixedIdeal hr
  rw [decompose_uniGrade, uniGrade_mk]
  exact Ideal.mem_map_of_mem (Ideal.Quotient.mkₐ k I_Q : A →+* A ⧸ I_Q)
    (dynStable_centraliserPtsIdeal hJ (i : ℤ) a ha)

lemma cellFixedIdeal_le_augIdeal : cellFixedIdeal c J ≤ augIdeal k (A ⧸ I_Q) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_cellFixedIdeal hx
  rw [mem_augIdeal, Bialgebra.Quotient.counit_mk]
  exact counit_eq_zero_of_mem_centraliserPtsIdeal J ha

/-- **`Lie (Q^J) = (Lie G)^J ∩ Lie Q`** (dimensions): point derivations of `k[Q]` killing the ideal
of `Q^J` correspond to `D ∈ Lie G` fixed by `J` and tangent to `Q`. -/
theorem finrank_pointDerivationKill_cellFixedIdeal :
    Module.finrank k (pointDerivationKill (k := k) (cellFixedIdeal c J)) =
      Module.finrank k ↥(lieFixed J ⊓ pointDerivationKill (k := k) I_Q) := by
  set e := pointDerivationQuotEquiv (k := k) I_Q
  let f : PointDerivation k (A ⧸ I_Q) →ₗ[k] PointDerivation k A :=
    (pointDerivationKill (k := k) I_Q).subtype ∘ₗ e.toLinearMap
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfa : ∀ D a, f D a = D (Ideal.Quotient.mk I_Q a) := fun _ _ => rfl
  have hmap : (pointDerivationKill (k := k) (cellFixedIdeal c J)).map f =
      lieFixed J ⊓ pointDerivationKill (k := k) I_Q := by
    rw [← pointDerivationKill_centraliserPtsIdeal, inf_comm, ← pointDerivationKill_sup]
    ext D
    constructor
    · rintro ⟨D₀, hD₀, rfl⟩ x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add, hfa, hfa, Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero, zero_add]
      exact hD₀ _ (Ideal.mem_map_of_mem _ hz)
    · intro hD
      have hDQ : D ∈ pointDerivationKill (k := k) I_Q := fun x hx => hD x (Ideal.mem_sup_left hx)
      have hfe : f (e.symm ⟨D, hDQ⟩) = D := congrArg Subtype.val (e.apply_symm_apply _)
      refine ⟨e.symm ⟨D, hDQ⟩, fun x hx => ?_, hfe⟩
      obtain ⟨a, ha, rfl⟩ := exists_of_mem_cellFixedIdeal hx
      rw [← hfa, hfe]
      exact hD a (Ideal.mem_sup_right ha)
  rw [← hmap, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf _)]

/-- **Homogeneous generators of `k[Q^J]`**: for `J ≤ L_λ(k)` there are `d = dim Lie(Q^J)`
homogeneous elements of positive degree in `k[Q]` whose images generate `k[Q] ⧸ I(Q^J)`. -/
theorem exists_surjective_cellFixed [Algebra.FiniteType k A] (hJ : J ≤ leviSubgroup k k c) :
    ∃ (y : Fin (Module.finrank k (pointDerivationKill (k := k) (cellFixedIdeal c J))) → A ⧸ I_Q)
      (deg : Fin (Module.finrank k (pointDerivationKill (k := k) (cellFixedIdeal c J))) → ℕ),
      (∀ i, 0 < deg i ∧ y i ∈ uniGradeSubmodule c (deg i)) ∧
      Function.Surjective ((Ideal.Quotient.mkₐ k (cellFixedIdeal c J)).comp
        (MvPolynomial.aeval (R := k) y)) := by
  classical
  have : Algebra.FiniteType k (A ⧸ I_Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Q)
      (Ideal.Quotient.mkₐ_surjective k _)
  set V := pointDerivationKill (k := k) (cellFixedIdeal c J)
  let ev : A ⧸ I_Q → Module.Dual k V := fun b =>
    { toFun := fun D => (D : PointDerivation k (A ⧸ I_Q)) b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : ∀ b (D : V), ev b D = (D : PointDerivation k (A ⧸ I_Q)) b := fun _ _ => rfl
  let S : Set (Module.Dual k V) :=
    {φ | ∃ n, 0 < n ∧ ∃ b ∈ uniGradeSubmodule c n, φ = ev b}
  have hS : Submodule.span k S = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ :=
      (Submodule.span k S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    set D := (Module.evalEquiv k V).symm f
    have hDf : ∀ φ : Module.Dual k V, φ D = f φ := fun φ =>
      congrArg (fun g => g φ) ((Module.evalEquiv k V).apply_symm_apply f)
    apply hf0
    have hD0 : D = 0 := by
      apply Subtype.ext
      apply PointDerivation.ext
      intro b
      change (D : PointDerivation k (A ⧸ I_Q)) b = 0
      rw [← DirectSum.sum_support_decompose (uniGradeSubmodule c) b, map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨r, hr⟩ := (mem_uniGradeSubmodule_zero_iff c).1
          (SetLike.coe_mem (DirectSum.decompose (uniGradeSubmodule c) b 0))
        rw [← hr]
        exact PointDerivation.apply_algebraMap _ r
      · set bn : A ⧸ I_Q := (DirectSum.decompose (uniGradeSubmodule c) b n : A ⧸ I_Q)
        have hmemS : ev bn ∈ S := ⟨n, hn, bn, SetLike.coe_mem _, rfl⟩
        have := hf (Submodule.subset_span hmemS)
        rw [LinearMap.mem_ker, ← hDf] at this
        exact this
    ext φ
    rw [← hDf, hD0, map_zero]
    rfl
  obtain ⟨t, htS, hspan, hli⟩ := exists_linearIndependent k S
  let bas : Module.Basis t k (Module.Dual k V) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, hS])
  have : Finite t := Module.Finite.finite_basis bas
  have hcard : Nat.card t = Module.finrank k V := by
    rw [← Module.finrank_eq_nat_card_basis bas]
    simp
  let eq : Fin (Module.finrank k V) ≃ t := (finCongr hcard.symm).trans (Finite.equivFin t).symm
  have hmem : ∀ φ : t, ∃ n, 0 < n ∧ ∃ b ∈ uniGradeSubmodule c n, (φ : Module.Dual k V) = ev b :=
    fun φ => htS φ.2
  choose deg hdeg y hy hφ using hmem
  refine ⟨fun i => y (eq i), fun i => deg (eq i), fun i => ⟨hdeg _, hy _⟩, ?_⟩
  refine surjective_mk_comp_aeval_of_pointDerivation (uniGradeSubmodule c)
    (fun b hb => (mem_uniGradeSubmodule_zero_iff c).1 hb)
    (fun b hb => decompose_zero_of_mem_augIdeal c hb)
    (fun n hn b hb => mem_augIdeal_of_mem_uniGradeSubmodule c hn hb) _
    (isHomogeneous_cellFixedIdeal c J hJ) (cellFixedIdeal_le_augIdeal c J) _
    (fun i => deg (eq i)) (fun i => hy _)
    (fun i => mem_augIdeal_of_mem_uniGradeSubmodule c (hdeg _) (hy _)) ?_
  intro D hDJ hDy
  set DividedPowerRelations : V := ⟨D, hDJ⟩
  have hle : Submodule.span k (Set.range bas) ≤ LinearMap.ker (Module.Dual.eval k V DividedPowerRelations) := by
    rw [Submodule.span_le]
    rintro _ ⟨φ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, Module.Basis.mk_apply, hφ φ,
      hev]
    obtain ⟨i, rfl⟩ := eq.surjective φ
    exact hDy i
  have hall : ∀ φ : Module.Dual k V, φ DividedPowerRelations = 0 := fun φ =>
    hle (bas.span_eq ▸ Submodule.mem_top : φ ∈ Submodule.span k (Set.range bas))
  exact congrArg Subtype.val ((Module.forall_dual_apply_eq_zero_iff k DividedPowerRelations).1 hall)

/-- `Q^J` is nonempty (it contains `1`), so `k[Q^J] ≠ 0`. -/
lemma cellFixed_ne_top : I_Q ⊔ centraliserPtsIdeal J ≠ ⊤ := by
  intro h
  have h1 : KillsIdeal k A (I_Q ⊔ centraliserPtsIdeal J) (1 : WithConv (A →ₐ[k] k)) :=
    (CommutingCocharacters.killsIdeal_sup_iff _ _ _).2 ⟨(killsIdeal_unipotent_iff k _).2 (one_mem _),
      (killsIdeal_centraliserPtsIdeal_iff J _).2 fun g _ => by rw [mul_one, mul_inv_cancel]⟩
  have := h1 1 (h ▸ Submodule.mem_top)
  rw [map_one] at this
  exact one_ne_zero this

/-- **`Q^J` is an affine space**: for `J ≤ L_λ(k)`, if
`dim Q^J = dim (Lie G)^J ∩ Lie Q`, then `k[Q^J] = A ⧸ (I_Q ⊔ I_{C(J)})` is a polynomial ring
`k[X₁, …, X_d]`, `d = dim (Lie G)^J ∩ Lie Q`, on the images of homogeneous elements `yᵢ` of
positive degree of `k[Q]`. -/
theorem exists_aeval_bijective_cellFixed [Algebra.FiniteType k A] (hJ : J ≤ leviSubgroup k k c)
    (hdim : algDim (A ⧸ (I_Q ⊔ centraliserPtsIdeal J)) =
      Module.finrank k ↥(lieFixed J ⊓ pointDerivationKill (k := k) I_Q)) :
    ∃ (d : ℕ) (y : Fin d → A ⧸ I_Q) (deg : Fin d → ℕ),
      d = Module.finrank k ↥(lieFixed J ⊓ pointDerivationKill (k := k) I_Q) ∧
      (∀ i, 0 < deg i ∧ y i ∈ uniGradeSubmodule c (deg i)) ∧
      Function.Bijective (MvPolynomial.aeval (R := k) fun i =>
        DoubleQuot.quotQuotEquivQuotSupₐ k I_Q (centraliserPtsIdeal J)
          (Ideal.Quotient.mk (cellFixedIdeal c J) (y i))) := by
  obtain ⟨y, deg, hy, hs⟩ := exists_surjective_cellFixed c J hJ
  have hd := finrank_pointDerivationKill_cellFixedIdeal c J
  set e := DoubleQuot.quotQuotEquivQuotSupₐ k I_Q (centraliserPtsIdeal J)
  refine ⟨_, y, deg, hd, hy, ?_⟩
  have hcomp : (MvPolynomial.aeval (R := k) fun i =>
      e (Ideal.Quotient.mk (cellFixedIdeal c J) (y i))) =
      (e.toAlgHom.comp (Ideal.Quotient.mkₐ k (cellFixedIdeal c J))).comp
        (MvPolynomial.aeval (R := k) y) := by
    rw [MvPolynomial.comp_aeval]
    rfl
  have : Nontrivial (A ⧸ (I_Q ⊔ centraliserPtsIdeal J)) :=
    Ideal.Quotient.nontrivial_iff.2 (cellFixed_ne_top c J)
  refine aeval_bijective_of_surjective_of_le_algDim _ ?_ (hd.trans hdim.symm).le
  rw [hcomp]
  exact e.surjective.comp hs

/-- **The fixed locus of the opposite cell.** Let `k = k̄`, `λ = c` a cocharacter of `G = Spec A`,
`Q = U_G(λ)`, and `J ≤ L_λ(k)`. The `J`-fixed locus of the opposite cell `Q ≅ Q P_{-λ}/P_{-λ}` at
the base point of `G/P_{-λ}` is the scheme `Q^J` (`levelTransporterIdeal_eq`), and
`dim Q^J = dim (Lie G)^J ∩ Lie Q` iff `Q^J` is reduced. In that case `Q^J` is an affine space
(`exists_aeval_bijective_cellFixed`), in particular smooth. -/
theorem algDim_cellFixed_eq_iff_isReduced [IsAlgClosed k] [Algebra.FiniteType k A]
    (hJ : J ≤ leviSubgroup k k c) :
    algDim (A ⧸ (I_Q ⊔ centraliserPtsIdeal J)) =
        Module.finrank k ↥(lieFixed J ⊓ pointDerivationKill (k := k) I_Q) ↔
      _root_.IsReduced (A ⧸ (I_Q ⊔ centraliserPtsIdeal J)) := by
  constructor
  · intro hdim
    obtain ⟨d, y, deg, -, -, hbij⟩ := exists_aeval_bijective_cellFixed c J hJ hdim
    let φ := AlgEquiv.ofBijective _ hbij
    exact isReduced_of_injective (φ.symm : (A ⧸ (I_Q ⊔ centraliserPtsIdeal J)) →+*
      MvPolynomial (Fin d) k) φ.symm.injective
  · intro hred
    have : Algebra.FiniteType k (A ⧸ (I_Q ⊔ centraliserPtsIdeal J)) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k (I_Q ⊔ centraliserPtsIdeal J))
        (Ideal.Quotient.mkₐ_surjective k _)
    rw [← algDim_eq_finrank_pointDerivation (k := k), (pointDerivationQuotEquiv (k := k) _).finrank_eq,
      pointDerivationKill_sup, pointDerivationKill_centraliserPtsIdeal, inf_comm]

end CellFixed

end GroupScheme

end AlgebraicGeometry
