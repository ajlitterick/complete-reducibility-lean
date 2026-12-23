import AlgGroups.Structure.ChevalleyQuotient
import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.TorusCent
import CompleteReducibility.CitedLinearlyReductive
import CompleteReducibility.SurjectiveCR
import CompleteReducibility.UnipotentConjugacy

/-!
# Complete reducibility in a Levi subgroup

Let `G = Spec A` be a reductive group over `k = k̄` and `L = L_c` the (R-)Levi subgroup given by a cocharacter `c`. A subgroup of `L(k)` is
`L`-completely reducible iff it is `G`-completely reducible (Bate–Martin–Röhrle, Invent. Math. 161 (2005), Corollary 3.22, credited there to
Serre). The proof here is direct; it uses neither geometric invariant theory nor buildings.

* `isGCompletelyReducible_levi_iff`: the equivalence, for `G` connected reductive and an abstract subgroup.
* `leviSubgroupCR`: the named proposition `LeviSubgroupCR k A` holds.
* `isGCompletelyReducible_levi_of_isGCompletelyReducible`: `G`-cr implies `L`-cr, for `G` reductive but possibly disconnected.
* `isGCompletelyReducible_of_levi`: `L`-cr implies `G`-cr.
* `exists_cocharConj_commute`: for cocharacters `c`, `λ` of `G` there is a conjugate `μ = h · λ` commuting with `c` such that
  `P_λ ∩ L_c ≤ P_μ` and such that `P_λ` is opposite to `P_{-μ}`, in a form stable under replacing `h` by other suitable elements of `h P_λ`.
* `exists_ne_zero_forall_mem_cell`: a nonzero regular function vanishing outside the open cell `U_{-λ} P_λ`.
* `exists_conj_le_leviSubgroup_of_quotient`: transfer of conjugating elements from a reductive closed subgroup `H` to `G`.

## Outline

`G`-cr ⟹ `L`-cr. If `X ≤ L ∩ P_μ` with `μ ∈ Y(L)`, then `X ≤ P_σ` for `σ = m c + μ` with `m` large, so `w⁻¹ X w ≤ L_σ = L_c ∩ L_μ` for some
`w ∈ U_σ ≤ P_c`. The `L_c`-component of `w` lies in `U_μ` and also conjugates `X` into `L_μ`.

`L`-cr ⟹ `G`-cr. Let `X ≤ L_c ∩ P_λ`. The closure of the `c`-orbit of the base point of `G/P_λ` contains a `c`-fixed point `h P_λ`; as `X`
centralises `c`, it fixes that point too. So `X ≤ P_μ` with `μ = h · λ`, and `μ` can be chosen to commute with `c`. As `X` is `L`-cr, `μ` can be
chosen so that also `X ≤ L_μ`. The points of `G/P_λ` opposite to `P_{-μ}` form a `c`-stable open set which contains `h P_λ`, hence it contains the
base point. So `P_λ` and `P_{-μ}` are opposite and both contain `X`, and `X` lies in a Levi subgroup of `P_λ`.

In place of the closure in `G/P_λ` we use Borel's fixed point theorem on a closed subset of the orbit of a line in a representation, and in
place of the open set a function which is semi-invariant under a Borel subgroup of `P_λ` and vanishes outside the cell `U_{-λ} P_λ`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### The open cell -/

section Cell

open CartesianMonoidalCategory
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **The open cell contains a basic open set**: there is a nonzero regular function `f` such that every `g ∈ G(k)` with `f(g) ≠ 0` lies in
`U_{-λ} P_λ`. -/
theorem exists_ne_zero_forall_mem_cell [_root_.IsReduced A] (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ f : A, f ≠ 0 ∧ ∀ g : WithConv (A →ₐ[k] k), g.ofConv f ≠ 0 →
      ∃ u ∈ uniSubgroup k k c.neg, ∃ p ∈ parSubgroup k k c, g = u * p := by
  set m := ((dynamicUnipotentScheme k A c.neg).incl ⊗ₘ
      (dynamicParabolicScheme k A c).incl) ≫ μ[(Spec ↧A).asOver (Spec ↧k)] with hm
  have hj : IsOpenImmersion m.left := isOpenImmersion_cellMul c
  let z : baseSpec k ⟶ (dynamicUnipotentScheme k A c.neg).carrier ⊗ (dynamicParabolicScheme k A c).carrier :=
    lift (1 : Points (dynamicUnipotentScheme k A c.neg).carrier (baseSpec k))
      (1 : Points (dynamicParabolicScheme k A c).carrier (baseSpec k))
  let o : PrimeSpectrum k := ⊥
  have hV : IsOpen (Set.range m.left) := m.left.isOpenEmbedding.isOpen_range
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfV⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (Set.mem_range_self (z.left o)) hV
  refine ⟨f, fun h0 => hxf (h0 ▸ zero_mem _), fun g hg => ?_⟩
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  have hrange : Set.range (e g).left ⊆ Set.range m.left := by
    rintro _ ⟨y, rfl⟩
    refine hfV ?_
    intro hy
    change g.ofConv f ∈ (y : PrimeSpectrum k).asIdeal at hy
    exact (y : PrimeSpectrum k).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy (Ne.isUnit hg))
  let l : (baseSpec k).left ⟶ _ := IsOpenImmersion.lift m.left (e g).left hrange
  have hl : l ≫ m.left = (e g).left := IsOpenImmersion.lift_fac _ _ _
  let L : baseSpec k ⟶ (dynamicUnipotentScheme k A c.neg).carrier ⊗ (dynamicParabolicScheme k A c).carrier :=
    Over.homMk l (by rw [← Over.w m, reassoc_of% hl, Over.w])
  have hL : L ≫ m = e g := Over.OverMorphism.ext hl
  have hL2 : L = lift (L ≫ fst _ _) (L ≫ snd _ _) := by ext <;> simp
  rw [hL2, hm, lift_cellMul] at hL
  obtain ⟨u, hu⟩ := e.surjective ((L ≫ fst _ _) ≫ (dynamicUnipotentScheme k A c.neg).incl)
  obtain ⟨p, hp⟩ := e.surjective ((L ≫ snd _ _) ≫ (dynamicParabolicScheme k A c).incl)
  refine ⟨u, ?_, p, ?_, ?_⟩
  · rw [← mem_dynamicUnipotent_mapMulEquiv_iff, hu, ← dynamicUnipotentScheme_pointsSubgroup]
    exact ⟨_, rfl⟩
  · rw [← mem_dynamicParabolic_mapMulEquiv_iff, hp, ← dynamicParabolicScheme_pointsSubgroup]
    exact ⟨_, rfl⟩
  · apply e.injective; rw [map_mul, hu, hp]; exact hL.symm

end Cell

/-! ### Density: the span of an orbit of a solvable group in `G/B` -/

section Span

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- Let `B` be a Borel subgroup, `S` a connected solvable subgroup, and let `w₁, w₂` span `B`-stable lines in two representations of `G`. There
is `g ∈ G(k)` with `g⁻¹ S g ≤ B` such that every linear form vanishing on `S · wᵢ` vanishes at `g · wᵢ`. (Borel's fixed point theorem for the
closed subset of `G/B` cut out by the linear forms vanishing on the orbit of `S`.) -/
theorem exists_conj_mem_borel_forall_linear (I_B : Ideal A) (hB : IsBorelIdeal k A I_B)
    (I_S : Ideal A) [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)] (hS : Group.IsSolvable (WithConv ((A ⧸ I_S) →ₐ[k] k)))
    {m₁ m₂ : ℕ} (τ₁ : Comodule k A (Fin m₁ → k)) (τ₂ : Comodule k A (Fin m₂ → k)) {w₁ : Fin m₁ → k} {w₂ : Fin m₂ → k}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (h₁ : ∀ g, KillsIdeal k A I_B g → g ∈ stabLineSubgroup τ₁ w₁)
    (h₂ : ∀ g, KillsIdeal k A I_B g → g ∈ stabLineSubgroup τ₂ w₂) :
    ∃ g : WithConv (A →ₐ[k] k), (∀ s, KillsIdeal k A I_S s → KillsIdeal k A I_B (g⁻¹ * s * g)) ∧
      (∀ φ : (Fin m₁ → k) →ₗ[k] k, (∀ s, KillsIdeal k A I_S s → φ (τ₁.toAutHom s w₁) = 0) → φ (τ₁.toAutHom g w₁) = 0) ∧
      (∀ φ : (Fin m₂ → k) →ₗ[k] k, (∀ s, KillsIdeal k A I_S s → φ (τ₂.toAutHom s w₂) = 0) → φ (τ₂.toAutHom g w₂) = 0) := by
  classical
  obtain ⟨hB_hopf, -⟩ := id hB
  have _ : Algebra.FiniteType k (A ⧸ I_S) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_S) Ideal.Quotient.mk_surjective
  obtain ⟨N, ρ₀, -, hρ₀⟩ := chevalley_semi_invariant (k := k) I_B
  set w₀ : Fin (N + 1) → k := Pi.single 0 1 with hw₀def
  have hw₀ : w₀ ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [hw₀def] using congrFun h 0)
  have hst₀ : ∀ g, KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ₀ w₀ := fun g => by
    refine (hρ₀ g).trans ⟨?_, fun ⟨c, _, h⟩ => ⟨c, h⟩⟩
    rintro ⟨c, h⟩
    refine ⟨c, fun h0 => hw₀ ((ρ₀.toAutHom g).injective ?_), h⟩
    rw [h, h0, zero_smul, map_zero]
  have hw12 : tensorVecFin w₁ w₂ ≠ 0 := tensorVecFin_ne_zero hw₁ hw₂
  have hw : tensorVecFin w₀ (tensorVecFin w₁ w₂) ≠ 0 := tensorVecFin_ne_zero hw₀ hw12
  obtain ⟨mF, _, ρF, v₀, hv₀, hstabX, hO⟩ := exists_closed_orbit_tensor_with_borel I_B hB
    (tensorComoduleFin ρ₀ (tensorComoduleFin τ₁ τ₂)) (tensorVecFin w₀ (tensorVecFin w₁ w₂)) hw (fun g => by
      rw [stabLineSubgroup_tensorVecFin _ _ hw₀ hw12, stabLineSubgroup_tensorVecFin _ _ hw₁ hw₂, Subgroup.mem_inf, Subgroup.mem_inf]
      exact ⟨fun h => ⟨(hst₀ g).mp h, h₁ g h, h₂ g h⟩, fun h => (hst₀ g).mpr h.1⟩)
  set ρX := tensorComoduleFin ρF (tensorComoduleFin ρ₀ (tensorComoduleFin τ₁ τ₂)) with hρX
  set u := tensorVecFin v₀ (tensorVecFin w₀ (tensorVecFin w₁ w₂)) with hu
  let Φ : Set ((Fin (mF * ((N + 1) * (m₁ * m₂))) → k) →ₗ[k] k) := {φ | ∀ s, KillsIdeal k A I_S s → φ (ρX.toAutHom s u) = 0}
  let 𝒢 : Set (WithConv (A →ₐ[k] k)) := {g | ∀ φ ∈ Φ, φ (ρX.toAutHom g u) = 0}
  have hX : ∀ (a b : WithConv (A →ₐ[k] k)) (v), ρX.toAutHom (a * b) v = ρX.toAutHom a (ρX.toAutHom b v) := fun a b v => by
    rw [map_mul]; rfl
  have hSmul : ∀ {s t : WithConv (A →ₐ[k] k)}, KillsIdeal k A I_S s → KillsIdeal k A I_S t → KillsIdeal k A I_S (s * t) := by
    intro s t hs ht
    exact (mem_killSubgroup_iff _ _).mp (mul_mem ((mem_killSubgroup_iff I_S s).mpr hs) ((mem_killSubgroup_iff I_S t).mpr ht))
  have hZ := isProjectiveClosed_of_linCut ρX u (𝒢 := 𝒢) ⟨Φ, fun g => Iff.rfl⟩
    (fun φ hφ => hφ 1 (killsIdeal_one (k := k) I_S)) hO
  let σ : Comodule k (A ⧸ I_S) (Fin (mF * ((N + 1) * (m₁ * m₂))) → k) := comoduleMap ρX (Bialgebra.Quotient.mkBialgHom I_S)
  have hσ : ∀ (y : WithConv ((A ⧸ I_S) →ₐ[k] k)) v, σ.toAutHom y v =
      ρX.toAutHom (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_S) y) v := fun y v => comoduleMap_toAutHom ρX _ y v
  obtain ⟨x, ⟨c, g, hc, hg, rfl⟩, hfix⟩ := borel_fixed_point hS σ hZ (by
    rintro y x ⟨c, g, hc, hg, rfl⟩
    refine ⟨c, kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_S) y * g, hc, fun φ hφ => ?_, ?_⟩
    · rw [hX]
      refine hg (φ ∘ₗ (ρX.toAutHom (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_S) y)).toLinearMap) fun s hs => ?_
      change φ (ρX.toAutHom _ (ρX.toAutHom s u)) = 0
      rw [← hX]
      exact hφ _ (hSmul (killsIdeal_kPointsPullHom_mk I_S y) hs)
    · rw [hσ, map_smul, hX])
  have hact : ∀ s, ρX.toAutHom s u = tensorVecFin (ρF.toAutHom s v₀)
      (tensorVecFin (ρ₀.toAutHom s w₀) (tensorVecFin (τ₁.toAutHom s w₁) (τ₂.toAutHom s w₂))) := fun s => by
    rw [hρX, hu, tensorComoduleFin_toAutHom, tensorComoduleFin_toAutHom, tensorComoduleFin_toAutHom]
  have hnz : ∀ {m : ℕ} (τ : Comodule k A (Fin m → k)) {w : Fin m → k}, w ≠ 0 → ∃ i, τ.toAutHom g w i ≠ 0 := by
    intro m τ w hw
    by_contra h
    push Not at h
    exact hw ((τ.toAutHom g).injective ((funext h).trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ := hnz ρF hv₀
  obtain ⟨j₀, hj₀⟩ := hnz ρ₀ hw₀
  obtain ⟨i₁, hi₁⟩ := hnz τ₁ hw₁
  obtain ⟨i₂, hi₂⟩ := hnz τ₂ hw₂
  refine ⟨g, fun s hs => ?_, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · obtain ⟨y, hy⟩ := exists_kPointsPullHom_mk_eq I_S hs
    obtain ⟨c', hc', h⟩ := hfix y
    rw [hσ, hy, map_smul] at h
    have h2 : ρX.toAutHom s (ρX.toAutHom g u) = c' • ρX.toAutHom g u :=
      smul_right_injective _ hc (by
        change c • ρX.toAutHom s (ρX.toAutHom g u) = c • c' • ρX.toAutHom g u
        rw [h, smul_comm])
    refine (hstabX _).mpr ⟨c', hc', ?_⟩
    change ρX.toAutHom (g⁻¹ * s * g) u = c' • u
    rw [mul_assoc, hX, hX, h2, map_smul, ← hX, inv_mul_cancel, map_one]; rfl
  · let L : (Fin (mF * ((N + 1) * (m₁ * m₂))) → k) →ₗ[k] (Fin m₁ → k) :=
      LinearMap.funLeft k k fun l => finProdFinEquiv (i₀, finProdFinEquiv (j₀, finProdFinEquiv (l, i₂)))
    have hL : ∀ s, L (ρX.toAutHom s u) = (ρF.toAutHom s v₀ i₀ * (ρ₀.toAutHom s w₀ j₀ * τ₂.toAutHom s w₂ i₂)) • τ₁.toAutHom s w₁ := by
      intro s; rw [hact]; ext l
      simp only [L, LinearMap.funLeft_apply, tensorVecFin, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h := hg (φ ∘ₗ L) fun s hs => by rw [LinearMap.comp_apply, hL, map_smul, hφ s hs, smul_zero]
    rw [LinearMap.comp_apply, hL, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hi₀ (mul_ne_zero hj₀ hi₂))
  · let L : (Fin (mF * ((N + 1) * (m₁ * m₂))) → k) →ₗ[k] (Fin m₂ → k) :=
      LinearMap.funLeft k k fun l => finProdFinEquiv (i₀, finProdFinEquiv (j₀, finProdFinEquiv (i₁, l)))
    have hL : ∀ s, L (ρX.toAutHom s u) = (ρF.toAutHom s v₀ i₀ * (ρ₀.toAutHom s w₀ j₀ * τ₁.toAutHom s w₁ i₁)) • τ₂.toAutHom s w₂ := by
      intro s; rw [hact]; ext l
      simp only [L, LinearMap.funLeft_apply, tensorVecFin, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h := hg (φ ∘ₗ L) fun s hs => by rw [LinearMap.comp_apply, hL, map_smul, hφ s hs, smul_zero]
    rw [LinearMap.comp_apply, hL, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hi₀ (mul_ne_zero hj₀ hi₁))

end Span

/-! ### Semi-invariant functions supported on a stable set -/

section SemiInvariant

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- Let `Ω ⊆ G(k)` be stable under right multiplication by a connected solvable subgroup `B`, and suppose that some nonzero regular function vanishes
outside `Ω`. Then there is a nonzero regular function `a` which vanishes outside `Ω` and is semi-invariant under right translation by `B`; it spans a
`B`-stable line of a finite-dimensional representation `τ` of `G`, on which evaluation at a point is a linear form. -/
theorem exists_semiInvariant_vanishing (I_B : Ideal A) [I_B.IsHopfIdeal k] [IsDomain (A ⧸ I_B)]
    (hB : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k))) (Ω : Set (WithConv (A →ₐ[k] k)))
    (hΩ : ∀ g, ∀ b, KillsIdeal k A I_B b → g * b ∈ Ω → g ∈ Ω) {f₀ : A} (hf₀ : f₀ ≠ 0) (hf₀Ω : ∀ g ∉ Ω, g.ofConv f₀ = 0) :
    ∃ (a : A) (m : ℕ) (τ : Comodule k A (Fin m → k)) (w : Fin m → k), a ≠ 0 ∧ (∀ g ∉ Ω, g.ofConv a = 0) ∧ w ≠ 0 ∧
      (∀ b, KillsIdeal k A I_B b → b ∈ stabLineSubgroup τ w) ∧
      (∀ b, KillsIdeal k A I_B b → ∃ χ : k, χ ≠ 0 ∧ ∀ g : WithConv (A →ₐ[k] k), (g * b).ofConv a = χ * g.ofConv a) ∧
      ∀ h : WithConv (A →ₐ[k] k), ∃ φ : (Fin m → k) →ₗ[k] k, ∀ g, φ (τ.toAutHom g w) = (h * g).ofConv a := by
  classical
  have _ : Algebra.FiniteType k (A ⧸ I_B) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  obtain ⟨W, hWfin, hfW⟩ := (regularComodule k A).exists_fg_subcomodule_mem f₀
  have : Module.Finite k W.toSubmodule := hWfin
  set ρ := W.toComodule with hρ
  let m := Module.finrank k W.toSubmodule
  let bV : Module.Basis (Fin m) k W.toSubmodule := Module.finBasis k W.toSubmodule
  let σ : Comodule k A (Fin m → k) :=
    comoduleOfMatrix (Matrix.of fun i j => ρ.matrixCoeff bV i j)
      (fun i j => by
        change Coalgebra.counit (R := k) (ρ.matrixCoeff bV i j) = _
        rw [ρ.counit_matrixCoeff bV i j, Matrix.one_apply])
      (fun i j => by
        change Coalgebra.comul (R := k) (ρ.matrixCoeff bV i j) = _
        exact ρ.comul_matrixCoeff bV i j)
  have hσ_act : ∀ (g : WithConv (A →ₐ[k] k)) (x : Fin m → k),
      bV.equivFun.symm (σ.toAutHom g x) = ρ.toAutHom g (bV.equivFun.symm x) := by
    intro g x
    apply bV.equivFun.injective
    rw [bV.equivFun.apply_symm_apply]
    ext i
    rw [comoduleOfMatrix_toAutHom_apply]
    have hx_sum : bV.equivFun.symm x = ∑ j : Fin m, x j • bV j := bV.equivFun_symm_apply x
    rw [hx_sum, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    have hcoeff : bV.equivFun (ρ.toAutHom g (bV j)) i = g.ofConv (ρ.matrixCoeff bV i j) := by
      change bV.repr (TensorProduct.rid k W.toSubmodule (g.ofConv.toLinearMap.lTensor W.toSubmodule (ρ.coact (bV j)))) i = _
      rw [ρ.coact_basis bV j, map_sum, map_sum, map_sum, _root_.sum_apply,
        Finset.sum_eq_single i]
      · simp [TensorProduct.rid_tmul]
      · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hcoeff, mul_comm]; rfl
  -- the linear form `x ↦ x(g)`, and the function attached to a vector
  let F : (Fin m → k) →ₗ[k] A := W.toSubmodule.subtype ∘ₗ bV.equivFun.symm.toLinearMap
  have hF : ∀ (h g : WithConv (A →ₐ[k] k)) x, h.ofConv (F (σ.toAutHom g x)) = (h * g).ofConv (F x) := by
    intro h g x
    change h.ofConv ((bV.equivFun.symm (σ.toAutHom g x) : W.toSubmodule) : A) = _
    rw [hσ_act, hρ, regularSubcomodule_toAutHom_apply, ← AlgHom.comp_apply, comp_rightTransAlgHom]
    rfl
  have hFinj : Function.Injective F := W.toSubmodule.injective_subtype.comp bV.equivFun.symm.injective
  let Z : Set (Fin m → k) := {x | x ≠ 0 ∧ ∀ g ∉ Ω, g.ofConv (F x) = 0}
  let P : WithConv (A →ₐ[k] k) → MvPolynomial (Fin m) k := fun g =>
    ∑ i, MvPolynomial.C (g.ofConv (F fun j => if i = j then 1 else 0)) * MvPolynomial.X i
  have hP : ∀ g x, MvPolynomial.eval x (P g) = g.ofConv (F x) := by
    intro g x
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (LinearMap.pi_apply_eq_sum_univ (g.ofConv.toLinearMap ∘ₗ F) x).symm
    rw [smul_eq_mul, mul_comm]; rfl
  have hZ : IsProjectiveClosed Z := by
    refine ⟨⟨bV.equivFun ⟨f₀, hfW⟩, fun h0 => hf₀ ?_, fun g hg => ?_⟩, fun _ hx => hx.1,
      fun c hc x hx => ⟨smul_ne_zero hc hx.1, fun g hg => by rw [map_smul, map_smul, hx.2 g hg, smul_zero]⟩,
      ⟨P '' Ωᶜ, fun v hv => ⟨?_, fun h => ⟨hv, fun g hg => by rw [← hP]; exact h _ ⟨g, hg, rfl⟩⟩⟩⟩⟩
    · exact congrArg Subtype.val (bV.equivFun.injective (h0.trans (map_zero _).symm))
    · change g.ofConv ((bV.equivFun.symm (bV.equivFun ⟨f₀, hfW⟩) : W.toSubmodule) : A) = 0
      rw [bV.equivFun.symm_apply_apply]
      exact hf₀Ω g hg
    · rintro hv' _ ⟨g, hg, rfl⟩
      rw [hP]; exact hv'.2 g hg
  let σB : Comodule k (A ⧸ I_B) (Fin m → k) := comoduleMap σ (Bialgebra.Quotient.mkBialgHom I_B)
  have hσB : ∀ (y : WithConv ((A ⧸ I_B) →ₐ[k] k)) v, σB.toAutHom y v =
      σ.toAutHom (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) y) v := fun y v => comoduleMap_toAutHom σ _ y v
  obtain ⟨w, hwZ, hw⟩ := borel_fixed_point hB σB hZ (by
    intro y x hx
    rw [hσB]
    refine ⟨fun h0 => hx.1 ((σ.toAutHom _).injective (h0.trans (map_zero _).symm)), fun g hg => ?_⟩
    rw [hF]
    exact hx.2 _ fun h => hg (hΩ g _ (killsIdeal_kPointsPullHom_mk I_B y) h))
  have hst : ∀ b, KillsIdeal k A I_B b → b ∈ stabLineSubgroup σ w := by
    intro b hb
    obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq I_B hb
    obtain ⟨c, hc, h⟩ := hw y
    exact ⟨c, hc, by rw [← hσB, h]⟩
  refine ⟨F w, m, σ, w, fun h0 => hwZ.1 (hFinj (h0.trans (map_zero _).symm)), hwZ.2, hwZ.1, hst, fun b hb => ?_,
    fun h => ⟨h.ofConv.toLinearMap ∘ₗ F, fun g => hF h g w⟩⟩
  obtain ⟨c, hc, h⟩ := hst b hb
  exact ⟨c, hc, fun g => by rw [← hF, h, map_smul, map_smul, smul_eq_mul]⟩

end SemiInvariant

/-! ### Conjugating a parabolic subgroup towards a cocharacter -/

section Core

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- `P_λ` contains a Borel subgroup which contains `U_λ`. -/
theorem exists_borel_between (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ I_B : Ideal A, IsBorelIdeal k A I_B ∧ dynamicParabolicIdeal k A c ≤ I_B ∧
      ∀ v ∈ uniSubgroup k k c, KillsIdeal k A I_B v := by
  obtain ⟨I_T, hT, hle⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le (k := k) c
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have hc := cocharFactorsThrough_of_dynamicLeviIdeal_le c hT hle
  obtain ⟨y₁, hy₁⟩ := exists_isRegularCochar I_T hT.isTorus
  obtain ⟨N, hN⟩ := exists_nat_forall_isRegularCochar_smul_add I_T hT.isTorus (cocharLatticeOf I_T c hc) y₁ hy₁
  obtain ⟨hreg, hsign⟩ := hN N le_rfl
  obtain ⟨ν, hν, hνy⟩ := exists_cocharLatticeOf_eq I_T hT.isTorus (N • cocharLatticeOf I_T c hc + y₁)
  have hPP : dynamicParabolicIdeal k A c ≤ dynamicParabolicIdeal k A ν := by
    rw [dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I_T hT.isTorus c ν hc hν]
    intro α hα h0
    by_contra hneg
    have h1 := (hsign α hα).2.1 (lt_of_not_ge hneg)
    rw [hνy] at h0
    exact absurd h0 (not_le.mpr h1)
  refine ⟨_, isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I_T hred hT ν hν (hνy ▸ hreg), hPP, fun v hv => ?_⟩
  exact BMR.killsIdeal_parabolic_of_killsIdeal_unipotent hred c ν (fun g hg a ha => hg a (hPP ha)) ((killsIdeal_unipotent_iff k v).mpr hv)

/-- **Moving `P_λ` towards a cocharacter `c`.** Let `G` be connected reductive and let `c`, `λ` be cocharacters. There is `h ∈ G(k)` such that
1. `h · λ` commutes with `c`;
2. every element of `P_λ` which commutes with `c` lies in `P_{h·λ}`;
3. if `h' ∈ h P_λ` and `h' · λ` commutes with `c` then `h'⁻¹` lies in the open cell `U_{-λ} P_λ`.
(The point `h P_λ` of `G/P_λ` is fixed by `c` and lies in the closure of the `c`-orbit of the base point.) -/
theorem exists_cocharConj_commute (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (c l : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ h : WithConv (A →ₐ[k] k),
      (∀ s, cocharEval (k := k) c s ∈ leviSubgroup k k (cocharConj h l)) ∧
      (∀ x ∈ parSubgroup k k l, x ∈ leviSubgroup k k c → x ∈ parSubgroup k k (cocharConj h l)) ∧
      ∀ h', h⁻¹ * h' ∈ parSubgroup k k l → (∀ s, cocharEval (k := k) c s ∈ leviSubgroup k k (cocharConj h' l)) →
        ∃ u ∈ uniSubgroup k k l.neg, ∃ p ∈ parSubgroup k k l, h'⁻¹ = u * p := by
  have hAred : _root_.IsReduced A := inferInstance
  obtain ⟨I_B, hB, hPB, hUB⟩ := exists_borel_between hred l
  obtain ⟨_, _, hBsolv, -⟩ := id hB
  set Ω : Set (WithConv (A →ₐ[k] k)) := {g | ∃ u ∈ uniSubgroup k k l.neg, ∃ p ∈ parSubgroup k k l, g = u * p} with hΩ
  have hBP : ∀ b, KillsIdeal k A I_B b → b ∈ parSubgroup k k l := fun b hb =>
    (killsIdeal_parabolic_iff k b).mp fun a ha => hb a (hPB ha)
  obtain ⟨f₀, hf₀, hf₀Ω⟩ := exists_ne_zero_forall_mem_cell (k := k) l
  obtain ⟨a, m₁, τ₁, w₁, ha0, haΩ, hw₁, hst₁, haχ, haφ⟩ := exists_semiInvariant_vanishing I_B hBsolv Ω
    (by
      rintro g b hb ⟨u, hu, p, hp, h⟩
      exact ⟨u, hu, p * b⁻¹, mul_mem hp (inv_mem (hBP b hb)), by rw [← mul_assoc, ← h, mul_inv_cancel_right]⟩)
    hf₀ (fun g hg => by by_contra h; exact hg (hf₀Ω g h))
  obtain ⟨N, τ₂, -, hτ₂⟩ := chevalley_semi_invariant (k := k) (dynamicParabolicIdeal k A l)
  set w₂ : Fin (N + 1) → k := Pi.single 0 1 with hw₂def
  have hw₂ : w₂ ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [hw₂def] using congrFun h 0)
  have hst₂ : ∀ b, KillsIdeal k A I_B b → b ∈ stabLineSubgroup τ₂ w₂ := fun b hb => by
    obtain ⟨χ, h⟩ := (hτ₂ b).mp fun a ha => hb a (hPB ha)
    refine ⟨χ, fun h0 => hw₂ ((τ₂.toAutHom b).injective ?_), h⟩
    rw [h, h0, zero_smul, map_zero]
  have hStor := isTorusIdeal_cocharImageIdeal (k := k) c
  have hS : Group.IsSolvable (WithConv ((A ⧸ cocharImageIdeal k c) →ₐ[k] k)) := torus_solvable _ hStor.isTorus
  obtain ⟨g₀, hg₀B, hφ₁, hφ₂⟩ := exists_conj_mem_borel_forall_linear I_B hB (cocharImageIdeal k c) hS τ₁ τ₂ hw₁ hw₂ hst₁ hst₂
  have hcS : ∀ s, KillsIdeal k A (cocharImageIdeal k c) (cocharEval (k := k) c s) := fun s =>
    (cocharFactorsThrough_iff_forall_cocharEval _ c).mp ((cocharFactorsThrough_iff_le_cocharImageIdeal _ c).mpr le_rfl) s
  have hSle : ∀ I : Ideal A, (∀ s, KillsIdeal k A I (cocharEval (k := k) c s)) → ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A (cocharImageIdeal k c) t →
      KillsIdeal k A I t := fun I hI t ht x hx =>
    ht x ((cocharFactorsThrough_iff_le_cocharImageIdeal _ c).mp ((cocharFactorsThrough_iff_forall_cocharEval _ c).mpr hI) hx)
  -- an element `p` of `P_λ` moves `g₀⁻¹ · c` into a maximal torus containing `λ`
  set J := dynamicParabolicIdeal k A l with hJ
  have hJd : IsDomain (A ⧸ J) := isDomain_dynamicParabolic l
  obtain ⟨I_T, hT, hTle⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le (k := k) l
  have _ := hT.isHopfIdeal
  have hJT : J ≤ I_T := (dynamicParabolicIdeal_le_dynamicLeviIdeal k A l).trans hTle
  have hlT := cocharFactorsThrough_of_dynamicLeviIdeal_le l hT hTle
  have hc'J : CocharFactorsThrough J (cocharConj g₀⁻¹ c) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro s
    rw [cocharEval_cocharConj, inv_inv]
    exact fun x hx => hg₀B _ (hcS s) x (hPB hx)
  obtain ⟨p', hp'⟩ := exists_cocharFactorsThrough_cocharConj_of_le J (cocharConj g₀⁻¹ c) hc'J (hT.map_mk J hJT)
  rw [comap_map_mk_of_le hJT] at hp'
  set p : WithConv (A →ₐ[k] k) := pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) k p' with hpdef
  have hp : p ∈ parSubgroup k k l := (killsIdeal_parabolic_iff k p).mp (killsIdeal_kPointsPullHom_mk J p')
  have hpar : ∀ h x : WithConv (A →ₐ[k] k), x ∈ parSubgroup k k (cocharConj h l) ↔ h⁻¹ * x * h ∈ parSubgroup k k l := fun h x => by
    rw [← killsIdeal_parabolic_iff, killsIdeal_dynamicParabolicIdeal_cocharConj_iff, killsIdeal_parabolic_iff]
  have hlev : ∀ h x : WithConv (A →ₐ[k] k), x ∈ leviSubgroup k k (cocharConj h l) ↔ h⁻¹ * x * h ∈ leviSubgroup k k l := fun h x => by
    rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_cocharConj_iff, killsIdeal_levi_iff]
  have hLP : ∀ x, x ∈ leviSubgroup k k l → x ∈ parSubgroup k k l := fun x hx =>
    (killsIdeal_parabolic_iff k x).mp (killsIdeal_parabolic_of_levi l ((killsIdeal_levi_iff k x).mpr hx))
  have hUP : ∀ x, x ∈ uniSubgroup k k l → x ∈ parSubgroup k k l := fun x hx =>
    (killsIdeal_parabolic_iff k x).mp (killsIdeal_parabolic_of_unipotent l ((killsIdeal_unipotent_iff k x).mpr hx))
  -- `L_λ` normalises `U_{-λ}`
  have hnorm : ∀ x ∈ leviSubgroup k k l, ∀ u ∈ uniSubgroup k k l.neg, x * u * x⁻¹ ∈ uniSubgroup k k l.neg := by
    intro x hx u hu
    rw [← killsIdeal_unipotent_iff] at hu ⊢
    refine killsIdeal_unipotent_conj l.neg (killsIdeal_parabolic_of_levi l.neg ?_) hu
    rw [killsIdeal_levi_iff, leviSubgroup_neg]; exact hx
  refine ⟨g₀ * p⁻¹, fun s => ?_, fun x hx hxc => ?_, fun h' hh' hch' => ?_⟩
  · rw [hlev, ← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]
    intro t
    have h1 := (cocharFactorsThrough_iff_forall_cocharEval _ _).mp hp' s
    rw [cocharEval_cocharConj, cocharEval_cocharConj] at h1
    have h2 := mul_comm_of_killsIdeal_isTorus I_T hT.isTorus ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hlT t) h1
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using h2
  · rw [hpar]
    have hxS : ∀ t, KillsIdeal k A (cocharImageIdeal k c) t → x * t = t * x := by
      intro t ht
      have h1 : KillsIdeal k A (centralizerIdeal k A (cocharImageIdeal k c)) x := by
        rw [(isTorus_and_centralizerIdeal_eq_dynamicLeviIdeal c (cocharImageIdeal k c) (mem_cocharImageIdeal c)).2, killsIdeal_levi_iff]
        exact hxc
      have h2 := (killsIdeal_centralizerIdeal_kPoints_iff k A _ x).mp h1 t ht
      exact mul_inv_eq_iff_eq_mul.mp h2
    obtain ⟨χ, hχ⟩ := (hτ₂ x).mp ((killsIdeal_parabolic_iff k x).mpr hx)
    have hmul : ∀ (a b : WithConv (A →ₐ[k] k)) v, τ₂.toAutHom (a * b) v = τ₂.toAutHom a (τ₂.toAutHom b v) := fun a b v => by
      rw [map_mul]; rfl
    have key : τ₂.toAutHom x (τ₂.toAutHom g₀ w₂) = χ • τ₂.toAutHom g₀ w₂ := by
      rw [← sub_eq_zero]
      ext i
      refine hφ₂ (LinearMap.proj i ∘ₗ ((τ₂.toAutHom x).toLinearMap - χ • LinearMap.id)) fun t ht => ?_
      change (τ₂.toAutHom x (τ₂.toAutHom t w₂) - χ • τ₂.toAutHom t w₂) i = 0
      rw [← hmul, hxS t ht, hmul, hχ, map_smul, sub_self]; rfl
    have h3 : g₀⁻¹ * x * g₀ ∈ parSubgroup k k l := by
      rw [← killsIdeal_parabolic_iff, ← hJ, hτ₂]
      refine ⟨χ, ?_⟩
      rw [mul_assoc, hmul, hmul, key, map_smul, ← hmul, inv_mul_cancel, map_one]; rfl
    have h4 := mul_mem (mul_mem hp h3) (inv_mem hp)
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using h4
  · set q := g₀⁻¹ * h' with hq
    have hqP : q ∈ parSubgroup k k l := by
      have := mul_mem (inv_mem hp) hh'
      simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using this
    -- a point `s` of `U_{-λ} L_λ` with `a(s q⁻¹) ≠ 0`
    obtain ⟨l₂, v₂, hl₂, hv₂, hq2⟩ := exists_levi_mul_unipotent l ((killsIdeal_parabolic_iff k _).mpr (inv_mem hqP))
    rw [killsIdeal_levi_iff] at hl₂
    rw [killsIdeal_unipotent_iff] at hv₂
    obtain ⟨u₁, l₁, hu₁, hl₁, hne⟩ : ∃ u₁ l₁, u₁ ∈ uniSubgroup k k l.neg ∧ l₁ ∈ leviSubgroup k k l ∧ (u₁ * l₁).ofConv a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine ha0 (eq_zero_of_forall_cell l fun u r hu hr => ?_)
      rw [killsIdeal_unipotent_iff] at hu
      obtain ⟨l₁, v₁, hl₁, hv₁, rfl⟩ := exists_levi_mul_unipotent l hr
      rw [killsIdeal_levi_iff] at hl₁
      rw [killsIdeal_unipotent_iff] at hv₁
      obtain ⟨χ, -, hχ⟩ := haχ v₁ (hUB v₁ hv₁)
      rw [← mul_assoc, hχ, hcon u l₁ hu hl₁, mul_zero]
    set l₃ := l₁ * l₂⁻¹ with hl₃
    have hl₃L : l₃ ∈ leviSubgroup k k l := mul_mem hl₁ (inv_mem hl₂)
    have hne2 : (u₁ * l₃ * q⁻¹).ofConv a ≠ 0 := by
      obtain ⟨χ, hχ0, hχ⟩ := haχ v₂ (hUB v₂ hv₂)
      have : u₁ * l₃ * q⁻¹ = u₁ * l₁ * v₂ := by rw [hq2, hl₃]; group
      rw [this, hχ]
      exact mul_ne_zero hχ0 hne
    -- some `t` in the closure of `c(kˣ)` has `a(u₁ l₃ h'⁻¹ t) ≠ 0`
    obtain ⟨t, ht, hat⟩ : ∃ t, KillsIdeal k A (cocharImageIdeal k c) t ∧ (u₁ * l₃ * h'⁻¹ * t).ofConv a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨φ, hφ⟩ := haφ (u₁ * l₃ * h'⁻¹)
      have h1 := hφ₁ φ fun t ht => by rw [hφ]; exact hcon t ht
      rw [hφ] at h1
      apply hne2
      rw [← h1, hq, mul_inv_rev, inv_inv, mul_assoc _ h'⁻¹ g₀]
    obtain ⟨u, hu, r, hr, hur⟩ : u₁ * l₃ * h'⁻¹ * t ∈ Ω := by by_contra h; exact hat (haΩ _ h)
    have htL : h'⁻¹ * t * h' ∈ leviSubgroup k k l := by
      rw [← hlev, ← killsIdeal_levi_iff]
      exact hSle _ (fun s => (killsIdeal_levi_iff k _).mpr (hch' s)) t ht
    set d := l₃ * (h'⁻¹ * t * h') with hd
    have hdL : d ∈ leviSubgroup k k l := mul_mem hl₃L htL
    refine ⟨d⁻¹ * (u₁⁻¹ * u) * d⁻¹⁻¹, hnorm _ (inv_mem hdL) _ (mul_mem (inv_mem hu₁) hu), d⁻¹ * r, mul_mem (inv_mem (hLP _ hdL)) hr, ?_⟩
    have : d⁻¹ * (u₁⁻¹ * u) * d⁻¹⁻¹ * (d⁻¹ * r) = d⁻¹ * u₁⁻¹ * (u * r) := by group
    rw [this, ← hur, hd]
    group

end Core

/-! ### Transfer of conjugating elements from a closed subgroup -/

section Transfer

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- Let `H = Spec (A ⧸ J)` be a reductive closed subgroup and `Y ≤ H(k)` an `H`-completely reducible subgroup. If `d` is a cocharacter of `H` with
`Y ≤ P_d(G)`, then `u⁻¹ Y u ≤ L_d(G)` for some `u ∈ H(k) ∩ U_d(G)`. -/
theorem exists_conj_le_leviSubgroup_of_quotient (J : Ideal A) [J.IsHopfIdeal k]
    (hJ : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k))) (Y : Subgroup (WithConv ((A ⧸ J) →ₐ[k] k)))
    (h : IsGCompletelyReducible k (A ⧸ J) (Y.map (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).toMonoidHom))
    (d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hd : CocharFactorsThrough J d)
    (hY : Y.map (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)) ≤ parSubgroup k k d) :
    ∃ u, KillsIdeal k A J u ∧ u ∈ uniSubgroup k k d ∧
      ∀ y ∈ Y.map (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)), u⁻¹ * y * u ∈ leviSubgroup k k d := by
  have hcm : cocharPush (Bialgebra.Quotient.mkBialgHom (R := k) J) (cocharRestrict J d hd) = d := by
    apply Cocharacter.ext k
    rw [← mapMulEquiv_cocharAlg k d, ← mapMulEquiv_cocharAlg k, cocharAlg_map]
    congr 2
    exact AlgHom.ext fun a => cocharAlg_cocharRestrict J d hd a
  have hYP : Y ≤ parSubgroup k k (cocharRestrict J d hd) := fun y hy => by
    rw [← kPointsPullHom_mem_parSubgroup_cocharPush_iff (Bialgebra.Quotient.mkBialgHom (R := k) J) Ideal.Quotient.mk_surjective, hcm]
    exact hY ⟨y, hy, rfl⟩
  obtain ⟨v, hv, hvL⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hJ _ hYP h
  refine ⟨kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) v, killsIdeal_kPointsPullHom_mk J v, ?_, ?_⟩
  · have := kPointsPullHom_mem_uniSubgroup_cocharPush (Bialgebra.Quotient.mkBialgHom (R := k) J) _ hv
    rwa [hcm] at this
  · rintro _ ⟨y', hy', rfl⟩
    have := kPointsPullHom_mem_leviSubgroup_cocharPush (Bialgebra.Quotient.mkBialgHom (R := k) J) _ (hvL y' hy')
    rw [hcm, map_mul, map_mul, map_inv] at this
    exact this

variable (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-- `x ∈ L_c` iff `x` commutes with all `c(s)`. -/
lemma mem_leviSubgroup_iff_commute (x : WithConv (A →ₐ[k] k)) :
    x ∈ leviSubgroup k k c ↔ ∀ s : kˣ, cocharEval (k := k) c s * x = x * cocharEval (k := k) c s := by
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]

omit [IsAlgClosed k] in
/-- `P_c ∩ P_{-c} = L_c`. -/
lemma mem_leviSubgroup_of_mem_parSubgroup_neg {x : WithConv (A →ₐ[k] k)} (h : x ∈ parSubgroup k k c) (h' : x ∈ parSubgroup k k c.neg) :
    x ∈ leviSubgroup k k c := by
  rw [mem_parSubgroup_iff] at h h'
  rw [mem_leviSubgroup_iff]
  intro a n hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact h a n hn
  · have := h' a (-n) (neg_neg_of_pos hn)
    rwa [dynCoeff_neg, neg_neg] at this

/-- If `x` commutes with `c` and `σ(t) = c(t)ᵐ d(t)`, then `x ∈ U_σ` iff `x ∈ U_d`. -/
lemma mem_uniSubgroup_iff_of_commute {d σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {m : ℕ}
    (hσ : ∀ t : kˣ, cocharEval (k := k) σ t = cocharEval (k := k) c t ^ m * cocharEval (k := k) d t)
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t = cocharEval (k := k) d t * cocharEval (k := k) c s)
    {x : WithConv (A →ₐ[k] k)} (hx : x ∈ leviSubgroup k k c) : x ∈ uniSubgroup k k σ ↔ x ∈ uniSubgroup k k d := by
  have h : orbitHom k k σ x = orbitHom k k d x := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_laurentEvalT_eq_zero
    intro t
    have h1 : cocharEval (k := k) σ t * x * (cocharEval (k := k) σ t)⁻¹ = cocharEval (k := k) d t * x * (cocharEval (k := k) d t)⁻¹ := by
      have e1 : Commute (cocharEval (k := k) c t ^ m) x := Commute.pow_left ((mem_leviSubgroup_iff_commute c x).mp hx t) m
      have e2 : Commute (cocharEval (k := k) c t ^ m) (cocharEval (k := k) d t) := Commute.pow_left (hcd t t) m
      rw [hσ, e2.eq, mul_inv_rev]
      calc _ = cocharEval (k := k) d t * (cocharEval (k := k) c t ^ m * x) * (cocharEval (k := k) c t ^ m)⁻¹ * (cocharEval (k := k) d t)⁻¹ := by group
        _ = _ := by rw [e1.eq]; group
    rw [← convPost_laurentEvalT_orbitHom, ← convPost_laurentEvalT_orbitHom] at h1
    have h2 := congrArg (fun y : WithConv (A →ₐ[k] k) => y.ofConv a) h1
    simp only [convPost_ofConv_apply] at h2
    rw [map_sub, h2, sub_self]
  unfold uniSubgroup
  rw [Subgroup.mem_comap, Subgroup.mem_comap, h]

end Transfer

/-! ### Levi subgroups -/

section Levi

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

local notation "pullL" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (dynamicLeviIdeal k A c))

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma map_pull_le_leviSubgroup (X : Subgroup (WithConv ((A ⧸ dynamicLeviIdeal k A c) →ₐ[k] k))) : X.map pullL ≤ leviSubgroup k k c := by
  rintro _ ⟨x, -, rfl⟩
  exact (killsIdeal_levi_iff k _).mp (killsIdeal_kPointsPullHom_mk _ x)

/-- **`G`-completely reducible subgroups of `L` are `L`-completely reducible.** Here `G` is reductive, possibly disconnected, `L = L_c` is an R-Levi
subgroup and `X ≤ L(k)` is any abstract subgroup. -/
theorem isGCompletelyReducible_levi_of_isGCompletelyReducible (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (X : Subgroup (WithConv ((A ⧸ dynamicLeviIdeal k A c) →ₐ[k] k)))
    (hX : IsGCompletelyReducible k A ((X.map pullL).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k (A ⧸ dynamicLeviIdeal k A c)
      (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ dynamicLeviIdeal k A c) (T := k)).toMonoidHom) := by
  have hXL := map_pull_le_leviSubgroup c X
  refine isGCompletelyReducible_quotient_of_forall_conj_le_leviSubgroup _ X fun d hd hXd => ?_
  have hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t = cocharEval (k := k) d t * cocharEval (k := k) c s := fun s t =>
    (mem_leviSubgroup_iff_commute c _).mp ((killsIdeal_levi_iff k _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ d).mp hd t)) s
  obtain ⟨T, hT, c', d', -, -, m, hm⟩ := BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute c d hcd
  obtain ⟨hσ, hPσ, hLσ, hle⟩ := hm m le_rfl
  set σ := T.cocharacter k (m • c' + d') with hσdef
  have hXσ : X.map pullL ≤ parSubgroup k k σ := fun x hx => by
    rw [← mem_dynamicParabolic_mapMulEquiv_iff, hPσ]
    exact Subgroup.mem_sup_left ⟨(mem_dynamicParabolic_mapMulEquiv_iff k A d x).mpr (hXd hx),
      (mem_dynamicLevi_mapMulEquiv_iff k A c x).mpr (hXL hx)⟩
  obtain ⟨w, hw, hwX⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred σ hXσ hX
  have hwσ := (killsIdeal_unipotent_iff k w).mpr hw
  have hwc : KillsIdeal k A (dynamicParabolicIdeal k A c) w := by
    rw [killsIdeal_parabolic_iff, ← mem_dynamicParabolic_mapMulEquiv_iff]
    exact hle ((mem_dynamicParabolic_mapMulEquiv_iff k A σ w).mpr ((killsIdeal_parabolic_iff k w).mp (killsIdeal_parabolic_of_unipotent σ hwσ)))
  have hcσ : ∀ s, KillsIdeal k A (dynamicLeviIdeal k A σ) (cocharEval (k := k) c s) := fun s => by
    rw [killsIdeal_levi_iff, mem_leviSubgroup_iff_commute]
    intro t
    rw [hσ, mul_assoc, ← hcd s t, ← mul_assoc, ← mul_assoc]
    congr 1
    have e : Commute (cocharEval (k := k) c t) (cocharEval (k := k) c s) :=
      (mem_leviSubgroup_iff_commute c _).mp (mem_leviSubgroup_cocharEval c s) t
    exact (e.pow_left m).eq
  obtain ⟨u, huL, huU, hv⟩ := BMR.exists_limit_mem c (dynamicUnipotentIdeal k A σ) hwc fun s =>
    killsIdeal_unipotent_conj σ (killsIdeal_parabolic_of_levi σ (hcσ s)) hwσ
  set v := u⁻¹ * w with hvdef
  have hwuv : w = u * v := by rw [hvdef, mul_inv_cancel_left]
  have huL' := (killsIdeal_levi_iff k u).mp huL
  have hud : u ∈ uniSubgroup k k d := (mem_uniSubgroup_iff_of_commute c hσ hcd huL').mp ((killsIdeal_unipotent_iff k u).mp huU)
  refine ⟨u⁻¹, ?_, ?_⟩
  · rw [CommutingCocharacters.killsIdeal_sup_iff]
    exact ⟨(killsIdeal_levi_iff k _).mpr (inv_mem huL'), (killsIdeal_unipotent_iff k _).mpr (inv_mem hud)⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hy := hwX _ hx
    rw [← mem_dynamicLevi_mapMulEquiv_iff, hLσ] at hy
    have hyc := (mem_dynamicLevi_mapMulEquiv_iff k A c _).mp hy.1
    have hyd := (mem_dynamicLevi_mapMulEquiv_iff k A d _).mp hy.2
    set y := w⁻¹ * x * w with hydef
    have hxc := hXL hx
    -- `x u v = u v y` with `x, u, y ∈ L_c` and `v ∈ U_c`, so `x u = u y`
    have hg : (u * y)⁻¹ * (x * u) = (y⁻¹ * v * y) * v⁻¹ := by rw [hydef, hwuv]; group
    have hg1 : (u * y)⁻¹ * (x * u) ∈ leviSubgroup k k c := mul_mem (inv_mem (mul_mem huL' hyc)) (mul_mem hxc huL')
    have hg2 : (u * y)⁻¹ * (x * u) ∈ uniSubgroup k k c := by
      rw [hg]
      refine mul_mem ((killsIdeal_unipotent_iff k _).mp ?_) (inv_mem ((killsIdeal_unipotent_iff k v).mp hv))
      have := killsIdeal_unipotent_conj c ((killsIdeal_parabolic_iff k _).mpr (leviSubgroup_le_parSubgroup c k (inv_mem hyc))) hv
      rwa [inv_inv] at this
    have hg3 := inv_mul_eq_one.mp (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c hg1 hg2)
    change u⁻¹ * x * u⁻¹⁻¹ ∈ _
    rw [inv_inv, mul_assoc, ← hg3, inv_mul_cancel_left]
    exact hyd

/-- **`L`-completely reducible subgroups are `G`-completely reducible.** Here `G` is connected reductive, `L = L_c` is a Levi subgroup and `X ≤ L(k)`
is any abstract subgroup. -/
theorem isGCompletelyReducible_of_levi [IsDomain A] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (X : Subgroup (WithConv ((A ⧸ dynamicLeviIdeal k A c) →ₐ[k] k)))
    (hX : IsGCompletelyReducible k (A ⧸ dynamicLeviIdeal k A c)
      (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ dynamicLeviIdeal k A c) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A ((X.map pullL).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have hXL := map_pull_le_leviSubgroup c X
  refine isGCompletelyReducible_of_forall_conj fun l hXl => ?_
  have hlev : ∀ h x : WithConv (A →ₐ[k] k), x ∈ leviSubgroup k k (cocharConj h l) ↔ h⁻¹ * x * h ∈ leviSubgroup k k l := fun h x => by
    rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_cocharConj_iff, killsIdeal_levi_iff]
  obtain ⟨h, h1, h2, h3⟩ := exists_cocharConj_commute hred c l
  have hfac : CocharFactorsThrough (dynamicLeviIdeal k A c) (cocharConj h l) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    rw [killsIdeal_levi_iff, mem_leviSubgroup_iff_commute]
    exact fun s => ((mem_leviSubgroup_iff_commute _ _).mp (h1 s) t).symm
  obtain ⟨u, huL, huU, hu⟩ := exists_conj_le_leviSubgroup_of_quotient (dynamicLeviIdeal k A c) (isReductive_dynamicLevi_of_isReductive hred c) X hX
    (cocharConj h l) hfac fun x hx => h2 x (hXl hx) (hXL hx)
  have huP : h⁻¹ * (u * h) ∈ parSubgroup k k l := by
    rw [← mul_assoc, ← killsIdeal_parabolic_iff, ← killsIdeal_dynamicParabolicIdeal_cocharConj_iff]
    exact killsIdeal_parabolic_of_unipotent _ ((killsIdeal_unipotent_iff k u).mpr huU)
  have huc := (mem_leviSubgroup_iff_commute c u).mp ((killsIdeal_levi_iff k u).mp huL)
  obtain ⟨v, hv, p, hp, hvp⟩ := h3 (u * h) huP fun s => by
    rw [hlev]
    have e : (u * h)⁻¹ * cocharEval (k := k) c s * (u * h) = h⁻¹ * (u⁻¹ * (cocharEval (k := k) c s * u)) * h := by group
    rw [e, huc s, inv_mul_cancel_left, ← hlev]
    exact h1 s
  obtain ⟨m, w, hm, hw, rfl⟩ := exists_levi_mul_unipotent l ((killsIdeal_parabolic_iff k p).mpr hp)
  rw [killsIdeal_levi_iff] at hm
  rw [killsIdeal_unipotent_iff] at hw
  refine ⟨w⁻¹, inv_mem hw, fun x hx => ?_⟩
  -- `z = (u h)⁻¹ x (u h) ∈ L_λ`, and `(m w) x (m w)⁻¹ = v⁻¹ z v`
  have hz : (u * h)⁻¹ * x * (u * h) ∈ leviSubgroup k k l := by
    have := (hlev h _).mp (hu x hx)
    rwa [show (u * h)⁻¹ * x * (u * h) = h⁻¹ * (u⁻¹ * x * u) * h by group]
  have hzn : (u * h)⁻¹ * x * (u * h) ∈ parSubgroup k k l.neg :=
    leviSubgroup_le_parSubgroup l.neg k (by rw [leviSubgroup_neg]; exact hz)
  have hvn : v ∈ parSubgroup k k l.neg :=
    (killsIdeal_parabolic_iff k v).mp (killsIdeal_parabolic_of_unipotent _ ((killsIdeal_unipotent_iff k v).mpr hv))
  have e1 : (m * w) * x * (m * w)⁻¹ = v⁻¹ * ((u * h)⁻¹ * x * (u * h)) * v := by
    have e2 : (u * h)⁻¹ * x * (u * h) = (u * h)⁻¹ * x * ((u * h)⁻¹)⁻¹ := by rw [inv_inv]
    rw [e2, hvp]; group
  have h5 : (m * w) * x * (m * w)⁻¹ ∈ leviSubgroup k k l := by
    refine mem_leviSubgroup_of_mem_parSubgroup_neg l (mul_mem (mul_mem hp (hXl hx)) (inv_mem hp)) ?_
    rw [e1]
    exact mul_mem (mul_mem (inv_mem hvn) hzn) hvn
  have h6 := mul_mem (mul_mem (inv_mem hm) h5) hm
  rwa [show m⁻¹ * (m * w * x * (m * w)⁻¹) * m = w⁻¹⁻¹ * x * w⁻¹ by group] at h6

/-- **Levi subgroups** (Bate–Martin–Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005), Corollary 3.22, credited there
to Serre). For `G` connected reductive, `L = L_c` a Levi subgroup and `X ≤ L(k)` an abstract subgroup, `X` is `L`-completely reducible iff it is
`G`-completely reducible. -/
theorem isGCompletelyReducible_levi_iff [IsDomain A] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (X : Subgroup (WithConv ((A ⧸ dynamicLeviIdeal k A c) →ₐ[k] k))) :
    IsGCompletelyReducible k (A ⧸ dynamicLeviIdeal k A c)
        (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ dynamicLeviIdeal k A c) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A ((X.map pullL).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) :=
  ⟨isGCompletelyReducible_of_levi c hred X, isGCompletelyReducible_levi_of_isGCompletelyReducible c hred X⟩

/-- The named proposition `LeviSubgroupCR k A` holds, so it can always be discharged. -/
theorem leviSubgroupCR [IsDomain A] : LeviSubgroupCR k A := fun hred c X _ => isGCompletelyReducible_levi_iff c hred X

end Levi

end GroupScheme
end AlgebraicGeometry
