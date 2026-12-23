/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.PrimeTables
import AlgGroups.Structure.Dynamic.RParabolic

/-!
# Frobenius endomorphisms, fixed points `G^σ`, and abstract Lang-map lemmas

This file has two unrelated parts.

1. **Frobenius endomorphisms in characteristic `p`.**
   * `frobeniusBialgHom`, `frobeniusEndo`: the `p`-th power map `a ↦ a ^ p` on a commutative Hopf
     `R`-algebra `A`, as a bialgebra endomorphism, and the induced group-scheme endomorphism of
     `Spec A`. **This exists only under the hypothesis `∀ r : R, r ^ p = r` on the base ring**
     (so `R = ZMod p`, or a product of copies of `𝔽_p`): without it `a ↦ a ^ p` is not
     `R`-linear. There is no construction here of the relative Frobenius `A^{(p)} → A` over a general
     base field such as `𝔽_q` with `q > p` or `𝔽̄_p`, nor of Frobenius/Steinberg endomorphisms of a
     general algebraic group.
   * For `GL_n` and `SL_n` only: `GL.frobeniusHom`, `SL.frobeniusHom` are the entrywise
     `q = p^k`-th power endomorphisms of the abstract groups `GL(n, R)`, `SL(n, R)` for any
     commutative ring `R` of characteristic `p`; `GLHopf.frobeniusBialgHom` and
     `GL.frobeniusSchemeEndo` are the corresponding `R`-endomorphism `X_{ij} ↦ X_{ij}^q` of the
     coordinate Hopf algebra and of the group scheme `GL_n` (the Frobenius coming from the standard
     `𝔽_p`-structure). Compatibility of the scheme endomorphism with `GL.frobeniusHom` on points is
     not stated.
2. **Abstract group theory around the Lang map.** For an abstract group `G` and an endomorphism
   `σ : G →* G`: the fixed subgroup `fixedSubgroup σ` (`G^σ`), the Lang map
   `langMap σ : g ↦ g⁻¹ * σ g`, and `HasLangSurjective σ` (the Lang map is surjective). The
   **Lang–Steinberg theorem itself is not proved or formalised here**: that theorem says
   `HasLangSurjective σ` holds for a connected linear algebraic group over `𝔽̄_p` with a
   Steinberg endomorphism `σ`, and here surjectivity of the Lang map is always an explicit
   *hypothesis*. Given that hypothesis, the lemmas are elementary manipulations in `G`:
   * `exists_fixed_point_of_langMap_surjective`: a `σ`-equivariant self-map of a transitive
     `G`-set has a fixed point;
   * `fixed_conj_of_centraliser_langMap_surjective`: if `x, y ∈ G^σ` are `G`-conjugate and the Lang
     map is surjective on `C_G(x)`, they are `G^σ`-conjugate;
   * `fixedConjClassesEquivH1`: under `HasLangSurjective σ`, a bijection
     between the `G^σ`-conjugacy classes in `(G-class of x) ∩ G^σ` and the pointed set `H¹(σ, C_G(x))`
     (`TwistedH1`, `σ`-conjugacy classes in `C_G(x)`);
   * `fixed_subgroup_conj_of_normaliser_langMap_surjective`: the analogue for `G`-conjugate subgroups
     `E₁, E₂ ≤ G^σ` when the Lang map is surjective on `N_G(E₁)`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Frobenius Endomorphisms in Characteristic `p` -/

section FrobeniusEndo

/-- Any `R`-algebra admitting an `R`-algebra retraction `A →ₐ[R] R` (such as a bialgebra via its
counit, or a tensor product of bialgebras) inherits `CharP R p`. -/
lemma charP_of_algHom_ret {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : A →ₐ[R] R) (p : ℕ) [CharP R p] : CharP A p := by
  refine ⟨fun n => ?_⟩
  have hinj : Function.Injective (algebraMap R A) := fun r₁ r₂ h => by
    have h1 := congrArg f h
    simpa [AlgHom.commutes] using h1
  rw [← map_natCast (algebraMap R A), ← map_zero (algebraMap R A), hinj.eq_iff]
  exact CharP.cast_eq_zero_iff R p n

/-- Over a commutative ring `R` of prime characteristic `p` whose elements satisfy `r ^ p = r`
(such as `R = ZMod p`), the `p`-th power map `a ↦ a ^ p` on any commutative Hopf `R`-algebra `A`
is an `R`-bialgebra endomorphism `A →ₐc[R] A`. The hypothesis `hfix : ∀ r : R, r ^ p = r` is
essential (it is what makes the map `R`-linear), so this applies essentially only to `R = 𝔽_p`. -/
noncomputable def frobeniusBialgHom (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hfix : ∀ r : R, r ^ p = r) :
    A →ₐc[R] A :=
  haveI : CharP A p := charP_of_algHom_ret (Bialgebra.counitAlgHom R A) p
  haveI : CharP (A ⊗[R] A) p :=
    charP_of_algHom_ret
      (Algebra.TensorProduct.lift (Bialgebra.counitAlgHom R A) (Bialgebra.counitAlgHom R A)
        (fun _ _ => mul_comm _ _)) p
  let φ : A →ₐ[R] A :=
    { toFun := frobenius A p
      map_one' := map_one (frobenius A p)
      map_mul' := map_mul (frobenius A p)
      map_zero' := map_zero (frobenius A p)
      map_add' := map_add (frobenius A p)
      commutes' := fun r => by
        change (algebraMap R A r) ^ p = algebraMap R A r
        rw [← map_pow, hfix r] }
  { __ := φ
    map_smul' := fun r x => map_smul φ r x
    counit_comp := by
      apply LinearMap.ext; intro a
      change Bialgebra.counitAlgHom R A (a ^ p) = Bialgebra.counitAlgHom R A a
      rw [map_pow, hfix]
    map_comp_comul := by
      apply LinearMap.ext; intro a
      change (Algebra.TensorProduct.map φ φ) (Bialgebra.comulAlgHom R A a) =
        Bialgebra.comulAlgHom R A (a ^ p)
      rw [map_pow]
      change (Algebra.TensorProduct.map φ φ) (Bialgebra.comulAlgHom R A a) =
        frobenius (A ⊗[R] A) p (Bialgebra.comulAlgHom R A a)
      induction Bialgebra.comulAlgHom R A a using TensorProduct.inductionOn with
      | tmul x y =>
        rw [Algebra.TensorProduct.map_tmul]
        change (x ^ p) ⊗ₜ[R] (y ^ p) = (x ⊗ₜ[R] y) ^ p
        rw [Algebra.TensorProduct.tmul_pow]
      | add t₁ t₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂] }

/-- The `p`-power Frobenius endomorphism `Spec A ⟶ Spec A` of an affine group scheme over a
commutative ring `R` of prime characteristic `p` satisfying `∀ r : R, r ^ p = r` (e.g. `R = ZMod p`);
the hypothesis `hfix` is required (see `frobeniusBialgHom`). -/
noncomputable def frobeniusEndo (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hfix : ∀ r : R, r ^ p = r) :
    Spec[R] A ⟶ Spec[R] A :=
  hopfSpecHom R (CommHopfAlgCat.ofHom (frobeniusBialgHom R A p hfix))

instance instIsMonHomFrobeniusEndo (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hfix : ∀ r : R, r ^ p = r) :
    IsMonHom (frobeniusEndo R A p hfix) := by
  dsimp [frobeniusEndo]; infer_instance

/-- Entrywise `q`-th power endomorphism `GL(n, R) →* GL(n, R)` of the abstract group, for any
commutative ring `R` of prime characteristic `p` (where `q = p ^ k`). -/
def GL.frobeniusHom {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] (k : ℕ)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.GeneralLinearGroup n R →* Matrix.GeneralLinearGroup n R :=
  Units.map (RingHom.mapMatrix (iterateFrobenius R p k)).toMonoidHom

@[simp]
lemma GL.frobeniusHom_apply_entry {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.GeneralLinearGroup n R) (i j : n) :
    (GL.frobeniusHom k n M).val i j = (M.val i j) ^ (p ^ k) :=
  rfl

/-- Entrywise `q`-th power endomorphism `SL(n, R) →* SL(n, R)` of the abstract group, for any
commutative ring `R` of prime characteristic `p` (where `q = p ^ k`). -/
def SL.frobeniusHom {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] (k : ℕ)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.SpecialLinearGroup n R →* Matrix.SpecialLinearGroup n R where
  toFun M := ⟨(iterateFrobenius R p k).mapMatrix M.1, by
    rw [← RingHom.map_det, M.2, map_one]⟩
  map_one' := by
    apply Subtype.ext; apply Matrix.ext; intro i j
    by_cases hij : i = j <;> simp [hij]
  map_mul' M₁ M₂ := by
    apply Subtype.ext
    exact map_mul (RingHom.mapMatrix (iterateFrobenius R p k)) M₁.1 M₂.1

@[simp]
lemma SL.frobeniusHom_apply_entry {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.SpecialLinearGroup n R) (i j : n) :
    (SL.frobeniusHom k n M).1 i j = (M.1 i j) ^ (p ^ k) :=
  rfl

/-- The `R`-bialgebra endomorphism `GLHopf R n →ₐc[R] GLHopf R n` sending `X_{i j} ↦ X_{i j}^{p^k}`,
for any commutative ring `R` of prime characteristic `p`. -/
noncomputable def GLHopf.frobeniusBialgHom (R : Type u) [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (k : ℕ) (n : Type) [Fintype n] [DecidableEq n] :
    GLHopf R n →ₐc[R] GLHopf R n :=
  let q := p ^ k
  let ψ : MatBialg R n →ₐ[R] GLHopf R n :=
    MvPolynomial.aeval fun ij : n × n => (glX R n ij.1 ij.2) ^ q
  haveI : CharP (GLHopf R n) p := charP_of_algHom_ret (Bialgebra.counitAlgHom R (GLHopf R n)) p
  have hdet : ψ (detPoly R n) = (matToGL R n (detPoly R n)) ^ q := by
    calc ψ (detPoly R n)
        = (ψ.toRingHom.mapMatrix (genericMatrix R n)).det := RingHom.map_det ψ.toRingHom _
      _ = ((iterateFrobenius (GLHopf R n) p k).mapMatrix
            ((matToGL R n).toRingHom.mapMatrix (genericMatrix R n))).det := by
          congr 1; apply Matrix.ext; intro i j
          simp [ψ, genericMatrix, glX, iterateFrobenius_def, q]
      _ = iterateFrobenius (GLHopf R n) p k
            (((matToGL R n).toRingHom.mapMatrix (genericMatrix R n)).det) :=
          (RingHom.map_det _ _).symm
      _ = iterateFrobenius (GLHopf R n) p k (matToGL R n (detPoly R n)) := by
          rw [← RingHom.map_det]; rfl
      _ = (matToGL R n (detPoly R n)) ^ q := iterateFrobenius_def p k _
  have hunit : IsUnit (ψ (detPoly R n)) := by
    rw [hdet]
    exact (IsLocalization.Away.algebraMap_isUnit (detPoly R n)).pow q
  let φ : GLHopf R n →ₐ[R] GLHopf R n := glLift R n ψ hunit
  have hφX : ∀ i j : n, φ (glX R n i j) = (glX R n i j) ^ q := fun i j => by
    simp [φ, glX, ψ]
  { __ := φ
    map_smul' := fun r x => map_smul φ r x
    counit_comp := by
      have h : (Bialgebra.counitAlgHom R (GLHopf R n)).comp φ =
          Bialgebra.counitAlgHom R (GLHopf R n) := by
        apply glHopf_algHom_ext R n
        intro i j
        simp only [AlgHom.comp_apply, hφX, Bialgebra.counitAlgHom_apply, map_pow]
        change (glCounit R n (glX R n i j)) ^ q = glCounit R n (glX R n i j)
        rw [glCounit_glX]
        split_ifs with hij
        · exact one_pow q
        · exact zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
      exact congrArg AlgHom.toLinearMap h
    map_comp_comul := by
      have h : (Bialgebra.comulAlgHom R (GLHopf R n)).comp φ =
          (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R (GLHopf R n)) := by
        apply glHopf_algHom_ext R n
        intro i j
        simp only [AlgHom.comp_apply, hφX, Bialgebra.comulAlgHom_apply, map_pow]
        change (glComul R n (glX R n i j)) ^ q =
          (Algebra.TensorProduct.map φ φ) (glComul R n (glX R n i j))
        rw [glComul_glX, map_sum]
        have : CharP (GLHopf R n ⊗[R] GLHopf R n) p :=
          charP_of_algHom_ret
            (Algebra.TensorProduct.lift (Bialgebra.counitAlgHom R (GLHopf R n))
              (Bialgebra.counitAlgHom R (GLHopf R n)) (fun _ _ => mul_comm _ _)) p
        -- Use `add_pow_char_pow` / `Finset.sum_pow_char_pow` (`iterateFrobenius` is a `RingHom`)
        have hpow : (∑ r : n, glX R n i r ⊗ₜ[R] glX R n r j) ^ q =
            ∑ r : n, (glX R n i r ⊗ₜ[R] glX R n r j) ^ q := by
          change iterateFrobenius (GLHopf R n ⊗[R] GLHopf R n) p k
              (∑ r : n, glX R n i r ⊗ₜ[R] glX R n r j) = _
          rw [map_sum]
          rfl
        rw [hpow]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Algebra.TensorProduct.map_tmul, hφX, hφX, Algebra.TensorProduct.tmul_pow]
      apply LinearMap.ext; intro x
      exact (AlgHom.congr_fun h x).symm }

/-- The endomorphism `F_q : GL_n,R ⟶ GL_n,R` (`q = p^k`) of group schemes over `Spec R`, induced by
`X_{ij} ↦ X_{ij}^q` (the Frobenius endomorphism for the standard `𝔽_p`-structure of `GL_n`), for any
commutative ring `R` of prime characteristic `p`. -/
noncomputable def GL.frobeniusSchemeEndo (R : Type u) [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (k : ℕ) (n : Type) [Fintype n] [DecidableEq n] :
    GLScheme R n ⟶ GLScheme R n :=
  hopfSpecHom R (CommHopfAlgCat.ofHom (GLHopf.frobeniusBialgHom R k n))

instance GL.instIsMonHomFrobeniusSchemeEndo (R : Type u) [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (k : ℕ) (n : Type) [Fintype n] [DecidableEq n] :
    IsMonHom (GL.frobeniusSchemeEndo R k n) := by
  dsimp [GL.frobeniusSchemeEndo]; infer_instance

end FrobeniusEndo

/-! ### Fixed subgroups `G^σ` and the Lang map (abstract groups) -/

section LangSteinberg

variable {G : Type*} [Group G]

/-- The fixed-point subgroup `G^σ = {g ∈ G | σ(g) = g}` of a group endomorphism `σ : G →* G`
(for instance, for `σ` a Frobenius map on `G(𝔽̄_p)`, a finite group of Lie type; no such
`σ` is constructed here). -/
def fixedSubgroup (σ : G →* G) : Subgroup G where
  carrier := {g : G | σ g = g}
  one_mem' := map_one σ
  mul_mem' {a b} ha hb := by
    change σ (a * b) = a * b
    rw [map_mul, ha, hb]
  inv_mem' {a} ha := by
    change σ a⁻¹ = a⁻¹
    rw [map_inv, ha]

@[simp]
lemma mem_fixedSubgroup_iff (σ : G →* G) (g : G) : g ∈ fixedSubgroup σ ↔ σ g = g :=
  Iff.rfl

/-- The Lang map `ℒ_σ : G → G`, `g ↦ g⁻¹ * σ(g)`. -/
def langMap (σ : G →* G) (g : G) : G :=
  g⁻¹ * σ g

/-- The property that the Lang map `g ↦ g⁻¹ * σ(g)` is surjective. For `G` a connected linear
algebraic group over `𝔽̄_p` and `σ` a Steinberg endomorphism, this is the conclusion of the
Lang–Steinberg theorem; that theorem is not proved here, and the property is used below only as a
hypothesis. -/
def HasLangSurjective (σ : G →* G) : Prop :=
  Function.Surjective (langMap σ)

/-- Let `G` act transitively on a nonempty set `X`, and let `σ_X : X → X` be `σ`-equivariant
(`σ_X (g • x) = σ g • σ_X x`). If the Lang map of `σ` is surjective (hypothesis `hlang`), then `X`
contains a `σ_X`-fixed point. (Abstract group theory: the Lang–Steinberg theorem is not proved.) -/
theorem exists_fixed_point_of_langMap_surjective {X : Type*} [MulAction G X] [Nonempty X]
    (σ : G →* G) (hlang : HasLangSurjective σ)
    (σX : X → X) (hequiv : ∀ (g : G) (x : X), σX (g • x) = σ g • σX x)
    (htrans : ∀ x y : X, ∃ g : G, g • x = y) :
    ∃ x : X, σX x = x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨a, ha⟩ := htrans (σX x₀) x₀
  -- Find `g ∈ G` with `g⁻¹ * σ g = a`, i.e., `σ g = g * a`
  obtain ⟨g, hg⟩ := hlang a
  refine ⟨g • x₀, ?_⟩
  have hσg : σ g = g * a := eq_mul_of_inv_mul_eq hg
  rw [hequiv, hσg, mul_smul, ha]

/-- `σ`-conjugacy (`g`-action `x ↦ g⁻¹ * x * σ g`) on a `σ`-stable subgroup `H ≤ G`. -/
def twistedConj (σ : G →* G) (g x : G) : G :=
  g⁻¹ * x * σ g

/-- The equivalence relation of `σ`-conjugacy on a `σ`-stable subgroup `H ≤ G`, whose quotient is
the non-abelian cohomology pointed set `H¹(σ, H)`. -/
def twistedConjSetoid (σ : G →* G) (H : Subgroup G) (_hH : ∀ x ∈ H, σ x ∈ H) : Setoid H where
  r x y := ∃ h : H, y.1 = h.1⁻¹ * x.1 * σ h.1
  iseqv :=
    { refl := fun x => ⟨1, by simp⟩
      symm := fun {x y} ⟨h, hh⟩ => ⟨h⁻¹, by
        have h1 : x.1 = h.1 * y.1 * (σ h.1)⁻¹ := by
          rw [hh]; group
        simp [h1, map_inv]⟩
      trans := fun {x y z} ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₁ * h₂, by
        rw [hh₂, hh₁]
        simp only [Subgroup.coe_mul, mul_inv_rev, map_mul]
        group⟩ }

/-- Non-abelian first cohomology `H¹(σ, H) := H / (σ-conjugacy)` of a `σ`-stable subgroup `H ≤ G`. -/
def TwistedH1 (σ : G →* G) (H : Subgroup G) (hH : ∀ x ∈ H, σ x ∈ H) : Type _ :=
  Quotient (twistedConjSetoid σ H hH)

/-- If `x, y ∈ G^σ` are `G`-conjugate and the Lang map of `σ` restricted to `C_G(x)` is surjective
onto `C_G(x)` (hypothesis `hC_lang`; in the algebraic-group setting this is what the Lang–Steinberg
theorem provides when `C_G(x)` is connected), then `x` and `y` are `G^σ`-conjugate. Abstract group
theory with the surjectivity as a hypothesis. -/
theorem fixed_conj_of_centraliser_langMap_surjective (σ : G →* G)
    {x y : G} (hx : x ∈ fixedSubgroup σ) (hy : y ∈ fixedSubgroup σ)
    (hconj : ∃ g : G, g * x * g⁻¹ = y)
    (hC_lang : ∀ c ∈ Subgroup.centralizer {x},
      ∃ z ∈ Subgroup.centralizer {x}, z⁻¹ * σ z = c) :
    ∃ f ∈ fixedSubgroup σ, f * x * f⁻¹ = y := by
  obtain ⟨g, hg⟩ := hconj
  -- `c := g⁻¹ * σ g` centralises `x` because `σ(y) = y` and `σ(x) = x`
  have hc_mem : g⁻¹ * σ g ∈ Subgroup.centralizer {x} := by
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    rw [Set.mem_singleton_iff.mp hm]
    have hσy : σ g * x * (σ g)⁻¹ = g * x * g⁻¹ := by
      have h1 := congrArg σ hg
      rw [map_mul, map_mul, map_inv, hx, hy] at h1
      exact h1.trans hg.symm
    have h2 := congrArg (fun u => g⁻¹ * u * σ g) hσy
    simpa [mul_assoc] using h2.symm
  -- Since `C_G(x)` has surjective Lang map, write `g⁻¹ * σ g = z⁻¹ * σ z` with `z ∈ C_G(x)`
  obtain ⟨z, hzC, hz_eq⟩ := hC_lang (g⁻¹ * σ g) hc_mem
  let f : G := g * z⁻¹
  have hf_fixed : f ∈ fixedSubgroup σ := by
    rw [mem_fixedSubgroup_iff]
    change σ (g * z⁻¹) = g * z⁻¹
    rw [map_mul, map_inv]
    have hσg : σ g = g * (z⁻¹ * σ z) := eq_mul_of_inv_mul_eq hz_eq.symm
    rw [hσg]
    group
  refine ⟨f, hf_fixed, ?_⟩
  have hzx : z⁻¹ * x * z = x := by
    have hcomm : x * z = z * x := Subgroup.mem_centralizer_iff.mp hzC x rfl
    calc z⁻¹ * x * z = z⁻¹ * (x * z) := mul_assoc _ _ _
      _ = z⁻¹ * (z * x) := by rw [hcomm]
      _ = x := inv_mul_cancel_left z x
  change g * z⁻¹ * x * (g * z⁻¹)⁻¹ = y
  rw [mul_inv_rev, inv_inv]
  calc g * z⁻¹ * x * (z * g⁻¹) = g * (z⁻¹ * x * z) * g⁻¹ := by group
    _ = g * x * g⁻¹ := by rw [hzx]
    _ = y := hg

/-- The set of elements `y ∈ G^σ` that are `G`-conjugate to `x`. (Its quotient by `G^σ`-conjugacy is
compared with `TwistedH1 σ (C_G(x))` in `fixedConjClassesEquivH1`.) -/
def FixedConjClass (σ : G →* G) (x : G) : Type _ :=
  {y : G // y ∈ fixedSubgroup σ ∧ ∃ g : G, g * x * g⁻¹ = y}

/-- Equivalence relation of `G^σ`-conjugacy on `FixedConjClass σ x`. -/
def fixedConjClassSetoid (σ : G →* G) (x : G) : Setoid (FixedConjClass σ x) where
  r y₁ y₂ := ∃ f : fixedSubgroup σ, f.1 * y₁.1 * f.1⁻¹ = y₂.1
  iseqv :=
    { refl := fun y => ⟨1, by simp⟩
      symm := fun {y₁ y₂} ⟨f, hf⟩ => ⟨f⁻¹, by
        rw [← hf]; change f.1⁻¹ * (f.1 * y₁.1 * f.1⁻¹) * f.1⁻¹⁻¹ = y₁.1; group⟩
      trans := fun {y₁ y₂ y₃} ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => ⟨f₂ * f₁, by
        rw [← hf₂, ← hf₁]
        change f₂.1 * f₁.1 * y₁.1 * (f₂.1 * f₁.1)⁻¹ = f₂.1 * (f₁.1 * y₁.1 * f₁.1⁻¹) * f₂.1⁻¹
        group⟩ }

/-- Helper: `C_G(x)` is `σ`-stable when `x ∈ G^σ`. -/
lemma centraliser_sigma_stable (σ : G →* G) {x : G} (hx : x ∈ fixedSubgroup σ) :
    ∀ z ∈ Subgroup.centralizer {x}, σ z ∈ Subgroup.centralizer {x} := by
  intro z hz
  rw [Subgroup.mem_centralizer_iff] at hz ⊢
  intro m hm
  rw [Set.mem_singleton_iff.mp hm]
  have h1 := congrArg σ (hz x rfl)
  rwa [map_mul, map_mul, hx] at h1

/-- Bijection `((G-class of x) ∩ G^σ) / G^σ ≃ H¹(σ, C_G(x))`: for any `x ∈ G^σ`, *assuming* the Lang
map of `σ` is surjective (`hlang`), the `G^σ`-conjugacy classes inside the `G`-class of `x` are in
bijection with the set `TwistedH1` of `σ`-conjugacy classes of `C_G(x)`. (Abstract group theory:
the Lang–Steinberg theorem, which would supply `hlang` for algebraic groups, is not proved here.) -/
noncomputable def fixedConjClassesEquivH1 (σ : G →* G)
    (hlang : HasLangSurjective σ) {x : G} (hx : x ∈ fixedSubgroup σ) :
    Quotient (fixedConjClassSetoid σ x) ≃
      TwistedH1 σ (Subgroup.centralizer {x}) (centraliser_sigma_stable σ hx) := by
  let C := Subgroup.centralizer ({x} : Set G)
  have hC := centraliser_sigma_stable σ hx
  -- Helper: if `g * x * g⁻¹ = y ∈ G^σ`, then `g⁻¹ * σ g ∈ C_G(x)`
  have hc_mem : ∀ {y : G} (_ : y ∈ fixedSubgroup σ) {g : G} (_ : g * x * g⁻¹ = y),
      g⁻¹ * σ g ∈ C := by
    intro y hy g hg
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    rw [Set.mem_singleton_iff.mp hm]
    have hσy : σ g * x * (σ g)⁻¹ = g * x * g⁻¹ := by
      have h1 := congrArg σ hg
      rw [map_mul, map_mul, map_inv, hx, hy] at h1
      exact h1.trans hg.symm
    have h2 := congrArg (fun u => g⁻¹ * u * σ g) hσy
    simpa [mul_assoc] using h2.symm
  -- Map `y = g x g⁻¹ ↦ [g⁻¹ σ g] ∈ H¹(σ, C)` (well-defined on `G^σ`-classes)
  let toFun : Quotient (fixedConjClassSetoid σ x) → TwistedH1 σ C hC :=
    Quotient.lift
      (fun y => Quotient.mk (twistedConjSetoid σ C hC) ⟨y.2.2.choose⁻¹ * σ y.2.2.choose,
        hc_mem y.2.1 y.2.2.choose_spec⟩)
      (by
        rintro y₁ y₂ ⟨f, hf⟩
        apply Quotient.sound
        let g₁ := y₁.2.2.choose
        let g₂ := y₂.2.2.choose
        have hg₁ : g₁ * x * g₁⁻¹ = y₁.1 := y₁.2.2.choose_spec
        have hg₂ : g₂ * x * g₂⁻¹ = y₂.1 := y₂.2.2.choose_spec
        -- `h := g₁⁻¹ * f⁻¹ * g₂` lies in `C_G(x)` and twists `g₁⁻¹ σ g₁` to `g₂⁻¹ σ g₂`
        have hhC : g₁⁻¹ * f.1⁻¹ * g₂ ∈ C := by
          rw [Subgroup.mem_centralizer_iff]
          intro m hm
          rw [Set.mem_singleton_iff.mp hm]
          have hconj : (g₁⁻¹ * f.1⁻¹ * g₂) * x * (g₁⁻¹ * f.1⁻¹ * g₂)⁻¹ = x := by
            calc (g₁⁻¹ * f.1⁻¹ * g₂) * x * (g₁⁻¹ * f.1⁻¹ * g₂)⁻¹
                = g₁⁻¹ * f.1⁻¹ * (g₂ * x * g₂⁻¹) * f.1 * g₁ := by group
              _ = g₁⁻¹ * f.1⁻¹ * y₂.1 * f.1 * g₁ := by rw [hg₂]
              _ = g₁⁻¹ * f.1⁻¹ * (f.1 * y₁.1 * f.1⁻¹) * f.1 * g₁ := by rw [← hf]
              _ = g₁⁻¹ * y₁.1 * g₁ := by group
              _ = g₁⁻¹ * (g₁ * x * g₁⁻¹) * g₁ := by rw [← hg₁]
              _ = x := by group
          have h2 := congrArg (· * (g₁⁻¹ * f.1⁻¹ * g₂)) hconj
          simpa [mul_assoc] using h2.symm
        refine ⟨⟨g₁⁻¹ * f.1⁻¹ * g₂, hhC⟩, ?_⟩
        have hfσ : σ f.1 = f.1 := f.2
        change g₂⁻¹ * σ g₂ = (g₁⁻¹ * f.1⁻¹ * g₂)⁻¹ * (g₁⁻¹ * σ g₁) * σ (g₁⁻¹ * f.1⁻¹ * g₂)
        rw [map_mul, map_mul, map_inv, map_inv, hfσ]
        group)
  -- Inverse map `[c] ∈ H¹(σ, C) ↦ [g x g⁻¹]` where `g⁻¹ σ g = c` via `hlang`
  let invFun : TwistedH1 σ C hC → Quotient (fixedConjClassSetoid σ x) :=
    Quotient.lift
      (fun c =>
        let g := (hlang c.1).choose
        have hg : g⁻¹ * σ g = c.1 := (hlang c.1).choose_spec
        have hfix : g * x * g⁻¹ ∈ fixedSubgroup σ := by
          rw [mem_fixedSubgroup_iff, map_mul, map_mul, map_inv, hx]
          have hσg : σ g = g * c.1 := eq_mul_of_inv_mul_eq hg
          have hcx : c.1 * x * c.1⁻¹ = x := by
            have hcomm := Subgroup.mem_centralizer_iff.mp c.2 x rfl
            calc c.1 * x * c.1⁻¹ = x * c.1 * c.1⁻¹ := by rw [hcomm]
              _ = x := mul_inv_cancel_right x c.1
          rw [hσg, mul_inv_rev]
          calc g * c.1 * x * (c.1⁻¹ * g⁻¹) = g * (c.1 * x * c.1⁻¹) * g⁻¹ := by group
            _ = g * x * g⁻¹ := by rw [hcx]
        Quotient.mk (fixedConjClassSetoid σ x) ⟨g * x * g⁻¹, hfix, g, rfl⟩)
      (by
        rintro c₁ c₂ ⟨h, hh⟩
        apply Quotient.sound
        let g₁ := (hlang c₁.1).choose
        let g₂ := (hlang c₂.1).choose
        have hg₁ : g₁⁻¹ * σ g₁ = c₁.1 := (hlang c₁.1).choose_spec
        have hg₂ : g₂⁻¹ * σ g₂ = c₂.1 := (hlang c₂.1).choose_spec
        -- `f := g₂ * h⁻¹ * g₁⁻¹` lies in `G^σ` and conjugates `g₁ x g₁⁻¹` to `g₂ x g₂⁻¹`
        have hf_fix : g₂ * h.1⁻¹ * g₁⁻¹ ∈ fixedSubgroup σ := by
          rw [mem_fixedSubgroup_iff, map_mul, map_mul, map_inv, map_inv]
          have hσ1 : σ g₁ = g₁ * c₁.1 := eq_mul_of_inv_mul_eq hg₁
          have hσ2 : σ g₂ = g₂ * c₂.1 := eq_mul_of_inv_mul_eq hg₂
          rw [hσ1, hσ2, hh]
          group
        refine ⟨⟨g₂ * h.1⁻¹ * g₁⁻¹, hf_fix⟩, ?_⟩
        have hhx : h.1⁻¹ * x * h.1 = x := by
          have hcomm := Subgroup.mem_centralizer_iff.mp h.2 x rfl
          calc h.1⁻¹ * x * h.1 = h.1⁻¹ * (x * h.1) := mul_assoc _ _ _
            _ = h.1⁻¹ * (h.1 * x) := by rw [hcomm]
            _ = x := inv_mul_cancel_left h.1 x
        change g₂ * h.1⁻¹ * g₁⁻¹ * (g₁ * x * g₁⁻¹) * (g₂ * h.1⁻¹ * g₁⁻¹)⁻¹ = g₂ * x * g₂⁻¹
        calc g₂ * h.1⁻¹ * g₁⁻¹ * (g₁ * x * g₁⁻¹) * (g₂ * h.1⁻¹ * g₁⁻¹)⁻¹
            = g₂ * (h.1⁻¹ * x * h.1) * g₂⁻¹ := by group
          _ = g₂ * x * g₂⁻¹ := by rw [hhx])
  refine ⟨toFun, invFun, ?_, ?_⟩
  · -- `invFun (toFun [y]) = [y]`
    intro q
    induction q using Quotient.inductionOn with
    | h y =>
      apply Quotient.sound
      let g₁ := y.2.2.choose
      have hg₁ : g₁ * x * g₁⁻¹ = y.1 := y.2.2.choose_spec
      let c : C := ⟨g₁⁻¹ * σ g₁, hc_mem y.2.1 hg₁⟩
      let g₂ := (hlang c.1).choose
      have hg₂ : g₂⁻¹ * σ g₂ = g₁⁻¹ * σ g₁ := (hlang c.1).choose_spec
      -- `f := g₁ * g₂⁻¹` lies in `G^σ` and conjugates `g₂ x g₂⁻¹` to `g₁ x g₁⁻¹ = y`
      have hf_fix : g₁ * g₂⁻¹ ∈ fixedSubgroup σ := by
        rw [mem_fixedSubgroup_iff, map_mul, map_inv]
        have hσ2 : σ g₂ = g₂ * (g₁⁻¹ * σ g₁) := eq_mul_of_inv_mul_eq hg₂
        rw [hσ2]; group
      refine ⟨⟨g₁ * g₂⁻¹, hf_fix⟩, ?_⟩
      change g₁ * g₂⁻¹ * (g₂ * x * g₂⁻¹) * (g₁ * g₂⁻¹)⁻¹ = y.1
      rw [← hg₁]; group
  · -- `toFun (invFun [c]) = [c]`
    intro q
    induction q using Quotient.inductionOn with
    | h c =>
      apply Quotient.sound
      let g₁ := (hlang c.1).choose
      have hg₁ : g₁⁻¹ * σ g₁ = c.1 := (hlang c.1).choose_spec
      let y : FixedConjClass σ x := ⟨g₁ * x * g₁⁻¹, by
        rw [mem_fixedSubgroup_iff, map_mul, map_mul, map_inv, hx]
        have hσg : σ g₁ = g₁ * c.1 := eq_mul_of_inv_mul_eq hg₁
        have hcx : c.1 * x * c.1⁻¹ = x := by
          have hcomm := Subgroup.mem_centralizer_iff.mp c.2 x rfl
          calc c.1 * x * c.1⁻¹ = x * c.1 * c.1⁻¹ := by rw [hcomm]
            _ = x := mul_inv_cancel_right x c.1
        rw [hσg, mul_inv_rev]
        calc g₁ * c.1 * x * (c.1⁻¹ * g₁⁻¹) = g₁ * (c.1 * x * c.1⁻¹) * g₁⁻¹ := by group
          _ = g₁ * x * g₁⁻¹ := by rw [hcx],
        g₁, rfl⟩
      let g₂ := y.2.2.choose
      have hg₂ : g₂ * x * g₂⁻¹ = g₁ * x * g₁⁻¹ := y.2.2.choose_spec
      -- `h := g₂⁻¹ * g₁ ∈ C_G(x)` twists `g₂⁻¹ σ g₂` to `g₁⁻¹ σ g₁ = c`
      have hhC : g₂⁻¹ * g₁ ∈ C := by
        rw [Subgroup.mem_centralizer_iff]
        intro m hm
        rw [Set.mem_singleton_iff.mp hm]
        have h2 := congrArg (fun u => g₂⁻¹ * u * g₁) hg₂
        simpa [mul_assoc] using h2
      refine ⟨⟨g₂⁻¹ * g₁, hhC⟩, ?_⟩
      change c.1 = (g₂⁻¹ * g₁)⁻¹ * (g₂⁻¹ * σ g₂) * σ (g₂⁻¹ * g₁)
      rw [map_mul, map_inv, ← hg₁]
      group

/-- If `E₁, E₂ ≤ G^σ` are `G`-conjugate (`E₂ = g E₁ g⁻¹`) and the Lang map of `σ` is surjective on
the normaliser `N_G(E₁)` (hypothesis `hN_lang`), then `E₁` and `E₂` are `G^σ`-conjugate. Abstract
group theory with the surjectivity as a hypothesis; the Lang–Steinberg theorem is not proved. -/
theorem fixed_subgroup_conj_of_normaliser_langMap_surjective (σ : G →* G)
    {E₁ E₂ : Subgroup G}
    (hE₁ : E₁ ≤ fixedSubgroup σ) (hE₂ : E₂ ≤ fixedSubgroup σ)
    (hconj : ∃ g : G, conjSubgroup g E₁ = E₂)
    (hN_lang : ∀ n ∈ Subgroup.normalizer (E₁ : Set G),
      ∃ z ∈ Subgroup.normalizer (E₁ : Set G), z⁻¹ * σ z = n) :
    ∃ f ∈ fixedSubgroup σ, conjSubgroup f E₁ = E₂ := by
  obtain ⟨g, hg⟩ := hconj
  -- Show `g⁻¹ * σ g ∈ N_G(E₁)`
  have hn_mem : g⁻¹ * σ g ∈ Subgroup.normalizer (E₁ : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      have hgx : g * x * g⁻¹ ∈ E₂ := by
        rw [← hg, mem_conjSubgroup_iff]; simpa [mul_assoc] using hx
      have hσgx : σ (g * x * g⁻¹) = g * x * g⁻¹ := hE₂ hgx
      have hσx : σ x = x := hE₁ hx
      rw [map_mul, map_mul, map_inv, hσx] at hσgx
      have hconj_eq : g⁻¹ * (σ g * x * (σ g)⁻¹) * g = x := by
        rw [hσgx]; group
      have heq : (g⁻¹ * σ g) * x * (g⁻¹ * σ g)⁻¹ = x := by
        calc (g⁻¹ * σ g) * x * (g⁻¹ * σ g)⁻¹
            = g⁻¹ * (σ g * x * (σ g)⁻¹) * g := by group
          _ = x := hconj_eq
      rwa [heq]
    · intro hx
      -- Symmetric: apply `g · (-) · g⁻¹`
      have h1 : σ g * x * (σ g)⁻¹ ∈ E₂ := by
        have hmem : g * ((g⁻¹ * σ g) * x * (g⁻¹ * σ g)⁻¹) * g⁻¹ ∈ E₂ := by
          rw [← hg, mem_conjSubgroup_iff]; simpa [mul_assoc] using hx
        have heq : g * ((g⁻¹ * σ g) * x * (g⁻¹ * σ g)⁻¹) * g⁻¹ = σ g * x * (σ g)⁻¹ := by group
        rwa [heq] at hmem
      -- `h1` says `σ g * x * (σ g)⁻¹ ∈ E₂ ≤ G^σ`; even simpler: show `g⁻¹ * σ g` maps `E₁`
      -- into `E₁` and `(g⁻¹ * σ g)⁻¹ = (σ g)⁻¹ * g` also maps `E₁` into `E₁`
      have hsymm : ∀ y ∈ E₁, (g⁻¹ * σ g)⁻¹ * y * (g⁻¹ * σ g) ∈ E₁ := by
        intro y hy
        have hgy : g * y * g⁻¹ ∈ E₂ := by
          rw [← hg, mem_conjSubgroup_iff]; simpa [mul_assoc] using hy
        have hσgy : σ (g * y * g⁻¹) = g * y * g⁻¹ := hE₂ hgy
        have hσy : σ y = y := hE₁ hy
        rw [map_mul, map_mul, map_inv, hσy] at hσgy
        have heq : (g⁻¹ * σ g)⁻¹ * y * (g⁻¹ * σ g) = y := by
          have h2 := congrArg (fun u => (σ g)⁻¹ * u * σ g) hσgy
          have h3 : (σ g)⁻¹ * (g * y * g⁻¹) * σ g = y := by
            simpa [mul_assoc] using h2.symm
          calc (g⁻¹ * σ g)⁻¹ * y * (g⁻¹ * σ g) = (σ g)⁻¹ * (g * y * g⁻¹) * σ g := by group
            _ = y := h3
        rwa [heq]
      have hy := hsymm _ hx
      simpa [mul_assoc] using hy
  obtain ⟨z, hzN, hz_eq⟩ := hN_lang (g⁻¹ * σ g) hn_mem
  let f : G := g * z⁻¹
  have hf_fix : f ∈ fixedSubgroup σ := by
    rw [mem_fixedSubgroup_iff]
    change σ (g * z⁻¹) = g * z⁻¹
    rw [map_mul, map_inv]
    have hσg : σ g = g * (z⁻¹ * σ z) := eq_mul_of_inv_mul_eq hz_eq.symm
    rw [hσg]; group
  refine ⟨f, hf_fix, ?_⟩
  rw [← hg]
  ext y
  rw [mem_conjSubgroup_iff, mem_conjSubgroup_iff]
  change (g * z⁻¹)⁻¹ * y * (g * z⁻¹) ∈ E₁ ↔ g⁻¹ * y * g ∈ E₁
  have heq : (g * z⁻¹)⁻¹ * y * (g * z⁻¹) = z * (g⁻¹ * y * g) * z⁻¹ := by group
  rw [heq]
  exact (Subgroup.mem_normalizer_iff.mp hzN (g⁻¹ * y * g)).symm

end LangSteinberg

end GroupScheme

end AlgebraicGeometry
