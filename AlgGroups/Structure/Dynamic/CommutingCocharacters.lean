import AlgGroups.Structure.Dynamic.DynamicScheme
import AlgGroups.Structure.Dynamic.RParabolic
import AlgGroups.Foundations.SubgroupOrder

/-!
# Commuting cocharacters (Bate–Martin–Röhrle, Lemma 6.2)

Let `R` be a commutative ring, `A` a commutative Hopf algebra over `R` of finite type as an
`R`-algebra, and `G = Spec A`. Let `T` be a closed subgroup scheme of `G` whose underlying group
scheme is commutative (for instance a torus), and let `c, d : 𝔾ₘ ⟶ T` be cocharacters of `T`.
Write `λ`, `μ`, `ν_m` for the images in `Y(G)` of `c`, `d`, `m • c + d`, so that
`ν_m(t) = λ(t)ᵐ μ(t)`. This is the situation of

> Bate, Martin, Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005),
> Lemma 6.2: if `λ(k*)` and `μ(k*)` commute, then for all sufficiently large `m`,
> `P_{mλ+μ} = P_μ(L_λ) ⋉ R_u(P_λ)` and `L_{mλ+μ} = L_μ(L_λ)`; in particular
> `P_{mλ+μ} ⊆ P_λ`.

Here `P`, `L`, `R_u` are the dynamic subgroup schemes of `DynamicScheme.lean`. No field hypothesis
is needed: all statements are proved over an arbitrary commutative ring `R`, scheme-theoretically
(as statements about the ideals `dynamicParabolicIdeal`, `dynamicLeviIdeal`,
`dynamicUnipotentIdeal`) and on `R`-points.

## Main statements

For a single `m₀` (depending on `T`, `c`, `d`), every `m ≥ m₀` satisfies:

* `exists_nat_forall_dynamicLeviIdeal_eq`: `I_L(ν_m) = I_L(λ) + I_L(μ)`, i.e. scheme-theoretically
  `L_{mλ+μ} = L_λ ∩ L_μ`; and `exists_nat_forall_dynamicLevi_eq` on `R`-points.
* `exists_nat_forall_dynamicParabolicIdeal_le`: `I_P(λ) ≤ I_P(ν_m)` (that is, `P_{mλ+μ} ⊆ P_λ`) and
  `I_U(ν_m) ≤ I_U(λ)` (that is, `R_u(P_λ) ⊆ R_u(P_{mλ+μ})`); and
  `exists_nat_forall_dynamicParabolic_le` on `R`-points.
* `exists_nat_forall_mem_dynamicParabolic_iff`: a point `p ∈ G(R)` lies in `P_{ν_m}` if and only if
  it lies in `P_λ` and its limit along `λ` (`limitMap`) lies in `P_μ`.
* `exists_nat_forall_dynamicParabolic_eq`: `P_{ν_m} = (P_μ ∩ L_λ) · R_u(P_λ)` on `R`-points; the
  product is semidirect, `L_λ ∩ R_u(P_λ) = 1` and `R_u(P_λ)` is normal in `P_λ`
  (`dynamicLevi_inf_dynamicUnipotent`, `dynamicUnipotent_normal_in_parabolic`).
* `exists_nat_forall_lemma_6_2_i`: all of the above with the same `m₀`.

## Method

There are no tori, roots or weights in the proof; everything is bookkeeping with the coefficient
operators `γ_n = dynCoeff R c n`, where `c(t) a c(t)⁻¹ = ∑ₙ tⁿ γ_n(a)`.

1. `cEval c B u` is the point `c(u) ∈ G(B)`, for a unit `u ∈ Bˣ`; it is a monoid homomorphism in
   `u`, and `orbitHom` is conjugation by `cEval c (B[t, t⁻¹]) t`.
2. `twoOrbit c d` is the `c`-orbit of the `d`-orbit of the identity, an algebra map
   `A → A[s⁻¹, s][t⁻¹, t]`. Its coefficients are `γ^d_j γ^c_i` (`twoOrbit_coeff`). Swapping the two
   variables, and using that `c(u)` and `d(v)` commute because they come from the commutative
   group scheme `T`, gives `γ^c_i γ^d_j = γ^d_j γ^c_i` (`dynCoeff_comm`).
   Specialising `s ↦ tᵐ` gives `γ^ν_n = ∑_{m i + j = n} γ^d_j γ^c_i` (`dynCoeff_eq_sum`).
3. Let `S` be a finite generating set of `A` as an `R`-algebra, and `M` a bound for the `d`-weights
   `j` with `γ^d_j γ^c_i x ≠ 0` for `x ∈ S`. For `m > 2 M`, the sum above has at most one nonzero
   term on each `x ∈ S` (`dynCoeff_nu_of_biCoeff`, `dynCoeff_nu_cases`).
4. A multiplicativity argument (`cone_mem`) shows that an ideal containing the relevant coefficients
   of the generators contains the coefficients of all of `A`. This identifies, for `m > 2 M`,
   `I_P(ν) = (γ^d_j γ^c_i a : (i, j) < 0 lexicographically)` and
   `I_L(ν) = (γ^d_j γ^c_i a : (i, j) ≠ 0)`, from which all statements follow.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

-- Auxiliary definitions and lemmas, and the versions of the main theorems for arbitrary
-- cocharacters `c`, `d`, `ν` of `G` satisfying `IsComb` and `CocharsCommute`.
namespace CommutingCocharacters

/-! ### The points `c(u)` of a cocharacter -/

section Eval

variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]

/-- The point `c(u) ∈ G(B)` of `G = Spec A` attached to a cocharacter `c` and a unit `u ∈ Bˣ`, as an
element of the convolution group `WithConv (A →ₐ[R] B)`. It is a monoid homomorphism in `u`. -/
noncomputable def cEval (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (B : Type u) [CommRing B] [Algebra R B] : Bˣ →* WithConv (A →ₐ[R] B) :=
  (affinePointsEquiv (R := R) (A := A) (T := B)).symm.toMonoidHom.comp
    (Cocharacter.evalPoints R c B)

/-- `c(u)` is the pushforward along `T 1 ↦ u` of the comorphism of `c`. -/
lemma cEval_eq_convPost (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (B : Type u) [CommRing B] [Algebra R B] (u : Bˣ) :
    cEval R c B u = convPost R A (GmHopf.evalUnit R u) (WithConv.toConv (cocharAlg R c)) := by
  rw [convPost, cEval]
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    mapMulEquiv_cocharAlg]
  congr 1

/-- The comorphism of `c(u)` is `A → R[t, t⁻¹] → B`, `t ↦ u`. -/
lemma cEval_ofConv (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (B : Type u) [CommRing B] [Algebra R B] (u : Bˣ) :
    (cEval R c B u).ofConv = (GmHopf.evalUnit R u).comp (cocharAlg R c) := by
  rw [cEval_eq_convPost, convPost_apply]

/-- Naturality of `c(u)` in the base ring: `φ(c(u)) = c(φ(u))`. -/
lemma cEval_natural (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    {C C' : Type u} [CommRing C] [CommRing C'] [Algebra R C] [Algebra R C']
    (φ : C →ₐ[R] C') (u : Cˣ) :
    convPost R A φ (cEval R c C u) = cEval R c C' (Units.map (φ : C →* C') u) := by
  apply WithConv.ofConv_injective
  rw [cEval_ofConv]
  have : φ.comp (GmHopf.evalUnit R u) = GmHopf.evalUnit R (Units.map (φ : C →* C') u) := by
    apply GmHopf.algHom_ext R
    simp
  rw [← this, AlgHom.comp_assoc]
  rw [cEval_eq_convPost, convPost_comp, convPost_apply]
  rfl

/-- The point `cocharT R T c` of `DynamicScheme.lean` is `c(t)` over `T[t, t⁻¹]`. -/
lemma cocharT_eq (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (T : Type u) [CommRing T] [Algebra R T] :
    cocharT R T c = cEval R c (GmHopf T) (GmHopf.TUnit T) := by
  apply WithConv.ofConv_injective
  rw [cEval_ofConv, cocharT]
  have : laurentMap R (Algebra.ofId R T) = GmHopf.evalUnit R (GmHopf.TUnit T) := by
    apply GmHopf.algHom_ext R
    rw [GmHopf.evalUnit_T]
    change laurentMap R (Algebra.ofId R T) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)) = _
    rw [laurentMap, AddMonoidAlgebra.mapAlgHom_single, map_one]
    simp [GmHopf.TUnit]
  rw [this]

end Eval

section TwoVar

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- The outer variable `t` of `A[s^±][t^±]` as a unit. The outer variable is the one used by the
first cocharacter in `twoOrbit`. -/
noncomputable def varOut : (GmHopf (GmHopf A))ˣ := GmHopf.TUnit (GmHopf A)

/-- The inner variable `s` of `A[s^±][t^±]` as a unit. The inner variable is the one used by the
second cocharacter in `twoOrbit`. -/
noncomputable def varIn : (GmHopf (GmHopf A))ˣ :=
  Units.map ((laurentConst R (GmHopf A) : GmHopf A →ₐ[R] GmHopf (GmHopf A)) :
    GmHopf A →* GmHopf (GmHopf A)) (GmHopf.TUnit A)

/-- The identity of `G(A)` pushed into `G(A[s^±][t^±])`. -/
noncomputable def idTwo : WithConv (A →ₐ[R] GmHopf (GmHopf A)) :=
  convPost R A ((laurentConst R (GmHopf A)).comp (laurentConst R A))
    (WithConv.toConv (AlgHom.id R A))

variable {R A}

/-- The iterated orbit `c(t) d(s) g d(s)⁻¹ c(t)⁻¹`, computed as the `c`-orbit of the `d`-orbit. -/
noncomputable def twoOrbit (c d : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    WithConv (A →ₐ[R] GmHopf (GmHopf A)) :=
  orbitHom R (GmHopf A) c (orbitHom R A d (WithConv.toConv (AlgHom.id R A)))

/-- The coefficient of `t ^ i s ^ j` in `twoOrbit c d (a)` is `γ^d_j γ^c_i a`. -/
lemma twoOrbit_coeff (c d : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) (a : A) (i j : ℤ) :
    (((twoOrbit c d).ofConv a).coeff i).coeff j = dynCoeff R d j (dynCoeff R c i a) := by
  unfold twoOrbit
  rw [orbitHom_coeff]
  rfl

/-- `twoOrbit c d` is the conjugate of the identity by `c(t) d(s)`. -/
lemma twoOrbit_eq (c d : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    twoOrbit c d = (cEval R c _ (varOut A) * cEval R d _ (varIn R A)) * idTwo R A *
      (cEval R c _ (varOut A) * cEval R d _ (varIn R A))⁻¹ := by
  unfold twoOrbit
  conv_lhs => rw [orbitHom]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [orbitHom]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv, convPost_comp, cocharT_eq]
  rw [cEval_natural]
  simp only [varOut, varIn, idTwo, mul_inv_rev, mul_assoc]

/-- Swapping the two Laurent variables of `A[s^±][t^±]`. -/
noncomputable def swapTwo : GmHopf (GmHopf A) ≃ₐ[R] GmHopf (GmHopf A) :=
  AddMonoidAlgebra.commAlgEquiv R

lemma swapTwo_single (i j : ℤ) (b : A) :
    swapTwo (R := R) (A := A) (AddMonoidAlgebra.single i (AddMonoidAlgebra.single j b)) =
      AddMonoidAlgebra.single j (AddMonoidAlgebra.single i b) :=
  AddMonoidAlgebra.commAlgEquiv_single_single ..

lemma swapTwo_coeff (z : GmHopf (GmHopf A)) (i j : ℤ) :
    ((swapTwo (R := R) z).coeff j).coeff i = (z.coeff i).coeff j := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i₀ w =>
    induction w using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [AddMonoidAlgebra.single_add, map_add]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hx hy ⊢
      rw [hx, hy]
    | single j₀ b =>
      rw [swapTwo_single]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hi : i₀ = i <;> by_cases hj : j₀ = j <;>
        simp only [hi, hj, ite_true, ite_false, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, AddMonoidAlgebra.coeff_zero] <;> simp

lemma swapTwo_varOut :
    Units.map ((swapTwo (R := R) (A := A) : GmHopf (GmHopf A) →ₐ[R] GmHopf (GmHopf A)) :
      GmHopf (GmHopf A) →* GmHopf (GmHopf A)) (varOut A) = varIn R A := by
  apply Units.ext
  change swapTwo (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : GmHopf A)) =
    AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (1 : ℤ) (1 : A))
  rw [show (1 : GmHopf A) = AddMonoidAlgebra.single (0 : ℤ) (1 : A) from rfl, swapTwo_single]

lemma swapTwo_varIn :
    Units.map ((swapTwo (R := R) (A := A) : GmHopf (GmHopf A) →ₐ[R] GmHopf (GmHopf A)) :
      GmHopf (GmHopf A) →* GmHopf (GmHopf A)) (varIn R A) = varOut A := by
  apply Units.ext
  change swapTwo (R := R)
      (AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (1 : ℤ) (1 : A))) =
    AddMonoidAlgebra.single (1 : ℤ) (1 : GmHopf A)
  rw [swapTwo_single]
  rfl

lemma convPost_swapTwo_idTwo :
    convPost R A (swapTwo (R := R) (A := A) : GmHopf (GmHopf A) →ₐ[R] GmHopf (GmHopf A))
      (idTwo R A) = idTwo R A := by
  rw [idTwo, convPost_comp]
  have : (swapTwo (R := R) (A := A) : GmHopf (GmHopf A) →ₐ[R] GmHopf (GmHopf A)).comp
      ((laurentConst R (GmHopf A)).comp (laurentConst R A)) =
      (laurentConst R (GmHopf A)).comp (laurentConst R A) := by
    apply AlgHom.ext
    intro a
    change swapTwo (R := R)
      (AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) a)) = _
    rw [swapTwo_single]
    rfl
  rw [this]

/-- The cocharacters `c` and `d` commute in the strong sense that the points `c(u)` and `d(v)` of
`G(B)` commute, for every `R`-algebra `B` and all units `u, v ∈ Bˣ`. -/
def CocharsCommute (c d : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] (u v : Bˣ),
    cEval R c B u * cEval R d B v = cEval R d B v * cEval R c B u

lemma convPost_swapTwo_twoOrbit (c d : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (hcomm : CocharsCommute c d) :
    convPost R A (swapTwo (R := R) (A := A) : GmHopf (GmHopf A) →ₐ[R] GmHopf (GmHopf A))
      (twoOrbit c d) = twoOrbit d c := by
  rw [twoOrbit_eq, twoOrbit_eq, map_mul, map_mul, map_inv, map_mul, cEval_natural, cEval_natural,
    swapTwo_varOut, swapTwo_varIn, convPost_swapTwo_idTwo, hcomm]

/-- Commuting cocharacters give commuting coefficient operators:
`γ^d_j γ^c_i = γ^c_i γ^d_j`. -/
lemma dynCoeff_comm (c d : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (hcomm : CocharsCommute c d) (i j : ℤ) (a : A) :
    dynCoeff R d j (dynCoeff R c i a) = dynCoeff R c i (dynCoeff R d j a) := by
  have h := congrArg (fun w => ((w.ofConv a).coeff j).coeff i)
    (convPost_swapTwo_twoOrbit c d hcomm)
  simp only [convPost_ofConv_apply] at h
  change ((swapTwo (R := R) ((twoOrbit c d).ofConv a)).coeff j).coeff i = _ at h
  rw [swapTwo_coeff, twoOrbit_coeff, twoOrbit_coeff] at h
  exact h

/-- The specialisation of `A[s^±][t^±]` to `A[u^±]` sending the outer variable `t` to `u ^ m` and
the inner variable `s` to `u`. It turns `c(t) d(s)` into `c(u) ^ m d(u)`. -/
noncomputable def specTwo (m : ℕ) : GmHopf (GmHopf A) →ₐ[R] GmHopf A :=
  (GmHopf.evalUnit (GmHopf A) ((GmHopf.TUnit A) ^ m)).restrictScalars R

lemma specTwo_const (m : ℕ) (w : GmHopf A) :
    specTwo (R := R) m (laurentConst R (GmHopf A) w) = w := by
  have : laurentConst R (GmHopf A) w = algebraMap (GmHopf A) (GmHopf (GmHopf A)) w := by
    simp [laurentConst]
  rw [this]
  exact (GmHopf.evalUnit (GmHopf A) ((GmHopf.TUnit A) ^ m)).commutes w

lemma specTwo_varOut (m : ℕ) :
    Units.map ((specTwo (R := R) (A := A) m : GmHopf (GmHopf A) →ₐ[R] GmHopf A) :
      GmHopf (GmHopf A) →* GmHopf A) (varOut A) = (GmHopf.TUnit A) ^ m := by
  apply Units.ext
  change GmHopf.evalUnit (GmHopf A) ((GmHopf.TUnit A) ^ m) (LaurentPolynomial.T (1 : ℤ)) = _
  rw [GmHopf.evalUnit_T, zpow_one]

lemma specTwo_varIn (m : ℕ) :
    Units.map ((specTwo (R := R) (A := A) m : GmHopf (GmHopf A) →ₐ[R] GmHopf A) :
      GmHopf (GmHopf A) →* GmHopf A) (varIn R A) = GmHopf.TUnit A := by
  apply Units.ext
  exact specTwo_const (R := R) m _

lemma TUnit_zpow (k : ℤ) :
    (((GmHopf.TUnit A) ^ k : (GmHopf A)ˣ) : GmHopf A) = LaurentPolynomial.T k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl

lemma specTwo_single (m : ℕ) (i : ℤ) (w : GmHopf A) :
    specTwo (R := R) m (AddMonoidAlgebra.single i w) = w * LaurentPolynomial.T ((m : ℤ) * i) := by
  have h1 : (AddMonoidAlgebra.single i w : GmHopf (GmHopf A)) =
      laurentConst R (GmHopf A) w * LaurentPolynomial.T i := by
    change _ = AddMonoidAlgebra.single (0 : ℤ) w * AddMonoidAlgebra.single (i : ℤ) (1 : GmHopf A)
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [h1, map_mul, specTwo_const]
  congr 1
  change GmHopf.evalUnit (GmHopf A) ((GmHopf.TUnit A) ^ m) (LaurentPolynomial.T i) = _
  rw [GmHopf.evalUnit_T, ← zpow_natCast, ← zpow_mul, TUnit_zpow]

/-- The coefficient of `u ^ n` in `specTwo m z` is `∑ᵢ (z.coeff i).coeff (n - m i)`. -/
lemma specTwo_coeff (m : ℕ) (z : GmHopf (GmHopf A)) (n : ℤ) :
    (specTwo (R := R) m z).coeff n = z.coeff.sum (fun i w => w.coeff (n - m * i)) := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro i; simp
    · intro i w₁ w₂; simp [sub_eq_add_neg]
  | single i w =>
    rw [specTwo_single, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    change (w * AddMonoidAlgebra.single ((m : ℤ) * i) (1 : A)).coeff n = _
    rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]

lemma convPost_specTwo_idTwo (m : ℕ) :
    convPost R A (specTwo (R := R) (A := A) m) (idTwo R A) =
      convPost R A (laurentConst R A) (WithConv.toConv (AlgHom.id R A)) := by
  rw [idTwo, convPost_comp]
  have : (specTwo (R := R) (A := A) m).comp
      ((laurentConst R (GmHopf A)).comp (laurentConst R A)) = laurentConst R A := by
    apply AlgHom.ext
    intro a
    exact specTwo_const (R := R) m _
  rw [this]

variable (R) in
/-- `nu` is `m • c + d`: for every `R`-algebra `B` and unit `u ∈ Bˣ`, `ν(u) = c(u) ^ m d(u)`. -/
def IsComb (c d nu : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) (m : ℕ) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] (u : Bˣ),
    cEval R nu B u = cEval R c B u ^ m * cEval R d B u

/-- The orbit of a cocharacter `ν = m • c + d` is the specialisation of the two-variable orbit
sending `t ↦ u ^ m` and `s ↦ u`. -/
lemma convPost_specTwo_twoOrbit (c d nu : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) (m : ℕ)
    (hn : IsComb R c d nu m) :
    convPost R A (specTwo (R := R) (A := A) m) (twoOrbit c d) =
      orbitHom R A nu (WithConv.toConv (AlgHom.id R A)) := by
  rw [twoOrbit_eq, map_mul, map_mul, map_inv, map_mul, cEval_natural, cEval_natural,
    specTwo_varOut, specTwo_varIn, convPost_specTwo_idTwo, map_pow,
    ← hn (GmHopf A) (GmHopf.TUnit A)]
  rw [orbitHom]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, cocharT_eq]

/-- For `ν = m • c + d`: `γ^ν_n a = ∑ᵢ γ^d_{n - m i} γ^c_i a`, the sum over the support of the
`t`-expansion of the two-variable orbit of `a`. -/
lemma dynCoeff_eq_sum (c d nu : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) (m : ℕ)
    (hn : IsComb R c d nu m) (a : A) (n : ℤ) :
    dynCoeff R nu n a =
      ∑ i ∈ ((twoOrbit c d).ofConv a).coeff.support,
        dynCoeff R d (n - m * i) (dynCoeff R c i a) := by
  have h := congrArg (fun w => (w.ofConv a).coeff n) (convPost_specTwo_twoOrbit c d nu m hn)
  simp only [convPost_ofConv_apply] at h
  rw [specTwo_coeff] at h
  change _ = dynCoeff R nu n a at h
  rw [← h]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun i _ => ?_
  exact twoOrbit_coeff c d a i _

end TwoVar

section Basic

variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))

/-- `γ_n` is additive. -/
lemma dynCoeff_add (n : ℤ) (a b : A) :
    dynCoeff R c n (a + b) = dynCoeff R c n a + dynCoeff R c n b := by
  simp [dynCoeff]

/-- `γ_n 0 = 0`. -/
lemma dynCoeff_zero_elt (n : ℤ) : dynCoeff R c n (0 : A) = 0 := by
  simp [dynCoeff]

/-- `dynCoeff` as an additive map. -/
noncomputable def dynCoeffHom (n : ℤ) : A →+ A where
  toFun := dynCoeff R c n
  map_zero' := dynCoeff_zero_elt R c n
  map_add' := dynCoeff_add R c n

/-- `γ_n` of a scalar: the constant `r` has weight `0`. -/
lemma dynCoeff_algebraMap (n : ℤ) (r : R) :
    dynCoeff R c n (algebraMap R A r) = if n = 0 then algebraMap R A r else 0 := by
  unfold dynCoeff
  rw [AlgHom.commutes]
  have : algebraMap R (GmHopf A) r = AddMonoidAlgebra.single (0 : ℤ) (algebraMap R A r) := by
    simp
  rw [this, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : n = 0
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Evaluation at `t = 1` is the sum of the coefficients. -/
lemma evalOneT_eq_sum (T : Type u) [CommRing T] [Algebra R T] (z : GmHopf T) :
    evalOneT R T z = z.coeff.sum (fun _ w => w) := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, hx, hy, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro i; rfl
    · intro i w₁ w₂; rfl
  | single i w =>
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
    have h1 : (AddMonoidAlgebra.single i w : GmHopf T) =
        laurentConst R T w * LaurentPolynomial.T i := by
      change _ = AddMonoidAlgebra.single (0 : ℤ) w * AddMonoidAlgebra.single (i : ℤ) (1 : T)
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [h1, map_mul]
    have h2 : evalOneT R T (laurentConst R T w) = w := AlgHom.congr_fun (evalOneT_comp_const R T) w
    have h3 : evalOneT R T (LaurentPolynomial.T i) = 1 := by
      change GmHopf.evalUnit T (1 : Tˣ) (LaurentPolynomial.T i) = 1
      rw [GmHopf.evalUnit_T]; simp
    rw [h2, h3, mul_one]

/-- The coefficients of the orbit sum to the identity. -/
lemma sum_dynCoeff (a : A) :
    ∑ n ∈ ((univOrbit R c) a).coeff.support, dynCoeff R c n a = a := by
  have h := congrArg (fun w => w.ofConv a)
    (convPost_evalOneT_orbitHom R A c (WithConv.toConv (AlgHom.id R A)))
  simp only [convPost_ofConv_apply] at h
  change evalOneT R A ((univOrbit R c) a) = a at h
  rw [evalOneT_eq_sum] at h
  exact h

/-- The counit kills all `γ_n a` with `n ≠ 0`, and `ε (γ₀ a) = ε a`. -/
lemma counit_dynCoeff (n : ℤ) (a : A) :
    Coalgebra.counit (R := R) (dynCoeff R c n a) =
      if n = 0 then Coalgebra.counit (R := R) a else 0 := by
  have h := orbitHom_coeff R R c (1 : WithConv (A →ₐ[R] R)) a n
  have h1 : (orbitHom R R c (1 : WithConv (A →ₐ[R] R))) = 1 := map_one _
  rw [h1] at h
  have h2 : (WithConv.ofConv (1 : WithConv (A →ₐ[R] GmHopf R))) a =
      algebraMap R (GmHopf R) (Coalgebra.counit (R := R) a) := rfl
  have h3 : (WithConv.ofConv (1 : WithConv (A →ₐ[R] R))) (dynCoeff R c n a) =
      Coalgebra.counit (R := R) (dynCoeff R c n a) := rfl
  rw [h2, h3] at h
  rw [← h]
  have : algebraMap R (GmHopf R) (Coalgebra.counit (R := R) a) =
      AddMonoidAlgebra.single (0 : ℤ) (Coalgebra.counit (R := R) a) := by simp
  rw [this, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, Ne.symm hn]

/-- The product formula `γ_n (a b) = ∑_{p + q = n} γ_p a γ_q b`, over a finite set of pairs. -/
lemma exists_dynCoeff_mul (n : ℤ) (a b : A) :
    ∃ s : Finset (ℤ × ℤ), (∀ x ∈ s, x.1 + x.2 = n) ∧
      dynCoeff R c n (a * b) = ∑ x ∈ s, dynCoeff R c x.1 a * dynCoeff R c x.2 b := by
  classical
  refine ⟨(((univOrbit R c) a).coeff.support ×ˢ ((univOrbit R c) b).coeff.support).filter
    (fun x => x.1 + x.2 = n), fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  unfold dynCoeff
  rw [map_mul, AddMonoidAlgebra.coeff_mul, Finset.sum_filter, Finset.sum_product]
  rfl

/-- Multiplicativity in ideal-membership form for a family `e : ι → A → A`. -/
def DynMulMem {Idx : Type*} [Add Idx] (e : Idx → A → A) : Prop :=
  ∀ (J : Ideal A) (a b : A) (p : Idx),
    (∀ q r, q + r = p → e q a ∈ J ∨ e r b ∈ J) → e p (a * b) ∈ J

/-- The family `γ_n` is multiplicative in the sense of `DynMulMem`. -/
lemma mulMem_dynCoeff : DynMulMem (fun n => dynCoeff R c n (A := A)) := by
  intro J a b p h
  obtain ⟨s, hs, hsum⟩ := exists_dynCoeff_mul R c p a b
  show dynCoeff R c p (a * b) ∈ J
  rw [hsum]
  refine Ideal.sum_mem _ fun x hx => ?_
  rcases h x.1 x.2 (hs x hx) with h1 | h1
  · exact Ideal.mul_mem_right _ _ h1
  · exact Ideal.mul_mem_left _ _ h1

/-- The bi-indexed coefficient operators `π (i, j) = γ^d_j ∘ γ^c_i`. -/
noncomputable def biCoeff (c d : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) (p : ℤ × ℤ)
    (a : A) : A :=
  dynCoeff R d p.2 (dynCoeff R c p.1 a)

/-- The family `γ^d_j γ^c_i` is multiplicative in the sense of `DynMulMem`. -/
lemma mulMem_biCoeff (d : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    DynMulMem (biCoeff R c d) := by
  intro J a b p h
  obtain ⟨s, hs, hsum⟩ := exists_dynCoeff_mul R c p.1 a b
  unfold biCoeff
  rw [hsum]
  change dynCoeffHom R d p.2 _ ∈ J
  rw [map_sum]
  refine Ideal.sum_mem _ fun x hx => ?_
  refine mulMem_dynCoeff R d J _ _ p.2 fun q r hqr => ?_
  exact h (x.1, q) (x.2, r) (Prod.ext (hs x hx) hqr)

/-- If the values of a multiplicative family `e` on a generating set lie in an ideal `J` for all
indices in a set `Sig` which is closed in the sense that `p + q ∈ Sig` forces `p ∈ Sig` or
`q ∈ Sig`, and `0 ∉ Sig`, then the same holds on all of `A`. -/
lemma cone_mem {Idx : Type*} [AddCommMonoid Idx] (e : Idx → A → A)
    (hadd : ∀ p a b, e p (a + b) = e p a + e p b)
    (hone : ∀ p : Idx, p ≠ 0 → ∀ r : R, e p (algebraMap R A r) = 0)
    (hmul : DynMulMem e) (Sig : Set Idx) (h0 : (0 : Idx) ∉ Sig)
    (hSig : ∀ p q : Idx, p + q ∈ Sig → p ∈ Sig ∨ q ∈ Sig)
    (J : Ideal A) (S : Set A) (hS : Algebra.adjoin R S = ⊤)
    (hgen : ∀ x ∈ S, ∀ p ∈ Sig, e p x ∈ J) (a : A) : ∀ p ∈ Sig, e p a ∈ J := by
  have ha : a ∈ Algebra.adjoin R S := by rw [hS]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hgen x hx
  | algebraMap r =>
    intro p hp
    rw [hone p (fun h => h0 (h ▸ hp)) r]
    exact J.zero_mem
  | add x y _ _ hx hy =>
    intro p hp
    rw [hadd]
    exact J.add_mem (hx p hp) (hy p hp)
  | mul x y _ _ hx hy =>
    intro p hp
    refine hmul J x y p fun q r hqr => ?_
    rcases hSig q r (hqr ▸ hp) with h | h
    · exact Or.inl (hx q h)
    · exact Or.inr (hy r h)

end Basic



section Arith

/-- Arithmetic helper. -/
lemma mul_nonneg_aux (m : ℕ) (i : ℤ) (hi : 1 ≤ i) : (m : ℤ) ≤ m * i := by
  nlinarith [(Nat.cast_nonneg m : (0 : ℤ) ≤ m)]

/-- Arithmetic helper. -/
lemma mul_neg_aux (m : ℕ) (i : ℤ) (hi : i ≤ -1) : (m : ℤ) * i ≤ -(m : ℤ) := by
  nlinarith [(Nat.cast_nonneg m : (0 : ℤ) ≤ m)]

/-- Arithmetic helper: for `m > 2 M`, `m i + j` with `|j| ≤ M` determines `i`. -/
lemma arith_unique (m M : ℕ) (hm : 2 * M < m) (i i' j j' : ℤ) (hj : j.natAbs ≤ M)
    (hj' : j'.natAbs ≤ M) (h : (m : ℤ) * i + j = m * i' + j') : i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := mul_nonneg_aux m (i' - i) (by omega)
    have e : (m : ℤ) * (i' - i) = m * i' - m * i := by ring
    omega
  · have := mul_nonneg_aux m (i - i') (by omega)
    have e : (m : ℤ) * (i - i') = m * i - m * i' := by ring
    omega

/-- Arithmetic helper: for `m > M`, `m i + j < 0` with `|j| ≤ M` forces `(i, j)` to be
lexicographically negative. -/
lemma arith_neg (m M : ℕ) (hm : M < m) (i j : ℤ) (hj : j.natAbs ≤ M)
    (h : (m : ℤ) * i + j < 0) : i < 0 ∨ (i = 0 ∧ j < 0) := by
  rcases lt_trichotomy i 0 with hi | hi | hi
  · exact Or.inl hi
  · subst hi
    right
    refine ⟨rfl, ?_⟩
    simpa using h
  · have := mul_nonneg_aux m i (by omega)
    omega

/-- Arithmetic helper: the converse of `arith_neg`. -/
lemma arith_neg' (m M : ℕ) (hm : M < m) (i j : ℤ) (hj : j.natAbs ≤ M)
    (h : i < 0 ∨ (i = 0 ∧ j < 0)) : (m : ℤ) * i + j < 0 := by
  rcases h with h | ⟨rfl, h⟩
  · have := mul_neg_aux m i (by omega)
    omega
  · simpa using h

/-- Arithmetic helper: for `m > M`, `m i + j ≠ 0` for `(i, j) ≠ 0` with `|j| ≤ M`. -/
lemma arith_ne (m M : ℕ) (hm : M < m) (i j : ℤ) (hj : j.natAbs ≤ M) (h : i ≠ 0 ∨ j ≠ 0) :
    (m : ℤ) * i + j ≠ 0 := by
  intro h0
  by_cases hi : i = 0
  · subst hi
    rcases h with h | h
    · exact h rfl
    · apply h; simpa using h0
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · have := mul_neg_aux m i (by omega)
      omega
    · have := mul_nonneg_aux m i (by omega)
      omega

end Arith


section ZeroMul

variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))

/-- If all negative coefficients lie in `J`, then `γ₀` is multiplicative modulo `J`. -/
lemma dynCoeff_zero_mul_sub_mem (J : Ideal A)
    (hJ : ∀ (b : A) (k : ℤ), k < 0 → dynCoeff R c k b ∈ J) (a b : A) :
    dynCoeff R c 0 (a * b) - dynCoeff R c 0 a * dynCoeff R c 0 b ∈ J := by
  classical
  set S1 := ((univOrbit R c) a).coeff.support
  set S2 := ((univOrbit R c) b).coeff.support
  have hmul : dynCoeff R c 0 (a * b) = ∑ p ∈ S1, ∑ q ∈ S2,
      if p + q = 0 then dynCoeff R c p a * dynCoeff R c q b else 0 := by
    unfold dynCoeff
    rw [map_mul, AddMonoidAlgebra.coeff_mul]
    rfl
  have hE : ∑ p ∈ S1, ∑ q ∈ S2, (if p = 0 then (if q = 0 then dynCoeff R c 0 a * dynCoeff R c 0 b
      else 0) else 0) = dynCoeff R c 0 a * dynCoeff R c 0 b := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    by_cases h1 : (0 : ℤ) ∈ S1
    · by_cases h2 : (0 : ℤ) ∈ S2
      · simp [h1, h2]
      · have : dynCoeff R c 0 b = 0 := by
          rw [Finsupp.notMem_support_iff] at h2; exact h2
        simp [h1, h2, this]
    · have : dynCoeff R c 0 a = 0 := by
        rw [Finsupp.notMem_support_iff] at h1; exact h1
      simp [h1, this]
  rw [hmul, ← hE, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun q _ => ?_
  by_cases hp : p = 0
  · subst hp
    by_cases hq : q = 0
    · subst hq; simp
    · simp [hq]
  · by_cases hpq : p + q = 0
    · rw [ite_eq_left hpq, ite_eq_right hp, sub_zero]
      rcases lt_or_gt_of_ne hp with h | h
      · exact Ideal.mul_mem_right _ _ (hJ a p h)
      · exact Ideal.mul_mem_left _ _ (hJ b q (by omega))
    · simp [hp, hpq]

end ZeroMul

section Weights

variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  (c d nu : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))

/-- Bound on the `d`-weights of the elements of `S`, after taking `c`-weight components. -/
def BiBounded (S : Finset A) (M : ℕ) : Prop :=
  ∀ x ∈ S, ∀ p : ℤ × ℤ, biCoeff R c d p x ≠ 0 → p.2.natAbs ≤ M

/-- A nonzero `γ^d_j γ^c_i x` forces `i` to lie in the support of the orbit of `x`. -/
lemma mem_support_of_biCoeff_ne_zero (x : A) (i j : ℤ) (h : biCoeff R c d (i, j) x ≠ 0) :
    i ∈ ((twoOrbit c d).ofConv x).coeff.support := by
  rw [Finsupp.mem_support_iff]
  intro h0
  apply h
  have := twoOrbit_coeff c d x i j
  rw [h0] at this
  simpa [biCoeff] using this.symm

/-- Every finite set has a bound on the `d`-weights of its bi-weight components. -/
lemma exists_biBounded (S : Finset A) : ∃ M : ℕ, BiBounded R c d S M := by
  classical
  refine ⟨S.sup fun x => ((twoOrbit c d).ofConv x).coeff.support.sup fun i =>
    (((twoOrbit c d).ofConv x).coeff i).coeff.support.sup Int.natAbs, ?_⟩
  intro x hx p hp
  obtain ⟨i, j⟩ := p
  have hi := mem_support_of_biCoeff_ne_zero R c d x i j hp
  have hj : j ∈ (((twoOrbit c d).ofConv x).coeff i).coeff.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hp
    have := twoOrbit_coeff c d x i j
    rw [h0] at this
    simpa [biCoeff] using this.symm
  refine le_trans ?_ (Finset.le_sup
    (f := fun x => ((twoOrbit c d).ofConv x).coeff.support.sup fun i =>
    (((twoOrbit c d).ofConv x).coeff i).coeff.support.sup Int.natAbs) hx)
  refine le_trans ?_ (Finset.le_sup (f := fun i =>
    (((twoOrbit c d).ofConv x).coeff i).coeff.support.sup Int.natAbs) hi)
  exact Finset.le_sup (f := Int.natAbs) hj

variable {R c d nu}

/-- If `ν = m c + d` and `m` is large compared to the `d`-weights occurring on `x`,
`γ^ν_{m i + j} x = γ^d_j γ^c_i x` whenever the right-hand side is nonzero. -/
lemma dynCoeff_nu_of_biCoeff {m : ℕ} (hn : IsComb R c d nu m) {S : Finset A} {M : ℕ}
    (hB : BiBounded R c d S M) (hm : 2 * M < m) {x : A} (hx : x ∈ S) (i j : ℤ)
    (h : biCoeff R c d (i, j) x ≠ 0) :
    dynCoeff R nu (m * i + j) x = biCoeff R c d (i, j) x := by
  classical
  rw [dynCoeff_eq_sum c d nu m hn]
  rw [Finset.sum_eq_single_of_mem i (mem_support_of_biCoeff_ne_zero R c d x i j h)]
  · unfold biCoeff
    simp
  · intro i' _ hne
    by_contra hne0
    have h1 := hB x hx (i', m * i + j - m * i') hne0
    have h2 := hB x hx (i, j) h
    apply hne
    exact arith_unique m M hm i' i _ j h1 h2 (by simp)

/-- A nonzero `γ^ν_n x` comes from a nonzero `γ^d_{n - m i} γ^c_i x`. -/
lemma exists_biCoeff_of_dynCoeff_ne_zero {m : ℕ} (hn : IsComb R c d nu m) {x : A} {n : ℤ}
    (h : dynCoeff R nu n x ≠ 0) : ∃ i : ℤ, biCoeff R c d (i, n - m * i) x ≠ 0 := by
  rw [dynCoeff_eq_sum c d nu m hn] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, hi⟩

/-- For a generator `x`, each coefficient `γ^ν_n x` is zero or a `biCoeff` of the right shape. -/
lemma dynCoeff_nu_cases {m : ℕ} (hn : IsComb R c d nu m) {S : Finset A} {M : ℕ}
    (hB : BiBounded R c d S M) (hm : 2 * M < m) {x : A} (hx : x ∈ S) (n : ℤ) :
    dynCoeff R nu n x = 0 ∨ ∃ i j : ℤ, n = m * i + j ∧ biCoeff R c d (i, j) x ≠ 0 ∧
      j.natAbs ≤ M ∧ dynCoeff R nu n x = biCoeff R c d (i, j) x := by
  by_cases h : dynCoeff R nu n x = 0
  · exact Or.inl h
  · right
    obtain ⟨i, hi⟩ := exists_biCoeff_of_dynCoeff_ne_zero hn h
    refine ⟨i, n - m * i, by ring, hi, hB x hx (i, n - m * i) hi, ?_⟩
    have := dynCoeff_nu_of_biCoeff hn hB hm hx i (n - m * i) hi
    rw [← this]
    congr 1
    ring

/-- `γ^d_j γ^c_i` is additive. -/
lemma biCoeff_add (p : ℤ × ℤ) (a b : A) :
    biCoeff R c d p (a + b) = biCoeff R c d p a + biCoeff R c d p b := by
  unfold biCoeff
  rw [dynCoeff_add, dynCoeff_add]

/-- `γ^d_j γ^c_i` kills scalars unless `(i, j) = 0`. -/
lemma biCoeff_algebraMap (p : ℤ × ℤ) (hp : p ≠ 0) (r : R) :
    biCoeff R c d p (algebraMap R A r) = 0 := by
  unfold biCoeff
  rw [dynCoeff_algebraMap]
  by_cases h1 : p.1 = 0
  · rw [ite_eq_left h1, dynCoeff_algebraMap, ite_eq_right]
    intro h2
    exact hp (Prod.ext h1 h2)
  · rw [ite_eq_right h1]
    exact dynCoeff_zero_elt R d _

end Weights


section IdealsNu

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {c d nu : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))}

/-- The lexicographically negative cone in `ℤ × ℤ`. -/
def lexNeg : Set (ℤ × ℤ) := {p | p.1 < 0 ∨ (p.1 = 0 ∧ p.2 < 0)}

/-- `0` is not lexicographically negative. -/
lemma lexNeg_zero : (0 : ℤ × ℤ) ∉ lexNeg := by
  simp [lexNeg]

/-- If `p + q` is lexicographically negative, so is `p` or `q`. -/
lemma lexNeg_add (p q : ℤ × ℤ) (h : p + q ∈ lexNeg) : p ∈ lexNeg ∨ q ∈ lexNeg := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [lexNeg, Set.mem_ofPred_eq, Prod.mk_add_mk] at h ⊢
  omega

/-- `I_P(ν) = (γ^d_j γ^c_i a : (i, j) < 0 lexicographically)`. -/
theorem dynamicParabolicIdeal_eq_span {m : ℕ} (hn : IsComb R c d nu m) {S : Finset A}
    (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M) (hm : 2 * M < m) :
    dynamicParabolicIdeal R A nu =
      Ideal.span {y | ∃ (a : A) (p : ℤ × ℤ), p ∈ lexNeg ∧ y = biCoeff R c d p a} := by
  apply le_antisymm
  · rw [dynamicParabolicIdeal, Ideal.span_le]
    rintro y ⟨a, n, hn0, rfl⟩
    refine cone_mem R (fun n => dynCoeff R nu n (A := A)) (fun p a b => dynCoeff_add R nu p a b)
      (fun p hp r => by rw [dynCoeff_algebraMap, ite_eq_right hp]) (mulMem_dynCoeff R nu)
      {n : ℤ | n < 0} (by simp) (fun p q h => by simp only [Set.mem_ofPred_eq] at h ⊢; omega)
      _ (S : Set A) hS ?_ a n hn0
    intro x hx k hk
    rcases dynCoeff_nu_cases hn hB hm (Finset.mem_coe.mp hx) k with h | ⟨i, j, rfl, hne, hj, h⟩
    · simp only [h]; exact Submodule.zero_mem _
    · simp only [h]
      exact Ideal.subset_span ⟨x, (i, j), arith_neg m M (by omega) i j hj hk, rfl⟩
  · rw [Ideal.span_le]
    rintro y ⟨a, p, hp, rfl⟩
    refine cone_mem R (biCoeff R c d) (fun p a b => biCoeff_add p a b)
      (fun p hp r => biCoeff_algebraMap p hp r) (mulMem_biCoeff R c d)
      lexNeg lexNeg_zero lexNeg_add (dynamicParabolicIdeal R A nu) (S : Set A) hS ?_ a p hp
    intro x hx p hp
    by_cases h0 : biCoeff R c d p x = 0
    · rw [h0]; exact Submodule.zero_mem _
    · obtain ⟨i, j⟩ := p
      have hj := hB x (Finset.mem_coe.mp hx) (i, j) h0
      rw [← dynCoeff_nu_of_biCoeff hn hB hm (Finset.mem_coe.mp hx) i j h0]
      exact Ideal.subset_span ⟨x, m * i + j, arith_neg' m M (by omega) i j hj hp, rfl⟩

/-- `I_L(ν) = (γ^d_j γ^c_i a : (i, j) ≠ 0)`. -/
theorem dynamicLeviIdeal_eq_span {m : ℕ} (hn : IsComb R c d nu m) {S : Finset A}
    (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M) (hm : 2 * M < m) :
    dynamicLeviIdeal R A nu =
      Ideal.span {y | ∃ (a : A) (p : ℤ × ℤ), p ≠ 0 ∧ y = biCoeff R c d p a} := by
  apply le_antisymm
  · rw [dynamicLeviIdeal, Ideal.span_le]
    rintro y ⟨a, n, hn0, rfl⟩
    refine cone_mem R (fun n => dynCoeff R nu n (A := A)) (fun p a b => dynCoeff_add R nu p a b)
      (fun p hp r => by rw [dynCoeff_algebraMap, ite_eq_right hp]) (mulMem_dynCoeff R nu)
      {n : ℤ | n ≠ 0} (by simp) (fun p q h => by
        simp only [Set.mem_ofPred_eq] at h ⊢; omega)
      _ (S : Set A) hS ?_ a n hn0
    intro x hx k hk
    rcases dynCoeff_nu_cases hn hB hm (Finset.mem_coe.mp hx) k with h | ⟨i, j, rfl, hne, hj, h⟩
    · simp only [h]; exact Submodule.zero_mem _
    · simp only [h]
      refine Ideal.subset_span ⟨x, (i, j), ?_, rfl⟩
      intro h0
      apply hk
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rw [h0.1, h0.2]; simp
  · rw [Ideal.span_le]
    rintro y ⟨a, p, hp, rfl⟩
    refine cone_mem R (biCoeff R c d) (fun p a b => biCoeff_add p a b)
      (fun p hp r => biCoeff_algebraMap p hp r) (mulMem_biCoeff R c d)
      {p : ℤ × ℤ | p ≠ 0} (by simp) (fun p q h => by
        simp only [Set.mem_ofPred_eq] at h ⊢
        by_contra hcon
        push Not at hcon
        apply h
        rw [hcon.1, hcon.2, add_zero])
      (dynamicLeviIdeal R A nu) (S : Set A) hS ?_ a p hp
    intro x hx p hp
    by_cases h0 : biCoeff R c d p x = 0
    · rw [h0]; exact Submodule.zero_mem _
    · obtain ⟨i, j⟩ := p
      have hj := hB x (Finset.mem_coe.mp hx) (i, j) h0
      rw [← dynCoeff_nu_of_biCoeff hn hB hm (Finset.mem_coe.mp hx) i j h0]
      refine Ideal.subset_span ⟨x, m * i + j, arith_ne m M (by omega) i j hj ?_, rfl⟩
      by_contra hcon
      push Not at hcon
      exact hp (Prod.ext hcon.1 hcon.2)

/-- A coefficient `γ_n a` with `n ≠ 0` lies in the Levi ideal. -/
lemma dynCoeff_mem_levi (e : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) {n : ℤ} (hn : n ≠ 0)
    (a : A) : dynCoeff R e n a ∈ dynamicLeviIdeal R A e :=
  Ideal.subset_span ⟨a, n, hn, rfl⟩

/-- `y - γ₀ y` lies in the Levi ideal. -/
lemma sub_dynCoeff_zero_mem_levi (e : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) (y : A) :
    y - dynCoeff R e 0 y ∈ dynamicLeviIdeal R A e := by
  classical
  have h := sum_dynCoeff R e y
  by_cases h0 : (0 : ℤ) ∈ ((univOrbit R e) y).coeff.support
  · rw [← Finset.add_sum_erase _ _ h0] at h
    have : y - dynCoeff R e 0 y = ∑ n ∈ ((univOrbit R e) y).coeff.support.erase 0,
        dynCoeff R e n y := by
      exact sub_eq_of_eq_add' h.symm
    rw [this]
    exact Ideal.sum_mem _ fun n hn => dynCoeff_mem_levi e (Finset.ne_of_mem_erase hn) y
  · have hz : dynCoeff R e 0 y = 0 := by
      rw [Finsupp.notMem_support_iff] at h0
      exact h0
    rw [hz, sub_zero, ← h]
    refine Ideal.sum_mem _ fun n hn => dynCoeff_mem_levi e ?_ y
    rintro rfl
    exact h0 hn

/-- Scheme-theoretically, `L_{mλ + μ} = L_λ ∩ L_μ`: `I_L(ν) = I_L(c) + I_L(d)`. -/
theorem dynamicLeviIdeal_eq_sup {m : ℕ} (hn : IsComb R c d nu m) {S : Finset A}
    (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M) (hm : 2 * M < m) :
    dynamicLeviIdeal R A nu = dynamicLeviIdeal R A c ⊔ dynamicLeviIdeal R A d := by
  have hspan := dynamicLeviIdeal_eq_span hn hS hB hm
  apply le_antisymm
  · rw [hspan, Ideal.span_le]
    rintro y ⟨a, ⟨i, j⟩, hp, rfl⟩
    by_cases hj : j = 0
    · subst hj
      have hi : i ≠ 0 := fun h => hp (by simp [h])
      have h1 : dynCoeff R c i a ∈ dynamicLeviIdeal R A c := dynCoeff_mem_levi c hi a
      have h2 := sub_dynCoeff_zero_mem_levi d (dynCoeff R c i a)
      have : biCoeff R c d (i, 0) a =
          dynCoeff R c i a - (dynCoeff R c i a - dynCoeff R d 0 (dynCoeff R c i a)) := by
        unfold biCoeff; ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
    · exact Ideal.mem_sup_right (dynCoeff_mem_levi d hj _)
  · refine sup_le ?_ ?_
    · rw [dynamicLeviIdeal, Ideal.span_le]
      rintro y ⟨a, i, hi, rfl⟩
      rw [← sum_dynCoeff R d (dynCoeff R c i a)]
      refine Ideal.sum_mem _ fun j _ => ?_
      rw [hspan]
      exact Ideal.subset_span ⟨a, (i, j), fun h => hi (by simpa using congrArg Prod.fst h), rfl⟩
    · rw [dynamicLeviIdeal, Ideal.span_le]
      rintro y ⟨a, j, hj, rfl⟩
      show dynCoeff R d j a ∈ dynamicLeviIdeal R A nu
      have e1 : dynCoeff R d j a =
          ∑ i ∈ ((univOrbit R c) a).coeff.support, biCoeff R c d (i, j) a := by
        conv_lhs => rw [← sum_dynCoeff R c a]
        exact map_sum (dynCoeffHom R d j) _ _
      rw [e1]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [hspan]
      exact Ideal.subset_span ⟨a, (i, j), fun h => hj (by simpa using congrArg Prod.snd h), rfl⟩

/-- For a generator `x` and `m > 2 M`, `γ^ν_0 x = γ^d_0 γ^c_0 x`. -/
lemma dynCoeff_nu_zero_eq {m : ℕ} (hn : IsComb R c d nu m) {S : Finset A} {M : ℕ}
    (hB : BiBounded R c d S M) (hm : 2 * M < m) {x : A} (hx : x ∈ S) :
    dynCoeff R nu 0 x = biCoeff R c d (0, 0) x := by
  by_cases h : biCoeff R c d (0, 0) x = 0
  · rw [h]
    rcases dynCoeff_nu_cases hn hB hm hx 0 with h0 | ⟨i, j, h0, hne, hj, _⟩
    · exact h0
    · exfalso
      by_cases hij : i = 0 ∧ j = 0
      · rw [hij.1, hij.2] at hne; exact hne h
      · exact arith_ne m M (by omega) i j hj (by tauto) h0.symm
  · have := dynCoeff_nu_of_biCoeff hn hB hm hx 0 0 h
    simpa using this

/-- The generators `γ₀ a - ε(a)` of the unipotent ideal. -/
lemma dynCoeff_zero_sub_mem_unipotent (e : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) (a : A) :
    dynCoeff R e 0 a - algebraMap R A (Coalgebra.counit (R := R) a) ∈
      dynamicUnipotentIdeal R A e :=
  Ideal.subset_span (Or.inr ⟨a, rfl⟩)

/-- A coefficient `γ_n a` with `n < 0` lies in the unipotent ideal. -/
lemma dynCoeff_mem_unipotent (e : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) {n : ℤ} (hn : n < 0)
    (a : A) : dynCoeff R e n a ∈ dynamicUnipotentIdeal R A e :=
  Ideal.subset_span (Or.inl ⟨a, n, hn, rfl⟩)

/-- Scheme-theoretically, `R_u(P_λ) ⊆ R_u(P_{mλ+μ})`: `I_U(ν) ≤ I_U(c)`. -/
theorem dynamicUnipotentIdeal_le {m : ℕ} (hn : IsComb R c d nu m) (hcomm : CocharsCommute c d)
    {S : Finset A} (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M)
    (hm : 2 * M < m) :
    dynamicUnipotentIdeal R A nu ≤ dynamicUnipotentIdeal R A c := by
  set J := dynamicUnipotentIdeal R A c with hJ
  -- negative coefficients
  have U1 : ∀ (a : A) (k : ℤ), k < 0 → dynCoeff R nu k a ∈ J := by
    intro a k hk
    refine cone_mem R (fun n => dynCoeff R nu n (A := A)) (fun p a b => dynCoeff_add R nu p a b)
      (fun p hp r => by rw [dynCoeff_algebraMap, ite_eq_right hp]) (mulMem_dynCoeff R nu)
      {n : ℤ | n < 0} (by simp) (fun p q h => by simp only [Set.mem_ofPred_eq] at h ⊢; omega)
      J (S : Set A) hS ?_ a k hk
    intro x hx k hk
    rcases dynCoeff_nu_cases hn hB hm (Finset.mem_coe.mp hx) k with h | ⟨i, j, rfl, hne, hj, h⟩
    · simp only [h]; exact J.zero_mem
    · simp only [h]
      rcases arith_neg m M (by omega) i j hj hk with hi | ⟨rfl, hj0⟩
      · unfold biCoeff
        rw [dynCoeff_comm c d hcomm]
        exact dynCoeff_mem_unipotent c hi _
      · unfold biCoeff
        simp only
        rw [dynCoeff_comm c d hcomm]
        have h1 := dynCoeff_zero_sub_mem_unipotent c (dynCoeff R d j x)
        rw [counit_dynCoeff, ite_eq_right hj0.ne] at h1
        simpa using h1
  -- the zero generators
  have U2 : ∀ a : A, dynCoeff R nu 0 a - algebraMap R A (Coalgebra.counit (R := R) a) ∈ J := by
    intro a
    have ha : a ∈ Algebra.adjoin R (S : Set A) := by rw [hS]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [dynCoeff_nu_zero_eq hn hB hm (Finset.mem_coe.mp hx)]
      unfold biCoeff
      simp only
      rw [dynCoeff_comm c d hcomm]
      have h1 := dynCoeff_zero_sub_mem_unipotent c (dynCoeff R d 0 x)
      rw [counit_dynCoeff, ite_eq_left rfl] at h1
      exact h1
    | algebraMap r =>
      rw [dynCoeff_algebraMap, ite_eq_left rfl, Bialgebra.counit_algebraMap, sub_self]
      exact J.zero_mem
    | add x y _ _ hx hy =>
      have : dynCoeff R nu 0 (x + y) - algebraMap R A (Coalgebra.counit (R := R) (x + y)) =
          (dynCoeff R nu 0 x - algebraMap R A (Coalgebra.counit (R := R) x)) +
          (dynCoeff R nu 0 y - algebraMap R A (Coalgebra.counit (R := R) y)) := by
        rw [dynCoeff_add, map_add, map_add]; ring
      rw [this]
      exact J.add_mem hx hy
    | mul x y _ _ hx hy =>
      have h1 := dynCoeff_zero_mul_sub_mem R nu J U1 x y
      have : dynCoeff R nu 0 (x * y) - algebraMap R A (Coalgebra.counit (R := R) (x * y)) =
          (dynCoeff R nu 0 (x * y) - dynCoeff R nu 0 x * dynCoeff R nu 0 y) +
          ((dynCoeff R nu 0 x - algebraMap R A (Coalgebra.counit (R := R) x)) * dynCoeff R nu 0 y +
            algebraMap R A (Coalgebra.counit (R := R) x) *
              (dynCoeff R nu 0 y - algebraMap R A (Coalgebra.counit (R := R) y))) := by
        rw [Bialgebra.counit_mul, map_mul]; ring
      rw [this]
      exact J.add_mem h1 (J.add_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy))
  rw [dynamicUnipotentIdeal, Ideal.span_le]
  rintro y (⟨a, n, hn0, rfl⟩ | ⟨a, rfl⟩)
  · exact U1 a n hn0
  · exact U2 a

/-- Scheme-theoretically, `P_{mλ+μ} ⊆ P_λ`: `I_P(c) ≤ I_P(ν)`. -/
theorem dynamicParabolicIdeal_le {m : ℕ} (hn : IsComb R c d nu m) {S : Finset A}
    (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M) (hm : 2 * M < m) :
    dynamicParabolicIdeal R A c ≤ dynamicParabolicIdeal R A nu := by
  have hspan := dynamicParabolicIdeal_eq_span hn hS hB hm
  rw [dynamicParabolicIdeal, Ideal.span_le]
  rintro y ⟨a, i, hi, rfl⟩
  show dynCoeff R c i a ∈ dynamicParabolicIdeal R A nu
  have e1 : dynCoeff R c i a =
      ∑ j ∈ ((univOrbit R d) (dynCoeff R c i a)).coeff.support, biCoeff R c d (i, j) a := by
    conv_lhs => rw [← sum_dynCoeff R d (dynCoeff R c i a)]
    rfl
  rw [e1]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [hspan]
  exact Ideal.subset_span ⟨a, (i, j), Or.inl hi, rfl⟩

end IdealsNu


section Torus

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  (T : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R))) [IsCommMonObj T.carrier]

/-- The points `(e₁ + e₂)(u)` are the products of the points `e₁(u)` and `e₂(u)`, in a commutative
group scheme. -/
lemma evalPoints_add (e₁ e₂ : Cocharacter R T.carrier) (B : Type u) [CommRing B] [Algebra R B]
    (u : Bˣ) :
    Cocharacter.evalPoints R (e₁ + e₂) B u =
      Cocharacter.evalPoints R e₁ B u * Cocharacter.evalPoints R e₂ B u := by
  simp only [Cocharacter.evalPoints, MonoidHom.coe_comp, Function.comp_apply, homPoints_apply]
  exact MonObj.comp_mul _ _ _

/-- The points of the zero cocharacter are trivial. -/
lemma evalPoints_zero (B : Type u) [CommRing B] [Algebra R B] (u : Bˣ) :
    Cocharacter.evalPoints R (0 : Cocharacter R T.carrier) B u = 1 := by
  simp only [Cocharacter.evalPoints, MonoidHom.coe_comp, Function.comp_apply, homPoints_apply]
  exact MonObj.comp_one _

/-- `(m • e)(u) = e(u) ^ m`. -/
lemma evalPoints_nsmul (e : Cocharacter R T.carrier) (m : ℕ) (B : Type u) [CommRing B]
    [Algebra R B] (u : Bˣ) :
    Cocharacter.evalPoints R (m • e) B u = Cocharacter.evalPoints R e B u ^ m := by
  induction m with
  | zero => rw [zero_nsmul, evalPoints_zero, pow_zero]
  | succ m ih => rw [succ_nsmul, evalPoints_add, ih, pow_succ]

omit [IsCommMonObj T.carrier] in
/-- The points of the image of a cocharacter of `T` in `G` are the images of its points. -/
lemma evalPoints_cocharacter (e : Cocharacter R T.carrier) (B : Type u) [CommRing B]
    [Algebra R B] (u : Bˣ) :
    Cocharacter.evalPoints R (T.cocharacter R e) B u =
      homPoints T.incl _ (Cocharacter.evalPoints R e B u) := by
  simp only [Cocharacter.evalPoints, MonoidHom.coe_comp, Function.comp_apply, homPoints_apply,
    ClosedSubgroupScheme.cocharacter_hom, Category.assoc]

/-- For a closed subgroup scheme `T ≤ G` with `T` commutative, `T.cocharacter (m • c + d)` is
`m • c + d` in the sense of `IsComb`. -/
lemma isComb_cocharacter (c d : Cocharacter R T.carrier) (m : ℕ) :
    IsComb R (T.cocharacter R c) (T.cocharacter R d) (T.cocharacter R (m • c + d)) m := by
  intro B _ _ u
  simp only [cEval, MonoidHom.coe_comp, Function.comp_apply, evalPoints_cocharacter,
    evalPoints_add, evalPoints_nsmul, map_mul, map_pow]

/-- Cocharacters coming from a commutative closed subgroup scheme commute in the sense of
`CocharsCommute`. -/
lemma cocharsCommute_cocharacter (c d : Cocharacter R T.carrier) :
    CocharsCommute (T.cocharacter R c) (T.cocharacter R d) := by
  intro B _ _ u v
  simp only [cEval, MonoidHom.coe_comp, Function.comp_apply, evalPoints_cocharacter]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  let _ : CommGroup (Points T.carrier ((Spec ↧B).asOver (Spec ↧R))) := inferInstance
  exact congrArg _ (congrArg (homPoints T.incl _)
    (mul_comm (Cocharacter.evalPoints R c B u) (Cocharacter.evalPoints R d B v)))

end Torus


section Points

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]
  (e : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))

/-- The limit of an `R`-point `g ∈ P(e)` along `e` is the point `a ↦ g (γ₀ a)`. -/
lemma limitMap_mapMulEquiv (g : WithConv (A →ₐ[R] R)) (hg : g ∈ parSubgroup R R e) :
    ∃ ℓ : WithConv (A →ₐ[R] R), (∀ a, ℓ.ofConv a = g.ofConv (dynCoeff R e 0 a)) ∧
      limitMap R A e ⟨Spec.mapMulEquiv g, (mem_dynamicParabolic_mapMulEquiv_iff R A e g).mpr hg⟩ =
        Spec.mapMulEquiv ℓ := by
  obtain ⟨ψ, hψ⟩ := hg
  refine ⟨convPost R A (evalZeroT R R) ψ, ?_, ?_⟩
  · intro a
    rw [convPost_ofConv_apply]
    have h1 := congrArg (fun φ => φ.ofConv a) hψ
    simp only [convPost_ofConv_apply] at h1
    rw [← polyT_coeff_zero, h1, orbitHom_coeff]
  · have hlift : gmToA1PointsHom R A (Spec.mapMulEquiv ψ) =
        conjOrbitHom R A e (Spec.mapMulEquiv g) := by
      rw [gmToA1PointsHom_specMap', conjOrbitHom_specMap, hψ]
    rw [limitMap_eq_of_lift R A e ⟨_, _⟩ _ hlift, a1ZeroPointsHom_specMap']

end Points


section PointsNu

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {c d nu : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))}

/-- A point lies in `P(ν)` iff it kills all `γ^d_j γ^c_i a` with `(i, j)` lexicographically
negative. -/
lemma mem_parSubgroup_nu_iff {m : ℕ} (hn : IsComb R c d nu m) {S : Finset A}
    (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M) (hm : 2 * M < m)
    (g : WithConv (A →ₐ[R] R)) :
    g ∈ parSubgroup R R nu ↔
      ∀ (a : A) (p : ℤ × ℤ), p ∈ lexNeg → g.ofConv (biCoeff R c d p a) = 0 := by
  rw [← killsIdeal_parabolic_iff, dynamicParabolicIdeal_eq_span hn hS hB hm, killsIdeal_span_iff]
  constructor
  · intro h a p hp
    exact h _ ⟨a, p, hp, rfl⟩
  · rintro h y ⟨a, p, hp, rfl⟩
    exact h a p hp

/-- Item (iii) of Lemma 6.2 on `R`-points: `p ∈ P_{mλ+μ}` iff `p ∈ P_λ` and the limit of `p` along
`λ` lies in `P_μ`. -/
theorem mem_dynamicParabolic_nu_iff {m : ℕ} (hn : IsComb R c d nu m) (hcomm : CocharsCommute c d)
    {S : Finset A} (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M)
    (hm : 2 * M < m) (p : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :
    p ∈ dynamicParabolic R A nu ↔
      ∃ hp : p ∈ dynamicParabolic R A c, limitMap R A c ⟨p, hp⟩ ∈ dynamicParabolic R A d := by
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := R) (S := A) (T := R)).surjective p
  simp only [mem_dynamicParabolic_mapMulEquiv_iff]
  rw [mem_parSubgroup_nu_iff hn hS hB hm]
  constructor
  · intro h
    have hpc : g ∈ parSubgroup R R c := by
      rw [mem_parSubgroup_iff]
      intro a i hi
      have e1 : dynCoeff R c i a =
          ∑ j ∈ ((univOrbit R d) (dynCoeff R c i a)).coeff.support, biCoeff R c d (i, j) a := by
        conv_lhs => rw [← sum_dynCoeff R d (dynCoeff R c i a)]
        rfl
      rw [e1, map_sum]
      exact Finset.sum_eq_zero fun j _ => h a (i, j) (Or.inl hi)
    obtain ⟨ℓ, hℓ, hlim⟩ := limitMap_mapMulEquiv R A c g hpc
    refine ⟨hpc, ?_⟩
    rw [hlim, mem_dynamicParabolic_mapMulEquiv_iff, mem_parSubgroup_iff]
    intro a j hj
    rw [hℓ, ← dynCoeff_comm c d hcomm]
    exact h a (0, j) (Or.inr ⟨rfl, hj⟩)
  · rintro ⟨hpc, hl⟩ a ⟨i, j⟩ hp
    obtain ⟨ℓ, hℓ, hlim⟩ := limitMap_mapMulEquiv R A c g hpc
    rw [hlim, mem_dynamicParabolic_mapMulEquiv_iff, mem_parSubgroup_iff] at hl
    rcases hp with hi | ⟨hi, hj⟩
    · unfold biCoeff
      rw [dynCoeff_comm c d hcomm]
      exact (mem_parSubgroup_iff R R c g).mp hpc _ i hi
    · simp only at hi hj
      have := hl a j hj
      rw [hℓ] at this
      unfold biCoeff
      simp only
      rw [hi, dynCoeff_comm c d hcomm]
      exact this

lemma killsIdeal_sup_iff {T : Type u} [CommRing T] [Algebra R T] (I J : Ideal A)
    (g : WithConv (A →ₐ[R] T)) :
    KillsIdeal R A (I ⊔ J) g ↔ KillsIdeal R A I g ∧ KillsIdeal R A J g := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (Ideal.mem_sup_left hx), fun x hx => h x (Ideal.mem_sup_right hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, h1 y hy, h2 z hz, add_zero]

lemma killsIdeal_mono {T : Type u} [CommRing T] [Algebra R T] {I J : Ideal A} (h : I ≤ J)
    (g : WithConv (A →ₐ[R] T)) (hg : KillsIdeal R A J g) : KillsIdeal R A I g :=
  fun x hx => hg x (h hx)

/-- On `R`-points: `L_{mλ+μ} = L_λ ∩ L_μ`. -/
theorem dynamicLevi_nu_eq {m : ℕ} (hn : IsComb R c d nu m) {S : Finset A}
    (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M) (hm : 2 * M < m) :
    dynamicLevi R A nu = dynamicLevi R A c ⊓ dynamicLevi R A d := by
  ext p
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := R) (S := A) (T := R)).surjective p
  rw [Subgroup.mem_inf]
  simp only [mem_dynamicLevi_mapMulEquiv_iff]
  rw [← killsIdeal_levi_iff, ← killsIdeal_levi_iff, ← killsIdeal_levi_iff,
    dynamicLeviIdeal_eq_sup hn hS hB hm, killsIdeal_sup_iff]

/-- On `R`-points: `P_{mλ+μ} ≤ P_λ`. -/
theorem dynamicParabolic_nu_le {m : ℕ} (hn : IsComb R c d nu m) {S : Finset A}
    (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M) (hm : 2 * M < m) :
    dynamicParabolic R A nu ≤ dynamicParabolic R A c := by
  intro p hp
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := R) (S := A) (T := R)).surjective p
  rw [mem_dynamicParabolic_mapMulEquiv_iff, ← killsIdeal_parabolic_iff] at hp ⊢
  exact killsIdeal_mono (dynamicParabolicIdeal_le hn hS hB hm) g hp

/-- On `R`-points: `R_u(P_λ) ≤ R_u(P_{mλ+μ})`. -/
theorem dynamicUnipotent_le_nu {m : ℕ} (hn : IsComb R c d nu m) (hcomm : CocharsCommute c d)
    {S : Finset A} (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M)
    (hm : 2 * M < m) :
    dynamicUnipotent R A c ≤ dynamicUnipotent R A nu := by
  intro p hp
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := R) (S := A) (T := R)).surjective p
  rw [mem_dynamicUnipotent_mapMulEquiv_iff, ← killsIdeal_unipotent_iff] at hp ⊢
  exact killsIdeal_mono (dynamicUnipotentIdeal_le hn hcomm hS hB hm) g hp

/-- `P_{mλ+μ} = (P_μ ∩ L_λ) ⋉ R_u(P_λ)` on `R`-points. -/
theorem dynamicParabolic_nu_eq {m : ℕ} (hn : IsComb R c d nu m) (hcomm : CocharsCommute c d)
    {S : Finset A} (hS : Algebra.adjoin R (S : Set A) = ⊤) {M : ℕ} (hB : BiBounded R c d S M)
    (hm : 2 * M < m) :
    dynamicParabolic R A nu =
      (dynamicParabolic R A d ⊓ dynamicLevi R A c) ⊔ dynamicUnipotent R A c := by
  apply le_antisymm
  · intro p hp
    obtain ⟨hpc, hl⟩ := (mem_dynamicParabolic_nu_iff hn hcomm hS hB hm p).mp hp
    obtain ⟨⟨l, u⟩, hpeq, _⟩ := dynamicParabolic_decomp R A c hpc
    have hl_p : l.1 ∈ dynamicParabolic R A c := dynamicLevi_le_dynamicParabolic R A c l.2
    have hu_p : u.1 ∈ dynamicParabolic R A c := dynamicUnipotent_le_dynamicParabolic R A c u.2
    have hlim : limitMap R A c ⟨p, hpc⟩ = l.1 := by
      have h1 : (⟨p, hpc⟩ : dynamicParabolic R A c) = ⟨l.1, hl_p⟩ * ⟨u.1, hu_p⟩ :=
        Subtype.ext hpeq
      rw [h1, map_mul]
      have hret : limitMap R A c ⟨l.1, hl_p⟩ = l.1 :=
        congrArg Subtype.val (limitRetract_of_mem_levi R A c l)
      obtain ⟨_, hu0⟩ := (mem_dynamicUnipotent_iff R A c u.1).mp u.2
      change limitMap R A c ⟨l.1, hl_p⟩ * limitMap R A c ⟨u.1, hu_p⟩ = l.1
      rw [hret, hu0, mul_one]
    rw [hlim] at hl
    rw [hpeq]
    exact Subgroup.mul_mem_sup ⟨hl, l.2⟩ u.2
  · refine sup_le ?_ ?_
    · rintro l ⟨hld, hlc⟩
      have hl_p : l ∈ dynamicParabolic R A c := dynamicLevi_le_dynamicParabolic R A c hlc
      refine (mem_dynamicParabolic_nu_iff hn hcomm hS hB hm l).mpr ⟨hl_p, ?_⟩
      have hret : limitMap R A c ⟨l, hl_p⟩ = l :=
        congrArg Subtype.val (limitRetract_of_mem_levi R A c ⟨l, hlc⟩)
      rw [hret]
      exact hld
    · intro u hu
      obtain ⟨hu_p, hu0⟩ := (mem_dynamicUnipotent_iff R A c u).mp hu
      refine (mem_dynamicParabolic_nu_iff hn hcomm hS hB hm u).mpr ⟨hu_p, ?_⟩
      rw [hu0]
      exact one_mem _


end PointsNu


end CommutingCocharacters

open CommutingCocharacters

section Final

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  [Algebra.FiniteType R A]
  (T : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R))) [IsCommMonObj T.carrier]
  (c d : Cocharacter R T.carrier)

omit [IsCommMonObj T.carrier] in
/-- A finite generating set of `A`, with a bound on the `μ`-weights of its `λ`-components. -/
lemma exists_generators_biBounded :
    ∃ (S : Finset A) (M : ℕ), Algebra.adjoin R (S : Set A) = ⊤ ∧
      BiBounded R (T.cocharacter R c) (T.cocharacter R d) S M := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := R) (A := A)
  obtain ⟨M, hM⟩ := exists_biBounded R (T.cocharacter R c) (T.cocharacter R d) S
  exact ⟨S, M, by simpa using hS, hM⟩

/-- Bate–Martin–Röhrle, Lemma 6.2(i), Levi part, scheme-theoretically: for `m` large,
`L_{mλ+μ} = L_λ ∩ L_μ`, i.e. `I_L(mλ+μ) = I_L(λ) + I_L(μ)`. -/
theorem exists_nat_forall_dynamicLeviIdeal_eq :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      dynamicLeviIdeal R A (T.cocharacter R (m • c + d)) =
        dynamicLeviIdeal R A (T.cocharacter R c) ⊔ dynamicLeviIdeal R A (T.cocharacter R d) := by
  obtain ⟨S, M, hS, hB⟩ := exists_generators_biBounded T c d
  exact ⟨2 * M + 1, fun m hm =>
    dynamicLeviIdeal_eq_sup (isComb_cocharacter T c d m) hS hB (by omega)⟩

/-- `L_{mλ+μ} = L_λ ∩ L_μ` on `R`-points. -/
theorem exists_nat_forall_dynamicLevi_eq :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      dynamicLevi R A (T.cocharacter R (m • c + d)) =
        dynamicLevi R A (T.cocharacter R c) ⊓ dynamicLevi R A (T.cocharacter R d) := by
  obtain ⟨S, M, hS, hB⟩ := exists_generators_biBounded T c d
  exact ⟨2 * M + 1, fun m hm =>
    dynamicLevi_nu_eq (isComb_cocharacter T c d m) hS hB (by omega)⟩

/-- Scheme-theoretic `P_{mλ+μ} ⊆ P_λ` (`I_P(λ) ≤ I_P(mλ+μ)`) and `R_u(P_λ) ⊆ R_u(P_{mλ+μ})`
(`I_U(mλ+μ) ≤ I_U(λ)`). -/
theorem exists_nat_forall_dynamicParabolicIdeal_le :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      dynamicParabolicIdeal R A (T.cocharacter R c) ≤
          dynamicParabolicIdeal R A (T.cocharacter R (m • c + d)) ∧
        dynamicUnipotentIdeal R A (T.cocharacter R (m • c + d)) ≤
          dynamicUnipotentIdeal R A (T.cocharacter R c) := by
  obtain ⟨S, M, hS, hB⟩ := exists_generators_biBounded T c d
  exact ⟨2 * M + 1, fun m hm =>
    ⟨dynamicParabolicIdeal_le (isComb_cocharacter T c d m) hS hB (by omega),
      dynamicUnipotentIdeal_le (isComb_cocharacter T c d m) (cocharsCommute_cocharacter T c d) hS hB
        (by omega)⟩⟩

/-- `P_{mλ+μ} ≤ P_λ` and `R_u(P_λ) ≤ R_u(P_{mλ+μ})` on `R`-points. -/
theorem exists_nat_forall_dynamicParabolic_le :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      dynamicParabolic R A (T.cocharacter R (m • c + d)) ≤
          dynamicParabolic R A (T.cocharacter R c) ∧
        dynamicUnipotent R A (T.cocharacter R c) ≤
          dynamicUnipotent R A (T.cocharacter R (m • c + d)) := by
  obtain ⟨S, M, hS, hB⟩ := exists_generators_biBounded T c d
  exact ⟨2 * M + 1, fun m hm =>
    ⟨dynamicParabolic_nu_le (isComb_cocharacter T c d m) hS hB (by omega),
      dynamicUnipotent_le_nu (isComb_cocharacter T c d m) (cocharsCommute_cocharacter T c d) hS hB
        (by omega)⟩⟩

/-- The semidirect product description of `P_{mλ+μ}` on `R`-points: `p ∈ P_{mλ+μ}` iff `p ∈ P_λ`
and the limit of `p` along `λ` lies in `P_μ`. -/
theorem exists_nat_forall_mem_dynamicParabolic_iff :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ p : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R),
      p ∈ dynamicParabolic R A (T.cocharacter R (m • c + d)) ↔
        ∃ hp : p ∈ dynamicParabolic R A (T.cocharacter R c),
          limitMap R A (T.cocharacter R c) ⟨p, hp⟩ ∈ dynamicParabolic R A (T.cocharacter R d) := by
  obtain ⟨S, M, hS, hB⟩ := exists_generators_biBounded T c d
  exact ⟨2 * M + 1, fun m hm p =>
    mem_dynamicParabolic_nu_iff (isComb_cocharacter T c d m) (cocharsCommute_cocharacter T c d)
      hS hB (by omega) p⟩

/-- `P_{mλ+μ} = (P_μ ∩ L_λ) ⋉ R_u(P_λ)` on `R`-points. -/
theorem exists_nat_forall_dynamicParabolic_eq :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      dynamicParabolic R A (T.cocharacter R (m • c + d)) =
        (dynamicParabolic R A (T.cocharacter R d) ⊓ dynamicLevi R A (T.cocharacter R c)) ⊔
          dynamicUnipotent R A (T.cocharacter R c) := by
  obtain ⟨S, M, hS, hB⟩ := exists_generators_biBounded T c d
  exact ⟨2 * M + 1, fun m hm =>
    dynamicParabolic_nu_eq (isComb_cocharacter T c d m) (cocharsCommute_cocharacter T c d)
      hS hB (by omega)⟩

/-- The same statements as closed subgroup schemes of `G`: for `m` large,
`P_{mλ+μ} ≤ P_λ`, `R_u(P_λ) ≤ R_u(P_{mλ+μ})`, and `L_{mλ+μ} ≤ L_λ`, `L_{mλ+μ} ≤ L_μ`, where `≤`
is the containment order of `SubgroupOrder.lean`. -/
theorem exists_nat_forall_dynamicScheme_le :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      dynamicParabolicScheme R A (T.cocharacter R (m • c + d)) ≤
          dynamicParabolicScheme R A (T.cocharacter R c) ∧
        dynamicUnipotentScheme R A (T.cocharacter R c) ≤
          dynamicUnipotentScheme R A (T.cocharacter R (m • c + d)) ∧
        dynamicLeviScheme R A (T.cocharacter R (m • c + d)) ≤
          dynamicLeviScheme R A (T.cocharacter R c) ∧
        dynamicLeviScheme R A (T.cocharacter R (m • c + d)) ≤
          dynamicLeviScheme R A (T.cocharacter R d) := by
  obtain ⟨S, M, hS, hB⟩ := exists_generators_biBounded T c d
  refine ⟨2 * M + 1, fun m hm => ?_⟩
  have hn := isComb_cocharacter T c d m
  have hcomm := cocharsCommute_cocharacter T c d
  have hLeq := dynamicLeviIdeal_eq_sup hn hS hB (by omega : 2 * M < m)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr
      (dynamicParabolicIdeal_le hn hS hB (by omega))
  · exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr
      (dynamicUnipotentIdeal_le hn hcomm hS hB (by omega))
  · exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr
      (hLeq ▸ le_sup_left)
  · exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr
      (hLeq ▸ le_sup_right)

/-- Bate–Martin–Röhrle, Lemma 6.2(i), with a single `m₀` for all statements: for all `m ≥ m₀`,
* `I_L(mλ+μ) = I_L(λ) + I_L(μ)` and `L_{mλ+μ} = L_λ ∩ L_μ` on `R`-points;
* `I_P(λ) ≤ I_P(mλ+μ)` and `I_U(mλ+μ) ≤ I_U(λ)`, and the corresponding inclusions of `R`-points;
* `p ∈ P_{mλ+μ}` iff `p ∈ P_λ` and its limit along `λ` lies in `P_μ`;
* `P_{mλ+μ} = (P_μ ∩ L_λ) · R_u(P_λ)` on `R`-points (as the subgroup generated by the two factors).

Parts (ii) and (iii) of the lemma are not proved in this library. -/
theorem exists_nat_forall_lemma_6_2_i :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (dynamicLeviIdeal R A (T.cocharacter R (m • c + d)) =
        dynamicLeviIdeal R A (T.cocharacter R c) ⊔ dynamicLeviIdeal R A (T.cocharacter R d)) ∧
      (dynamicLevi R A (T.cocharacter R (m • c + d)) =
        dynamicLevi R A (T.cocharacter R c) ⊓ dynamicLevi R A (T.cocharacter R d)) ∧
      (dynamicParabolicIdeal R A (T.cocharacter R c) ≤
          dynamicParabolicIdeal R A (T.cocharacter R (m • c + d)) ∧
        dynamicUnipotentIdeal R A (T.cocharacter R (m • c + d)) ≤
          dynamicUnipotentIdeal R A (T.cocharacter R c)) ∧
      (dynamicParabolic R A (T.cocharacter R (m • c + d)) ≤
          dynamicParabolic R A (T.cocharacter R c) ∧
        dynamicUnipotent R A (T.cocharacter R c) ≤
          dynamicUnipotent R A (T.cocharacter R (m • c + d))) ∧
      (∀ p : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R),
        p ∈ dynamicParabolic R A (T.cocharacter R (m • c + d)) ↔
          ∃ hp : p ∈ dynamicParabolic R A (T.cocharacter R c),
            limitMap R A (T.cocharacter R c) ⟨p, hp⟩ ∈ dynamicParabolic R A (T.cocharacter R d)) ∧
      (dynamicParabolic R A (T.cocharacter R (m • c + d)) =
        (dynamicParabolic R A (T.cocharacter R d) ⊓ dynamicLevi R A (T.cocharacter R c)) ⊔
          dynamicUnipotent R A (T.cocharacter R c)) := by
  obtain ⟨S, M, hS, hB⟩ := exists_generators_biBounded T c d
  refine ⟨2 * M + 1, fun m hm => ?_⟩
  have hn := isComb_cocharacter T c d m
  have hcomm := cocharsCommute_cocharacter T c d
  have hm' : 2 * M < m := by omega
  exact ⟨dynamicLeviIdeal_eq_sup hn hS hB hm', dynamicLevi_nu_eq hn hS hB hm',
    ⟨dynamicParabolicIdeal_le hn hS hB hm', dynamicUnipotentIdeal_le hn hcomm hS hB hm'⟩,
    ⟨dynamicParabolic_nu_le hn hS hB hm', dynamicUnipotent_le_nu hn hcomm hS hB hm'⟩,
    mem_dynamicParabolic_nu_iff hn hcomm hS hB hm', dynamicParabolic_nu_eq hn hcomm hS hB hm'⟩

end Final

end GroupScheme

end AlgebraicGeometry
