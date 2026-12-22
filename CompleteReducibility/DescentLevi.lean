import AlgGroups.Structure.Dynamic.ScalarExtension
import AlgGroups.Structure.Transporter.Cell
import AlgGroups.Structure.Transporter.LeadingTerm
import AlgGroups.Structure.CocharImage

/-!
# Descent of conjugacy into a Levi subgroup

Let `k / F` be an extension of fields with `k` algebraically closed, `G = Spec A₀` an affine
algebraic group over `F` and `λ` a cocharacter of `G` over `F`. Write `P = P_λ`, `L = L_λ` and
`Q = U_G(λ) = R_u(P_λ)`. Let `H ≤ G(k)` be the group of `k`-points of a closed subgroup of `G`
defined over `F`, and suppose that `z₀⁻¹ H z₀ ≤ L(k)` for some `z₀ ∈ Q(k)`. If
`dim Q^J = dim (Lie Q)^J` for `J = z₀⁻¹ H z₀`, then `u⁻¹ H u ≤ L(k)` for some `u ∈ Q(F)`. No
separability of `k / F` is assumed.

The proof: let `π : P → L` be the projection. For `z ∈ Q(k)` the condition `z⁻¹ H z ≤ L(k)`
says that `h z = z π(h)` for all `h ∈ H`, which is linear in `z` as a functional on `F[G]`. Hence, if
`ρ : k → F` is an `F`-linear retraction, `ρ ∘ z` satisfies the same equation. The coordinate ring
`F[Q]` is graded by the `λ`-weight; if `z` takes values in `F` in degrees less than `n`, then
`ρ ∘ z - z` is in degree `n` a weight vector of `(Lie Q)^J`, so it is the leading term of a point
`φ ∈ Q(k)` centralising `J`, and `z φ` takes values in `F` in degrees at most `n`.

## Main statements

* `exists_uniSubgroup_conj_mem_leviSubgroup`: the statement above.
* `exists_le_leviSubgroup_cocharExt_conj`: the same conclusion as `H ≤ L_{u · λ}(k)`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry.GroupScheme

namespace DescentLevi

section Generic

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- A `k`-point as an element of the convolution algebra of linear functionals. -/
private noncomputable abbrev lin (g : WithConv (A →ₐ[k] k)) : WithConv (A →ₗ[k] k) :=
  toConv g.ofConv.toLinearMap

private lemma lin_mul (g h : WithConv (A →ₐ[k] k)) : lin (g * h) = lin g * lin h :=
  AlgHom.toLinearMap_convMul g h

private lemma lin_one : lin (1 : WithConv (A →ₐ[k] k)) = 1 := rfl

private lemma linear_comp_leftTrans (g : WithConv (A →ₐ[k] k)) (D : A →ₗ[k] k) :
    D ∘ₗ (leftTransAlgHom g).toLinearMap = (lin g * toConv D).ofConv := by
  have key : D ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.rTensor A =
      LinearMap.mul' k k ∘ₗ TensorProduct.map g.ofConv.toLinearMap D := by
    apply TensorProduct.ext'
    intro x y
    simp
  rw [leftTransAlgHom_toLinearMap]
  ext a
  exact LinearMap.congr_fun key (Coalgebra.comul (R := k) a)

private lemma linear_comp_rightTrans (g : WithConv (A →ₐ[k] k)) (D : A →ₗ[k] k) :
    D ∘ₗ (rightTransAlgHom g).toLinearMap = (toConv D * lin g).ofConv := by
  have key : D ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A =
      LinearMap.mul' k k ∘ₗ TensorProduct.map D g.ofConv.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    simp [mul_comm]
  rw [rightTransAlgHom_toLinearMap]
  ext a
  exact LinearMap.congr_fun key (Coalgebra.comul (R := k) a)

/-- `D ∘ conj_g = g D g⁻¹` for a linear functional `D`. -/
private lemma linear_comp_conj (g : WithConv (A →ₐ[k] k)) (D : A →ₗ[k] k) :
    toConv (D ∘ₗ (conjAlgEquiv g).toAlgHom.toLinearMap) = lin g * toConv D * lin g⁻¹ := by
  have h : D ∘ₗ (conjAlgEquiv g).toAlgHom.toLinearMap =
      (D ∘ₗ (leftTransAlgHom g).toLinearMap) ∘ₗ (rightTransAlgHom g⁻¹).toLinearMap := by
    ext a; exact congrArg D (conjAlgEquiv_apply g a)
  rw [h, linear_comp_leftTrans, linear_comp_rightTrans]

/-- If `q ∈ Q(k)` and the functional `D` on `k[Q]` vanishes in degrees less than `n`, then
`q D = D` in degree `n`. -/
private lemma lin_mul_apply {q : WithConv (A →ₐ[k] k)} (hq : q ∈ uniSubgroup k k c)
    {D : A →ₗ[k] k} (hD : ∀ a ∈ I_Q, D a = 0) {n : ℕ}
    (hlt : ∀ m : ℕ, m < n → ∀ a : A, Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c m → D a = 0)
    {a : A} (ha : Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c n) :
    (lin q * toConv D).ofConv a = D a := by
  let qb : (A ⧸ I_Q) →ₐ[k] k := Ideal.Quotient.liftₐ I_Q q.ofConv
    ((killsIdeal_unipotent_iff (R := k) (A := A) (c := c) k q).2 hq)
  let E : (A ⧸ I_Q) →ₗ[k] k := ((I_Q).restrictScalars k).liftQ D hD
  have hE : ∀ x, E (Ideal.Quotient.mk I_Q x) = D x := fun _ => rfl
  have hE0 : ∀ m : ℕ, m < n → ∀ y, E (uniGrade c m y) = 0 := by
    intro m hm y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (uniGrade c m y)
    rw [← hx, hE]
    exact hlt m hm x (hx ▸ LinearMap.mem_range_self _ _)
  let π := Bialgebra.Quotient.mkBialgHom (R := k) I_Q
  have h1 : (lin q * toConv D).ofConv =
      (toConv qb.toLinearMap * toConv E).ofConv ∘ₗ π.toCoalgHom.toLinearMap := by
    rw [LinearMap.convMul_comp_coalgHom_distrib]
    rfl
  have h2 : (lin q * toConv D).ofConv a =
      (toConv qb.toLinearMap * toConv E).ofConv (Ideal.Quotient.mk I_Q a) :=
    LinearMap.congr_fun h1 a
  let 𝓡 := Coalgebra.Repr.arbitrary k (Ideal.Quotient.mk I_Q a)
  have h3 : (toConv qb.toLinearMap * toConv E).ofConv (Ideal.Quotient.mk I_Q a) =
      ∑ i ∈ Finset.range (n + 1), ∑ t ∈ 𝓡.index,
        qb (uniGrade c i (𝓡.left t)) * E (uniGrade c ((n : ℤ) - i) (𝓡.right t)) := by
    change LinearMap.mul' k k (TensorProduct.map qb.toLinearMap E
      (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_Q a))) = _
    rw [comul_eq_sum_of_mem_uniGradeSubmodule c ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← 𝓡.eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply]
  rw [h2, h3, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 n.succ_pos), ← hE a]
  · have hl : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) • 𝓡.right i =
        Ideal.Quotient.mk I_Q a := Coalgebra.sum_counit_smul 𝓡
    conv_rhs => rw [← (mem_uniGradeSubmodule_iff c).1 ha, ← hl]
    simp only [map_sum, map_smul, smul_eq_mul, Nat.cast_zero, sub_zero, uniGrade_zero,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  · intro i hi hi0
    have hi := Finset.mem_range.1 hi
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [show (n : ℤ) - i = ((n - i : ℕ) : ℤ) by omega, hE0 (n - i) (by omega), mul_zero]

/-- Let `h = q g` with `q ∈ Q(k)`, `g ∈ L(k)`, and let `D` be a functional on `k[Q]` with
`h D = D g` that vanishes in degrees less than `n`. Then `D` is invariant under conjugation by `g`
in degree `n`. -/
private lemma conj_invariant {q g : WithConv (A →ₐ[k] k)} (hq : q ∈ uniSubgroup k k c)
    (hg : g ∈ leviSubgroup k k c) {D : A →ₗ[k] k} (hD : ∀ a ∈ I_Q, D a = 0) {n : ℕ}
    (hlt : ∀ m : ℕ, m < n → ∀ a : A, Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c m → D a = 0)
    (heq : lin (q * g) * toConv D = toConv D * lin g)
    {a : A} (ha : Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c n) :
    D (conjAlgEquiv g a) = D a := by
  have h1 : lin q * toConv (D ∘ₗ (conjAlgEquiv g).toAlgHom.toLinearMap) = toConv D := by
    rw [linear_comp_conj, ← mul_assoc, ← mul_assoc, ← lin_mul, heq, mul_assoc, ← lin_mul,
      mul_inv_cancel, lin_one, mul_one]
  have h2 := lin_mul_apply hq (D := D ∘ₗ (conjAlgEquiv g).toAlgHom.toLinearMap)
    (fun a ha => hD _ (conjAlgEquiv_mem_dynamicUnipotentIdeal_of_mem hg ha)) (n := n)
    (fun m hm a ha => hlt m hm _ (by
      change Ideal.Quotient.mk I_Q (conjAlgEquiv g a) ∈ _
      rw [mem_uniGradeSubmodule_iff, uniGrade_mk] at ha ⊢
      rw [dynCoeff_conjAlgEquiv hg]
      rw [Ideal.Quotient.eq] at ha ⊢
      rw [← map_sub]
      exact conjAlgEquiv_mem_dynamicUnipotentIdeal_of_mem hg ha)) ha
  rw [h1] at h2
  exact h2.symm

/-- The projection `P → L` on points: if `z ∈ Q(k)` and `g ∈ L(k)`, then `h = z g z⁻¹` satisfies
`h(γ₀(a)) = g(a)`, where `γ₀` is the weight-`0` projection. -/
private lemma apply_dynCoeff_zero {z g : WithConv (A →ₐ[k] k)} (hz : z ∈ uniSubgroup k k c)
    (hg : g ∈ leviSubgroup k k c) (a : A) :
    (z * g * z⁻¹).ofConv (dynCoeff k c 0 a) = g.ofConv a := by
  have hgP : g ∈ parSubgroup k k c := (mem_parSubgroup_iff k k c g).mpr fun a n hn =>
    (mem_leviSubgroup_iff k k c g).mp hg a n hn.ne
  obtain ⟨ψ, hψ0, hψ⟩ := hz
  obtain ⟨χ, hχ⟩ := hgP
  have h0 : ∀ (p : WithConv (A →ₐ[k] k)) (θ : WithConv (A →ₐ[k] Polynomial k)),
      convPost k A (polyT k k) θ = orbitHom k k c p →
      p.ofConv (dynCoeff k c 0 a) = (convPost k A (evalZeroT k k) θ).ofConv a := by
    intro p θ hθ
    rw [← orbitHom_coeff, ← hθ, convPost_ofConv_apply, polyT_coeff_zero, convPost_ofConv_apply]
  have hψ0' : convPost k A (evalZeroT k k) ψ = 1 := hψ0
  rw [h0 _ (ψ * χ * ψ⁻¹) (by simp only [map_mul, map_inv, hψ, hχ]), map_mul, map_mul, map_inv,
    hψ0', one_mul, inv_one, mul_one, ← h0 g χ hχ]
  conv_rhs => rw [← sum_dynSupport_dynCoeff c a]
  rw [map_sum, Finset.sum_eq_single 0
    (fun n _ hn => (mem_leviSubgroup_iff k k c g).mp hg a n hn)
    (fun h => by rw [dynCoeff_eq_zero_of_notMem h, map_zero])]

private lemma mem_leviSubgroup_cocharConj_iff (g x : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ leviSubgroup k k (cocharConj g c) ↔ g⁻¹ * x * g ∈ leviSubgroup k k c := by
  have hconj : ∀ y b, y.ofConv (conjAlgEquiv g b) = (g * y * g⁻¹).ofConv b := fun y b =>
    congrArg (fun f : A →ₐ[k] k => f b) (comp_conjAlgEquiv y g)
  rw [← killsIdeal_levi_iff, ← killsIdeal_levi_iff, dynamicLeviIdeal_cocharConj']
  constructor
  · intro h b hb
    have h' := h (conjAlgEquiv g⁻¹ b) (by
      change conjAlgEquiv g (conjAlgEquiv g⁻¹ b) ∈ dynamicLeviIdeal k A c
      rwa [conjAlgEquiv_conjAlgEquiv_inv])
    have h2 : x.ofConv (conjAlgEquiv g⁻¹ b) = (g⁻¹ * x * g⁻¹⁻¹).ofConv b :=
      congrArg (fun f : A →ₐ[k] k => f b) (comp_conjAlgEquiv x g⁻¹)
    rwa [h2, inv_inv] at h'
  · intro h a ha
    have h' : (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) = 0 := h _ ha
    rw [hconj] at h'
    have he : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rwa [he] at h'

end Generic

section Descent

variable {F : Type u} (k : Type u) [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

local notation "inclA" => (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀)

/-- Convolution of functionals on `k ⊗ A₀`, evaluated on `1 ⊗ a`. -/
private lemma conv_one_tmul (f g : (k ⊗[F] A₀) →ₗ[k] k) {a : A₀} {X : Type*}
    (𝓡 : Coalgebra.Repr F a X) :
    (toConv f * toConv g).ofConv ((1 : k) ⊗ₜ[F] a) =
      ∑ i ∈ 𝓡.index, f (1 ⊗ₜ 𝓡.left i) * g (1 ⊗ₜ 𝓡.right i) := by
  change LinearMap.mul' k k (TensorProduct.map f g
    (Coalgebra.comul (R := k) ((1 : k) ⊗ₜ[F] a))) = _
  rw [TensorProduct.comul_tmul, ← 𝓡.eq, CommSemiring.comul_apply, TensorProduct.tmul_sum]
  simp only [map_sum, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- Two functionals on `k ⊗ A₀` that agree on `1 ⊗ a` for all `a` are equal. -/
private lemma functional_ext {f g : (k ⊗[F] A₀) →ₗ[k] k}
    (h : ∀ a : A₀, f (1 ⊗ₜ a) = g (1 ⊗ₜ a)) : f = g := by
  apply (LinearMap.liftBaseChangeEquiv (R := F) (M := A₀) (N := k) k).symm.injective
  ext a
  exact h a

private lemma map_eq_zero_of_mem_span {R : Type*} [CommRing R] {S : Set R} (θ : R →+ k)
    (hθ : ∀ s ∈ S, ∀ y, θ (y * s) = 0) {x : R} (hx : x ∈ Ideal.span S) : θ x = 0 := by
  suffices H : ∀ y, θ (y * x) = 0 by simpa only [one_mul] using H 1
  induction hx using Submodule.span_induction with
  | mem x hx => exact hθ x hx
  | zero => intro y; rw [mul_zero, map_zero]
  | add x x' _ _ hx hx' => intro y; rw [mul_add, map_add, hx, hx', add_zero]
  | smul b x _ hx => intro y; rw [smul_eq_mul, ← mul_assoc]; exact hx _

/-- An additive map killing `r ⊗ b` for `b ∈ I₀` kills the extension of `I₀`. -/
private lemma map_eq_zero_of_mem_map {I₀ : Ideal A₀} (θ : (k ⊗[F] A₀) →+ k)
    (hθ : ∀ (r : k), ∀ b ∈ I₀, θ (r ⊗ₜ b) = 0) {x : k ⊗[F] A₀}
    (hx : x ∈ (I₀.map inclA : Ideal (k ⊗[F] A₀))) : θ x = 0 := by
  refine map_eq_zero_of_mem_span k θ ?_ hx
  rintro _ ⟨i, hi, rfl⟩ y
  induction y using TensorProduct.inductionOn with
  | tmul r a =>
    have h2 : (r ⊗ₜ[F] a) * ((1 : k) ⊗ₜ[F] i) = r ⊗ₜ[F] (a * i) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact (congrArg θ h2).trans (hθ r _ (I₀.mul_mem_left a hi))
  | add y y' hy hy' => rw [add_mul, map_add, hy, hy', add_zero]

/-- The functional `r ⊗ a ↦ σ(r) h(1 ⊗ a)`, for an `F`-linear map `σ : k → k`. -/
private noncomputable def twist (σ : k →ₗ[F] k) (h : (k ⊗[F] A₀) →ₗ[k] k) :
    (k ⊗[F] A₀) →ₗ[F] k :=
  TensorProduct.lift ((LinearMap.mul F k).compl₁₂ σ
    ((h.restrictScalars F) ∘ₗ (inclA).toLinearMap))

private lemma twist_tmul (σ : k →ₗ[F] k) (h : (k ⊗[F] A₀) →ₗ[k] k) (r : k) (a : A₀) :
    twist k σ h (r ⊗ₜ a) = σ r * h (1 ⊗ₜ a) := rfl

/-- If the `k`-point `h` kills the extension of an ideal `I₀` of `A₀`, so does `twist k σ h`. -/
private lemma twist_apply_eq_zero (σ : k →ₗ[F] k) {I₀ : Ideal A₀}
    {h : WithConv ((k ⊗[F] A₀) →ₐ[k] k)}
    (hh : KillsIdeal k (k ⊗[F] A₀) (I₀.map inclA) h) {x : k ⊗[F] A₀}
    (hx : x ∈ (I₀.map inclA : Ideal (k ⊗[F] A₀))) :
    twist k σ h.ofConv.toLinearMap x = 0 := by
  have h0 : ∀ (r : k), ∀ b ∈ I₀, twist k σ h.ofConv.toLinearMap (r ⊗ₜ b) = 0 := by
    intro r b hb
    have h1 : h.ofConv.toLinearMap ((1 : k) ⊗ₜ[F] b) = 0 :=
      hh _ (Ideal.subset_span ⟨b, hb, rfl⟩)
    rw [twist_tmul, h1, mul_zero]
  generalize twist k σ h.ofConv.toLinearMap = θ at h0 ⊢
  exact map_eq_zero_of_mem_map k θ.toAddMonoidHom h0 hx

variable (c₀ : Cocharacter F ((Spec ↧A₀).asOver (Spec ↧F)))

local notation "A_k" => k ⊗[F] A₀
local notation "c_k" => cocharExt k c₀
local notation "I_Q0" => dynamicUnipotentIdeal F A₀ c₀
local notation "I_Q" => dynamicUnipotentIdeal k (k ⊗[F] A₀) (cocharExt k c₀)

variable {c₀} in
/-- **Linearity of the conjugacy equation.** Suppose `h z = z g_h` for all `h ∈ H`, where
`g_h = π(h)` is the image of `h` in `L_λ`. If `σ : k → k` is `F`-linear, the functional `σ ∘ z` on
`A₀`, extended to `k ⊗ A₀`, satisfies the same equations. -/
private lemma twist_equation [IsAlgClosed k] [Algebra.FiniteType F A₀]
    {H : Subgroup (WithConv (A_k →ₐ[k] k))} {I₀ : Ideal A₀}
    (hH : ∀ h, h ∈ H ↔ KillsIdeal k A_k (I₀.map inclA) h)
    (hred : _root_.IsReduced (A_k ⧸ (I₀.map inclA : Ideal (k ⊗[F] A₀))))
    {g : WithConv (A_k →ₐ[k] k) → WithConv (A_k →ₐ[k] k)}
    (hg : ∀ h ∈ H, ∀ a : A₀, (g h).ofConv (1 ⊗ₜ a) = h.ofConv (1 ⊗ₜ dynCoeff F c₀ 0 a))
    {z : WithConv (A_k →ₐ[k] k)} (hz : ∀ h ∈ H, h * z = z * g h) (σ : k →ₗ[F] k)
    {h : WithConv (A_k →ₐ[k] k)} (hh : h ∈ H) :
    lin h * toConv ((σ ∘ₗ (z.ofConv.toLinearMap.restrictScalars F) ∘ₗ
        (inclA).toLinearMap).liftBaseChange k) =
      toConv ((σ ∘ₗ (z.ofConv.toLinearMap.restrictScalars F) ∘ₗ
        (inclA).toLinearMap).liftBaseChange k) * lin (g h) := by
  apply WithConv.ofConv_injective
  apply functional_ext
  intro a
  let 𝓡 := Coalgebra.Repr.arbitrary F a
  rw [conv_one_tmul k _ _ 𝓡, conv_one_tmul k _ _ 𝓡]
  -- the equation at the universal point of `H`
  let e : A_k := ∑ i ∈ 𝓡.index, z.ofConv (1 ⊗ₜ 𝓡.right i) ⊗ₜ[F] 𝓡.left i -
    ∑ i ∈ 𝓡.index, z.ofConv (1 ⊗ₜ 𝓡.left i) ⊗ₜ[F] dynCoeff F c₀ 0 (𝓡.right i)
  have he : e ∈ (I₀.map inclA : Ideal (k ⊗[F] A₀)) := by
    refine mem_of_forall_killsIdeal (k := k) _ fun h' hh' => ?_
    have hh'H := (hH h').2 hh'
    have h0 := congrArg lin (hz h' hh'H)
    rw [lin_mul, lin_mul] at h0
    have h1 := congrArg (fun f => f.ofConv ((1 : k) ⊗ₜ[F] a)) h0
    beta_reduce at h1
    rw [conv_one_tmul k _ _ 𝓡, conv_one_tmul k _ _ 𝓡] at h1
    have ht : ∀ (r : k) (b : A₀), h'.ofConv (r ⊗ₜ[F] b) = r * h'.ofConv (1 ⊗ₜ b) :=
      fun r b => ofConv_tmul_eq_extPts k h' r b
    simp only [e, map_sub, map_sum, ht (z.ofConv _)]
    rw [sub_eq_zero]
    simp only [AlgHom.toLinearMap_apply, hg h' hh'H] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 := twist_apply_eq_zero k σ ((hH h).1 hh) he
  simp only [e, map_sub, map_sum, sub_eq_zero, twist_tmul, AlgHom.toLinearMap_apply] at h2
  simp only [LinearMap.liftBaseChange_one_tmul, AlgHom.toLinearMap_apply, hg h hh]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _) h2

variable {k c₀} in
/-- A functional on `k[Q]` vanishes in degree `m` if it vanishes on the image of the degree-`m`
piece of `F[Q]`. -/
private lemma eq_zero_of_uniQuotExt (d : (A_k ⧸ I_Q) →ₗ[k] k) {m : ℕ}
    (hd : ∀ b ∈ uniGradeSubmodule c₀ m, d (uniQuotExt k c₀ b) = 0) {x : A_k ⧸ I_Q}
    (hx : x ∈ uniGradeSubmodule (A := k ⊗[F] A₀) (cocharExt k c₀) m) : d x = 0 := by
  rw [uniGradeSubmodule_cocharExt] at hx
  have hle : Submodule.span k (uniQuotExt k c₀ '' (uniGradeSubmodule c₀ m : Set _)) ≤
      LinearMap.ker d := by
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact hd b hb
  exact hle hx

variable {c₀} in
/-- The inductive step: a solution `z ∈ Q(k)` with values in `F` in degrees less than `n` can be
corrected to one with values in `F` in degrees at most `n`. -/
private lemma step [IsAlgClosed k] [Algebra.FiniteType F A₀]
    {H J : Subgroup (WithConv (A_k →ₐ[k] k))} {I₀ : Ideal A₀}
    (hH : ∀ h, h ∈ H ↔ KillsIdeal k A_k (I₀.map inclA) h)
    (hred : _root_.IsReduced (A_k ⧸ (I₀.map inclA : Ideal (k ⊗[F] A₀))))
    {z₀ : WithConv (A_k →ₐ[k] k)}
    (hz₀ : z₀ ∈ uniSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀))
    (hJ : ∀ g, g ∈ J ↔ z₀ * g * z₀⁻¹ ∈ H)
    (hJL : J ≤ leviSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀))
    (hdim : algDim (A_k ⧸ (I_Q ⊔ centralizerPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k) I_Q :
        Submodule k (PointDerivation k A_k)))
    {n : ℕ} (hn : 0 < n) {z : WithConv (A_k →ₐ[k] k)}
    (hz : z ∈ uniSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀))
    (hzJ : ∀ g ∈ J, z₀ * g * z₀⁻¹ * z = z * g)
    (hzF : ∀ m : ℕ, m < n → ∀ a : A₀, Ideal.Quotient.mk I_Q0 a ∈ uniGradeSubmodule c₀ m →
      ∃ r : F, algebraMap F k r = z.ofConv (1 ⊗ₜ a)) :
    ∃ z' ∈ uniSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀),
      (∀ g ∈ J, z₀ * g * z₀⁻¹ * z' = z' * g) ∧
      ∀ m : ℕ, m < n + 1 → ∀ a : A₀, Ideal.Quotient.mk I_Q0 a ∈ uniGradeSubmodule c₀ m →
        ∃ r : F, algebraMap F k r = z'.ofConv (1 ⊗ₜ a) := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap F k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F k).injective)
  let σ : k →ₗ[F] k := Algebra.linearMap F k ∘ₗ ρ - LinearMap.id
  have hσ : ∀ x, σ x = algebraMap F k (ρ x) - x := fun _ => rfl
  have hσF : ∀ r : F, σ (algebraMap F k r) = 0 := fun r => by
    rw [hσ, show ρ (algebraMap F k r) = r from LinearMap.congr_fun hρ r, sub_self]
  let D : A_k →ₗ[k] k := (σ ∘ₗ (z.ofConv.toLinearMap.restrictScalars F) ∘ₗ
    (inclA).toLinearMap).liftBaseChange k
  have hDt : ∀ (r : k) (a : A₀), D (r ⊗ₜ a) = r * σ (z.ofConv (1 ⊗ₜ a)) := fun _ _ => rfl
  have hD1 : ∀ a : A₀, D (1 ⊗ₜ a) = σ (z.ofConv (1 ⊗ₜ a)) := fun a => by rw [hDt, one_mul]
  have hzI : ∀ b ∈ I_Q0, z.ofConv ((1 : k) ⊗ₜ[F] b) = 0 :=
    (killsIdeal_unipotent_iff (R := F) (A := A₀) (c := c₀) k (extPts F k A₀ k z)).2
      ((extPts_mem_uniSubgroup_iff k c₀ z).2 hz)
  have hD : ∀ a ∈ I_Q, D a = 0 := by
    intro a ha
    rw [dynamicUnipotentIdeal_cocharExt] at ha
    refine map_eq_zero_of_mem_map k D.toAddMonoidHom (fun r b hb => ?_) ha
    change D (r ⊗ₜ b) = 0
    rw [hDt, hzI b hb, map_zero, mul_zero]
  let d : (A_k ⧸ I_Q) →ₗ[k] k := ((I_Q).restrictScalars k).liftQ D hD
  have hd : ∀ a : A_k, d (Ideal.Quotient.mk I_Q a) = D a := fun _ => rfl
  have hd1 : ∀ a : A₀, d (uniQuotExt k c₀ (Ideal.Quotient.mk I_Q0 a)) = σ (z.ofConv (1 ⊗ₜ a)) :=
    fun a => by rw [uniQuotExt_mk, hd, hD1]
  have hlt : ∀ m : ℕ, m < n → ∀ a : A_k, Ideal.Quotient.mk I_Q a ∈
      uniGradeSubmodule (A := k ⊗[F] A₀) (cocharExt k c₀) m → D a = 0 := by
    intro m hm a ha
    rw [← hd]
    refine eq_zero_of_uniQuotExt d (fun b hb => ?_) ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨r, hr⟩ := hzF m hm b hb
    rw [hd1, ← hr, hσF]
  have hmul : ∀ i j : ℕ, 0 < i → 0 < j → i + j = n →
      ∀ x ∈ uniGradeSubmodule (A := k ⊗[F] A₀) (cocharExt k c₀) i,
      ∀ y ∈ uniGradeSubmodule (A := k ⊗[F] A₀) (cocharExt k c₀) j, d (x * y) = 0 := by
    intro i j hi hj hij x hx y hy
    refine eq_zero_of_uniQuotExt (d ∘ₗ LinearMap.mulRight k y) (fun b hb => ?_) hx
    refine eq_zero_of_uniQuotExt (d ∘ₗ LinearMap.mulLeft k (uniQuotExt k c₀ b))
      (fun b' hb' => ?_) hy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b'
    obtain ⟨r, hr⟩ := hzF i (by omega) b hb
    obtain ⟨r', hr'⟩ := hzF j (by omega) b' hb'
    have h1 : z.ofConv ((1 : k) ⊗ₜ[F] (b * b')) = z.ofConv (1 ⊗ₜ b) * z.ofConv (1 ⊗ₜ b') :=
      map_mul (extPts F k A₀ k z).ofConv b b'
    change d (uniQuotExt k c₀ (Ideal.Quotient.mk I_Q0 b) *
      uniQuotExt k c₀ (Ideal.Quotient.mk I_Q0 b')) = 0
    rw [← map_mul, ← map_mul, hd1, h1, ← hr, ← hr', ← map_mul, hσF]
  have hinv : ∀ g ∈ J, ∀ a : A_k, Ideal.Quotient.mk I_Q a ∈
      uniGradeSubmodule (A := k ⊗[F] A₀) (cocharExt k c₀) n →
      d (Ideal.Quotient.mk I_Q (conjAlgEquiv g a)) = d (Ideal.Quotient.mk I_Q a) := by
    intro g hg a ha
    rw [hd, hd]
    have hq : z * (g * z⁻¹ * g⁻¹) ∈ uniSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀) :=
      mul_mem hz (conj_mem_uniSubgroup_of_mem_leviSubgroup (hJL hg) (inv_mem hz))
    refine conj_invariant hq (hJL hg) hD hlt ?_ ha
    have hqg : z * (g * z⁻¹ * g⁻¹) * g = z₀ * g * z₀⁻¹ := by
      rw [eq_mul_inv_of_mul_eq (hzJ g hg)]; group
    rw [hqg]
    have h := twist_equation k (c₀ := c₀) hH hred (g := fun h => z₀⁻¹ * h * z₀) (z := z)
      (fun h hh b => ?_) (fun h hh => ?_) σ ((hJ g).1 hg)
    · have e : z₀⁻¹ * (z₀ * g * z₀⁻¹) * z₀ = g := by group
      beta_reduce at h
      rw [e] at h
      exact h
    · have e : z₀ * (z₀⁻¹ * h * z₀) * z₀⁻¹ = h := by group
      have h1 := apply_dynCoeff_zero hz₀ (hJL ((hJ (z₀⁻¹ * h * z₀)).2 (e.symm ▸ hh)))
        ((1 : k) ⊗ₜ[F] b)
      rw [e, dynCoeff_cocharExt_one_tmul] at h1
      exact h1.symm
    · have e : z₀ * (z₀⁻¹ * h * z₀) * z₀⁻¹ = h := by group
      have h1 := hzJ (z₀⁻¹ * h * z₀) ((hJ _).2 (e.symm ▸ hh))
      rwa [e] at h1
  obtain ⟨φ, hφ, hφJ, hφ0, hφn⟩ :=
    LeadingTerm.exists_leadingTerm_of_functional hJL hdim hn d hmul hinv
  refine ⟨z * φ, mul_mem hz hφ, fun g hg => ?_, fun m hm a ha => ?_⟩
  · rw [← mul_assoc, hzJ g hg, mul_assoc, mul_assoc, hφJ g hg]
  · have ha' := uniQuotExt_mem_uniGradeSubmodule k c₀ ha
    rw [uniQuotExt_mk] at ha'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [LeadingTerm.mul_apply_of_lt hz hφ hφ0 hm ha']
      exact hzF m hm a ha
    · refine ⟨ρ (z.ofConv (1 ⊗ₜ a)), ?_⟩
      rw [LeadingTerm.mul_apply_of_eq hz hφ hn hφ0 ha', hφn _ ha', hd, hD1, hσ, add_sub_cancel]

variable {c₀} in
/-- A point `z ∈ Q(k)` with values in `F` in all degrees is a point of `Q(F)`. -/
private lemma exists_pointExt_eq [Algebra.FiniteType F A₀] : ∃ N : ℕ,
    ∀ z ∈ uniSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀),
      (∀ m : ℕ, m < N → ∀ a : A₀, Ideal.Quotient.mk I_Q0 a ∈ uniGradeSubmodule c₀ m →
        ∃ r : F, algebraMap F k r = z.ofConv (1 ⊗ₜ a)) →
      ∃ u ∈ uniSubgroup F F c₀, pointExt k u = z := by
  classical
  obtain ⟨S, hS⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra F A₀).FG)
  choose t ht0 hts using fun a : A₀ => exists_sum_uniGrade c₀ (Ideal.Quotient.mk I_Q0 a)
  refine ⟨(S.biUnion t).sup id + 1, fun z hz hzF => ?_⟩
  set y : WithConv (A₀ →ₐ[F] k) := extPts F k A₀ k z with hy
  have hyU : y ∈ uniSubgroup F k c₀ := (extPts_mem_uniSubgroup_iff k c₀ z).2 hz
  have hyI : KillsIdeal F A₀ I_Q0 y := (killsIdeal_unipotent_iff k y).2 hyU
  let yb : (A₀ ⧸ I_Q0) →ₐ[F] k := Ideal.Quotient.liftₐ I_Q0 y.ofConv hyI
  have hyb : ∀ a, yb (Ideal.Quotient.mk I_Q0 a) = y.ofConv a := fun _ => rfl
  have hgen : ∀ a ∈ S, y.ofConv a ∈ (⊥ : Subalgebra F k) := by
    intro a ha
    rw [← hyb, ← hts a, map_sum]
    refine sum_mem fun m hm => ?_
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (uniGrade c₀ m (Ideal.Quotient.mk I_Q0 a))
    have hmN : m < (S.biUnion t).sup id + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨a, ha, hm⟩))
    obtain ⟨r, hr⟩ := hzF m hmN b (hb ▸ LinearMap.mem_range_self _ _)
    rw [← hb, hyb]
    exact Algebra.mem_bot.2 ⟨r, hr⟩
  have hall : ∀ a, y.ofConv a ∈ (⊥ : Subalgebra F k) := by
    have hle : (⊤ : Subalgebra F A₀) ≤ (⊥ : Subalgebra F k).comap y.ofConv := by
      rw [← hS]
      exact Algebra.adjoin_le hgen
    exact fun a => hle Algebra.mem_top
  let u : WithConv (A₀ →ₐ[F] F) :=
    toConv ((Algebra.botEquiv F k).toAlgHom.comp (y.ofConv.codRestrict ⊥ hall))
  have hu : ∀ a, algebraMap F k (u.ofConv a) = y.ofConv a := by
    intro a
    have h := (Algebra.botEquiv F k).symm_apply_apply (y.ofConv.codRestrict ⊥ hall a)
    rw [Algebra.botEquiv_symm_apply] at h
    exact congrArg Subtype.val h
  refine ⟨u, (killsIdeal_unipotent_iff F u).1 fun a ha => ?_, ?_⟩
  · apply (algebraMap F k).injective
    rw [hu, hyI a ha, map_zero]
  · apply (extPts F k A₀ k).injective
    rw [extPts_pointExt]
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    rw [convPost_ofConv_apply]
    exact hu a

/-- **Descent of conjugacy into a Levi subgroup.** Let `k / F` be an extension of fields with `k`
algebraically closed, `G = Spec A₀` an affine algebraic group over `F`, `c₀` a cocharacter of `G`
over `F` with base change `c`, and `Q = U_G(c)`. Let `H ≤ G(k)` be the group of `k`-points of a
closed subgroup scheme defined over `F` (by the ideal `I₀`) whose base change to `k` is reduced.
Suppose that `J = z₀⁻¹ H z₀ ≤ L_c(k)` for some `z₀ ∈ Q(k)` and that
`dim (Q ∩ C_G(J)) = dim (Lie Q)^J`. Then `u⁻¹ H u ≤ L_c(k)` for some `u ∈ U_G(c₀)(F)`. -/
theorem exists_uniSubgroup_conj_mem_leviSubgroup [IsAlgClosed k] [Algebra.FiniteType F A₀]
    {H J : Subgroup (WithConv (k ⊗[F] A₀ →ₐ[k] k))} {I₀ : Ideal A₀}
    (hH : ∀ h, h ∈ H ↔ KillsIdeal k (k ⊗[F] A₀)
      (I₀.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀)) h)
    (hred : _root_.IsReduced (k ⊗[F] A₀ ⧸
      (I₀.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀) : Ideal (k ⊗[F] A₀))))
    {z₀ : WithConv (k ⊗[F] A₀ →ₐ[k] k)}
    (hz₀ : z₀ ∈ uniSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀))
    (hJ : ∀ g, g ∈ J ↔ z₀ * g * z₀⁻¹ ∈ H)
    (hJL : J ≤ leviSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀))
    (hdim : algDim (k ⊗[F] A₀ ⧸ (dynamicUnipotentIdeal k (k ⊗[F] A₀) (cocharExt k c₀) ⊔
        centralizerPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
        (dynamicUnipotentIdeal k (k ⊗[F] A₀) (cocharExt k c₀)) :
        Submodule k (PointDerivation k (k ⊗[F] A₀)))) :
    ∃ u ∈ uniSubgroup F F c₀, ∀ h ∈ H, (pointExt k u)⁻¹ * h * pointExt k u ∈
      leviSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀) := by
  have main : ∀ n : ℕ, ∃ z ∈ uniSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀),
      (∀ g ∈ J, z₀ * g * z₀⁻¹ * z = z * g) ∧
      ∀ m : ℕ, m < n + 1 → ∀ a : A₀, Ideal.Quotient.mk I_Q0 a ∈ uniGradeSubmodule c₀ m →
        ∃ r : F, algebraMap F k r = z.ofConv (1 ⊗ₜ a) := by
    intro n
    induction n with
    | zero =>
      refine ⟨z₀, hz₀, fun g _ => by group, fun m hm a ha => ?_⟩
      obtain rfl : m = 0 := by omega
      obtain ⟨r, hr⟩ := (mem_uniGradeSubmodule_zero_iff c₀).1 ha
      have hmem : a - algebraMap F A₀ r ∈ I_Q0 := by
        rw [← Ideal.Quotient.eq, ← hr]; rfl
      have h0 : (extPts F k A₀ k z₀).ofConv (a - algebraMap F A₀ r) = 0 :=
        (killsIdeal_unipotent_iff (R := F) (A := A₀) (c := c₀) k (extPts F k A₀ k z₀)).2
          ((extPts_mem_uniSubgroup_iff k c₀ z₀).2 hz₀) _ hmem
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
      exact ⟨r, h0.symm⟩
    | succ n ih =>
      obtain ⟨z, hz, hzJ, hzF⟩ := ih
      exact step k hH hred hz₀ hJ hJL hdim n.succ_pos hz hzJ hzF
  obtain ⟨N, hN⟩ := exists_pointExt_eq k (c₀ := c₀)
  obtain ⟨z, hz, hzJ, hzF⟩ := main N
  obtain ⟨u, hu, rfl⟩ := hN z hz fun m hm => hzF m (by omega)
  refine ⟨u, hu, fun h hh => ?_⟩
  have e : z₀ * (z₀⁻¹ * h * z₀) * z₀⁻¹ = h := by group
  have hg : z₀⁻¹ * h * z₀ ∈ J := (hJ _).2 (e.symm ▸ hh)
  have h1 := hzJ _ hg
  rw [e] at h1
  rw [mul_assoc, h1, inv_mul_cancel_left]
  exact hJL hg

/-- **Descent of conjugacy into a Levi subgroup, for cocharacters.** Under the hypotheses of
`exists_uniSubgroup_conj_mem_leviSubgroup`, there is `u ∈ U_G(c₀)(F)` such that
`H ≤ L_{u · c₀}(k)`; here `u · c₀` is a cocharacter of `G` over `F`. -/
theorem exists_le_leviSubgroup_cocharExt_conj [IsAlgClosed k] [Algebra.FiniteType F A₀]
    {H J : Subgroup (WithConv (k ⊗[F] A₀ →ₐ[k] k))} {I₀ : Ideal A₀}
    (hH : ∀ h, h ∈ H ↔ KillsIdeal k (k ⊗[F] A₀)
      (I₀.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀)) h)
    (hred : _root_.IsReduced (k ⊗[F] A₀ ⧸
      (I₀.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] k ⊗[F] A₀) : Ideal (k ⊗[F] A₀))))
    {z₀ : WithConv (k ⊗[F] A₀ →ₐ[k] k)}
    (hz₀ : z₀ ∈ uniSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀))
    (hJ : ∀ g, g ∈ J ↔ z₀ * g * z₀⁻¹ ∈ H)
    (hJL : J ≤ leviSubgroup (A := k ⊗[F] A₀) k k (cocharExt k c₀))
    (hdim : algDim (k ⊗[F] A₀ ⧸ (dynamicUnipotentIdeal k (k ⊗[F] A₀) (cocharExt k c₀) ⊔
        centralizerPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
        (dynamicUnipotentIdeal k (k ⊗[F] A₀) (cocharExt k c₀)) :
        Submodule k (PointDerivation k (k ⊗[F] A₀)))) :
    ∃ u ∈ uniSubgroup F F c₀, H ≤ leviSubgroup (A := k ⊗[F] A₀) k k
      (cocharExt k (Cocharacter.conj F ((baseSpecIsoUnit F).inv ≫ Spec.mapMulEquiv u) c₀)) := by
  obtain ⟨u, hu, huH⟩ :=
    exists_uniSubgroup_conj_mem_leviSubgroup k c₀ hH hred hz₀ hJ hJL hdim
  refine ⟨u, hu, fun h hh => ?_⟩
  rw [cocharExt_conj]
  exact (mem_leviSubgroup_cocharConj_iff (pointExt k u) h _).2 (huH h hh)

end Descent

end DescentLevi

end AlgebraicGeometry.GroupScheme
