import AlgGroups.Structure.RankOne
import AlgGroups.Structure.UnipotentRadicalParabolic
import AlgGroups.Structure.RootSubgroups.BruhatChart

/-!
# Bruhat decomposition for a group with Weyl group of order two (abstract form)

`k` is an algebraically closed field, `G = Spec A` a connected reductive group (`A` a commutative
Hopf domain of finite type), `T = Spec (A ⧸ I)` a maximal torus with `N_G(T)(k) = T(k) ∪ n₀ T(k)`,
`n₀ ∉ T(k)`, and `c` a cocharacter with `L_G(c) = T`, so that `B = P_G(c)` is a Borel subgroup of
codimension one (`algDim_eq_algDim_dynamicParabolicIdeal_add_one`).

We show: if `γ : 𝔸¹ → G` is a curve (given by `Γ : A →ₐ[k] k[X]`) avoiding `B` and not contained in
a single coset `γ(b) B`, then every `g ∈ G(k) \ B(k)` lies in `γ(a) B(k)` for some `a ∈ k`.

Proof. Take a representation `ρ` of `G` and `u₀` whose line has stabilizer exactly `B`, with closed
orbit cone, and a linear form `ℓ` with `ℓ(u₀) = 0` and `ℓ(g u₀) = 0 ⇒ g ∈ B` (the data behind
`exists_vanishing_in_dynamicParabolic`). Change coordinates so that `ℓ` is a coordinate `i₀`; the
orbit chart for `i₀` has dimension `dim G - dim B = 1` (`algDim_orbitChart_add_stabLine`). The curve
lies in this chart, and `exists_aeval_curve_of_chart` gives `a` with `[g u₀] = [γ(a) u₀]`.

## Main results

* `Comodule.conjEquiv`: a comodule transported along a linear automorphism.
* `exists_rep_linear_separating_dynamicParabolic`: `B` is the stabilizer of a line `[u₀]` and a
  linear form vanishes on the orbit of `u₀` exactly along `B`.
* `exists_curve_inv_mul_killsIdeal`: the curve statement above.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section ConjComodule

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {V : Type*} [AddCommGroup V] [Module k V]

omit [IsAlgClosed k] in
/-- A comodule transported along a linear automorphism `e` of the underlying space:
`ρ' = (e ⊗ id) ∘ ρ ∘ e⁻¹`. -/
noncomputable def Comodule.conjEquiv (ρ : Comodule k A V) (e : V ≃ₗ[k] V) : Comodule k A V where
  coact := e.toLinearMap.rTensor A ∘ₗ ρ.coact ∘ₗ e.symm.toLinearMap
  coassoc := by
    have hρ := ρ.coassoc
    have hnat : (TensorProduct.assoc k V A A).toLinearMap ∘ₗ
        (e.toLinearMap.rTensor A).rTensor A =
        e.toLinearMap.rTensor (A ⊗[k] A) ∘ₗ (TensorProduct.assoc k V A A).toLinearMap := by
      apply TensorProduct.ext_threefold
      intro x y z
      rfl
    have hcomm : (Coalgebra.comul (R := k) (A := A)).lTensor V ∘ₗ e.toLinearMap.rTensor A =
        e.toLinearMap.rTensor (A ⊗[k] A) ∘ₗ (Coalgebra.comul (R := k) (A := A)).lTensor V := by
      rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
    have hid : e.symm.toLinearMap.rTensor A ∘ₗ e.toLinearMap.rTensor A = LinearMap.id := by
      rw [← LinearMap.rTensor_comp, LinearEquiv.symm_comp, LinearMap.rTensor_id]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.rTensor_comp_apply]
    have h1 := LinearMap.congr_fun hnat
      ((ρ.coact.rTensor A) (e.symm.toLinearMap.rTensor A (e.toLinearMap.rTensor A
        (ρ.coact (e.symm v)))))
    have h2 := LinearMap.congr_fun hid (ρ.coact (e.symm v))
    have h3 := LinearMap.congr_fun hρ (e.symm v)
    have h4 := LinearMap.congr_fun hcomm (ρ.coact (e.symm v))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  counit := by
    apply LinearMap.ext
    intro v
    have hρ := LinearMap.congr_fun ρ.counit (e.symm v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap] at hρ ⊢
    have key : ∀ z : V ⊗[k] A, (TensorProduct.rid k V)
        ((Coalgebra.counit (R := k) (A := A)).lTensor V (e.toLinearMap.rTensor A z)) =
        e ((TensorProduct.rid k V) ((Coalgebra.counit (R := k) (A := A)).lTensor V z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x a => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [key, hρ, LinearEquiv.apply_symm_apply]

omit [IsAlgClosed k] in
lemma Comodule.conjEquiv_toAutHom (ρ : Comodule k A V) (e : V ≃ₗ[k] V)
    (g : WithConv (A →ₐ[k] k)) (v : V) :
    (ρ.conjEquiv e).toAutHom g (e v) = e (ρ.toAutHom g v) := by
  change (TensorProduct.rid k V) (g.ofConv.toLinearMap.lTensor V
      (e.toLinearMap.rTensor A (ρ.coact (e.symm (e v))))) =
    e ((TensorProduct.rid k V) (g.ofConv.toLinearMap.lTensor V (ρ.coact v)))
  rw [LinearEquiv.symm_apply_apply]
  generalize ρ.coact v = z
  induction z using TensorProduct.inductionOn with
  | tmul x a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end ConjComodule

section Coordinate

variable {m : ℕ}

omit [IsAlgClosed k] in
/-- A nonzero linear form on `kᵐ` is a coordinate function after a linear change of
coordinates. -/
lemma exists_linearEquiv_apply_eq (ℓ : (Fin m → k) →ₗ[k] k) (hℓ : ℓ ≠ 0) :
    ∃ (e : (Fin m → k) ≃ₗ[k] (Fin m → k)) (i₀ : Fin m), ∀ v, e v i₀ = ℓ v := by
  classical
  have hj : ∃ j, ℓ (Pi.single j 1) ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (LinearMap.pi_ext' fun j => LinearMap.ext_ring (h j))
  obtain ⟨j, hj⟩ := hj
  let e₀ : (Fin m → k) →ₗ[k] (Fin m → k) :=
    LinearMap.pi fun i => if i = j then ℓ else LinearMap.proj i
  have he₀ : ∀ v i, e₀ v i = if i = j then ℓ v else v i := by
    intro v i
    change (if i = j then ℓ else LinearMap.proj i) v = _
    split_ifs <;> rfl
  have hinj : Function.Injective e₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hoff : ∀ i, i ≠ j → v i = 0 := fun i hi => by
      have := congrFun hv i
      simpa [he₀, hi] using this
    have hv' : v = v j • Pi.single j 1 := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hoff i hi, hi]
    have hℓv : ℓ v = 0 := by
      have := congrFun hv j
      simpa [he₀] using this
    rw [hv', map_smul, smul_eq_mul] at hℓv
    have hvj : v j = 0 := (mul_eq_zero.mp hℓv).resolve_right hj
    rw [hv', hvj, zero_smul]
  refine ⟨LinearEquiv.ofInjectiveEndo e₀ hinj, j, fun v => ?_⟩
  change e₀ v j = ℓ v
  simp [he₀]

end Coordinate

section StabLine

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {m : ℕ}

omit [IsAlgClosed k] in
/-- If `ρ(x) v` and `ρ(y) v` have proportional coordinates (with nonzero coordinate `i₀`), then
`y⁻¹ x` stabilizes the line of `v`. -/
lemma inv_mul_mem_stabLineSubgroup (ρ : Comodule k A (Fin m → k)) (v : Fin m → k)
    (x y : WithConv (A →ₐ[k] k)) (i₀ : Fin m) (hx : ρ.toAutHom x v i₀ ≠ 0)
    (hy : ρ.toAutHom y v i₀ ≠ 0)
    (h : ∀ j, ρ.toAutHom x v j * ρ.toAutHom y v i₀ = ρ.toAutHom y v j * ρ.toAutHom x v i₀) :
    y⁻¹ * x ∈ stabLineSubgroup ρ v := by
  set c := ρ.toAutHom x v i₀ / ρ.toAutHom y v i₀
  have hxy : ρ.toAutHom x v = c • ρ.toAutHom y v := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hy, h j, mul_comm]
  refine ⟨c, div_ne_zero hx hy, ?_⟩
  rw [map_mul]
  change ρ.toAutHom y⁻¹ (ρ.toAutHom x v) = c • v
  rw [hxy, map_smul]
  congr 1
  change (ρ.toAutHom y⁻¹ * ρ.toAutHom y) v = v
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

end StabLine

section RankOneRep

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- Let `G` be connected reductive with maximal torus `T` such that `N_G(T)(k) = T(k) ∪ n₀ T(k)`
with `n₀ ∉ T(k)`, and `c` a cocharacter with `L_G(c) = T`. Then `B = P_G(c)` is the stabilizer of
the line of some `u₀` in a representation `ρ`, and some linear form `ℓ` vanishes at `u₀` and, on
the orbit of `u₀`, only on the line of `u₀`. (The data behind
`exists_vanishing_in_dynamicParabolic`; the proof is the same.) -/
theorem exists_rep_linear_separating_dynamicParabolic
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    {n₀ : WithConv (A →ₐ[k] k)} (hn₀ : n₀ ∈ normalizerPoints k I)
    (hn₀T : ¬ KillsIdeal k A I n₀)
    (hW : ∀ n ∈ normalizerPoints k I, KillsIdeal k A I n ∨ KillsIdeal k A I (n₀⁻¹ * n))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hL : dynamicLeviIdeal k A c = I)
    (hB : IsBorelIdeal k A (dynamicParabolicIdeal k A c)) :
    ∃ (m : ℕ) (ρ : Comodule k A (Fin m → k)) (u₀ : Fin m → k) (ℓ : (Fin m → k) →ₗ[k] k),
      u₀ ≠ 0 ∧
      (∀ g : WithConv (A →ₐ[k] k),
        KillsIdeal k A (dynamicParabolicIdeal k A c) g ↔ g ∈ stabLineSubgroup ρ u₀) ∧
      ℓ u₀ = 0 ∧
      ∀ g : WithConv (A →ₐ[k] k), ℓ (ρ.toAutHom g u₀) = 0 →
        KillsIdeal k A (dynamicParabolicIdeal k A c) g := by
  classical
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have hBT : dynamicParabolicIdeal k A c ≤ I :=
    hL ▸ dynamicParabolicIdeal_le_dynamicLeviIdeal k A c
  generalize dynamicParabolicIdeal k A c = I_B at hB hBT ⊢
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  have hn₀B : ¬ KillsIdeal k A I_B n₀ := fun h =>
    hn₀T (killsIdeal_of_mem_normalizerPoints_of_killsIdeal_borel hred hT hB hBT hn₀ h)
  obtain ⟨m, ρ, u₀, hstab, hOcl⟩ := exists_rep_stabLine_eq_borel hB
  obtain ⟨S, hLA⟩ := exists_laurentAction_cocharEval ρ c
  have hgO : ∀ t : kˣ, ∀ v ∈ { u | ∃ (a : k) (g : WithConv (A →ₐ[k] k)),
      a ≠ 0 ∧ u = a • ρ.toAutHom g u₀ },
      (ρ.toAutHom (cocharEval (k := k) c t)).toLinearMap v ∈ { u | ∃ (a : k)
        (g : WithConv (A →ₐ[k] k)), a ≠ 0 ∧ u = a • ρ.toAutHom g u₀ } := by
    rintro t _ ⟨a, g, ha, rfl⟩
    refine ⟨a, cocharEval (k := k) c t * g, ha, ?_⟩
    rw [map_mul]
    change ρ.toAutHom _ (a • _) = a • ρ.toAutHom _ (ρ.toAutHom g u₀)
    rw [map_smul]
  have hu₀O : u₀ ∈ { u | ∃ (a : k) (g : WithConv (A →ₐ[k] k)),
      a ≠ 0 ∧ u = a • ρ.toAutHom g u₀ } :=
    ⟨1, 1, one_ne_zero, by rw [map_one, one_smul]; rfl⟩
  have hu₀ : u₀ ≠ 0 := hOcl.ne_zero _ hu₀O
  have hcT : ∀ t : kˣ, KillsIdeal k A I (cocharEval (k := k) c t) :=
    (cocharFactorsThrough_iff_forall_cocharEval I c).mp
      (cocharFactorsThrough_of_dynamicLeviIdeal_le c hT hL.le)
  have hstabB : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g →
      ∃ a : k, a ≠ 0 ∧ ρ.toAutHom g u₀ = a • u₀ := fun g hg => (hstab g).mp hg
  have hu₁ : ρ.toAutHom n₀ u₀ ≠ 0 := (ρ.toAutHom n₀).map_ne_zero_iff.mpr hu₀
  obtain ⟨a, ha, h0⟩ := hLA.exists_apply_eq_self hu₀ (fun t => by
    obtain ⟨χ, _, h⟩ := hstabB _ (fun x hx => hcT t x (hBT hx))
    exact ⟨χ, h⟩)
  obtain ⟨a', ha', h1⟩ := hLA.exists_apply_eq_self hu₁ (fun t => by
    have hconj : KillsIdeal k A I (n₀⁻¹ * cocharEval (k := k) c t * n₀) :=
      ((mem_normalizerPoints_iff I n₀).mp hn₀ _ (hcT t)).2
    obtain ⟨χ, _, h⟩ := hstabB _ (fun x hx => hconj x (hBT hx))
    refine ⟨χ, ?_⟩
    change ρ.toAutHom (cocharEval (k := k) c t) (ρ.toAutHom n₀ u₀) = χ • ρ.toAutHom n₀ u₀
    rw [← map_smul, ← h]
    have e : cocharEval (k := k) c t * n₀ = n₀ * (n₀⁻¹ * cocharEval (k := k) c t * n₀) := by
      group
    change (ρ.toAutHom (cocharEval (k := k) c t) * ρ.toAutHom n₀) u₀ =
      (ρ.toAutHom n₀ * ρ.toAutHom (n₀⁻¹ * cocharEval (k := k) c t * n₀)) u₀
    rw [← map_mul, ← map_mul, ← e])
  have hindep : ∀ b : k, ρ.toAutHom n₀ u₀ ≠ b • u₀ := fun b hEq =>
    hn₀B ((hstab n₀).mpr ⟨b, fun h0' => hu₁ (by rw [hEq, h0', zero_smul]), hEq⟩)
  have hfix : ∀ w ∈ { u | ∃ (a : k) (g : WithConv (A →ₐ[k] k)),
      a ≠ 0 ∧ u = a • ρ.toAutHom g u₀ }, ∀ n ∈ S, cocharWeightComp ρ c n w = w →
      (∃ b : k, w = b • u₀) ∨ ∃ b : k, w = b • ρ.toAutHom n₀ u₀ := by
    rintro w ⟨a₁, g, ha₁, rfl⟩ n hn hnw
    have hw : ∀ t : kˣ, ρ.toAutHom (cocharEval (k := k) c t) (ρ.toAutHom g u₀) =
        (t : k) ^ n • ρ.toAutHom g u₀ := by
      intro t
      have h2 := hLA.apply_weight t hn (a₁ • ρ.toAutHom g u₀)
      rw [hnw] at h2
      have h3 : a₁ • ρ.toAutHom (cocharEval (k := k) c t) (ρ.toAutHom g u₀) =
          a₁ • ((t : k) ^ n • ρ.toAutHom g u₀) := by
        rw [smul_comm a₁, ← h2]
        exact (map_smul (ρ.toAutHom (cocharEval (k := k) c t)) a₁ _).symm
      exact smul_right_injective _ ha₁ h3
    have hcB : ∀ t : kˣ, KillsIdeal k A I_B (g⁻¹ * cocharEval (k := k) c t * g) := fun t =>
      (hstab _).mpr ⟨(t : k) ^ n, zpow_ne_zero _ t.ne_zero, by
        rw [map_mul, map_mul]
        change ρ.toAutHom g⁻¹ (ρ.toAutHom (cocharEval (k := k) c t) (ρ.toAutHom g u₀)) = _
        rw [hw t, map_smul]
        congr 1
        change (ρ.toAutHom g⁻¹ * ρ.toAutHom g) u₀ = u₀
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl⟩
    have hB' := isBorelIdeal_conj hB g
    obtain ⟨_, _, _, hk', _, _⟩ := conj_hopfIdeal_properties g I_B
    have hB'T : Ideal.comap (conjAlgEquiv g).toRingHom I_B ≤ I :=
      borel_le_of_forall_killsIdeal_cocharEval hT c hL hB' (fun t => (hk' _).mpr (hcB t))
    obtain ⟨b, hb, hnb⟩ := exists_killsIdeal_borel_mul_inv_mem_normalizerPoints hT hB hBT g hB'T
    obtain ⟨β, hβ, hbu⟩ := hstabB b hb
    have hg : g = (g * b⁻¹) * b := by group
    have hgu : ρ.toAutHom g u₀ = β • ρ.toAutHom (g * b⁻¹) u₀ := by
      conv_lhs => rw [hg, map_mul]
      change ρ.toAutHom (g * b⁻¹) (ρ.toAutHom b u₀) = _
      rw [hbu, map_smul]
    rcases hW _ hnb with h | h
    · obtain ⟨γ, _, hγ⟩ := hstabB _ (fun x hx => h x (hBT hx))
      exact Or.inl ⟨a₁ * β * γ, by rw [hgu, hγ, smul_smul, smul_smul]⟩
    · obtain ⟨γ, _, hγ⟩ := hstabB _ (fun x hx => h x (hBT hx))
      refine Or.inr ⟨a₁ * β * γ, ?_⟩
      have e : g * b⁻¹ = n₀ * (n₀⁻¹ * (g * b⁻¹)) := by group
      rw [hgu, e, map_mul]
      change a₁ • β • ρ.toAutHom n₀ (ρ.toAutHom (n₀⁻¹ * (g * b⁻¹)) u₀) = _
      rw [hγ, map_smul, smul_smul, smul_smul]
  obtain ⟨ℓ, hℓ0, hℓ⟩ := hLA.exists_linear_separating hOcl hgO hfix ha ha' h0 h1 hindep
  refine ⟨m, ρ, u₀, ℓ, hu₀, hstab, hℓ0, fun g hg => ?_⟩
  obtain ⟨a₂, ha₂⟩ := hℓ _ ⟨1, g, one_ne_zero, (one_smul _ _).symm⟩ hg
  exact (hstab g).mpr ⟨a₂, fun h0' =>
    (ρ.toAutHom g).map_ne_zero_iff.mpr hu₀ (by rw [ha₂, h0', zero_smul]), ha₂⟩

end RankOneRep

section CurveBruhat

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **Bruhat decomposition along a curve, Weyl group of order two.** Let `G` be connected
reductive with maximal torus `T`, `N_G(T)(k) = T(k) ∪ n₀ T(k)`, `n₀ ∉ T(k)`, and `c` a cocharacter
with `L_G(c) = T`; put `B = P_G(c)`. Let `γ(a) = (aeval a) ∘ Γ` be a curve `𝔸¹ → G` with
`γ(a) ∉ B(k)` for all `a` and `γ(b)⁻¹ γ(a) ∉ B(k)` for some `a, b`. Then every `g ∈ G(k) \ B(k)`
satisfies `γ(a)⁻¹ g ∈ B(k)` for some `a ∈ k`. -/
theorem exists_curve_inv_mul_killsIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    {n₀ : WithConv (A →ₐ[k] k)} (hn₀ : n₀ ∈ normalizerPoints k I)
    (hn₀T : ¬ KillsIdeal k A I n₀)
    (hW : ∀ n ∈ normalizerPoints k I, KillsIdeal k A I n ∨ KillsIdeal k A I (n₀⁻¹ * n))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hL : dynamicLeviIdeal k A c = I)
    (Γ : A →ₐ[k] Polynomial k)
    (hΓB : ∀ a : k, ¬ KillsIdeal k A (dynamicParabolicIdeal k A c)
      (WithConv.toConv ((Polynomial.aeval a).comp Γ)))
    (hΓnc : ∃ a b : k, ¬ KillsIdeal k A (dynamicParabolicIdeal k A c)
      ((WithConv.toConv ((Polynomial.aeval b).comp Γ))⁻¹ *
        WithConv.toConv ((Polynomial.aeval a).comp Γ)))
    (g : WithConv (A →ₐ[k] k)) (hg : ¬ KillsIdeal k A (dynamicParabolicIdeal k A c) g) :
    ∃ a : k, KillsIdeal k A (dynamicParabolicIdeal k A c)
      ((WithConv.toConv ((Polynomial.aeval a).comp Γ))⁻¹ * g) := by
  classical
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  -- `B` is a Borel subgroup of codimension one
  have hW' : ∀ n n' : WithConv (A →ₐ[k] k), n ∈ normalizerPoints k I →
      n' ∈ normalizerPoints k I →
      KillsIdeal k A I n ∨ KillsIdeal k A I n' ∨ KillsIdeal k A I (n⁻¹ * n') := by
    intro n n' hn hn'
    rcases hW n hn with h | h
    · exact Or.inl h
    rcases hW n' hn' with h' | h'
    · exact Or.inr (Or.inl h')
    · refine Or.inr (Or.inr ?_)
      have e : n⁻¹ * n' = (n₀⁻¹ * n)⁻¹ * (n₀⁻¹ * n') := by group
      rw [e, ← mem_killSubgroup_iff]
      exact mul_mem (inv_mem ((mem_killSubgroup_iff I _).mpr h)) ((mem_killSubgroup_iff I _).mpr h')
  have hB := isBorelIdeal_dynamicParabolicIdeal_of_weyl_le_two hred hT hW' c hL
  have hdim := algDim_eq_algDim_dynamicParabolicIdeal_add_one hred hT hn₀ hn₀T hW c hL
  obtain ⟨hB_hopf, hB_dom, _, _⟩ := id hB
  obtain ⟨m, ρ, u₀, ℓ, hu₀, hstab, -, hsep⟩ :=
    exists_rep_linear_separating_dynamicParabolic hred hT hn₀ hn₀T hW c hL hB
  set P := dynamicParabolicIdeal k A c with hP
  let γ : k → WithConv (A →ₐ[k] k) := fun a => WithConv.toConv ((Polynomial.aeval a).comp Γ)
  have hγ : ∀ a x, Polynomial.aeval a (Γ x) = (γ a).ofConv x := fun _ _ => rfl
  have hℓγ : ∀ a, ℓ (ρ.toAutHom (γ a) u₀) ≠ 0 := fun a h => hΓB a (hsep _ h)
  have hℓne : ℓ ≠ 0 := fun h => hℓγ 0 (by rw [h]; rfl)
  -- make `ℓ` a coordinate
  obtain ⟨e, i₀, he⟩ := exists_linearEquiv_apply_eq ℓ hℓne
  set ρ' := ρ.conjEquiv e
  set v := e u₀
  have hv : v ≠ 0 := fun h => hu₀ (e.injective (h.trans (map_zero e).symm))
  have hρ' : ∀ x : WithConv (A →ₐ[k] k), ρ'.toAutHom x v = e (ρ.toAutHom x u₀) :=
    fun x => Comodule.conjEquiv_toAutHom ρ e x u₀
  have hcoord : ∀ x : WithConv (A →ₐ[k] k), x.ofConv (orbitCoord ρ' v i₀) =
      ℓ (ρ.toAutHom x u₀) := fun x => by rw [eval_orbitCoord, hρ', he]
  have hstab' : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A P x ↔ x ∈ stabLineSubgroup ρ' v := by
    intro x
    rw [hstab]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨a, ha, by rw [hρ', h, map_smul]⟩
    · rintro ⟨a, ha, h⟩
      refine ⟨a, ha, e.injective ?_⟩
      rw [← hρ', h, map_smul]
  have hideal : stabLineHopfIdeal A ρ' v = P := by
    have hsub : stabLineSubgroup ρ' v = killSubgroup (k := k) P := by
      ext x
      rw [mem_killSubgroup_iff, hstab']
    unfold stabLineHopfIdeal
    rw [hsub]
    exact vanishingIdeal_killSubgroup P
  -- the orbit chart has dimension one
  have hwi₀ : orbitCoord ρ' v i₀ ≠ 0 := fun h => hℓγ 0 (by rw [← hcoord, h, map_zero])
  have hchart := algDim_orbitChart_add_stabLine ρ' hv i₀ hwi₀
  simp only at hchart
  rw [hideal] at hchart
  have hR : algDim (MvPolynomial.aeval (fun j => algebraMap A (Localization.Away
      (orbitCoord ρ' v i₀)) (orbitCoord ρ' v j) * IsLocalization.Away.invSelf
      (orbitCoord ρ' v i₀)) : MvPolynomial (Fin m) k →ₐ[k] _).range = 1 := by
    omega
  -- proportionality gives membership in `B`
  have hprop : ∀ x y : WithConv (A →ₐ[k] k), ℓ (ρ.toAutHom x u₀) ≠ 0 →
      ℓ (ρ.toAutHom y u₀) ≠ 0 → (∀ j, x.ofConv (orbitCoord ρ' v j) *
        y.ofConv (orbitCoord ρ' v i₀) = y.ofConv (orbitCoord ρ' v j) *
        x.ofConv (orbitCoord ρ' v i₀)) → KillsIdeal k A P (y⁻¹ * x) := by
    intro x y hx hy h
    rw [hstab']
    refine inv_mul_mem_stabLineSubgroup ρ' v x y i₀ ?_ ?_ fun j => ?_
    · rw [← eval_orbitCoord, hcoord]; exact hx
    · rw [← eval_orbitCoord, hcoord]; exact hy
    · simpa only [eval_orbitCoord] using h j
  have hnc : ∃ (j : Fin m) (a b : k),
      Polynomial.aeval a (Γ (orbitCoord ρ' v j)) * Polynomial.aeval b (Γ (orbitCoord ρ' v i₀)) ≠
        Polynomial.aeval b (Γ (orbitCoord ρ' v j)) * Polynomial.aeval a
          (Γ (orbitCoord ρ' v i₀)) := by
    obtain ⟨a, b, hab⟩ := hΓnc
    by_contra hall
    push Not at hall
    exact hab (hprop (γ a) (γ b) (hℓγ a) (hℓγ b) fun j => hall j a b)
  have hg' : g.ofConv (orbitCoord ρ' v i₀) ≠ 0 := by
    rw [hcoord]; exact fun h => hg (hsep g h)
  obtain ⟨a, ha⟩ := exists_aeval_curve_of_chart (orbitCoord ρ' v) i₀ hwi₀ hR Γ
    (fun a => by rw [hγ, hcoord]; exact hℓγ a) hnc g.ofConv hg'
  exact ⟨a, hprop g (γ a) (fun h => hg (hsep g h)) (hℓγ a) fun j => by
    rw [← hγ, ← hγ]; exact ha j⟩

end CurveBruhat

end GroupScheme

end AlgebraicGeometry
