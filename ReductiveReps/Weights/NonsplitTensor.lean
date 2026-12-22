import ReductiveReps.Weights.TensorSquare
import ReductiveReps.Weights.Orbits

/-!
# Extensions which become semisimple after tensoring with a self-dual module

Let `F` be an extension of a simple module `Q` by a simple module `P` which does not split, and let `B` be a module with a nondegenerate invariant form such that
`F ⊗ B` is semisimple. Then `F` embeds in `Hom(B, P ⊗ B)`, and it is a quotient of `Q ⊗ B ⊗ B`. So the weights of `F` are `α + β + β'`, where `β` and `-β'`
(or `β'`) are weights of `B`, and where `α` is a weight of `P` or a weight of `Q`, as we please.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals

namespace AlgebraicGeometry
namespace GroupScheme

section Semisimple

variable {k G V W B : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
  {ρ : Representation k G V} {τ : Representation k G W} {σ : Representation k G B}

/-- The action on a submodule. -/
noncomputable abbrev subRepOf (X : Subrepresentation ρ) : Representation k G X.toSubmodule :=
  ρ.subrepresentation X.toSubmodule fun g _ hw => X.apply_mem_toSubmodule g hw

/-- A quotient of a semisimple representation is semisimple. -/
theorem isSemisimple_of_surjective (h : ρ.IsSemisimpleRepresentation) (φ : V →ₗ[k] W) (hφ : Function.Surjective φ) (hc : ∀ g v, φ (ρ g v) = τ g (φ v)) :
    τ.IsSemisimpleRepresentation := by
  let K : Subrepresentation ρ := ⟨LinearMap.ker φ, fun g v hv => by rw [LinearMap.mem_ker, hc, LinearMap.mem_ker.1 hv, map_zero]⟩
  obtain ⟨N, hN⟩ := h.exists_isCompl K
  have hN' : (subRepOf N).IsSemisimpleRepresentation := h.of_injective N.toSubmodule.subtype N.toSubmodule.injective_subtype fun _ _ => rfl
  let ψ : N.toSubmodule →ₗ[k] W := φ ∘ₗ N.toSubmodule.subtype
  have hψ : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_zero ψ).2 fun x hx => ?_, fun p => ?_⟩
    · have h3 : (x : V) ∈ K ⊓ N := ⟨LinearMap.mem_ker.2 hx, x.2⟩
      rw [hN.inf_eq_bot] at h3
      exact Subtype.ext ((Submodule.mem_bot k).1 h3)
    · obtain ⟨v, rfl⟩ := hφ p
      have h3 : v ∈ K ⊔ N := by rw [hN.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h3
      exact ⟨⟨b, hb⟩, by rw [map_add, LinearMap.mem_ker.1 ha, zero_add]; rfl⟩
  let e := LinearEquiv.ofBijective ψ hψ
  refine hN'.of_injective e.symm.toLinearMap e.symm.injective fun g w => ?_
  obtain ⟨x, rfl⟩ := e.surjective w
  have h1 : τ g (e x) = e (subRepOf N g x) := (hc g x).symm
  rw [h1]
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- If `V ⊗ B` is semisimple, then so is `(Y / X) ⊗ B`. -/
theorem subquot_tprod_isSemisimple (h : (ρ.tprod σ).IsSemisimpleRepresentation) (X Y : Subrepresentation ρ) : ((subquotRep X Y).tprod σ).IsSemisimpleRepresentation := by
  have h1 : ((subRepOf Y).tprod σ).IsSemisimpleRepresentation := h.of_injective (Y.toSubmodule.subtype.rTensor B)
    (Module.Flat.rTensor_preserves_injective_linearMap _ Y.toSubmodule.injective_subtype) fun g v => by
      induction v using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
  refine isSemisimple_of_surjective h1 ((Submodule.mkQ (X.toSubmodule.comap Y.toSubmodule.subtype)).rTensor B)
    (LinearMap.rTensor_surjective _ (Submodule.mkQ_surjective _)) fun g v => ?_
  induction v using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

variable [FiniteDimensional k V] in
/-- A complement of `Y / X` in `Z / X` splits the extension. -/
theorem compl_of_inf_sup {X Y Z P : Subrepresentation ρ} (hXY : X ⋖ Y) (hYZ : Y ⋖ Z) (h1 : Y ⊓ P = X) (h2 : Y ⊔ P = Z) : Compl X Z := by
  have h6 : X ⋖ P := by
    rw [← h1]; refine inf_covBy_of_covBy_sup_left ?_; rw [h2]; exact hYZ
  rw [← h2]
  exact (compl_of_covBy hXY).sup hXY.le h6.le (compl_of_covBy h6)

end Semisimple

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
  {F P Q B V : Type*} [AddCommGroup F] [Module k F] [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q] [AddCommGroup B] [Module k B]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [FiniteDimensional k F] [FiniteDimensional k P] [FiniteDimensional k Q] [FiniteDimensional k B]
  {τ : Representation k (WithConv (A →ₐ[k] k)) F} {ρ : Representation k (WithConv (A →ₐ[k] k)) P} {χ : Representation k (WithConv (A →ₐ[k] k)) Q}
  {σ : Representation k (WithConv (A →ₐ[k] k)) B} {θ : Representation k (WithConv (A →ₐ[k] k)) V}

section Exact

variable (hτ : IsRational τ) (hρ : IsRational ρ) (hχ : IsRational χ) (hσ : IsRational σ) (hss : (τ.tprod σ).IsSemisimpleRepresentation)
  {j : P →ₗ[k] F} (hj : Function.Injective j) (hjc : ∀ g v, j (ρ g v) = τ g (j v))
include hT hσ hss hjc

include hτ hρ in
/-- The weights of `F` in terms of the submodule `P`. -/
theorem exists_wt_of_sub [Nontrivial B] (hj : Function.Injective j) (hns : ∀ K : Submodule k F, (∀ g, ∀ v ∈ K, τ g v ∈ K) → K ⊓ LinearMap.range j = ⊥ → K = ⊥)
    {μ : CharLattice k I} (hμ : wt I τ μ ≠ ⊥) : ∃ α β β', wt I ρ α ≠ ⊥ ∧ wt I σ β ≠ ⊥ ∧ wt I σ β' ≠ ⊥ ∧ μ + β = α + β' := by
  let E : Submodule k (F ⊗[k] B) := LinearMap.range (j.rTensor B)
  have hjt : ∀ g v, j.rTensor B (ρ.tprod σ g v) = τ.tprod σ g (j.rTensor B v) := fun g v => by
    induction v using TensorProduct.inductionOn with
    | tmul a b => change j (ρ g a) ⊗ₜ σ g b = τ g (j a) ⊗ₜ σ g b; rw [hjc]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hE : ∀ g, ∀ v ∈ E, τ.tprod σ g v ∈ E := by rintro g _ ⟨v, rfl⟩; exact ⟨_, hjt g v⟩
  obtain ⟨π, h1, h2, h3⟩ := hss.exists_projection E hE
  obtain ⟨v, hv, hv0⟩ := (wt I τ μ).ne_bot_iff.1 hμ
  -- some `π (v ⊗ b)` is not zero
  obtain ⟨b, hb⟩ : ∃ b, π (v ⊗ₜ b) ≠ 0 := by
    by_contra! h0
    let K : Submodule k F := ⨅ b, LinearMap.ker (π ∘ₗ (TensorProduct.mk k F B).flip b)
    have hK : ∀ {w}, w ∈ K ↔ ∀ b, π (w ⊗ₜ b) = 0 := fun {w} => by rw [Submodule.mem_iInf]; rfl
    have hK0 := hns K (fun g w hw => hK.2 fun b => by
      have h4 : τ g w ⊗ₜ[k] b = τ.tprod σ g (w ⊗ₜ σ g⁻¹ b) := by
        change _ = τ g w ⊗ₜ σ g (σ g⁻¹ b)
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [h4, h3, hK.1 hw, map_zero]) (le_antisymm (fun w hw => by
        obtain ⟨hw, ⟨x, rfl⟩⟩ := hw
        obtain ⟨b, hb⟩ := exists_ne (0 : B)
        have h4 := hK.1 hw b
        have h5 : π (j x ⊗ₜ b) = j x ⊗ₜ b := h2 _ ⟨x ⊗ₜ b, rfl⟩
        rw [h5] at h4
        obtain ⟨l, hl⟩ : ∃ l : Module.Dual k B, l b ≠ 0 := by
          by_contra! h0
          exact hb ((Module.forall_dual_apply_eq_zero_iff k b).1 h0)
        have h6 := congrArg (TensorProduct.rid k F ∘ l.lTensor F) h4
        simp only [Function.comp_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h6
        exact (Submodule.mem_bot k).2 ((smul_eq_zero.1 h6).resolve_left hl)) bot_le)
    exact hv0 ((Submodule.mem_bot k).1 (hK0 ▸ hK.2 h0))
  obtain ⟨β, b, hbw, hb⟩ : ∃ β, ∃ b ∈ wt I σ β, π (v ⊗ₜ b) ≠ 0 := by
    by_contra! h0
    suffices h : ∀ b, π (v ⊗ₜ b) = 0 from hb (h b)
    intro b
    have h7 : b ∈ ⨆ ν, wt I σ ν := by rw [iSup_wt_eq_top hT.isTorus hσ]; trivial
    induction h7 using Submodule.iSup_induction' with
    | mem β w hw => exact h0 β w hw
    | zero => rw [TensorProduct.tmul_zero, map_zero]
    | add a b _ _ ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, add_zero]
  have h5 : wt I ((τ.tprod σ).subrepresentation E fun g v hv => hE g v hv) (μ + β) ≠ ⊥ := (Submodule.ne_bot_iff _).2
    ⟨⟨_, h1 (v ⊗ₜ b)⟩, fun t ht => Subtype.ext (by
      change τ.tprod σ t (π (v ⊗ₜ b)) = _
      rw [← h3, tmul_mem_wt hv hbw t ht, map_smul]; rfl), fun h => hb (congrArg Subtype.val h)⟩
  have hjt' : ∀ g v, (j.rTensor B).rangeRestrict (ρ.tprod σ g v) = (τ.tprod σ).subrepresentation E (fun g v hv => hE g v hv) g ((j.rTensor B).rangeRestrict v) :=
    fun g v => Subtype.ext (hjt g v)
  obtain ⟨α, β', h6, h7, h8⟩ := exists_wt_of_tprod hT hρ hσ (wt_ne_bot_of_surjective (W := E) hT (hρ.tprod hσ) (j.rTensor B).rangeRestrict
    (LinearMap.surjective_rangeRestrict _) hjt' h5)
  exact ⟨α, β, β', h6, (Submodule.ne_bot_iff _).2 ⟨b, hbw, fun h => hb (by rw [h, TensorProduct.tmul_zero, map_zero])⟩, h7, h8.symm⟩

include hχ in
/-- The weights of `F` in terms of the quotient `Q`. -/
theorem exists_wt_of_quot {q : F →ₗ[k] Q} (hq : Function.Surjective q) (hqc : ∀ g v, q (τ g v) = χ g (q v)) (hex : LinearMap.ker q = LinearMap.range j)
    (hns : ∀ K : Submodule k F, (∀ g, ∀ v ∈ K, τ g v ∈ K) → K ⊔ LinearMap.range j = ⊤ → K = ⊤) {f : LinearMap.BilinForm k B}
    (hf : ∀ g v w, f (σ g v) (σ g w) = f v w) (hf0 : f ≠ 0) {μ : CharLattice k I} (hμ : wt I τ μ ≠ ⊥) :
    ∃ α β β', wt I χ α ≠ ⊥ ∧ wt I σ β ≠ ⊥ ∧ wt I σ β' ≠ ⊥ ∧ α + β + β' = μ := by
  let E : Submodule k (F ⊗[k] B) := LinearMap.range (j.rTensor B)
  have hjt : ∀ g v, j.rTensor B (ρ.tprod σ g v) = τ.tprod σ g (j.rTensor B v) := fun g v => by
    induction v using TensorProduct.inductionOn with
    | tmul a b => change j (ρ g a) ⊗ₜ σ g b = τ g (j a) ⊗ₜ σ g b; rw [hjc]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hE : ∀ g, ∀ v ∈ E, τ.tprod σ g v ∈ E := by rintro g _ ⟨v, rfl⟩; exact ⟨_, hjt g v⟩
  obtain ⟨π, h1, h2, h3⟩ := hss.exists_projection E hE
  -- the contraction
  let c : F ⊗[k] B →ₗ[k] B →ₗ[k] F := TensorProduct.lift (LinearMap.mk₂ k (fun v b => (f b).smulRight v)
    (fun v v' b => LinearMap.ext fun r => by simp) (fun a v b => LinearMap.ext fun r => smul_comm _ _ _)
    (fun v b b' => LinearMap.ext fun r => by simp [add_smul]) (fun a v b => LinearMap.ext fun r => by simp [mul_smul]))
  have hc : ∀ v b r, c (v ⊗ₜ b) r = f b r • v := fun _ _ _ => rfl
  have hcc : ∀ g x r, c (τ.tprod σ g x) (σ g r) = τ g (c x r) := fun g x r => by
    induction x using TensorProduct.inductionOn with
    | tmul v b => change f (σ g b) (σ g r) • τ g v = τ g (f b r • v); rw [hf, map_smul]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  have hcE : ∀ x ∈ E, ∀ r, c x r ∈ LinearMap.range j := by
    rintro _ ⟨x, rfl⟩ r
    induction x using TensorProduct.inductionOn with
    | tmul v b => exact ⟨f b r • v, by rw [map_smul]; rfl⟩
    | add a b ha hb => simp only [map_add, LinearMap.add_apply]; exact add_mem ha hb
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)
  have hs' : ∀ x, q (s x) = x := fun x => LinearMap.congr_fun hs x
  let ε : F ⊗[k] B →ₗ[k] F ⊗[k] B := LinearMap.id - π
  have hε : ∀ x ∈ E, ε x = 0 := fun x hx => by change x - π x = 0; rw [h2 x hx, sub_self]
  have hεc : ∀ g x, ε (τ.tprod σ g x) = τ.tprod σ g (ε x) := fun g x => by change _ - π _ = τ.tprod σ g (x - π x); rw [h3, map_sub]; rfl
  have hεq : ∀ v v' b, q v = q v' → ε (v ⊗ₜ b) = ε (v' ⊗ₜ b) := fun v v' b h => by
    have h4 : v - v' ∈ LinearMap.range j := by rw [← hex, LinearMap.mem_ker, map_sub, h, sub_self]
    obtain ⟨x, hx⟩ := h4
    rw [← sub_eq_zero, ← map_sub, ← TensorProduct.sub_tmul, ← hx]
    exact hε _ ⟨x ⊗ₜ b, rfl⟩
  let Ψ : (Q ⊗[k] B) ⊗[k] B →ₗ[k] F := TensorProduct.lift (c ∘ₗ ε ∘ₗ s.rTensor B)
  have hΨ : ∀ v b r, Ψ ((q v ⊗ₜ b) ⊗ₜ r) = c (ε (v ⊗ₜ b)) r := fun v b r => by
    change c (ε (s (q v) ⊗ₜ b)) r = _
    rw [hεq _ v b (hs' _)]
  have hΨc : ∀ g x, Ψ ((χ.tprod σ).tprod σ g x) = τ g (Ψ x) := fun g x => by
    induction x using TensorProduct.inductionOn with
    | tmul y r =>
      induction y using TensorProduct.inductionOn with
      | tmul x b =>
        obtain ⟨v, rfl⟩ := hq x
        change Ψ ((χ g (q v) ⊗ₜ σ g b) ⊗ₜ σ g r) = _
        rw [← hqc, hΨ, hΨ, ← hcc, ← hεc]; rfl
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hΨs : Function.Surjective Ψ := by
    refine LinearMap.range_eq_top.1 (hns _ (by rintro g _ ⟨x, rfl⟩; exact ⟨_, hΨc g x⟩) (le_antisymm le_top fun v _ => ?_))
    obtain ⟨b, r, hbr⟩ : ∃ b r, f b r ≠ 0 := by
      by_contra! h0
      exact hf0 (LinearMap.ext fun b => LinearMap.ext fun r => h0 b r)
    have h4 : v = Ψ ((q ((f b r)⁻¹ • v) ⊗ₜ b) ⊗ₜ r) + c (π (((f b r)⁻¹ • v) ⊗ₜ b)) r := by
      rw [hΨ]
      change v = c (_ - _) r + _
      rw [map_sub, LinearMap.sub_apply, sub_add_cancel, LinearMap.id_apply, hc, smul_smul, mul_inv_cancel₀ hbr, one_smul]
    rw [h4]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ (hcE _ (h1 _) r)
  obtain ⟨γ, β', h6, h7, rfl⟩ := exists_wt_of_tprod hT (hχ.tprod hσ) hσ (wt_ne_bot_of_surjective hT ((hχ.tprod hσ).tprod hσ) Ψ hΨs hΨc hμ)
  obtain ⟨α, β, h8, h9, rfl⟩ := exists_wt_of_tprod hT hχ hσ h6
  exact ⟨α, β, β', h8, h9, h7, rfl⟩

end Exact

section Subquotient

variable (hθ : IsRational θ) (hσ : IsRational σ) (hss : (θ.tprod σ).IsSemisimpleRepresentation) {f : LinearMap.BilinForm k B}
  (hf : ∀ g v w, f (σ g v) (σ g w) = f v w) (hf0 : f ≠ 0) {X Y Z : Subrepresentation θ} (hXY : X ⋖ Y) (hYZ : Y ⋖ Z) (hns : ¬ Compl X Z)
include hT hθ hσ hss hf hf0 hXY hYZ hns

/-- The weights of an extension `Z / X` which does not split, in terms of `Y / X` and in terms of `Z / Y`. -/
theorem exists_wt_of_nonsplit {μ : CharLattice k I} (hμ : wt I (subquotRep X Z) μ ≠ ⊥) :
    (∃ α β β', wt I (subquotRep X Y) α ≠ ⊥ ∧ wt I σ β ≠ ⊥ ∧ wt I σ β' ≠ ⊥ ∧ μ + β = α + β') ∧
    ∃ α β β', wt I (subquotRep Y Z) α ≠ ⊥ ∧ wt I σ β ≠ ⊥ ∧ wt I σ β' ≠ ⊥ ∧ α + β + β' = μ := by
  have hB : Nontrivial B := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hf0 (LinearMap.ext fun b => by rw [Subsingleton.elim b 0, map_zero, map_zero])
  have hXZ := hXY.le.trans hYZ.le
  let j : Subquot X Y →ₗ[k] Subquot X Z := Submodule.mapQ _ _ (Submodule.inclusion hYZ.le) fun v hv => hv
  have hj1 : ∀ v : Y.toSubmodule, j (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨v, hYZ.le v.2⟩ := fun _ => rfl
  let q : Subquot X Z →ₗ[k] Subquot Y Z := Submodule.mapQ _ _ LinearMap.id fun v hv => hXY.le hv
  have hq1 : ∀ v : Z.toSubmodule, q (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := fun _ => rfl
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun v hv => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have h3 : (v : V) ∈ X.toSubmodule := (mk_subquot_eq_zero (X := X) (Y := Z)).1 ((hj1 v).symm.trans hv)
    exact mk_subquot_eq_zero.2 h3
  have hjc : ∀ g v, j (subquotRep X Y g v) = subquotRep X Z g (j v) := fun g v => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v; rfl
  have hqc : ∀ g v, q (subquotRep X Z g v) = subquotRep Y Z g (q v) := fun g v => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v; rfl
  have hq : Function.Surjective q := fun v => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v; exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hr : ∀ v : Z.toSubmodule, (Submodule.Quotient.mk v : Subquot X Z) ∈ LinearMap.range j ↔ (v : V) ∈ Y.toSubmodule := fun v => by
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [hj1, ← sub_eq_zero, ← Submodule.Quotient.mk_sub] at hw
      have h1 : (w : V) - v ∈ X.toSubmodule := mk_subquot_eq_zero.1 hw
      have h2 := Y.toSubmodule.sub_mem w.2 (hXY.le h1)
      rwa [sub_sub_cancel] at h2
    · exact fun h => ⟨Submodule.Quotient.mk ⟨v, h⟩, rfl⟩
  have hex : LinearMap.ker q = LinearMap.range j := by
    ext v
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [hr, LinearMap.mem_ker, hq1]; exact mk_subquot_eq_zero
  have hss' := subquot_tprod_isSemisimple hss X Z
  constructor
  · refine exists_wt_of_sub hT (isRational_subquot hθ X Z) (isRational_subquot hθ X Y) hσ hss' hjc hj (fun K hK hK0 => ?_) hμ
    by_contra hne
    have h1 : Y ⊓ pullSub X Z K hK = X := le_antisymm (fun v hv => by
      obtain ⟨h2, h3⟩ := mem_pullSub.1 hv.2
      have h4 : (Submodule.Quotient.mk ⟨v, h2⟩ : Subquot X Z) ∈ K ⊓ LinearMap.range j := ⟨h3, (hr _).2 hv.1⟩
      rw [hK0, Submodule.mem_bot] at h4
      exact mk_subquot_eq_zero.1 h4) (le_inf hXY.le (le_pullSub hXZ K hK))
    refine hns (compl_of_inf_sup hXY hYZ h1 ?_)
    rcases hYZ.eq_or_eq le_sup_left (sup_le hYZ.le (pullSub_le K hK)) with h2 | h2
    · exfalso
      rw [inf_eq_right.2 (le_sup_right.trans h2.le)] at h1
      exact hne (pullSub_injective (hN' := fun g w hw => by rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]) (h1.trans (pullSub_bot hXZ _).symm))
    · exact h2
  · refine exists_wt_of_quot hT (isRational_subquot hθ Y Z) hσ hss' hjc hq hqc hex (fun K hK hK0 => ?_) hf hf0 hμ
    by_contra hne
    have h1 : Y ⊔ pullSub X Z K hK = Z := le_antisymm (sup_le hYZ.le (pullSub_le K hK)) fun v hv => by
      have h2 : (Submodule.Quotient.mk ⟨v, hv⟩ : Subquot X Z) ∈ K ⊔ LinearMap.range j := by rw [hK0]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h2
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      have h3 : (Submodule.Quotient.mk (⟨v, hv⟩ - a) : Subquot X Z) ∈ LinearMap.range j := by
        rw [Submodule.Quotient.mk_sub, ← hab, add_sub_cancel_left]; exact hb
      have h4 : v = (v - a) + a := by abel
      change v ∈ Y.toSubmodule ⊔ (pullSub X Z K hK).toSubmodule
      rw [h4]
      exact Submodule.add_mem_sup ((hr _).1 h3) (mem_pullSub.2 ⟨a.2, ha⟩)
    refine hns (compl_of_inf_sup hXY hYZ ?_ h1)
    rcases hXY.eq_or_eq (le_inf hXY.le (le_pullSub hXZ K hK)) inf_le_left with h2 | h2
    · exact h2
    · exfalso
      rw [sup_eq_right.2 (inf_eq_left.1 h2)] at h1
      exact hne (pullSub_injective (hN' := fun _ _ _ => trivial) (h1.trans (pullSub_top _).symm))

end Subquotient

end GroupScheme
end AlgebraicGeometry
