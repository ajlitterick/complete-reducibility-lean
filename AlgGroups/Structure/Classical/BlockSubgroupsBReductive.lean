import AlgGroups.Structure.Classical.BlockSubgroupsSOReductive
import AlgGroups.Structure.Classical.BlockSubgroupsB
import AlgGroups.Structure.Classical.OrthogonalReductiveChar2

/-!
# `H = (SO(V_1) × SO(V_2))° ⊆ SO_{2(a+b)+1}` is reductive (`a, b ≥ 2`, every characteristic)

The `B`-type analogue of `BlockSubgroupsSOReductive.lean`. Here `V = V_1 ⊥ V_2` with
`V_1 = ⟨e_c : c ∈ V_1-coordinates⟩` of dimension `2a` and `V_2 ∋ e_none` of dimension `2b+1`. For
`p = 2` the module `V_2` is not semisimple (the polar radical `k e_none` is a stable line), so we
argue with composition layers, as for `SO_{2n+1}` in `OrthogonalReductiveChar2.lean`:

* `unipotentRadicalPoints_trivial_mod`: if `U ≠ V` is stable and every stable `W ⊇ U` with
  `W ≠ U` is `V`, then `R_u(G)(k)` acts trivially on `V / U` (Kolchin on `V / U`).
* `isReductive_of_two_stable_layers`: if two such `U₁, U₂` have the property that an isometry
  trivial modulo `U₁ ∩ U₂` is trivial, then `G` is reductive.
* `isReductive_blockIdealB`: `U₁ = V_2`; `U₂ = V_1` for `p ≠ 2` and `U₂ = V_1 + k e_none` for
  `p = 2` (so `U₁ ∩ U₂ = k e_none` is the polar radical).
* `isReductive_blockIdealBA`: the same for `Spec (A ⧸ blockIdealBA a b k)`, `A = k[SO_{2(a+b)+1}]`.
-/

universe u

open Matrix Polynomial QuadraticMap AlgebraicGeometry GroupScheme ClassicalForms

namespace AlgebraicGeometry.GroupScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]

/-- **Kolchin on a quotient layer.** Let `ρ` be a comodule `V`, `R ≠ V` a stable subspace such that
every stable `W ⊇ R` with `W ≠ R` is `V`. Then every unipotent-radical point acts trivially on
`V / R`. -/
theorem unipotentRadicalPoints_trivial_mod
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Comodule k B V) (hfaith : Function.Injective ρ.toAutHom) (R : Submodule k V)
    (hRne : R ≠ ⊤) (hRst : ∀ g, ∀ w ∈ R, ρ.toAutHom g w ∈ R)
    (htop : ∀ W : Submodule k V, (∀ g, ∀ w ∈ W, ρ.toAutHom g w ∈ W) → R ≤ W →
      (∃ v ∈ W, v ∉ R) → W = ⊤) :
    ∀ g ∈ unipotentRadicalPoints k B, ∀ v, ρ.toAutHom g v - v ∈ R := by
  classical
  obtain ⟨hNnorm, hNunip⟩ := unipotentRadicalPoints_normal_and_unipotent (k := k) (B := B)
  set N := unipotentRadicalPoints k B with hN
  let r := ρ.toAutHom
  have hmulr : ∀ g h x, r (g * h) x = r g (r h x) := fun g h x => by rw [map_mul]; rfl
  have hinv : ∀ g x, r g (r g⁻¹ x) = x := fun g x => by
    rw [← hmulr, mul_inv_cancel, map_one]; rfl
  let V1 : Submodule k V :=
    { carrier := {v | ∀ g ∈ N, r g v - v ∈ R}
      add_mem' := fun {a b} ha hb g hg => by
        have := R.add_mem (ha g hg) (hb g hg)
        rwa [map_add, show r g a + r g b - (a + b) = (r g a - a) + (r g b - b) by abel]
      zero_mem' := fun g _ => by simp
      smul_mem' := fun c v hv g hg => by
        have := R.smul_mem c (hv g hg)
        rwa [map_smul, ← smul_sub] }
  have hV1st : ∀ h, ∀ w ∈ V1, r h w ∈ V1 := by
    intro h v hv g hg
    have hconj : h⁻¹ * g * h⁻¹⁻¹ ∈ N := hNnorm.conj_mem g hg h⁻¹
    have h1 := hv _ hconj
    rw [inv_inv] at h1
    have h2 := hRst h _ h1
    have e1 : r h (r (h⁻¹ * g * h) v) = r g (r h v) := by
      rw [← hmulr, show h * (h⁻¹ * g * h) = g * h by group, hmulr]
    rwa [map_sub, e1] at h2
  have hRV1 : R ≤ V1 := fun v hv g _ => R.sub_mem (hRst g v hv) hv
  have hV1top : V1 = ⊤ := by
    by_cases hex : ∃ v ∈ V1, v ∉ R
    · exact htop V1 hV1st hRV1 hex
    · push Not at hex
      have hRtop := hRne
      · exfalso
        have hlt : R < ⊤ := lt_top_iff_ne_top.2 hRtop
        have : Nontrivial (V ⧸ R) := Submodule.Quotient.nontrivial_iff.mpr hRtop
        have hmap : ∀ g, R.map (r g).toLinearMap = R := by
          intro g
          apply le_antisymm
          · rintro _ ⟨w, hw, rfl⟩
            exact hRst g w hw
          · intro w hw
            exact ⟨r g⁻¹ w, hRst g⁻¹ w hw, hinv g w⟩
        let rQ : WithConv (B →ₐ[k] k) → ((V ⧸ R) ≃ₗ[k] (V ⧸ R)) := fun g =>
          Submodule.Quotient.equiv R R (r g) (hmap g)
        have hrQ : ∀ g (x : V), rQ g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (r g x) :=
          fun g x => rfl
        obtain ⟨v, hv0, hvfix⟩ := kolchin_exists_common_fixed_vec (Set.range fun g : N => rQ g)
          (by
            rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
            refine ⟨g * h, ?_⟩
            ext c
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R c
            change rQ ((g * h : N) : WithConv (B →ₐ[k] k)) (Submodule.Quotient.mk x) =
              rQ g (rQ h (Submodule.Quotient.mk x))
            rw [hrQ, hrQ, hrQ, Subgroup.coe_mul, hmulr])
          (by
            rintro _ ⟨g, rfl⟩
            obtain ⟨m, hm⟩ := (isUnipotentPoint_iff_of_faithful ρ hfaith g).mp (hNunip g g.2)
            refine ⟨m, ?_⟩
            have key : ∀ j : ℕ, ∀ x : V,
                (((rQ g).toLinearMap - 1) ^ j) (Submodule.Quotient.mk x) =
                  Submodule.Quotient.mk ((((r g).toLinearMap - 1) ^ j) x) := by
              intro j
              induction j with
              | zero => intro x; rfl
              | succ j ih =>
                intro x
                rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
                rfl
            have hpow : ((r g).toLinearMap - 1) ^ m = 0 := hm
            apply LinearMap.ext
            intro c
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R c
            rw [key m x, hpow]
            rfl)
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R v
        have hxR : x ∉ R := fun hx => hv0 ((Submodule.Quotient.mk_eq_zero R).2 hx)
        apply hxR
        apply hex x
        intro g hg
        have h1 := hvfix (rQ g) ⟨⟨g, hg⟩, rfl⟩
        rw [hrQ] at h1
        exact (Submodule.Quotient.eq R).1 h1
  intro g hg v
  exact (show v ∈ V1 from by rw [hV1top]; trivial) g hg

end Generic

section Natural

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

/-- `W ≤ k^n` is stable under the `k`-points of `Spec (GLHopf ⧸ I)`. -/
def PtStable (I : Ideal (GLHopf k n)) (W : Submodule k (n → k)) : Prop :=
  ∀ g : WithConv (GLHopf k n →ₐ[k] k), KillsIdeal k (GLHopf k n) I g →
    ∀ w ∈ W, (pointMatrix g).mulVec w ∈ W

/-- A point of `GL_n` killing the Hopf ideal `I` acts on `k^n` by an invertible linear map. -/
lemma exists_equiv_of_kills (I : Ideal (GLHopf k n)) [I.IsHopfIdeal k]
    (g : WithConv (GLHopf k n →ₐ[k] k)) (hg : KillsIdeal k (GLHopf k n) I g) :
    ∃ φ : (n → k) ≃ₗ[k] (n → k), ∀ v, φ v = (pointMatrix g).mulVec v := by
  classical
  let f : GLHopf k n →ₐc[k] (GLHopf k n ⧸ I) := Bialgebra.Quotient.mkBialgHom (R := k) I
  let ρ := stdComodule f
  let g' : WithConv ((GLHopf k n ⧸ I) →ₐ[k] k) :=
    WithConv.toConv (Ideal.Quotient.liftₐ I g.ofConv hg)
  refine ⟨ρ.toAutHom g', fun v => ?_⟩
  have hM : LinearMap.toMatrix' (ρ.toAutHom g').toLinearMap = pointMatrix g := by
    ext i j
    rw [← LinearMap.toMatrix_eq_toMatrix', stdComodule_toMatrix]
    rfl
  rw [← hM, LinearMap.toMatrix'_mulVec]
  rfl

/-- **Reductivity from two stable layers.**  Let `I` be a reduced Hopf ideal of `GLHopf k n`.
Suppose `U₁, U₂ ≠ k^n` are stable under the points of `G = Spec (GLHopf ⧸ I)` and each is
"maximal in the sense of layers": every stable `W ⊇ U_i` with `W ≠ U_i` is `k^n`.  If a point of
`G` acting trivially modulo `U₁ ∩ U₂` is trivial, then `G` is reductive. -/
theorem isReductive_of_two_stable_layers (I : Ideal (GLHopf k n)) [I.IsHopfIdeal k]
    [_root_.IsReduced (GLHopf k n ⧸ I)] (U₁ U₂ : Submodule k (n → k))
    (hU₁ : PtStable I U₁) (hU₂ : PtStable I U₂) (hne₁ : U₁ ≠ ⊤) (hne₂ : U₂ ≠ ⊤)
    (htop₁ : ∀ W : Submodule k (n → k), PtStable I W → U₁ ≤ W → (∃ v ∈ W, v ∉ U₁) → W = ⊤)
    (htop₂ : ∀ W : Submodule k (n → k), PtStable I W → U₂ ≤ W → (∃ v ∈ W, v ∉ U₂) → W = ⊤)
    (hq : ∀ g : WithConv (GLHopf k n →ₐ[k] k), KillsIdeal k (GLHopf k n) I g →
      (∀ v, (pointMatrix g).mulVec v - v ∈ U₁ ⊓ U₂) → ∀ v, (pointMatrix g).mulVec v = v) :
    IsReductive k ((Spec ↧(GLHopf k n ⧸ I)).asOver (Spec ↧k)) := by
  classical
  let f : GLHopf k n →ₐc[k] (GLHopf k n ⧸ I) := Bialgebra.Quotient.mkBialgHom (R := k) I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let ρ := stdComodule f
  have hmv : ∀ (g : WithConv ((GLHopf k n ⧸ I) →ₐ[k] k)) (w : n → k),
      ρ.toAutHom g w =
        (pointMatrix (WithConv.toConv (g.ofConv.comp (Ideal.Quotient.mkₐ k I)))).mulVec w := by
    intro g w
    have hM : LinearMap.toMatrix' (ρ.toAutHom g).toLinearMap =
        pointMatrix (WithConv.toConv (g.ofConv.comp (Ideal.Quotient.mkₐ k I))) := by
      ext i j
      rw [← LinearMap.toMatrix_eq_toMatrix', stdComodule_toMatrix]
      rfl
    rw [← hM, LinearMap.toMatrix'_mulVec]
    rfl
  have hkill : ∀ g : WithConv ((GLHopf k n ⧸ I) →ₐ[k] k),
      KillsIdeal k (GLHopf k n) I (WithConv.toConv (g.ofConv.comp (Ideal.Quotient.mkₐ k I))) :=
    fun g a ha => by
      change g.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hlift : ∀ g : WithConv (GLHopf k n →ₐ[k] k), KillsIdeal k (GLHopf k n) I g →
      ∃ g' : WithConv ((GLHopf k n ⧸ I) →ₐ[k] k),
        WithConv.toConv (g'.ofConv.comp (Ideal.Quotient.mkₐ k I)) = g := fun g hg =>
    ⟨WithConv.toConv (Ideal.Quotient.liftₐ I g.ofConv hg), by
      apply WithConv.ofConv_injective; ext a; rfl⟩
  have hfaith := stdComodule_faithful f hf
  have hst : ∀ U : Submodule k (n → k), PtStable I U →
      ∀ g, ∀ w ∈ U, ρ.toAutHom g w ∈ U := fun U hU g w hw => by
    rw [hmv]; exact hU _ (hkill g) w hw
  have htp : ∀ U : Submodule k (n → k),
      (∀ W : Submodule k (n → k), PtStable I W → U ≤ W → (∃ v ∈ W, v ∉ U) → W = ⊤) →
      ∀ W : Submodule k (n → k), (∀ g, ∀ w ∈ W, ρ.toAutHom g w ∈ W) → U ≤ W →
        (∃ v ∈ W, v ∉ U) → W = ⊤ := fun U h W hW hUW hex =>
    h W (fun g hg w hw => by
      obtain ⟨g', rfl⟩ := hlift g hg
      rw [← hmv]; exact hW g' w hw) hUW hex
  have h1 := unipotentRadicalPoints_trivial_mod ρ hfaith U₁ hne₁ (hst U₁ hU₁) (htp U₁ htop₁)
  have h2 := unipotentRadicalPoints_trivial_mod ρ hfaith U₂ hne₂ (hst U₂ hU₂) (htp U₂ htop₂)
  have hbot : unipotentRadicalPoints k (GLHopf k n ⧸ I) = ⊥ := by
    refine le_antisymm (fun g hg => ?_) bot_le
    rw [Subgroup.mem_bot]
    apply hfaith
    rw [map_one]
    refine LinearEquiv.ext fun v => ?_
    have := hq _ (hkill g) (fun w => ⟨by rw [← hmv]; exact h1 g hg w,
      by rw [← hmv]; exact h2 g hg w⟩) v
    rw [← hmv] at this
    exact this
  rw [isReductive_iff_unipotentRadicalIdealOf_eq]
  have hB := (unipotentRadicalPoints_eq_bot_iff (k := k) (B := GLHopf k n ⧸ I)).mp hbot
  have hc : ∀ a : GLHopf k n,
      Bialgebra.counitAlgHom k (GLHopf k n ⧸ I) (Ideal.Quotient.mk I a) =
        Bialgebra.counitAlgHom k (GLHopf k n) a := fun a => by
    change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) = Coalgebra.counit (R := k) a
    rw [Bialgebra.Quotient.counit_mk]
  ext a
  rw [unipotentRadicalIdealOf, Ideal.mem_comap, hB, RingHom.mem_ker, RingHom.mem_ker]
  exact (hc a ▸ Iff.rfl)

end Natural

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.GroupScheme.Orth

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

section Stable

variable (a b : ℕ) {k : Type u} [Field k] [IsAlgClosed k]

local notation "IxB" => Option (Fin (a + b) ⊕ Fin (a + b))
local notation "𝐞" c => (Pi.single c (1 : k) : Option (Fin (a + b) ⊕ Fin (a + b)) → k)

variable {a b}

/-- Points of a polynomial curve in `H` through `1` preserve an `H`-stable subspace. -/
lemma ptStable_curve {W : Submodule k (IxB → k)} (hW : PtStable (blockIdealB a b k) W)
    {A B : Matrix IxB IxB k}
    (h : IsCurveIn (blockB a b k) (polyCurve A B)) (t : k) {w : IxB → k} (hw : w ∈ W) :
    (1 + t • A + t ^ 2 • B).mulVec w ∈ W := by
  obtain ⟨g, -, hgt⟩ := h.mem t
  rw [polyCurve_map] at hgt
  have hgt' : (g : Matrix IxB IxB k) = (polyCurve A B).map (Polynomial.eval t) := by
    rw [polyCurve_map]; exact hgt
  have hkill : KillsIdeal k (GLHopf k IxB) (blockIdealB a b k)
      ((GLHopf.pointsEquiv k k IxB).symm g) :=
    fun f hf => by
      rw [← eval_curveMap (hu := h.isUnit_det) t g hgt' f,
        curveMap_eq_zero_of_mem_matrixIdentityIdeal h hf]
      simp
  have hM : pointMatrix ((GLHopf.pointsEquiv k k IxB).symm g) = 1 + t • A + t ^ 2 • B := by
    rw [← hgt]
    ext i j
    have := congrArg (fun g : Matrix.GeneralLinearGroup IxB k => (g : Matrix IxB IxB k) i j)
      (MulEquiv.apply_symm_apply (GLHopf.pointsEquiv k k IxB) g)
    exact this
  have := hW _ hkill w hw
  rwa [hM] at this

/-- Points of the diagonal torus (contained in `H`) preserve an `H`-stable subspace. -/
lemma ptStable_diag {W : Submodule k (IxB → k)} (hW : PtStable (blockIdealB a b k) W)
    (φ : AddMonoidAlgebra k (DiagM.{u} (a + b)) →ₐ[k] k) {v : IxB → k} (hv : v ∈ W) :
    (fun c => φ (AddMonoidAlgebra.single (wtVec.{u} (orthWeightsB (a + b)) c) (1 : k)) * v c)
      ∈ W := by
  let ψ : WithConv (GLHopf k IxB →ₐ[k] k) :=
    WithConv.toConv (φ.comp (wtBialgHom.{u} k (orthWeightsB (a + b))).toAlgHom)
  have hkill : KillsIdeal k (GLHopf k IxB) (blockIdealB a b k) ψ := fun f hf => by
    have := (mem_wtTorusIdeal k (orthWeightsB (a + b)) f).1 (blockIdealB_le_wtTorusIdeal a b hf)
    change φ (wtBialgHom.{u} k (orthWeightsB (a + b)) f) = 0
    rw [this, map_zero]
  have hM : pointMatrix ψ =
      Matrix.diagonal fun c => φ (AddMonoidAlgebra.single
        (wtVec.{u} (orthWeightsB (a + b)) c) (1 : k)) := by
    ext c d
    change φ (wtBialgHom.{u} k (orthWeightsB (a + b)) (glX k IxB c d)) = _
    rw [wtBialgHom_glX']
    by_cases hcd : c = d
    · subst hcd; simp
    · simp [hcd]
  have := hW ψ hkill v hv
  rw [hM] at this
  convert this using 1
  funext c
  rw [Matrix.mulVec_diagonal]

lemma ptStable_sep {W : Submodule k (IxB → k)} (hW : PtStable (blockIdealB a b k) W) :
    ∀ x y, x ≠ y → ∃ d : IxB → k, (∀ v ∈ W, (fun z => d z * v z) ∈ W) ∧ d x ≠ d y := by
  intro x y hxy
  obtain ⟨φ, hφ⟩ := exists_char_sep (k := k) (orthWeightsB (a + b))
    (fun e => hxy (orthWeightsB_injective (a + b) e))
  exact ⟨fun z => φ (AddMonoidAlgebra.single (wtVec.{u} (orthWeightsB (a + b)) z) (1 : k)),
    fun v hv => ptStable_diag hW φ hv, hφ⟩

lemma ptStable_single_mem {W : Submodule k (IxB → k)} (hW : PtStable (blockIdealB a b k) W)
    {v : IxB → k} (hv : v ∈ W) {c : IxB} (hc : v c ≠ 0) : (𝐞 c) ∈ W :=
  single_one_mem hc (single_mem_of_sep (ptStable_sep hW) hv c)

omit [IsAlgClosed k] in
lemma top_of_all_single {W : Submodule k (IxB → k)} (h : ∀ c : IxB, (𝐞 c) ∈ W) : W = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro u
  rw [← Finset.univ_sum_single u]
  refine W.sum_mem fun c _ => ?_
  have := W.smul_mem (u c) (h c)
  convert this using 1
  funext x
  by_cases hx : x = c <;> simp [hx]

/-- Off-block entries of every point of `H` vanish. -/
lemma pointMatrix_off_block {g : WithConv (GLHopf k IxB →ₐ[k] k)}
    (hg : KillsIdeal k (GLHopf k IxB) (blockIdealB a b k) g) {c d : IxB}
    (hcd : ¬ SameBlkB a b c d) : pointMatrix g c d = 0 :=
  hg _ (matrixGroupIdeal_le_matrixIdentityIdeal k _ (blockB a b k)
    (glX_mem_matrixGroupIdeal_blockB a b hcd))

/-- Long root moves inside a block. -/
lemma ptStable_reach (ha : 2 ≤ a) (hb : 2 ≤ b) {W : Submodule k (IxB → k)}
    (hW : PtStable (blockIdealB a b k) W) {x y : Fin (a + b) ⊕ Fin (a + b)}
    (hs : SameBlk a b x y) (hy : (𝐞 (some y)) ∈ W) : (𝐞 (some x)) ∈ W := by
  have hsat : ∀ x y : Fin (a + b) ⊕ Fin (a + b), SameBlk a b x y → x ≠ y.swap →
      (𝐞 (some y)) ∈ W → (𝐞 (some x)) ∈ W := by
    intro x y hxy hxs hy
    by_cases hx : x = y
    · subst hx; exact hy
    have hne : x.swap ≠ y := fun e => hxs (by rw [← e, Sum.swap_swap])
    have := ptStable_curve hW (isCurveIn_blockB_rootBl (k := k) a b hx hxy) 1 hy
    rw [mulVec_rootBl_curve] at this
    have h3 := W.sub_mem this hy
    convert h3 using 1
    funext z
    rcases z with _ | z
    · simp
    · simp [Pi.single_apply, hne]
  by_cases hxs : x = y.swap
  · obtain ⟨z, hz, hzi⟩ := exists_third a b ha hb y
    have hzy := ne_swap_of_spIdx_ne a b hzi
    have hzS := hsat z y hz hzy.2 hy
    have hxi : spIdx a b x ≠ spIdx a b z := by
      rw [hxs, spIdx_swap]; exact fun e => hzi e.symm
    have hxz := ne_swap_of_spIdx_ne a b hxi
    have hxz' : SameBlk a b x z := by
      unfold SameBlk InBlk1 at hs hz ⊢
      exact hs.trans hz.symm
    exact hsat x z hxz' hxz.2 hzS
  · exact hsat x y hs hxs hy

/-- Short root moves in `V_2`: `e_c ∈ W` (`c ∈ V_2`) gives `e_none` and `e_{c'}`. -/
lemma ptStable_short {W : Submodule k (IxB → k)} (hW : PtStable (blockIdealB a b k) W)
    {c : Fin (a + b) ⊕ Fin (a + b)} (hc : ¬ InBlk1 a b c) (hec : (𝐞 (some c)) ∈ W) :
    (𝐞 none) ∈ W ∧ (𝐞 (some c.swap)) ∈ W := by
  have hc' : ¬ InBlk1 a b c.swap := by
    unfold InBlk1 at hc ⊢; rw [spIdx_swap]; exact hc
  have hcurve : ∀ t : k, (Pi.single (some c) 1 + Pi.single none t +
      Pi.single (some c.swap) (-(t ^ 2)) : IxB → k) ∈ W := by
    intro t
    have := ptStable_curve hW (isCurveIn_blockB_rootBs (k := k) a b hc') t hec
    rw [mulVec_rootBs_curve] at this
    simpa using this
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  have hs0 : s ≠ 0 := fun e => hs (by simp [e])
  have hs1 : s ≠ 1 := fun e => hs (by simp [e])
  have hcs : (s ^ 2 - s) • (Pi.single (some c.swap) 1 : IxB → k) ∈ W := by
    have h1 := W.sub_mem (hcurve 1) hec
    have h3 := W.sub_mem (hcurve s) hec
    have := W.sub_mem (W.smul_mem s h1) h3
    convert this using 1
    funext x
    rcases x with _ | x
    · simp
    · simp [Pi.single_apply]
      split_ifs <;> ring
  have hec' : (𝐞 (some c.swap)) ∈ W := by
    have := W.smul_mem (s ^ 2 - s)⁻¹ hcs
    rwa [smul_smul, inv_mul_cancel₀ (by
      intro e
      exact mul_ne_zero hs0 (sub_ne_zero.2 hs1) (by linear_combination e)), one_smul] at this
  refine ⟨?_, hec'⟩
  have h1 := W.sub_mem (hcurve 1) hec
  have := W.add_mem h1 hec'
  convert this using 1
  funext x
  rcases x with _ | x
  · simp
  · simp [Pi.single_apply]
    split_ifs <;> ring

/-- For `p ≠ 2`, `e_none ∈ W` gives `e_c ∈ W` for every `c ∈ V_2`. -/
lemma ptStable_none_to_some (h2 : (2 : k) ≠ 0) {W : Submodule k (IxB → k)}
    (hW : PtStable (blockIdealB a b k) W) {c : Fin (a + b) ⊕ Fin (a + b)} (hc : ¬ InBlk1 a b c)
    (h0 : (𝐞 none) ∈ W) : (𝐞 (some c)) ∈ W := by
  have := ptStable_curve hW (isCurveIn_blockB_rootBs (k := k) a b hc) 1 h0
  rw [mulVec_rootBs_curve] at this
  have h1 : ((-2 : k)) • (𝐞 (some c)) ∈ W := by
    have h3 := W.sub_mem this h0
    convert h3 using 1
    funext x
    rcases x with _ | x
    · simp
    · simp [Pi.single_apply]
  have := W.smul_mem ((-2 : k)⁻¹) h1
  rwa [smul_smul, inv_mul_cancel₀ (by simpa using h2), one_smul] at this

end Stable


section Layers

variable {Ix : Type*} {k : Type u} [Field k]

/-- The coordinate subspace of vectors supported in `S`. -/
def suppB (S : Set Ix) : Submodule k (Ix → k) where
  carrier := {w | ∀ c, c ∉ S → w c = 0}
  add_mem' := fun {x y} hx hy c hc => by simp [hx c hc, hy c hc]
  zero_mem' := fun c _ => rfl
  smul_mem' := fun r x hx c hc => by simp [hx c hc]

lemma mem_suppB {S : Set Ix} {w : Ix → k} : w ∈ suppB (k := k) S ↔ ∀ c, c ∉ S → w c = 0 := Iff.rfl

lemma suppB_mono {S T : Set Ix} (h : S ⊆ T) : suppB (k := k) S ≤ suppB (k := k) T :=
  fun _ hw c hc => hw c (fun hcS => hc (h hcS))

lemma suppB_ne_top [DecidableEq Ix] {S : Set Ix} {c : Ix} (hc : c ∉ S) : suppB (k := k) S ≠ ⊤ := by
  intro h
  have h1 : (Pi.single c (1 : k) : Ix → k) ∈ suppB (k := k) S := h ▸ Submodule.mem_top
  have := h1 c hc
  simp at this

lemma mulVec_mem_suppB [Fintype Ix] (S : Set Ix) (M : Matrix Ix Ix k)
    (hM : ∀ c d, c ∉ S → d ∈ S → M c d = 0) {w : Ix → k} (hw : w ∈ suppB (k := k) S) :
    M.mulVec w ∈ suppB (k := k) S := by
  rw [mem_suppB]
  intro c hc
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : d ∈ S
  · rw [hM c d hc hd, zero_mul]
  · rw [hw d hd, mul_zero]

end Layers

section Tops

variable (a b : ℕ) {k : Type u} [Field k] [IsAlgClosed k]

local notation "IxB" => Option (Fin (a + b) ⊕ Fin (a + b))
local notation "𝐞" c => (Pi.single c (1 : k) : Option (Fin (a + b) ⊕ Fin (a + b)) → k)

/-- Coordinates in the block `V_1`. -/
def blk1B : Set (Option (Fin (a + b) ⊕ Fin (a + b))) := {c | InBlk1B a b c}

/-- Coordinates in the block `V_2` (including `e_none`). -/
def blk2B : Set (Option (Fin (a + b) ⊕ Fin (a + b))) := {c | ¬ InBlk1B a b c}

variable {a b}

lemma ptStable_suppB_blk1 : PtStable (blockIdealB a b k) (suppB (k := k) (blk1B a b)) := by
  intro g hg w hw
  refine mulVec_mem_suppB _ _ (fun c d hc hd => pointMatrix_off_block hg fun hs => hc (hs.2 hd)) hw

lemma ptStable_suppB_blk2 : PtStable (blockIdealB a b k) (suppB (k := k) (blk2B a b)) := by
  intro g hg w hw
  refine mulVec_mem_suppB _ _ (fun c d hc hd => pointMatrix_off_block hg fun hs =>
    (show ¬ InBlk1B a b d from hd) (hs.1 (not_not.1 hc))) hw

lemma ptStable_span_none (h2 : (2 : k) = 0) :
    PtStable (blockIdealB a b k) (Submodule.span k {(Pi.single none 1 : IxB → k)}) := by
  intro g hg w hw
  obtain ⟨φ, hφ⟩ := exists_equiv_of_kills (blockIdealB a b k) g hg
  have hpres : ∀ v, qB (Fin (a + b)) k (φ v) = qB (Fin (a + b)) k v := fun v => by
    rw [hφ]; exact pointMatrix_qB g (fun f hf => hg f (soB_le_blockIdealB a b hf)) v
  have h1 := isometry_stab_e0 h2 φ hpres
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [← hφ, map_smul]
  exact Submodule.smul_mem _ _ h1

lemma ptStable_sup {I : Ideal (GLHopf k IxB)} {U V : Submodule k (IxB → k)}
    (hU : PtStable I U) (hV : PtStable I V) : PtStable I (U ⊔ V) := by
  intro g hg w hw
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
  rw [Matrix.mulVec_add]
  exact (U ⊔ V).add_mem (Submodule.mem_sup_left (hU g hg x hx))
    (Submodule.mem_sup_right (hV g hg y hy))

lemma top_of_block2 (ha : 2 ≤ a) (hb : 2 ≤ b) {W : Submodule k (IxB → k)}
    (hW : PtStable (blockIdealB a b k) W) (h1 : ∀ c, InBlk1B a b c → (𝐞 c) ∈ W)
    {d : Fin (a + b) ⊕ Fin (a + b)} (hd : ¬ InBlk1 a b d) (hed : (𝐞 (some d)) ∈ W) : W = ⊤ := by
  have he0 := (ptStable_short hW hd hed).1
  apply top_of_all_single
  intro c
  rcases c with _ | c
  · exact he0
  · by_cases hc : InBlk1 a b c
    · exact h1 (some c) hc
    · exact ptStable_reach ha hb hW (x := c) (y := d)
        ⟨fun h => absurd h hc, fun h => absurd h hd⟩ hed

lemma top_of_block1 (ha : 2 ≤ a) (hb : 2 ≤ b) {W : Submodule k (IxB → k)}
    (hW : PtStable (blockIdealB a b k) W) (h2 : ∀ c, ¬ InBlk1B a b c → (𝐞 c) ∈ W)
    {x : Fin (a + b) ⊕ Fin (a + b)} (hx : InBlk1 a b x) (hex : (𝐞 (some x)) ∈ W) : W = ⊤ := by
  apply top_of_all_single
  intro c
  rcases c with _ | c
  · exact h2 none (InBlk1B_none a b)
  · by_cases hc : InBlk1 a b c
    · exact ptStable_reach ha hb hW (x := c) (y := x) ⟨fun _ => hx, fun _ => hc⟩ hex
    · exact h2 (some c) hc

lemma htop_blk2 (ha : 2 ≤ a) (hb : 2 ≤ b) {W : Submodule k (IxB → k)}
    (hW : PtStable (blockIdealB a b k) W) (hle : suppB (k := k) (blk2B a b) ≤ W)
    (hex : ∃ v ∈ W, v ∉ suppB (k := k) (blk2B a b)) : W = ⊤ := by
  classical
  obtain ⟨v, hvW, hv⟩ := hex
  rw [mem_suppB] at hv
  push Not at hv
  obtain ⟨c, hc, hvc⟩ := hv
  have hcW := ptStable_single_mem hW hvW hvc
  have h2 : ∀ c, ¬ InBlk1B a b c → (𝐞 c) ∈ W := fun c hc => hle (by
    rw [mem_suppB]
    intro d hd
    have hd' : InBlk1B a b d := not_not.1 hd
    exact Pi.single_eq_of_ne (fun h => hc (by rw [← h]; exact hd')) _)
  have hc' : InBlk1B a b c := not_not.1 hc
  rcases c with _ | x
  · exact absurd hc' (InBlk1B_none a b)
  · exact top_of_block1 ha hb hW h2 hc' hcW

lemma exists_blk2 (hb : 1 ≤ b) : ∃ d : Fin (a + b) ⊕ Fin (a + b), ¬ InBlk1 a b d :=
  ⟨Sum.inl ⟨a, by omega⟩, by simp [InBlk1, spIdx]⟩

lemma htop_blk1 (ha : 2 ≤ a) (hb : 2 ≤ b) (h2 : (2 : k) ≠ 0) {W : Submodule k (IxB → k)}
    (hW : PtStable (blockIdealB a b k) W) (hle : suppB (k := k) (blk1B a b) ≤ W)
    (hex : ∃ v ∈ W, v ∉ suppB (k := k) (blk1B a b)) : W = ⊤ := by
  classical
  obtain ⟨v, hvW, hv⟩ := hex
  rw [mem_suppB] at hv
  push Not at hv
  obtain ⟨c, hc, hvc⟩ := hv
  have hcW := ptStable_single_mem hW hvW hvc
  have h1 : ∀ c, InBlk1B a b c → (𝐞 c) ∈ W := fun c hc => hle (by
    rw [mem_suppB]
    intro d hd
    exact Pi.single_eq_of_ne (fun h => hd (by rw [h]; exact hc)) _)
  obtain ⟨d0, hd0⟩ := exists_blk2 (a := a) (by omega : 1 ≤ b)
  rcases c with _ | d
  · exact top_of_block2 ha hb hW h1 hd0 (ptStable_none_to_some h2 hW hd0 hcW)
  · exact top_of_block2 ha hb hW h1 (d := d) hc hcW

lemma htop_blk1R (ha : 2 ≤ a) (hb : 2 ≤ b) {W : Submodule k (IxB → k)}
    (hW : PtStable (blockIdealB a b k) W)
    (hle : suppB (k := k) (blk1B a b) ⊔ Submodule.span k {(Pi.single none 1 : IxB → k)} ≤ W)
    (hex : ∃ v ∈ W, v ∉ suppB (k := k) (blk1B a b) ⊔
      Submodule.span k {(Pi.single none 1 : IxB → k)}) : W = ⊤ := by
  classical
  obtain ⟨v, hvW, hv⟩ := hex
  have hc : ∃ c : IxB, ¬ InBlk1B a b c ∧ c ≠ none ∧ v c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv
    refine Submodule.mem_sup.2 ⟨fun c => if c = none then 0 else v c, ?_,
      v none • (Pi.single none 1 : IxB → k),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    · rw [mem_suppB]
      intro c hc'
      by_cases h : c = none
      · simp [h]
      · simp only [h, ite_false]
        exact hcon c hc' h
    · funext c
      by_cases h : c = none
      · simp [h]
      · simp [h]
  obtain ⟨c, hc1, hc2, hvc⟩ := hc
  have hcW := ptStable_single_mem hW hvW hvc
  have h1 : ∀ c, InBlk1B a b c → (𝐞 c) ∈ W := fun c hc => hle
    (Submodule.mem_sup_left (by
      rw [mem_suppB]
      intro d hd
      exact Pi.single_eq_of_ne (fun h => hd (by rw [h]; exact hc)) _))
  rcases c with _ | d
  · exact absurd rfl hc2
  · exact top_of_block2 ha hb hW h1 (d := d) hc1 hcW

end Tops


section Main

variable (a b : ℕ) {k : Type u} [Field k] [IsAlgClosed k]

local notation "IxB" => Option (Fin (a + b) ⊕ Fin (a + b))

omit [IsAlgClosed k] in
/-- `V_2 ∩ (V_1 + k e_none) = k e_none`. -/
lemma inf_blk2_blk1R {x : IxB → k} (h1 : x ∈ suppB (k := k) (blk2B a b))
    (h2 : x ∈ suppB (k := k) (blk1B a b) ⊔ Submodule.span k {(Pi.single none 1 : IxB → k)}) :
    x ∈ Submodule.span k {(Pi.single none 1 : IxB → k)} := by
  classical
  obtain ⟨y, hy, r, hr, rfl⟩ := Submodule.mem_sup.1 h2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hr
  have hy0 : y = 0 := by
    funext d
    by_cases hd : InBlk1B a b d
    · have := h1 d (not_not.2 hd)
      have hne : d ≠ none := fun h => InBlk1B_none a b (h ▸ hd)
      simpa [Pi.single_apply, hne] using this
    · exact hy d hd
  rw [hy0, zero_add]; exact hr

omit [IsAlgClosed k] in
/-- `V_2 ∩ V_1 = 0`. -/
lemma inf_blk2_blk1 {x : IxB → k} (h1 : x ∈ suppB (k := k) (blk2B a b))
    (h2 : x ∈ suppB (k := k) (blk1B a b)) : x = 0 := by
  funext d
  by_cases hd : InBlk1B a b d
  · exact h1 d (not_not.2 hd)
  · exact h2 d hd

variable (k)

/-- **`H = (SO(V_1) × SO(V_2))° ⊆ SO_{2(a+b)+1}` is reductive**, in every characteristic
(`a, b ≥ 2`).  For `p = 2` the layers are `V_2` and `V_1 + k e_none`, meeting in the polar
radical `k e_none`; for `p ≠ 2` they are `V_2` and `V_1`. -/
theorem isReductive_blockIdealB (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsReductive k ((Spec ↧(GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b))) ⧸
      blockIdealB a b k)).asOver (Spec ↧k)) := by
  classical
  obtain ⟨d0, hd0⟩ := exists_blk2 (a := a) (by omega : 1 ≤ b)
  have hne₁ : suppB (k := k) (blk2B a b) ≠ ⊤ :=
    suppB_ne_top (c := some (Sum.inl ⟨0, by omega⟩)) (fun h => h (by
      simp only [InBlk1B_some, InBlk1, spIdx, Sum.elim_inl, id]; omega))
  by_cases h2 : (2 : k) = 0
  · have hle : suppB (k := k) (blk1B a b) ⊔ Submodule.span k {(Pi.single none 1 : IxB → k)} ≤
        suppB (k := k) (blk1B a b ∪ {none}) :=
      sup_le (suppB_mono Set.subset_union_left) (Submodule.span_le.2 (by
        rintro _ rfl
        rw [SetLike.mem_coe, mem_suppB]
        intro d hd
        exact Pi.single_eq_of_ne (fun h => hd (Or.inr h)) _))
    refine isReductive_of_two_stable_layers (blockIdealB a b k) (suppB (blk2B a b))
      (suppB (blk1B a b) ⊔ Submodule.span k {(Pi.single none 1 : IxB → k)})
      ptStable_suppB_blk2 (ptStable_sup ptStable_suppB_blk1 (ptStable_span_none h2)) hne₁ ?_
      (fun W hW hle hex => htop_blk2 ha hb hW hle hex)
      (fun W hW hle hex => htop_blk1R ha hb hW hle hex) ?_
    · intro h
      have hT : (some d0 : IxB) ∉ blk1B a b ∪ {none} := by
        rintro (h' | h')
        · exact hd0 h'
        · exact absurd h' (by simp)
      rw [h] at hle
      exact suppB_ne_top hT (top_le_iff.1 hle)
    · intro g hg hx v
      obtain ⟨φ, hφ⟩ := exists_equiv_of_kills (blockIdealB a b k) g hg
      have hpres : ∀ v, qB (Fin (a + b)) k (φ v) = qB (Fin (a + b)) k v := fun v => by
        rw [hφ]; exact pointMatrix_qB g (fun f hf => hg f (soB_le_blockIdealB a b hf)) v
      have hR : ∀ v, φ v - v ∈ Submodule.span k {(Pi.single none 1 : IxB → k)} := fun v => by
        have := hx v
        rw [← hφ] at this
        exact inf_blk2_blk1R a b this.1 this.2
      rw [← hφ]
      exact isometry_eq_one h2 φ hpres hR v
  · have hne₂ : suppB (k := k) (blk1B a b) ≠ ⊤ :=
      suppB_ne_top (c := none) (fun h => InBlk1B_none a b h)
    refine isReductive_of_two_stable_layers (blockIdealB a b k) (suppB (blk2B a b))
      (suppB (blk1B a b)) ptStable_suppB_blk2 ptStable_suppB_blk1 hne₁ hne₂
      (fun W hW hle hex => htop_blk2 ha hb hW hle hex)
      (fun W hW hle hex => htop_blk1 ha hb h2 hW hle hex) ?_
    intro g hg hx v
    have := inf_blk2_blk1 a b (hx v).1 (hx v).2
    exact sub_eq_zero.1 this

section InA

/-- The image of `blockIdealB` in `A = k[SO_{2(a+b)+1}]` is a Hopf ideal. -/
instance isHopfIdeal_blockIdealBA (k : Type u) [Field k] [IsAlgClosed k] :
    (blockIdealBA a b k).IsHopfIdeal k :=
  isHopfIdeal_map_mk _ _

/-- `GLHopf ⧸ blockIdealB ≃ A ⧸ blockIdealBA` as bialgebras, `A = k[SO_{2(a+b)+1}]`. -/
noncomputable def blockQuotEquivB :
    (GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b))) ⧸ blockIdealB a b k) ≃ₐc[k]
      ((GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b))) ⧸ soB k (a + b)) ⧸
        blockIdealBA a b k) :=
  quotBialgEquivOfSurjective _
    ((Bialgebra.Quotient.mkBialgHom (R := k) (blockIdealBA a b k)).comp
      (Bialgebra.Quotient.mkBialgHom (R := k) (soB k (a + b))))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    (fun x => Ideal.Quotient.eq_zero_iff_mem.trans (by
      change x ∈ Ideal.comap (Ideal.Quotient.mk (soB k (a + b)))
        ((blockIdealB a b k).map (Ideal.Quotient.mk (soB k (a + b)))) ↔
          x ∈ blockIdealB a b k
      rw [comap_map_mk_of_le (soB_le_blockIdealB a b)]))

/-- **`H = (SO(V_1) × SO(V_2))°`, as a subgroup of `SO_{2(a+b)+1}`, is reductive**
(`a, b ≥ 2`, every characteristic). -/
theorem isReductive_blockIdealBA (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsReductive k ((Spec ↧((GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b))) ⧸
      soB k (a + b)) ⧸ blockIdealBA a b k)).asOver (Spec ↧k)) := by
  haveI : _root_.IsReduced ((GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b))) ⧸
      soB k (a + b)) ⧸ blockIdealBA a b k) :=
    isReduced_of_injective (blockQuotEquivB a b k).symm.toAlgEquiv
      (blockQuotEquivB a b k).symm.toAlgEquiv.injective
  have hC : IsReductive k ((Spec ↧(GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b))) ⧸
      blockIdealB a b k)).asOver (Spec ↧k)) := isReductive_blockIdealB a b k ha hb
  exact isReductive_of_bialgEquiv (blockQuotEquivB a b k).symm hC

end InA

end Main

end AlgebraicGeometry.GroupScheme.Orth
