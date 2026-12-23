import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.Lie.Weights
import AlgGroups.Structure.RootSubgroups.Graded
import AlgGroups.Structure.Lie.SubtorusWeights

/-!
# The weight filtration of the coordinate ring attached to a cocharacter

Let `G = Spec A` be an affine group scheme over a field `k` and `c` a cocharacter of `G`. Through `c`, the group `𝔾ₘ` acts on `A` by right translations.

* `rightConv f`: the operator `a ↦ ∑ f(a₂) a₁` on `A` attached to a linear functional `f`.
* `wtProj c n`: the projection of `A` to the weight space of weight `n`.
* `wtFil c n`: the sum of the weight spaces of weights `≥ n`.
* `rightConv_mem_wtFil`: if `f` kills the ideal of `P_c`, then `rightConv f` preserves the filtration.
* `wtFil_cocharConj`: the filtration does not change if `c` is conjugated by a point of `P_c`.
* `exists_cocharacter_of_coeff`: algebra maps `A → k[t, t⁻¹]` whose coefficients are orthogonal idempotents for convolution are cocharacters.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry.GroupScheme

namespace WeightFiltration

section RightConv

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The operator `a ↦ ∑ f(a₂) a₁` on `A`. -/
noncomputable def rightConv (f : A →ₗ[k] k) : A →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ f.lTensor A ∘ₗ Coalgebra.comul (R := k) (A := A)

lemma rightConv_repr (f : A →ₗ[k] k) {a : A} {κ : Type*} (𝓡 : Coalgebra.Repr k a κ) :
    rightConv f a = ∑ i ∈ 𝓡.index, f (𝓡.right i) • 𝓡.left i := by
  change (TensorProduct.rid k A) (f.lTensor A (Coalgebra.comul (R := k) a)) = _
  rw [← 𝓡.eq]
  simp [TensorProduct.rid_tmul]

lemma rightConv_point (g : WithConv (A →ₐ[k] k)) : rightConv g.ofConv.toLinearMap = (rightTransAlgHom g).toLinearMap :=
  (rightTransAlgHom_toLinearMap g).symm

lemma counit_rightConv (f : A →ₗ[k] k) (a : A) : Coalgebra.counit (R := k) (rightConv f a) = f a := by
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [rightConv_repr f 𝓡, map_sum]
  conv_rhs => rw [← Coalgebra.sum_counit_smul 𝓡, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

lemma rightConv_counit (a : A) : rightConv (Coalgebra.counit (R := k)) a = a :=
  (LinearMap.congr_fun (rightConv_point (1 : WithConv (A →ₐ[k] k))) a).trans (AlgHom.congr_fun rightTransAlgHom_one a)

lemma rightConv_add (f g : A →ₗ[k] k) : rightConv (f + g) = rightConv f + rightConv g := by
  simp only [rightConv, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]

lemma rightConv_smul (r : k) (f : A →ₗ[k] k) : rightConv (r • f) = r • rightConv f := by
  simp only [rightConv, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]

/-- Composition of the operators is convolution of the functionals. -/
lemma rightConv_rightConv (f g : A →ₗ[k] k) (a : A) :
    rightConv f (rightConv g a) = rightConv (toConv f * toConv g).ofConv a := by
  have hco := LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := A)) a
  let Φ : A ⊗[k] (A ⊗[k] A) →ₗ[k] A :=
    (TensorProduct.rid k A).toLinearMap ∘ₗ (LinearMap.mul' k k ∘ₗ TensorProduct.map f g).lTensor A
  have h1 : Φ ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∘ₗ (Coalgebra.comul (R := k) (A := A)).rTensor A =
      rightConv f ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ g.lTensor A := by
    apply TensorProduct.ext'
    intro x y
    let 𝓡 := Coalgebra.Repr.arbitrary k x
    have h2 : (Coalgebra.comul (R := k) (A := A)).rTensor A (x ⊗ₜ y) = ∑ i ∈ 𝓡.index, (𝓡.left i ⊗ₜ 𝓡.right i) ⊗ₜ y := by
      rw [LinearMap.rTensor_tmul, ← 𝓡.eq, TensorProduct.sum_tmul]
    simp only [LinearMap.comp_apply, h2, map_sum, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
      rightConv_repr f 𝓡, Φ, TensorProduct.map_tmul, LinearMap.mul'_apply, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have h3 : rightConv (toConv f * toConv g).ofConv a = Φ ((Coalgebra.comul (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) a)) := by
    rw [LinearMap.convMul_def, rightConv]
    simp only [LinearMap.lTensor_comp, LinearMap.comp_apply, Φ]
  rw [h3]
  exact (LinearMap.congr_fun h1 (Coalgebra.comul (R := k) a)).symm.trans (congrArg Φ hco)

end RightConv

section Weights

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-- The coefficient of `tⁿ`, as a linear functional on `k[t, t⁻¹]`. -/
noncomputable def lcoef (n : ℤ) : GmHopf k →ₗ[k] k where
  toFun x := x.coeff n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma lcoef_apply (n : ℤ) (x : GmHopf k) : lcoef n x = x.coeff n := rfl

/-- The coefficient of `tⁿ` in the comorphism of `c`. -/
noncomputable def wtFun (n : ℤ) : A →ₗ[k] k := lcoef n ∘ₗ (cocharAlg k c).toLinearMap

lemma wtFun_apply (n : ℤ) (a : A) : wtFun c n a = (cocharAlg k c a).coeff n := rfl

/-- The projection to the weight space of weight `n` for the right translation action through `c`. -/
noncomputable def wtProj (n : ℤ) : A →ₗ[k] A := rightConv (wtFun c n)

lemma counit_wtProj (n : ℤ) (a : A) : Coalgebra.counit (R := k) (wtProj c n a) = (cocharAlg k c a).coeff n :=
  counit_rightConv _ _

/-- The functionals `coeff m ⊗ coeff n` separate the points of `k[t, t⁻¹] ⊗ k[t, t⁻¹]`. -/
private lemma tensor_ext {x y : GmHopf k ⊗[k] GmHopf k}
    (h : ∀ m n : ℤ, LinearMap.mul' k k (TensorProduct.map (lcoef m) (lcoef n) x) = LinearMap.mul' k k (TensorProduct.map (lcoef m) (lcoef n) y)) :
    x = y := by
  let e : GmHopf k ≃ₗ[k] (ℤ →₀ k) :=
    { AddMonoidAlgebra.coeffAddEquiv with map_smul' := fun _ _ => rfl }
  let b : Module.Basis ℤ k (GmHopf k) := .ofRepr e
  apply (b.tensorProduct b).repr.injective
  ext ⟨m, n⟩
  have key : ∀ z : GmHopf k ⊗[k] GmHopf k, (b.tensorProduct b).repr z (m, n) = LinearMap.mul' k k (TensorProduct.map (lcoef m) (lcoef n) z) := by
    intro z
    induction z with
    | add x y hx hy => rw [map_add, add_apply, hx, hy, map_add, map_add]
    | tmul x y =>
      rw [Module.Basis.tensorProduct_repr_tmul_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, smul_eq_mul]
      exact mul_comm _ _
  rw [key, key, h]

private lemma mul'_comul (m n : ℤ) (x : GmHopf k) :
    LinearMap.mul' k k (TensorProduct.map (lcoef m) (lcoef n) (Coalgebra.comul (R := k) x)) = if m = n then x.coeff n else 0 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    split_ifs
    · rfl
    · exact add_zero _
  | single i r =>
    rw [AddMonoidAlgebra.comul_single]
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, lcoef_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.lsingle_apply,
      Finsupp.single_apply]
    split_ifs <;> simp_all

/-- The coefficient functionals of `c` are orthogonal idempotents for the convolution product. -/
lemma wtFun_mul (m n : ℤ) : (toConv (wtFun c m) * toConv (wtFun c n)).ofConv = if m = n then wtFun c n else 0 := by
  ext a
  have h1 : (toConv (wtFun c m) * toConv (wtFun c n)).ofConv a =
      LinearMap.mul' k k (TensorProduct.map (lcoef m) (lcoef n) (TensorProduct.map (cocharBialgHom c).toCoalgHom.toLinearMap
        (cocharBialgHom c).toCoalgHom.toLinearMap (Coalgebra.comul (R := k) a))) := by
    rw [LinearMap.convMul_def]
    change LinearMap.mul' k k (TensorProduct.map (wtFun c m) (wtFun c n) _) = _
    rw [← LinearMap.comp_apply (TensorProduct.map (lcoef m) (lcoef n)), ← TensorProduct.map_comp]
    have h : ∀ i, wtFun c i = lcoef i ∘ₗ (cocharBialgHom c).toCoalgHom.toLinearMap := fun i => by
      rw [wtFun, ← cocharBialgHom_toAlgHom c]; rfl
    rw [h m, h n]
  have h2 := LinearMap.congr_fun (cocharBialgHom c).map_comp_comul a
  rw [h1]
  refine (congrArg _ (congrArg _ h2)).trans ?_
  refine (mul'_comul m n _).trans ?_
  have h3 : (cocharBialgHom c) a = cocharAlg k c a := AlgHom.congr_fun (cocharBialgHom_toAlgHom c) a
  split_ifs
  · exact congrArg (fun x => x.coeff n) h3
  · rfl

/-- **Cocharacters from their coefficients.** An algebra map `f : A → k[t, t⁻¹]` compatible with the counits whose coefficients are orthogonal idempotents for
the convolution product is the comorphism of a cocharacter. -/
theorem exists_cocharacter_of_coeff (f : A →ₐ[k] GmHopf k) (h0 : ∀ a, Coalgebra.counit (R := k) (f a) = Coalgebra.counit (R := k) a)
    (h : ∀ (m n : ℤ) (a : A), LinearMap.mul' k k (TensorProduct.map (lcoef m ∘ₗ f.toLinearMap) (lcoef n ∘ₗ f.toLinearMap) (Coalgebra.comul (R := k) a)) =
      if m = n then (f a).coeff n else 0) :
    ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), cocharAlg k c = f := by
  let F : A →ₐc[k] GmHopf k :=
    { f with
      map_smul' := fun r x => map_smul f r x
      counit_comp := LinearMap.ext h0
      map_comp_comul := by
        apply LinearMap.ext
        intro a
        apply tensor_ext
        intro m n
        refine Eq.trans ?_ (mul'_comul m n (f a)).symm
        rw [← h m n a, TensorProduct.map_comp]
        rfl }
  refine ⟨⟨hopfSpecHom k (CommHopfAlgCat.ofHom F)⟩, ?_⟩
  have h1 : cocharAlg k (⟨hopfSpecHom k (CommHopfAlgCat.ofHom F)⟩ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) = F.toAlgHom := by
    apply WithConv.toConv_injective
    apply (Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)).injective
    rw [mapMulEquiv_cocharAlg]
    ext1; rfl
  rw [h1]
  rfl

lemma wtProj_wtProj (m n : ℤ) (a : A) : wtProj c m (wtProj c n a) = if m = n then wtProj c n a else 0 := by
  rw [wtProj, wtProj, rightConv_rightConv, wtFun_mul]
  split_ifs
  · rfl
  · simp [rightConv]

/-- The coaction `A → A[t, t⁻¹]`, whose coefficients are the weight projections. -/
noncomputable def wtHom : A →ₐ[k] GmHopf A :=
  (Algebra.TensorProduct.lift (laurentConst k A) ((laurentMap k (Algebra.ofId k A)).comp (cocharAlg k c)) (fun _ _ => Commute.all _ _)).comp
    (Bialgebra.comulAlgHom k A)

private lemma wtHom_repr {a : A} {κ : Type*} (𝓡 : Coalgebra.Repr k a κ) :
    wtHom c a = ∑ i ∈ 𝓡.index, laurentConst k A (𝓡.left i) * laurentMap k (Algebra.ofId k A) (cocharAlg k c (𝓡.right i)) := by
  rw [wtHom, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← 𝓡.eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.TensorProduct.lift_tmul]; rfl

lemma wtHom_coeff (n : ℤ) (a : A) : (wtHom c a).coeff n = wtProj c n a := by
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [wtProj, rightConv_repr _ 𝓡, wtHom_repr c 𝓡, AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((AddMonoidAlgebra.single (0 : ℤ) (𝓡.left i) : GmHopf A) * _).coeff n = _
  rw [AddMonoidAlgebra.coeff_single_zero_mul]
  change 𝓡.left i * (laurentMap k (Algebra.ofId k A) (cocharAlg k c (𝓡.right i))).coeff n = _
  rw [laurentMap_coeff, wtFun_apply, Algebra.smul_def, mul_comm]
  rfl

/-- `x` has weight `i`. -/
def IsWt (i : ℤ) (x : A) : Prop := wtProj c i x = x

variable {c}

lemma isWt_wtProj (i : ℤ) (a : A) : IsWt c i (wtProj c i a) := by
  rw [IsWt, wtProj_wtProj, ite_eq_left rfl]

lemma IsWt.wtProj_of_ne {i j : ℤ} {x : A} (h : IsWt c i x) (hij : j ≠ i) : wtProj c j x = 0 := by
  rw [← h, wtProj_wtProj, ite_eq_right hij]

lemma isWt_iff {i : ℤ} {x : A} : IsWt c i x ↔ wtHom c x = AddMonoidAlgebra.single i x := by
  constructor
  · intro h
    ext j
    rw [wtHom_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hij
    · exact hij ▸ h
    · exact h.wtProj_of_ne (by tauto)
  · intro h
    have := wtHom_coeff c i x
    rw [h, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
    exact this.symm

lemma IsWt.mul {i j : ℤ} {x y : A} (hx : IsWt c i x) (hy : IsWt c j y) : IsWt c (i + j) (x * y) := by
  rw [isWt_iff] at *
  rw [map_mul, hx, hy, AddMonoidAlgebra.single_mul_single]

variable (c)

/-- The weights of `a`. -/
noncomputable def wtSupp (a : A) : Finset ℤ := (wtHom c a).coeff.support

lemma wtProj_eq_zero {a : A} {n : ℤ} (h : n ∉ wtSupp c a) : wtProj c n a = 0 := by
  rw [← wtHom_coeff]; exact Finsupp.notMem_support_iff.1 h

lemma sum_wtProj (a : A) {s : Finset ℤ} (hs : wtSupp c a ⊆ s) : ∑ n ∈ s, wtProj c n a = a := by
  have h1 : (evalOneT k A).comp (wtHom c) = AlgHom.id k A := by
    have h2 : (evalOneT k A).comp ((laurentMap k (Algebra.ofId k A)).comp (cocharAlg k c)) = (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k A) := by
      rw [← AlgHom.comp_assoc, evalOneT_comp_laurentMap]
      ext x
      exact congrArg (algebraMap k A) (counit_cocharAlg k c x)
    ext a
    let 𝓡 := Coalgebra.Repr.arbitrary k a
    rw [AlgHom.comp_apply, wtHom_repr c 𝓡, map_sum]
    conv_rhs => rw [← rightConv_counit (k := k) a, rightConv_repr _ 𝓡]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    have h3 := AlgHom.congr_fun h2 (𝓡.right i)
    have h4 := AlgHom.congr_fun (evalOneT_comp_const k A) (𝓡.left i)
    simp only [AlgHom.comp_apply] at h3 h4 ⊢
    rw [h3, h4, Algebra.smul_def, mul_comm]
    rfl
  have h5 : ∀ x : GmHopf A, evalOneT k A x = x.coeff.sum fun _ y => y := by
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    | single i r =>
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
      change GmHopf.evalUnit A (1 : Aˣ) (AddMonoidAlgebra.single i r) = r
      rw [GmHopf.evalUnit, AddMonoidAlgebra.lift_single]
      simp
  conv_rhs => rw [← AlgHom.id_apply (R := k) a, ← h1, AlgHom.comp_apply, h5, Finsupp.sum]
  rw [← Finset.sum_subset hs fun n _ hn => wtProj_eq_zero c hn]
  exact Finset.sum_congr rfl fun n _ => (wtHom_coeff c n a).symm

/-- The sum of the weight spaces of weights `≥ i`. -/
noncomputable def wtFil (i : ℤ) : Submodule k A := ⨅ j : {j : ℤ // j < i}, LinearMap.ker (wtProj c j)

variable {c}

lemma mem_wtFil {i : ℤ} {x : A} : x ∈ wtFil c i ↔ ∀ j < i, wtProj c j x = 0 := by
  simp [wtFil, Submodule.mem_iInf]

lemma wtFil_anti {i j : ℤ} (h : i ≤ j) : wtFil c j ≤ wtFil c i := fun _ hx => mem_wtFil.2 fun m hm => mem_wtFil.1 hx m (hm.trans_le h)

lemma IsWt.mem_wtFil {i j : ℤ} {x : A} (hx : IsWt c i x) (h : j ≤ i) : x ∈ wtFil c j :=
  WeightFiltration.mem_wtFil.2 fun _ hm => hx.wtProj_of_ne (hm.trans_le h).ne

lemma wtProj_mem_wtFil {i j : ℤ} {x : A} (hx : x ∈ wtFil c i) : wtProj c j x ∈ wtFil c i := by
  by_cases h : i ≤ j
  · exact (isWt_wtProj j x).mem_wtFil h
  · rw [mem_wtFil.1 hx j (not_le.1 h)]; exact zero_mem _

/-- Induction principle for `wtFil`. -/
lemma wtFil_induction {i : ℤ} {p : A → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y)) (hwt : ∀ j x, i ≤ j → IsWt c j x → p x)
    {x : A} (hx : x ∈ wtFil c i) : p x := by
  rw [← sum_wtProj c x subset_rfl]
  refine Finset.sum_induction _ p hadd h0 fun j _ => ?_
  by_cases h : i ≤ j
  · exact hwt j _ h (isWt_wtProj j x)
  · rw [mem_wtFil.1 hx j (not_le.1 h)]; exact h0

lemma mul_mem_wtFil {i j : ℤ} {x y : A} (hx : x ∈ wtFil c i) (hy : y ∈ wtFil c j) : x * y ∈ wtFil c (i + j) := by
  refine wtFil_induction (p := fun x => x * y ∈ wtFil c (i + j)) (by simp) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb) (fun m a hm ha => ?_) hx
  refine wtFil_induction (p := fun y => a * y ∈ wtFil c (i + j)) (by simp) (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb) (fun n b hn hb => ?_) hy
  exact (ha.mul hb).mem_wtFil (add_le_add hm hn)

/-- An element of `wtFil c i` is its component of weight `i` up to `wtFil c (i + 1)`. -/
lemma sub_wtProj_mem {i : ℤ} {x : A} (hx : x ∈ wtFil c i) : x - wtProj c i x ∈ wtFil c (i + 1) := by
  refine mem_wtFil.2 fun j hj => ?_
  rw [map_sub, wtProj_wtProj]
  split_ifs with h
  · rw [h, sub_self]
  · rw [sub_zero]; exact mem_wtFil.1 hx j (by omega)

lemma mem_wtFil_of_wtProj_eq_zero {i : ℤ} {x : A} (hx : x ∈ wtFil c i) (h : wtProj c i x = 0) : x ∈ wtFil c (i + 1) := by
  simpa [h] using sub_wtProj_mem hx

end Weights

section Points

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}

/-- Translation by `c(t)` is the value of the coaction at `t`. -/
lemma rightTrans_cocharEval (t : kˣ) (a : A) : rightTransAlgHom (cocharEval (k := k) c t) a = laurentEvalT (k := k) A t (wtHom c a) := by
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  refine (LinearMap.congr_fun (rightConv_point (cocharEval (k := k) c t)) a).symm.trans ?_
  rw [rightConv_repr _ 𝓡, wtHom_repr c 𝓡, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : laurentEvalT (k := k) A t (laurentConst k A (𝓡.left i)) = 𝓡.left i := by
    change laurentEvalT (k := k) A t (AddMonoidAlgebra.single (0 : ℤ) (𝓡.left i)) = _
    rw [laurentEvalT_single, zpow_zero, one_smul]
  have h2 : ∀ f : GmHopf k, laurentEvalT (k := k) A t (laurentMap k (Algebra.ofId k A) f) = algebraMap k A (laurentEvalT (k := k) k t f) := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single n r =>
      change laurentEvalT (k := k) A t (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A) (AddMonoidAlgebra.single n r)) = _
      rw [AddMonoidAlgebra.mapAlgHom_single, laurentEvalT_single, laurentEvalT_single, smul_eq_mul, map_mul, Algebra.smul_def, Algebra.ofId_apply]
  rw [map_mul, h1, h2, Algebra.smul_def, mul_comm]
  rfl

lemma IsWt.rightTrans {i : ℤ} {x : A} (h : IsWt c i x) (t : kˣ) : rightTransAlgHom (cocharEval (k := k) c t) x = (t : k) ^ i • x := by
  rw [rightTrans_cocharEval, isWt_iff.1 h, laurentEvalT_single]

lemma wtProj_rightTrans (t : kˣ) (m : ℤ) (x : A) : wtProj c m (rightTransAlgHom (cocharEval (k := k) c t) x) = (t : k) ^ m • wtProj c m x := by
  classical
  conv_lhs => rw [← sum_wtProj c x (s := insert m (wtSupp c x)) (Finset.subset_insert _ _), map_sum, map_sum]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_insert_self _ _)]
  · rw [(isWt_wtProj m x).rightTrans, map_smul, isWt_wtProj m x]
  · intro n _ hn
    rw [(isWt_wtProj n x).rightTrans, map_smul, (isWt_wtProj n x).wtProj_of_ne hn.symm, smul_zero]

variable [IsAlgClosed k]

lemma isWt_of_forall {i : ℤ} {x : A} (h : ∀ t : kˣ, rightTransAlgHom (cocharEval (k := k) c t) x = (t : k) ^ i • x) : IsWt c i x := by
  classical
  have h0 : ∀ m, m ≠ i → wtProj c m x = 0 := by
    intro m hm
    obtain ⟨t, ht⟩ := exists_unit_avoiding_finset_zpow (k := k) {m - i}
    have h1 := wtProj_rightTrans (c := c) t m x
    rw [h t, map_smul, ← sub_eq_zero, ← sub_smul] at h1
    refine (smul_eq_zero.1 h1).resolve_left fun h2 => ht (m - i) (Finset.mem_singleton_self _) (sub_ne_zero.2 hm) ?_
    rw [zpow_sub₀ t.ne_zero, ← sub_eq_zero.1 h2, div_self (zpow_ne_zero _ t.ne_zero)]
  have h1 := sum_wtProj c x (s := insert i (wtSupp c x)) (Finset.subset_insert _ _)
  rwa [Finset.sum_eq_single_of_mem i (Finset.mem_insert_self _ _) fun n _ hn => h0 n hn] at h1

lemma wtProj_cocharConj (g : WithConv (A →ₐ[k] k)) (n : ℤ) (x : A) :
    wtProj (cocharConj g c) n x = rightTransAlgHom g (wtProj c n (rightTransAlgHom g⁻¹ x)) := by
  classical
  have hw : ∀ m, IsWt (cocharConj g c) m (rightTransAlgHom g (wtProj c m (rightTransAlgHom g⁻¹ x))) := fun m => isWt_of_forall fun t => by
    rw [cocharEval_cocharConj, ← AlgHom.comp_apply, ← rightTransAlgHom_mul, inv_mul_cancel_right, rightTransAlgHom_mul, AlgHom.comp_apply,
      (isWt_wtProj m _).rightTrans, map_smul]
  have h1 : x = ∑ m ∈ insert n (wtSupp c (rightTransAlgHom g⁻¹ x)), rightTransAlgHom g (wtProj c m (rightTransAlgHom g⁻¹ x)) := by
    rw [← map_sum, sum_wtProj c _ (Finset.subset_insert _ _), ← AlgHom.comp_apply, ← rightTransAlgHom_mul, mul_inv_cancel, rightTransAlgHom_one]
    rfl
  conv_lhs => rw [h1, map_sum]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_insert_self _ _) fun m _ hm => (hw m).wtProj_of_ne hm.symm]
  exact hw n

omit [IsAlgClosed k] in
private lemma comp_conj (t : kˣ) (f : A →ₗ[k] k) (x : A) :
    rightConv (f ∘ₗ (conjAlgEquiv (cocharEval (k := k) c t)).toAlgHom.toLinearMap) x =
      rightTransAlgHom (cocharEval (k := k) c t) (rightConv f (rightTransAlgHom (cocharEval (k := k) c t)⁻¹ x)) := by
  set g := cocharEval (k := k) c t
  have hr : ∀ (h : WithConv (A →ₐ[k] k)) y, rightTransAlgHom h y = rightConv h.ofConv.toLinearMap y := fun h y =>
    (LinearMap.congr_fun (rightConv_point h) y).symm
  rw [hr, hr, rightConv_rightConv, rightConv_rightConv]
  congr 2
  ext a
  have h1 : ∀ (u v : A →ₗ[k] k) (a : A), (toConv u * toConv v).ofConv a = u (rightConv v a) := fun u v a => by
    rw [← counit_rightConv u, rightConv_rightConv, counit_rightConv]
  have h2 : ∀ (h : WithConv (A →ₐ[k] k)) (v : A →ₗ[k] k) (a : A), (toConv h.ofConv.toLinearMap * toConv v).ofConv a = v (leftTransAlgHom h a) := by
    intro h v a
    let 𝓡 := Coalgebra.Repr.arbitrary k a
    rw [h1, rightConv_repr _ 𝓡, map_sum]
    have h3 : leftTransAlgHom h a = ∑ i ∈ 𝓡.index, h.ofConv (𝓡.left i) • 𝓡.right i := by
      refine (LinearMap.congr_fun (leftTransAlgHom_toLinearMap h) a).trans ?_
      simp only [LinearMap.comp_apply]
      rw [← 𝓡.eq]
      simp
    rw [h3, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  change f (conjAlgEquiv g a) = _
  rw [conjAlgEquiv_apply, h1, h2, hr g⁻¹]

variable [_root_.IsReduced A] [Algebra.FiniteType k A]

/-- **Operators and weights.** On the weight space of weight `i`, the component of weight `i + m` of `rightConv f` is given by the component of `f` of
weight `m` for conjugation. -/
theorem wtProj_rightConv (f : A →ₗ[k] k) {i : ℤ} {x : A} (hx : IsWt c i x) (m : ℤ) :
    wtProj c (i + m) (rightConv f x) = rightConv (f ∘ₗ dynCoeffLin c m) x := by
  classical
  have hw : ∀ m, IsWt c (i + m) (rightConv (f ∘ₗ dynCoeffLin c m) x) := fun m => isWt_of_forall fun t => by
    have h1 := comp_conj (c := c) t (f ∘ₗ dynCoeffLin c m) x
    have h2 : (f ∘ₗ dynCoeffLin c m) ∘ₗ (conjAlgEquiv (cocharEval (k := k) c t)).toAlgHom.toLinearMap = (t : k) ^ m • (f ∘ₗ dynCoeffLin c m) := by
      ext a
      change f (dynCoeff k c m (conjAlgEquiv (cocharEval (k := k) c t) a)) = (t : k) ^ m • f (dynCoeff k c m a)
      rw [dynCoeff_conjAlgEquiv (cocharEval_mem_leviSubgroup c t), conjAlgEquiv_cocharEval_dynCoeff, map_smul]
    have h3 : rightTransAlgHom (cocharEval (k := k) c t)⁻¹ x = (t : k) ^ (-i) • x := by
      have h4 : rightTransAlgHom (cocharEval (k := k) c t)⁻¹ (rightTransAlgHom (cocharEval (k := k) c t) x) = x := by
        rw [← AlgHom.comp_apply, ← rightTransAlgHom_mul, inv_mul_cancel, rightTransAlgHom_one]; rfl
      rw [hx.rightTrans, map_smul] at h4
      conv_rhs => rw [← h4]
      rw [smul_smul, ← zpow_add₀ t.ne_zero, neg_add_cancel, zpow_zero, one_smul]
    rw [h2, rightConv_smul, LinearMap.smul_apply, h3, map_smul, map_smul] at h1
    rw [zpow_add₀ t.ne_zero, mul_smul, h1, smul_smul, ← zpow_add₀ t.ne_zero, add_neg_cancel, zpow_zero, one_smul]
  let 𝓡 := Coalgebra.Repr.arbitrary k x
  let S : Finset ℤ := insert m (𝓡.index.biUnion fun j => dynSupport c (𝓡.right j))
  have h1 : rightConv f x = ∑ m ∈ S, rightConv (f ∘ₗ dynCoeffLin c m) x := by
    simp only [rightConv_repr _ 𝓡]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_smul]
    congr 1
    have h2 : ∑ n ∈ S, dynCoeff k c n (𝓡.right j) = 𝓡.right j := by
      conv_rhs => rw [← sum_dynSupport_dynCoeff c (𝓡.right j)]
      refine (Finset.sum_subset (fun n hn => ?_) fun n _ hn => dynCoeff_eq_zero_of_notMem hn).symm
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, hj, hn⟩)
    conv_lhs => rw [← h2, map_sum]
    rfl
  rw [h1, map_sum, Finset.sum_eq_single_of_mem m (Finset.mem_insert_self _ _) fun n _ hn => (hw n).wtProj_of_ne (by omega)]
  exact hw m

/-- If `f` kills the ideal of `P_c`, then `rightConv f` preserves the weight filtration. -/
theorem rightConv_mem_wtFil {f : A →ₗ[k] k} (hf : ∀ a ∈ dynamicParabolicIdeal k A c, f a = 0) {i : ℤ} {x : A} (hx : x ∈ wtFil c i) :
    rightConv f x ∈ wtFil c i := by
  refine wtFil_induction (p := fun x => rightConv f x ∈ wtFil c i) (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) (fun j x hj hx => ?_) hx
  refine mem_wtFil.2 fun m hm => ?_
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by ring⟩
  rw [wtProj_rightConv f hx]
  have h1 : f ∘ₗ dynCoeffLin c d = 0 := LinearMap.ext fun a => hf _ (Ideal.subset_span ⟨a, d, by omega, rfl⟩)
  rw [h1]
  simp [rightConv]

/-- Conjugation by a point of `P_c` does not change the weight filtration. -/
theorem wtFil_cocharConj {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k c) (i : ℤ) : wtFil (cocharConj g c) i = wtFil c i := by
  have hr : ∀ h ∈ parSubgroup k k c, ∀ y ∈ wtFil c i, rightTransAlgHom h y ∈ wtFil c i := fun h hh y hy => by
    have := rightConv_mem_wtFil (f := h.ofConv.toLinearMap) ((killsIdeal_parabolic_iff k h).2 hh) hy
    rwa [rightConv_point] at this
  have hinj : ∀ y, rightTransAlgHom g⁻¹ (rightTransAlgHom g y) = y := fun y => by
    rw [← AlgHom.comp_apply, ← rightTransAlgHom_mul, inv_mul_cancel, rightTransAlgHom_one]; rfl
  have hinj' : ∀ y, rightTransAlgHom g (rightTransAlgHom g⁻¹ y) = y := fun y => by
    rw [← AlgHom.comp_apply, ← rightTransAlgHom_mul, mul_inv_cancel, rightTransAlgHom_one]; rfl
  have key : ∀ x, x ∈ wtFil (cocharConj g c) i ↔ rightTransAlgHom g⁻¹ x ∈ wtFil c i := fun x => by
    rw [mem_wtFil, mem_wtFil]
    refine forall₂_congr fun j _ => ?_
    rw [wtProj_cocharConj]
    exact ⟨fun h => by rw [← hinj (wtProj c j _), h, map_zero], fun h => by rw [h, map_zero]⟩
  ext x
  rw [key]
  exact ⟨fun h => by simpa [hinj'] using hr g hg _ h, fun h => hr _ (inv_mem hg) _ h⟩

end Points

end WeightFiltration

end AlgebraicGeometry.GroupScheme
