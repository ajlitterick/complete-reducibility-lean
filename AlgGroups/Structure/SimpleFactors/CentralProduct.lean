/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.TupleHopf
import AlgGroups.Structure.Radical.Basic

/-!
# Products of commuting closed subgroups and the multiplication map

Let `G = Spec A` be an affine algebraic group over an algebraically closed field `k`, and let
`Γ : κ → Subgroup G(k)` be a finite family of (groups of `k`-points of) closed subgroups which
commute pairwise. This file builds the external direct product `G~ = ∏_i Γ_i` as a reduced closed
subgroup of `G^κ` and the multiplication map `φ : G~ → G`, `(g_i)_i ↦ ∏_i g_i`, as a homomorphism of
group schemes:

* `productPoints Γ` (the subgroup `∏_i Γ_i` of `G^κ(k)`), `productIdeal Γ` (its vanishing ideal in
  `TupleRing k A κ`), `ProductRing Γ` (the coordinate ring `k[G~]`, a reduced Hopf algebra);
* `productMk Γ` (comorphism of `G~ ↪ G^κ`), `productProj Γ i` (comorphism of the `i`-th
  projection `G~ → Γ_i ⊆ G`), both bialgebra maps;
* `productPointsHom Γ : G~(k) →* (κ → G(k))`, injective, with image `∏_i Γ_i`
  (`productPointsHom_mem`, `exists_productPointsHom_eq`);
* `productMul Γ hcomm hΓ : A →ₐc[k] ProductRing Γ`, the comorphism of the multiplication
  map; it is a bialgebra map (checked on `k`-points, using that `k[G~] ⊗ k[G~]` is reduced), so
  `ofBialgHom (productMul …)` is a homomorphism of group schemes (`isMonHom_ofBialgHom`), and on
  points `kPointsPullHom_productMul`: `φ(g) = ∏_i g_i` (product in the order of
  `Finset.univ.toList`).

The index type lives in `Type` (as for `TupleRing`); families indexed by larger finite types are
reindexed along `Finite.equivFin` (see `Isogeny.lean`).
-/

open scoped TensorProduct

set_option linter.unusedSectionVars false

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### List products of commuting families -/

section ListLemmas

variable {G : Type*} [Group G] {κ : Type*}

/-- `∏ (a_i b_i) = (∏ a_i)(∏ b_i)` over a duplicate-free list when `a_i` commutes with `b_j` for
`i ≠ j`. -/
lemma list_prod_map_mul_of_commute {l : List κ} (hl : l.Nodup) (a b : κ → G)
    (h : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Commute (a i) (b j)) :
    (l.map fun i => a i * b i).prod = (l.map a).prod * (l.map b).prod := by
  induction l with
  | nil => simp
  | cons c t ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2 fun i hi j hj hij =>
      h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) hij
    have hc : Commute (b c) (t.map a).prod := Commute.list_prod_right _ _ fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      exact (h j (List.mem_cons_of_mem _ hj) c List.mem_cons_self
        (fun e => hl.1 (e ▸ hj))).symm
    simp only [List.map_cons, List.prod_cons, ih', mul_assoc]
    rw [← mul_assoc (b c), hc.eq, mul_assoc]

/-- Pull one factor out of a product of pairwise commuting elements. -/
lemma list_prod_map_eq_mul_erase [DecidableEq κ] {l : List κ} (hl : l.Nodup) (f : κ → G)
    (h : ∀ i ∈ l, ∀ j ∈ l, Commute (f i) (f j)) {c : κ} (hc : c ∈ l) :
    (l.map f).prod = f c * ((l.erase c).map f).prod := by
  induction l with
  | nil => simp at hc
  | cons d t ih =>
    rw [List.nodup_cons] at hl
    by_cases hdc : d = c
    · subst hdc
      simp
    · have hct : c ∈ t := (List.mem_cons.mp hc).resolve_left (Ne.symm hdc)
      rw [List.erase_cons_tail (by simpa using hdc)]
      simp only [List.map_cons, List.prod_cons]
      rw [ih hl.2 (fun i hi j hj => h i (List.mem_cons_of_mem _ hi) j
        (List.mem_cons_of_mem _ hj)) hct, ← mul_assoc, ← mul_assoc,
        (h d List.mem_cons_self c hc).eq]

/-- The product of `Pi.mulSingle c g` over a duplicate-free list containing `c` is `g`. -/
lemma list_prod_map_mulSingle [DecidableEq κ] {l : List κ} (hl : l.Nodup) {c : κ} (hc : c ∈ l)
    (g : G) : (l.map (Pi.mulSingle c g)).prod = g := by
  rw [list_prod_map_eq_mul_erase hl _ ?_ hc, Pi.mulSingle_eq_same]
  · rw [List.prod_eq_one, mul_one]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact Pi.mulSingle_eq_of_ne (M := fun _ => G) (((List.Nodup.mem_erase_iff hl).mp hj).1) g
  · intro i _ j _
    by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj, Pi.mulSingle_eq_of_ne]

end ListLemmas

/-! ### Points separate maps into reduced finitely generated algebras -/

section Separation

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Two algebra maps into a reduced finitely generated `k`-algebra `B` (`k` algebraically closed)
agreeing after composition with every `k`-point of `B` are equal. -/
theorem algHom_ext_of_points {C B : Type u} [CommRing C] [Algebra k C] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [_root_.IsReduced B] {u v : C →ₐ[k] B}
    (h : ∀ x : B →ₐ[k] k, x.comp u = x.comp v) : u = v := by
  ext c
  rw [← sub_eq_zero]
  refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun x => ?_).eq_zero
  rw [map_sub, sub_eq_zero]
  exact AlgHom.congr_fun (h x) c

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [Algebra k B]

/-- Composition with a `k`-point `y` of `B` is a homomorphism of convolution monoids. -/
noncomputable def convPostcompHom (y : B →ₐ[k] k) :
    WithConv (A →ₐ[k] B) →* WithConv (A →ₐ[k] k) where
  toFun f := WithConv.toConv (y.comp f.ofConv)
  map_one' := by
    rw [AlgHom.convOne_def, AlgHom.convOne_def]
    congr 1
    rw [← AlgHom.comp_assoc]
    congr 1
    exact Subsingleton.elim _ _
  map_mul' f g := by
    change WithConv.toConv (y.comp (f * g).ofConv) = _
    rw [AlgHom.comp_convMul_distrib]

@[simp]
lemma convPostcompHom_apply (y : B →ₐ[k] k) (f : WithConv (A →ₐ[k] B)) :
    convPostcompHom y f = WithConv.toConv (y.comp f.ofConv) := rfl

end Separation

/-! ### The product `∏_i Γ_i` as a closed subgroup of `G^κ` -/

section Product

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {κ : Type} [Fintype κ] [DecidableEq κ] (Γ : κ → Subgroup (WithConv (A →ₐ[k] k)))

/-- The subgroup `∏_i Γ_i` of `G^κ(k)`. -/
noncomputable def productPoints : Subgroup (WithConv (TupleRing k A κ →ₐ[k] k)) :=
  (Subgroup.pi Set.univ Γ).comap (tuplePointsMulEquiv (k := k) (A := A) (ι := κ)).toMonoidHom

lemma mem_productPoints_iff (y : WithConv (TupleRing k A κ →ₐ[k] k)) :
    y ∈ productPoints Γ ↔ ∀ i, tuplePointsMulEquiv y i ∈ Γ i := by
  simp [productPoints, Subgroup.mem_pi]

/-- The (radical) Hopf ideal of `G~ = ∏_i Γ_i` in the coordinate ring of `G^κ`. -/
noncomputable def productIdeal : Ideal (TupleRing k A κ) :=
  vanishingIdeal k (TupleRing k A κ) (productPoints Γ)

instance instIsHopfIdealProductIdeal : (productIdeal Γ).IsHopfIdeal k :=
  isHopfIdeal_vanishingIdeal k _ _

instance instIsReducedProductRing : _root_.IsReduced (TupleRing k A κ ⧸ productIdeal Γ) :=
  isReduced_quotient_vanishingIdeal k _ _

/-- The coordinate ring `k[G~]` of the product `G~ = ∏_i Γ_i` (a reduced Hopf algebra). -/
abbrev ProductRing : Type u := TupleRing k A κ ⧸ productIdeal Γ

instance [Algebra.FiniteType k A] : Algebra.FiniteType k (ProductRing Γ) :=
  Algebra.FiniteType.trans (S := TupleRing k A κ) inferInstance inferInstance

/-- The comorphism of the inclusion `G~ ↪ G^κ`. -/
noncomputable def productMk : TupleRing k A κ →ₐc[k] ProductRing Γ :=
  Bialgebra.Quotient.mkBialgHom (R := k) (productIdeal Γ)

/-- The comorphism `p_i^* : A → k[G~]` of the `i`-th projection `G~ → G`, a bialgebra
map. -/
noncomputable def productProj (i : κ) : A →ₐc[k] ProductRing Γ :=
  (productMk Γ).comp (tupleSingleBialgHom i)

@[simp]
lemma productProj_apply (i : κ) (a : A) :
    productProj Γ i a = Ideal.Quotient.mk (productIdeal Γ) (tupleSingle i a) := rfl

/-- The `k`-points of `G~`, as `κ`-tuples of points of `G`. -/
noncomputable def productPointsHom :
    WithConv (ProductRing Γ →ₐ[k] k) →* (κ → WithConv (A →ₐ[k] k)) :=
  (tuplePointsMulEquiv (k := k) (A := A) (ι := κ)).toMonoidHom.comp
    (kPointsPullHom (productMk Γ))

@[simp]
lemma productPointsHom_apply_ofConv (x : WithConv (ProductRing Γ →ₐ[k] k)) (i : κ) (a : A) :
    (productPointsHom Γ x i).ofConv a =
      x.ofConv (Ideal.Quotient.mk (productIdeal Γ) (tupleSingle i a)) := rfl

lemma productPointsHom_apply (x : WithConv (ProductRing Γ →ₐ[k] k)) (i : κ) :
    productPointsHom Γ x i = kPointsPullHom (productProj Γ i) x := rfl

lemma productPointsHom_injective : Function.Injective (productPointsHom Γ) :=
  (tuplePointsMulEquiv (k := k) (A := A) (ι := κ)).injective.comp
    (kPointsPullHom_mk_injective (k := k) (productIdeal Γ))

/-- If each `Γ_i` is Zariski closed, the points of `G~` lie in `∏_i Γ_i`. -/
lemma productPointsHom_mem
    (hΓ : ∀ i g, KillsIdeal k A (vanishingIdeal k A (Γ i)) g → g ∈ Γ i)
    (x : WithConv (ProductRing Γ →ₐ[k] k)) (i : κ) : productPointsHom Γ x i ∈ Γ i := by
  refine hΓ i _ fun a ha => ?_
  rw [productPointsHom_apply_ofConv, Ideal.Quotient.eq_zero_iff_mem.mpr, map_zero]
  intro y hy
  rw [← tuplePointsMulEquiv_apply]
  exact ha _ ((mem_productPoints_iff Γ y).mp hy i)

/-- Every family `(g_i) ∈ ∏_i Γ_i` is a point of `G~`. -/
lemma exists_productPointsHom_eq {f : κ → WithConv (A →ₐ[k] k)} (hf : ∀ i, f i ∈ Γ i) :
    ∃ x, productPointsHom Γ x = f := by
  have hy : (tuplePointsMulEquiv (k := k) (A := A) (ι := κ)).symm f ∈ productPoints Γ := by
    rw [mem_productPoints_iff]
    simpa using hf
  refine ⟨WithConv.toConv (vanishingIdealLift k _ (productPoints Γ) hy), funext fun i => ?_⟩
  apply WithConv.ofConv_injective
  ext a
  rw [productPointsHom_apply_ofConv]
  exact tuplePointsMulEquiv_symm_single f i a

/-! ### The multiplication map `G~ → G` -/

/-- The ordered product `∏_i g_i` of a `κ`-tuple (order of `Finset.univ.toList`). -/
noncomputable def tupleProd {G : Type*} [Monoid G] (f : κ → G) : G :=
  ((Finset.univ : Finset κ).toList.map f).prod

/-- The comorphism of the multiplication map `G~ → G`, `(g_i) ↦ ∏_i g_i`, as an algebra map
(the convolution product of the `p_i^*`). -/
noncomputable def productMulAlgHom : A →ₐ[k] ProductRing Γ :=
  (tupleProd fun i => WithConv.toConv (productProj Γ i : A →ₐ[k] ProductRing Γ)).ofConv

lemma comp_productMulAlgHom (x : WithConv (ProductRing Γ →ₐ[k] k)) :
    WithConv.toConv (x.ofConv.comp (productMulAlgHom Γ)) =
      tupleProd (productPointsHom Γ x) := by
  have h := map_list_prod (convPostcompHom (A := A) x.ofConv)
    ((Finset.univ : Finset κ).toList.map fun i =>
      WithConv.toConv (productProj Γ i : A →ₐ[k] ProductRing Γ))
  rw [List.map_map] at h
  exact h

variable [Algebra.FiniteType k A]

lemma tupleProd_mul_of_commute
    (hcomm : Pairwise fun i j => ∀ x ∈ Γ i, ∀ y ∈ Γ j, Commute x y)
    {a b : κ → WithConv (A →ₐ[k] k)} (ha : ∀ i, a i ∈ Γ i) (hb : ∀ i, b i ∈ Γ i) :
    tupleProd (a * b) = tupleProd a * tupleProd b :=
  list_prod_map_mul_of_commute (Finset.nodup_toList _) a b
    fun i _ j _ hij => hcomm hij _ (ha i) _ (hb j)

/-- The multiplication map is a homomorphism: its comorphism is a bialgebra map. -/
noncomputable def productMul
    (hcomm : Pairwise fun i j => ∀ x ∈ Γ i, ∀ y ∈ Γ j, Commute x y)
    (hΓ : ∀ i g, KillsIdeal k A (vanishingIdeal k A (Γ i)) g → g ∈ Γ i) :
    A →ₐc[k] ProductRing Γ :=
  BialgHom.ofAlgHom (productMulAlgHom Γ)
    (by
      have h1 := comp_productMulAlgHom Γ 1
      rw [map_one] at h1
      have h2 : tupleProd (1 : κ → WithConv (A →ₐ[k] k)) = 1 := by
        simp [tupleProd, Pi.one_def]
      rw [h2, AlgHom.convOne_def, AlgHom.convOne_def] at h1
      have h3 := congrArg WithConv.ofConv h1
      simp only at h3
      have e : Algebra.ofId k k = AlgHom.id k k := Subsingleton.elim _ _
      rw [e, AlgHom.id_comp, AlgHom.id_comp] at h3
      exact h3)
    (by
      have : Algebra.FiniteType k (ProductRing Γ ⊗[k] ProductRing Γ) :=
        algebraFiniteType_tensorProduct
      have : _root_.IsReduced (ProductRing Γ ⊗[k] ProductRing Γ) :=
        isReduced_tensorProduct_of_isAlgClosed (k := k)
      refine algHom_ext_of_points (k := k) (B := ProductRing Γ ⊗[k] ProductRing Γ) fun x => ?_
      set xL : ProductRing Γ →ₐ[k] k := x.comp Algebra.TensorProduct.includeLeft
      set xR : ProductRing Γ →ₐ[k] k := x.comp Algebra.TensorProduct.includeRight
      have hx : x = (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map xL xR) := by
        apply AlgHom.toLinearMap_injective
        refine TensorProduct.ext' fun a b => ?_
        simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, xL, xR, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
      have hL : WithConv.toConv (x.comp ((Algebra.TensorProduct.map (productMulAlgHom Γ)
          (productMulAlgHom Γ)).comp (Bialgebra.comulAlgHom k A))) =
          WithConv.toConv (xL.comp (productMulAlgHom Γ)) *
            WithConv.toConv (xR.comp (productMulAlgHom Γ)) := by
        rw [AlgHom.convMul_def, hx, AlgHom.comp_assoc,
          ← AlgHom.comp_assoc (Algebra.TensorProduct.map xL xR), ← Algebra.TensorProduct.map_comp]
      have hR : WithConv.toConv (x.comp ((Bialgebra.comulAlgHom k (ProductRing Γ)).comp
          (productMulAlgHom Γ))) =
          WithConv.toConv (((WithConv.toConv xL * WithConv.toConv xR :
            WithConv (ProductRing Γ →ₐ[k] k)).ofConv).comp (productMulAlgHom Γ)) := by
        rw [AlgHom.convMul_def, hx]
        rfl
      apply WithConv.toConv_injective
      rw [hL, hR, comp_productMulAlgHom, comp_productMulAlgHom, comp_productMulAlgHom,
        map_mul]
      exact (tupleProd_mul_of_commute Γ hcomm (productPointsHom_mem Γ hΓ _)
        (productPointsHom_mem Γ hΓ _)).symm)

variable (hcomm : Pairwise fun i j => ∀ x ∈ Γ i, ∀ y ∈ Γ j, Commute x y)
  (hΓ : ∀ i g, KillsIdeal k A (vanishingIdeal k A (Γ i)) g → g ∈ Γ i)

@[simp]
lemma productMul_toAlgHom :
    (productMul Γ hcomm hΓ : A →ₐ[k] ProductRing Γ) = productMulAlgHom Γ := rfl

/-- On `k`-points the multiplication map is `(g_i)_i ↦ ∏_i g_i`. -/
theorem kPointsPullHom_productMul (x : WithConv (ProductRing Γ →ₐ[k] k)) :
    kPointsPullHom (productMul Γ hcomm hΓ) x = tupleProd (productPointsHom Γ x) :=
  comp_productMulAlgHom Γ x

/-- The multiplication map `G~ → G` is a homomorphism of group schemes. -/
theorem isMonHom_productMul : CategoryTheory.IsMonHom (ofBialgHom (productMul Γ hcomm hΓ)) := inferInstance

end Product

end GroupScheme

end AlgebraicGeometry
