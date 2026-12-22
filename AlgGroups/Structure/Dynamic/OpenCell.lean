import AlgGroups.Foundations.EpiGeneric
import AlgGroups.Structure.Dynamic.DynamicCell
import AlgGroups.Structure.Roots
import AlgGroups.Structure.UnipotentRadicalParabolic

/-!
# The open cell `U_{-λ} × P_λ ⟶ G`

Let `G = Spec A` be a reduced algebraic group, not necessarily connected, over an algebraically closed
field `k` and let `λ` be a cocharacter of `G`. We prove that multiplication
`U_{-λ} × P_λ ⟶ G` is an open immersion. Here `P_λ` and `U_λ` are the dynamic parabolic and
unipotent subgroup schemes; "parabolic subgroup" always means a subgroup `P_λ`.

The proof avoids tangent spaces. Suppose first that `G` is connected, so that `A` is a domain.
* `U_{-λ}(T) ∩ P_λ(T) = 1` for every `k`-algebra `T`, so multiplication is a monomorphism, i.e. its
  comorphism `φ : A → B = k[U_{-λ}] ⊗ k[P_λ]` is an epimorphism of rings. The same holds for
  `A → C = k[U_{-λ}] ⊗ (k[L_λ] ⊗ k[U_λ])`.
* `C` is a domain with `dim C = dim A`, so `A → C` is injective; it factors through `φ`, so `φ` is
  injective.
* An injective epimorphism of finite type of domains is an isomorphism after inverting some
  `f ≠ 0`. Translating by the `k`-points of `U_{-λ} × P_λ`, we see that `φ` is flat everywhere.
* A flat monomorphism locally of finite presentation is an open immersion.

In general it is still enough to show that `φ` is flat, and by translation it is enough to do this on
one open neighbourhood of `(1, 1)`. The inverse image of the clopen subgroup `G°` is such a
neighbourhood: since `U_{-λ} ≤ G°`, it is the open cell of `G°`.

## Main results
* `eq_one_of_mem_uniSubgroup_neg_inf_parSubgroup`: `U_{-λ}(T) ∩ P_λ(T) = 1`.
* `Cocharacter.neg_neg_eq`: `-(-λ) = λ`; `leviSubgroup_neg`: `L_{-λ}(T) = L_λ(T)`.
* `isOpenImmersion_cellMul`: the open cell; `eq_zero_of_forall_cell`: it is dense;
  `exists_ne_zero_of_notMem_dynamicUnipotentIdeal_neg`: openness in terms of points.
* `cellTranslate`, `isOpenImmersion_cellTranslate`, `exists_mem_range_cellTranslate`: for
  `g ∈ G(k)` the map `(u, p) ↦ g u p` is an open immersion, and the images of these maps cover `G`.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section Cell

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-! ### Points -/

/-- `U_{-λ}(T) ∩ P_λ(T) = 1` for every `T`. -/
theorem eq_one_of_mem_uniSubgroup_neg_inf_parSubgroup {T : Type u} [CommRing T] [Algebra k T]
    {g : WithConv (A →ₐ[k] T)} (hu : g ∈ uniSubgroup k T c.neg) (hp : g ∈ parSubgroup k T c) :
    g = 1 := by
  obtain ⟨hu_neg, hu_zero⟩ := (mem_uniSubgroup_iff k T c.neg g).mp hu
  have hp_neg := (mem_parSubgroup_iff k T c g).mp hp
  apply WithConv.ext; apply AlgHom.ext; intro a
  change g.ofConv a = algebraMap k T (Coalgebra.counit (R := k) a)
  conv_lhs => rw [← dynCoeff_sum c a]
  rw [map_sum]
  let supp := ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff.support
  have hzero_ne : ∀ n : ℤ, n ≠ 0 → g.ofConv (dynCoeff k c n a) = 0 := fun n hn => by
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact hp_neg a n hlt
    · have := hu_neg a (-n) (by omega)
      rwa [dynCoeff_neg, neg_neg] at this
  have hzero_0 : g.ofConv (dynCoeff k c 0 a) =
      algebraMap k T (Coalgebra.counit (R := k) a) := by
    have := hu_zero a
    rw [dynCoeff_neg, neg_zero] at this
    exact this
  by_cases h0 : (0 : ℤ) ∈ supp
  · rw [Finset.sum_eq_single 0 (fun n _ hn => hzero_ne n hn) (fun h => absurd h0 h)]
    exact hzero_0
  · have hsum0 : ∑ n ∈ supp, g.ofConv (dynCoeff k c n a) = 0 :=
      Finset.sum_eq_zero fun n hn => hzero_ne n (fun h => h0 (h ▸ hn))
    have hc0 : dynCoeff k c 0 a = 0 := Finsupp.notMem_support_iff.mp h0
    rw [hc0, map_zero] at hzero_0
    rw [hsum0, hzero_0]

/-- `L_{-λ}(T) = L_λ(T)` for every `T`. -/
theorem leviSubgroup_neg (T : Type u) [CommRing T] [Algebra k T] :
    leviSubgroup k T c.neg = leviSubgroup k T c := by
  ext g
  rw [mem_leviSubgroup_iff, mem_leviSubgroup_iff]
  constructor
  · intro h a n hn
    have := h a (-n) (neg_ne_zero.mpr hn)
    rwa [dynCoeff_neg, neg_neg] at this
  · intro h a n hn
    rw [dynCoeff_neg]
    exact h a (-n) (neg_ne_zero.mpr hn)

/-- `-(-λ) = λ`. -/
theorem Cocharacter.neg_neg_eq : c.neg.neg = c := by
  apply Cocharacter.ext
  change Gm.powHom k (-1) ≫ Gm.powHom k (-1) ≫ c.hom = c.hom
  have h : (GmHopf.powAlgHom k (-1)).comp (GmHopf.powAlgHom k (-1)) = AlgHom.id k (GmHopf k) := by
    apply GmHopf.algHom_ext k
    change GmHopf.powAlgHom k (-1) (GmHopf.powAlgHom k (-1) (LaurentPolynomial.T 1)) =
      LaurentPolynomial.T 1
    have h1 := GmHopf.powAlgHom_T_one k (-1)
    have h2 : GmHopf.powAlgHom k (-1) (LaurentPolynomial.T (-1)) *
        GmHopf.powAlgHom k (-1) (LaurentPolynomial.T 1) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
    have h3 : (LaurentPolynomial.T (-1) : GmHopf k) * LaurentPolynomial.T 1 = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    rw [h1] at h2 ⊢
    exact left_inv_eq_right_inv h2 h3
  have h2 : Gm.powHom k (-1) ≫ Gm.powHom k (-1) = 𝟙 (Gm k) := by
    ext1
    change Spec.map (CommRingCat.ofHom (GmHopf.powAlgHom k (-1)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (GmHopf.powAlgHom k (-1)).toRingHom) = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (congrArg (fun f : GmHopf k →ₐ[k] GmHopf k =>
      Spec.map (CommRingCat.ofHom f.toRingHom)) h).trans (Spec.map_id _)
  rw [← Category.assoc, h2, Category.id_comp]

private lemma par_of_levi {T : Type u} [CommRing T] [Algebra k T] {g : WithConv (A →ₐ[k] T)}
    (h : g ∈ leviSubgroup k T c) : g ∈ parSubgroup k T c :=
  (mem_parSubgroup_iff k T c g).mpr fun a n hn => (mem_leviSubgroup_iff k T c g).mp h a n hn.ne

private lemma par_of_uni {T : Type u} [CommRing T] [Algebra k T] {g : WithConv (A →ₐ[k] T)}
    (h : g ∈ uniSubgroup k T c) : g ∈ parSubgroup k T c :=
  (mem_parSubgroup_iff k T c g).mpr ((mem_uniSubgroup_iff k T c g).mp h).1

/-- `L_λ(T) ∩ U_λ(T) = 1`. -/
private lemma eq_one_of_levi_uni {T : Type u} [CommRing T] [Algebra k T]
    {g : WithConv (A →ₐ[k] T)} (hl : g ∈ leviSubgroup k T c) (hu : g ∈ uniSubgroup k T c) :
    g = 1 := by
  obtain ⟨-, h0⟩ := (mem_uniSubgroup_iff k T c g).mp hu
  have hl' := (mem_leviSubgroup_iff k T c g).mp hl
  refine eq_one_of_mem_uniSubgroup_neg_inf_parSubgroup c
    ((mem_uniSubgroup_iff k T c.neg g).mpr ⟨fun a n hn => ?_, fun a => ?_⟩) (par_of_levi c hl)
  · rw [dynCoeff_neg]; exact hl' a (-n) (by omega)
  · rw [dynCoeff_neg, neg_zero]; exact h0 a

private lemma unique_of_inf {Γ : Type*} [Group Γ] {H K : Subgroup Γ}
    (h1 : ∀ x ∈ H, x ∈ K → x = 1) {u u' p p' : Γ} (hu : u ∈ H) (hu' : u' ∈ H) (hp : p ∈ K)
    (hp' : p' ∈ K) (h : u * p = u' * p') : u = u' ∧ p = p' := by
  have e : u'⁻¹ * u = p' * p⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  have h2 := h1 (u'⁻¹ * u) (H.mul_mem (H.inv_mem hu') hu) (e ▸ K.mul_mem hp' (K.inv_mem hp))
  have h3 : u = u' := (inv_mul_eq_one.mp h2).symm
  exact ⟨h3, mul_left_cancel (h3 ▸ h)⟩

/-! ### The product of two closed subschemes on the level of rings -/

section Prod

variable {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']

private lemma kills_convPost {I : Ideal A} {g : WithConv (A →ₐ[k] T)} (h : KillsIdeal k A I g)
    (φ : T →ₐ[k] T') : KillsIdeal k A I (convPost k A φ g) := fun x hx => by
  rw [convPost_ofConv_apply, h x hx, map_zero]

/-- The `B`-point of `Spec (A ⧸ I)` attached to `A ⧸ I → B`. -/
private noncomputable def qpt (I : Ideal A) (φ : (A ⧸ I) →ₐ[k] T) : WithConv (A →ₐ[k] T) :=
  toConv (φ.comp (Ideal.Quotient.mkₐ k I))

private lemma kills_qpt (I : Ideal A) (φ : (A ⧸ I) →ₐ[k] T) : KillsIdeal k A I (qpt I φ) :=
  fun x hx => by
    change φ (Ideal.Quotient.mkₐ k I x) = 0
    rw [show Ideal.Quotient.mkₐ k I x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

private lemma convPost_qpt (I : Ideal A) (φ : (A ⧸ I) →ₐ[k] T) (ψ : T →ₐ[k] T') :
    convPost k A ψ (qpt I φ) = qpt I (ψ.comp φ) := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rw [convPost_ofConv_apply]; rfl

private lemma qpt_injective (I : Ideal A) {φ ψ : (A ⧸ I) →ₐ[k] T} (h : qpt I φ = qpt I ψ) :
    φ = ψ := by
  apply Ideal.Quotient.algHom_ext
  exact congrArg WithConv.ofConv h

private lemma exists_qpt {I : Ideal A} {g : WithConv (A →ₐ[k] T)} (h : KillsIdeal k A I g) :
    ∃ φ : (A ⧸ I) →ₐ[k] T, qpt I φ = g :=
  ⟨Ideal.Quotient.liftₐ I g.ofConv h, by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl⟩

/-- Points of `Spec (A ⧸ I) × Spec (A ⧸ J)`. -/
private lemma exists_pair {I J : Ideal A} {u p : WithConv (A →ₐ[k] T)}
    (hu : KillsIdeal k A I u) (hp : KillsIdeal k A J p) :
    ∃ ψ : (A ⧸ I) ⊗[k] (A ⧸ J) →ₐ[k] T,
      convPost k A ψ (qpt I Algebra.TensorProduct.includeLeft) = u ∧
      convPost k A ψ (qpt J Algebra.TensorProduct.includeRight) = p := by
  obtain ⟨a, rfl⟩ := exists_qpt hu
  obtain ⟨b, rfl⟩ := exists_qpt hp
  refine ⟨Algebra.TensorProduct.lift a b fun _ _ => Commute.all _ _, ?_, ?_⟩
  · rw [convPost_qpt, Algebra.TensorProduct.lift_comp_includeLeft]
  · rw [convPost_qpt, Algebra.TensorProduct.lift_comp_includeRight']

private lemma pair_ext {I J : Ideal A} {φ ψ : (A ⧸ I) ⊗[k] (A ⧸ J) →ₐ[k] T}
    (h1 : convPost k A φ (qpt I Algebra.TensorProduct.includeLeft) =
      convPost k A ψ (qpt I Algebra.TensorProduct.includeLeft))
    (h2 : convPost k A φ (qpt J Algebra.TensorProduct.includeRight) =
      convPost k A ψ (qpt J Algebra.TensorProduct.includeRight)) : φ = ψ := by
  rw [convPost_qpt, convPost_qpt] at h1 h2
  exact Algebra.TensorProduct.ext (qpt_injective I h1) (qpt_injective J h2)

end Prod

/-! ### The comorphism of the multiplication map -/

section Comorphism

/-- `k[U_{-λ}] ⊗ k[P_λ]`. -/
private abbrev CellRing : Type u :=
  (A ⧸ dynamicUnipotentIdeal k A c.neg) ⊗[k] (A ⧸ dynamicParabolicIdeal k A c)

/-- The universal point of `U_{-λ}`. -/
private noncomputable def univU : WithConv (A →ₐ[k] CellRing c) :=
  qpt (dynamicUnipotentIdeal k A c.neg) Algebra.TensorProduct.includeLeft

/-- The universal point of `P_λ`. -/
private noncomputable def univP : WithConv (A →ₐ[k] CellRing c) :=
  qpt (dynamicParabolicIdeal k A c) Algebra.TensorProduct.includeRight

/-- The comorphism of `(u, p) ↦ up`. -/
private noncomputable def cellHom : A →ₐ[k] CellRing c := (univU c * univP c).ofConv

variable {T : Type u} [CommRing T] [Algebra k T]

private lemma comp_cellHom (ψ : CellRing c →ₐ[k] T) :
    toConv (ψ.comp (cellHom c)) = convPost k A ψ (univU c) * convPost k A ψ (univP c) := by
  rw [← map_mul]
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rw [convPost_ofConv_apply]; rfl

private lemma convPost_univU_mem (ψ : CellRing c →ₐ[k] T) :
    convPost k A ψ (univU c) ∈ uniSubgroup k T c.neg :=
  (killsIdeal_unipotent_iff T _).mp (kills_convPost (kills_qpt _ _) ψ)

private lemma convPost_univP_mem (ψ : CellRing c →ₐ[k] T) :
    convPost k A ψ (univP c) ∈ parSubgroup k T c :=
  (killsIdeal_parabolic_iff T _).mp (kills_convPost (kills_qpt _ _) ψ)

private lemma exists_cellPt {u p : WithConv (A →ₐ[k] T)} (hu : u ∈ uniSubgroup k T c.neg)
    (hp : p ∈ parSubgroup k T c) : ∃ ψ : CellRing c →ₐ[k] T,
      convPost k A ψ (univU c) = u ∧ convPost k A ψ (univP c) = p :=
  exists_pair ((killsIdeal_unipotent_iff T u).mpr hu) ((killsIdeal_parabolic_iff T p).mpr hp)

/-- A `k`-algebra homomorphism `f : A → C` which is an epimorphism of `k`-algebras is an
epimorphism of rings. -/
private lemma epi_of_algHom {C : Type u} [CommRing C] [Algebra k C] (f : A →ₐ[k] C)
    (h : ∀ (Z : Type u) [CommRing Z] [Algebra k Z] (φ ψ : C →ₐ[k] Z),
      φ.comp f = ψ.comp f → φ = ψ) : Epi (CommRingCat.ofHom f.toRingHom) := by
  refine ⟨fun {Z} g g' hg => ?_⟩
  have hg' : ∀ a, g.hom (f a) = g'.hom (f a) := fun a => congr($hg a)
  let _ : Algebra k Z := (g.hom.comp (algebraMap k C)).toAlgebra
  let φ : C →ₐ[k] Z := { g.hom with commutes' := fun r => rfl }
  have hψ : ∀ r : k, g'.hom (algebraMap k C r) = g.hom (algebraMap k C r) := fun r => by
    rw [← f.commutes, hg']
  let ψ : C →ₐ[k] Z := { g'.hom with commutes' := hψ }
  have := h Z φ ψ (AlgHom.ext hg')
  ext x
  exact congr($this x)

private lemma epi_cellHom : Epi (CommRingCat.ofHom (cellHom c).toRingHom) := by
  refine epi_of_algHom _ fun Z _ _ φ ψ h => ?_
  have h' := congrArg toConv h
  rw [comp_cellHom, comp_cellHom] at h'
  obtain ⟨h1, h2⟩ := unique_of_inf
    (fun x hx hx' => eq_one_of_mem_uniSubgroup_neg_inf_parSubgroup c hx hx')
    (convPost_univU_mem c φ) (convPost_univU_mem c ψ) (convPost_univP_mem c φ)
    (convPost_univP_mem c ψ) h'
  exact pair_ext h1 h2

private lemma mul_assoc_middle {Γ : Type*} [Group Γ] (a b c d : Γ) :
    a * b * (c * d) = a * (b * c) * d := by simp only [mul_assoc]

/-! ### Injectivity, by dimensions -/

/-- If `C` is a finitely generated domain of dimension `dim G` through which `u ∈ U_{-λ}(C)`,
`l ∈ L_λ(C)` and `v ∈ U_λ(C)` are jointly universal, then `(u, p) ↦ up` is dominant. -/
private lemma cellHom_injective_aux [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    {C : Type u} [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C]
    (hdim : algDim C = algDim A) (u l v : WithConv (A →ₐ[k] C))
    (hu : KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u)
    (hl : KillsIdeal k A (dynamicLeviIdeal k A c) l)
    (hv : KillsIdeal k A (dynamicUnipotentIdeal k A c) v)
    (hext : ∀ (Z : Type u) [CommRing Z] [Algebra k Z] (φ ψ : C →ₐ[k] Z),
      convPost k A φ u = convPost k A ψ u → convPost k A φ l = convPost k A ψ l →
      convPost k A φ v = convPost k A ψ v → φ = ψ) :
    Function.Injective (cellHom c) := by
  have hu' : ∀ (Z : Type u) [CommRing Z] [Algebra k Z] (φ : C →ₐ[k] Z),
      convPost k A φ u ∈ uniSubgroup k Z c.neg :=
    fun Z _ _ φ => (killsIdeal_unipotent_iff Z _).mp (kills_convPost hu φ)
  have hl' : ∀ (Z : Type u) [CommRing Z] [Algebra k Z] (φ : C →ₐ[k] Z),
      convPost k A φ l ∈ leviSubgroup k Z c :=
    fun Z _ _ φ => (killsIdeal_levi_iff Z _).mp (kills_convPost hl φ)
  have hv' : ∀ (Z : Type u) [CommRing Z] [Algebra k Z] (φ : C →ₐ[k] Z),
      convPost k A φ v ∈ uniSubgroup k Z c :=
    fun Z _ _ φ => (killsIdeal_unipotent_iff Z _).mp (kills_convPost hv φ)
  let f : A →ₐ[k] C := (u * (l * v)).ofConv
  have hf : ∀ (Z : Type u) [CommRing Z] [Algebra k Z] (φ : C →ₐ[k] Z),
      toConv (φ.comp f) =
        convPost k A φ u * (convPost k A φ l * convPost k A φ v) := fun Z _ _ φ => by
    rw [← map_mul, ← map_mul]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]; rfl
  have hepi : Epi (CommRingCat.ofHom f.toRingHom) := by
    refine epi_of_algHom _ fun Z _ _ φ ψ h => ?_
    have h' := congrArg toConv h
    rw [hf, hf] at h'
    obtain ⟨h1, h2⟩ := unique_of_inf
      (fun x hx hx' => eq_one_of_mem_uniSubgroup_neg_inf_parSubgroup c hx hx')
      (hu' Z φ) (hu' Z ψ) (mul_mem (par_of_levi c (hl' Z φ)) (par_of_uni c (hv' Z φ)))
      (mul_mem (par_of_levi c (hl' Z ψ)) (par_of_uni c (hv' Z ψ))) h'
    obtain ⟨h3, h4⟩ := unique_of_inf (fun x hx hx' => eq_one_of_levi_uni c hx hx')
      (hl' Z φ) (hl' Z ψ) (hv' Z φ) (hv' Z ψ) h2
    exact hext Z φ ψ h1 h3 h4
  have hinj := injective_of_epi_of_algDim_eq f hdim
  -- `A → C` factors through `A → B`
  obtain ⟨ψ, h1, h2⟩ := exists_cellPt c ((killsIdeal_unipotent_iff C u).mp hu)
    (mul_mem (par_of_levi c ((killsIdeal_levi_iff C l).mp hl))
      (par_of_uni c ((killsIdeal_unipotent_iff C v).mp hv)))
  have h3 : ψ.comp (cellHom c) = f := by
    have := comp_cellHom c ψ
    rw [h1, h2] at this
    exact congrArg WithConv.ofConv this
  intro a b hab
  refine hinj ?_
  rw [← h3]
  exact congrArg ψ hab

private lemma cellHom_injective_aux' [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    {C : Type u} [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C]
    (hdim : algDim C = algDim A) (i₁ : (A ⧸ dynamicUnipotentIdeal k A c.neg) →ₐ[k] C)
    (i₂ : (A ⧸ dynamicLeviIdeal k A c) →ₐ[k] C) (i₃ : (A ⧸ dynamicUnipotentIdeal k A c) →ₐ[k] C)
    (hext : ∀ (Z : Type u) [CommRing Z] [Algebra k Z] (φ ψ : C →ₐ[k] Z),
      φ.comp i₁ = ψ.comp i₁ → φ.comp i₂ = ψ.comp i₂ → φ.comp i₃ = ψ.comp i₃ → φ = ψ) :
    Function.Injective (cellHom c) := by
  refine cellHom_injective_aux c hdim (qpt _ i₁) (qpt _ i₂) (qpt _ i₃) (kills_qpt _ _)
    (kills_qpt _ _) (kills_qpt _ _) fun Z _ _ φ ψ h1 h2 h3 => ?_
  rw [convPost_qpt, convPost_qpt] at h1 h2 h3
  exact hext Z φ ψ (qpt_injective _ h1) (qpt_injective _ h2) (qpt_injective _ h3)

private lemma cellHom_injective [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] :
    Function.Injective (cellHom c) := by
  let IU := dynamicUnipotentIdeal k A c.neg
  let IL := dynamicLeviIdeal k A c
  let IV := dynamicUnipotentIdeal k A c
  have ftq : ∀ I : Ideal A, Algebra.FiniteType k (A ⧸ I) := fun I =>
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have := ftq IU
  have := ftq IL
  have := ftq IV
  have : IsDomain (A ⧸ IU) := isDomain_dynamicUnipotent c.neg
  have : IsDomain (A ⧸ IL) := isDomain_dynamicLevi c
  have : IsDomain (A ⧸ IV) := isDomain_dynamicUnipotent c
  have : Algebra.FiniteType k ((A ⧸ IL) ⊗[k] (A ⧸ IV)) := algebraFiniteType_tensorProduct
  have : IsDomain ((A ⧸ IL) ⊗[k] (A ⧸ IV)) := isDomain_tensorProduct_of_isAlgClosed
  have : Algebra.FiniteType k ((A ⧸ IU) ⊗[k] ((A ⧸ IL) ⊗[k] (A ⧸ IV))) :=
    algebraFiniteType_tensorProduct
  have : IsDomain ((A ⧸ IU) ⊗[k] ((A ⧸ IL) ⊗[k] (A ⧸ IV))) :=
    isDomain_tensorProduct_of_isAlgClosed
  have hdim : algDim ((A ⧸ IU) ⊗[k] ((A ⧸ IL) ⊗[k] (A ⧸ IV))) = algDim A := by
    rw [← algDim_dynamicUnipotent_neg_add_levi_add_pos c, add_assoc,
      algDim_tensorProduct (k := k), algDim_tensorProduct (k := k)]
  let i : (A ⧸ IL) ⊗[k] (A ⧸ IV) →ₐ[k] (A ⧸ IU) ⊗[k] ((A ⧸ IL) ⊗[k] (A ⧸ IV)) :=
    Algebra.TensorProduct.includeRight
  exact cellHom_injective_aux' c hdim Algebra.TensorProduct.includeLeft
    (i.comp Algebra.TensorProduct.includeLeft) (i.comp Algebra.TensorProduct.includeRight)
    fun Z _ _ φ ψ h1 h2 h3 =>
      Algebra.TensorProduct.ext h1 (Algebra.TensorProduct.ext h2 h3)

/-! ### Flatness, by translation -/

/-- `f` is a denominator for `φ : A → B` if every element of `B` is a fraction with a denominator
a power of `f`. If moreover `φ` is injective then `A_f = B_f`. -/
private def IsDenom {B : Type u} [CommRing B] (φ : A →+* B) (f : A) : Prop :=
  ∀ b : B, ∃ (a : A) (n : ℕ), φ (f ^ n) * b = φ a

omit [HopfAlgebra k A] in
private lemma flat_of_isDenom {B : Type u} [CommRing B] {φ : A →+* B}
    (hφ : Function.Injective φ) {f : A} (h : IsDenom φ f) :
    ((algebraMap B (Localization.Away (φ f))).comp φ).Flat := by
  let L := Localization.Away (φ f)
  let _ : Algebra A L := ((algebraMap B L).comp φ).toAlgebra
  have hmap : ∀ a, algebraMap A L a = algebraMap B L (φ a) := fun _ => rfl
  have hu : ∀ n : ℕ, IsUnit (algebraMap B L (φ f ^ n)) := fun n => by
    rw [map_pow]; exact IsLocalization.Away.algebraMap_pow_isUnit (φ f) n
  have : IsLocalization.Away f L := by
    constructor; constructor
    · rintro ⟨_, n, rfl⟩
      change IsUnit (algebraMap B L (φ (f ^ n)))
      rw [map_pow]; exact hu n
    · intro z
      obtain ⟨b, ⟨_, m, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (φ f)) z
      obtain ⟨a, n, hab⟩ := h b
      refine ⟨⟨a, ⟨f ^ (n + m), n + m, rfl⟩⟩, ?_⟩
      have h1 : IsLocalization.mk' L b (⟨φ f ^ m, m, rfl⟩ : Submonoid.powers (φ f)) *
          algebraMap B L (φ f ^ m) = algebraMap B L b := IsLocalization.mk'_spec L b _
      change IsLocalization.mk' L b (⟨φ f ^ m, m, rfl⟩ : Submonoid.powers (φ f)) *
        algebraMap B L (φ (f ^ (n + m))) = algebraMap B L (φ a)
      rw [← hab, map_mul, ← h1, add_comm n m, pow_add, map_mul, map_mul, map_pow φ f m]
      ring
    · intro x y hxy
      change algebraMap B L (φ x) = algebraMap B L (φ y) at hxy
      obtain ⟨⟨_, n, rfl⟩, h1⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (φ f)) L).mp hxy
      refine ⟨⟨f ^ n, n, rfl⟩, hφ ?_⟩
      rw [map_mul, map_mul, map_pow]
      exact h1
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L (Submonoid.powers f))

/-- Generic isomorphism (`genIso`) for homomorphisms of `k`-algebras. -/
private lemma exists_isDenom [IsDomain A] {B : Type u} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (φ : A →ₐ[k] B) (hφ : Function.Injective φ)
    [Epi (CommRingCat.ofHom φ.toRingHom)] : ∃ f : A, f ≠ 0 ∧ IsDenom φ.toRingHom f := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : Epi (CommRingCat.ofHom (algebraMap A B)) :=
    inferInstanceAs (Epi (CommRingCat.ofHom φ.toRingHom))
  exact genIso (A := A) (B := B) hφ

private lemma IsDenom.map {B : Type u} [CommRing B] {φ : A →+* B} {f : A} (h : IsDenom φ f)
    (σ : A →+* A) (τ : B →+* B) (hτ : Function.Surjective τ) (e : ∀ a, τ (φ a) = φ (σ a)) :
    IsDenom φ (σ f) := fun b => by
  obtain ⟨b, rfl⟩ := hτ b
  obtain ⟨a, n, hab⟩ := h b
  refine ⟨σ a, n, ?_⟩
  rw [← map_pow, ← e, ← e, ← map_mul, hab]

private lemma convPost_convPost {T T' T'' : Type u} [CommRing T] [Algebra k T] [CommRing T']
    [Algebra k T'] [CommRing T''] [Algebra k T''] (φ : T →ₐ[k] T') (ψ : T' →ₐ[k] T'')
    (x : WithConv (A →ₐ[k] T)) :
    convPost k A ψ (convPost k A φ x) = convPost k A (ψ.comp φ) x := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  simp only [convPost_ofConv_apply]; rfl

/-- The constant `T`-point attached to a `k`-point. -/
private noncomputable def cst (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] k)) :
    WithConv (A →ₐ[k] T) := convPost k A (Algebra.ofId k T) g

private lemma convPost_cst {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') (g : WithConv (A →ₐ[k] k)) : convPost k A φ (cst T g) = cst T' g := by
  rw [cst, convPost_convPost, cst]
  exact congrArg (fun r : k →ₐ[k] T' => convPost k A r g) (Subsingleton.elim _ _)

/-- The translation `(u', p') ↦ (u u', p' p)` of `U_{-λ} × P_λ` by a `k`-point `(u, p)`. -/
private lemma exists_translation {u p : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c.neg)
    (hp : p ∈ parSubgroup k k c) : ∃ τ : CellRing c →ₐ[k] CellRing c,
      convPost k A τ (univU c) = cst _ u * univU c ∧
      convPost k A τ (univP c) = univP c * cst _ p := by
  refine exists_cellPt c (mul_mem ?_ ?_) (mul_mem ?_ ?_)
  · exact (killsIdeal_unipotent_iff _ _).mp
      (kills_convPost ((killsIdeal_unipotent_iff k u).mpr hu) _)
  · rw [← convPost_id (univU c)]; exact convPost_univU_mem c _
  · rw [← convPost_id (univP c)]; exact convPost_univP_mem c _
  · exact (killsIdeal_parabolic_iff _ _).mp
      (kills_convPost ((killsIdeal_parabolic_iff k p).mpr hp) _)

private lemma translation_comp {u p : WithConv (A →ₐ[k] k)} {τ τ' : CellRing c →ₐ[k] CellRing c}
    (h1 : convPost k A τ (univU c) = cst _ u * univU c)
    (h2 : convPost k A τ (univP c) = univP c * cst _ p)
    (h1' : convPost k A τ' (univU c) = cst _ u⁻¹ * univU c)
    (h2' : convPost k A τ' (univP c) = univP c * cst _ p⁻¹) : τ.comp τ' = AlgHom.id k _ := by
  have hinv : ∀ g : WithConv (A →ₐ[k] k), cst (CellRing c) g⁻¹ = (cst _ g)⁻¹ :=
    fun g => map_inv (convPost k A (Algebra.ofId k (CellRing c))) g
  refine pair_ext ?_ ?_
  · change convPost k A (τ.comp τ') (univU c) = convPost k A (AlgHom.id k _) (univU c)
    rw [← convPost_convPost, h1', map_mul, convPost_cst, h1, convPost_id, hinv]
    exact inv_mul_cancel_left (G := WithConv (A →ₐ[k] CellRing c)) _ _
  · change convPost k A (τ.comp τ') (univP c) = convPost k A (AlgHom.id k _) (univP c)
    rw [← convPost_convPost, h2', map_mul, convPost_cst, h2, convPost_id, hinv]
    exact mul_inv_cancel_right (G := WithConv (A →ₐ[k] CellRing c)) _ _

private lemma cellHom_flat [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] :
    (cellHom c).toRingHom.Flat := by
  have ftq : ∀ I : Ideal A, Algebra.FiniteType k (A ⧸ I) := fun I =>
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have := ftq (dynamicUnipotentIdeal k A c.neg)
  have := ftq (dynamicParabolicIdeal k A c)
  have : IsDomain (A ⧸ dynamicUnipotentIdeal k A c.neg) := isDomain_dynamicUnipotent c.neg
  have : IsDomain (A ⧸ dynamicParabolicIdeal k A c) := isDomain_dynamicParabolic c
  have : Algebra.FiniteType k (CellRing c) := algebraFiniteType_tensorProduct
  have : IsDomain (CellRing c) := isDomain_tensorProduct_of_isAlgClosed
  have hinj := cellHom_injective c
  let φ : A →+* CellRing c := (cellHom c).toRingHom
  -- a denominator
  obtain ⟨f, hf0, hf⟩ : ∃ f : A, f ≠ 0 ∧ IsDenom φ f := by
    have := epi_cellHom c
    exact exists_isDenom (cellHom c) hinj
  -- the images of the denominators generate the unit ideal
  let s : Set (CellRing c) := φ '' {f | IsDenom φ f}
  refine RingHom.Flat.ofLocalizationSpanTarget φ s ?_ ?_
  · by_contra hs
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hs
    obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) m
    obtain ⟨χ₀, hχ₀⟩ := exists_algHom_ne_zero_of_isReduced (k := k)
      (a := cellHom c f) ((map_ne_zero_iff _ hinj).mpr hf0)
    -- translate `χ` to `χ₀`
    let u := convPost k A χ₀ (univU c) * (convPost k A χ (univU c))⁻¹
    let p := (convPost k A χ (univP c))⁻¹ * convPost k A χ₀ (univP c)
    have hu : u ∈ uniSubgroup k k c.neg :=
      mul_mem (convPost_univU_mem c _) (inv_mem (convPost_univU_mem c _))
    have hp : p ∈ parSubgroup k k c :=
      mul_mem (inv_mem (convPost_univP_mem c _)) (convPost_univP_mem c _)
    obtain ⟨τ, h1, h2⟩ := exists_translation c hu hp
    obtain ⟨τ', h1', h2'⟩ := exists_translation c (inv_mem hu) (inv_mem hp)
    have hτ : Function.Surjective τ := fun b =>
      ⟨τ' b, congr($(translation_comp c h1 h2 h1' h2') b)⟩
    have hcst : ∀ g : WithConv (A →ₐ[k] k), cst k g = g := fun g => by
      rw [cst, show Algebra.ofId k k = AlgHom.id k k from Subsingleton.elim _ _, convPost_id]
    have hχτ : χ.comp τ = χ₀ := by
      refine pair_ext ?_ ?_
      · change convPost k A (χ.comp τ) (univU c) = convPost k A χ₀ (univU c)
        rw [← convPost_convPost, h1, map_mul, convPost_cst, hcst, inv_mul_cancel_right]
      · change convPost k A (χ.comp τ) (univP c) = convPost k A χ₀ (univP c)
        rw [← convPost_convPost, h2, map_mul, convPost_cst, hcst, mul_inv_cancel_left]
    let idA : WithConv (A →ₐ[k] A) := toConv (AlgHom.id k A)
    let σ : A →ₐ[k] A := (cst A u * idA * cst A p).ofConv
    have hidA : convPost k A (cellHom c) idA = univU c * univP c := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]; rfl
    have hσ : τ.comp (cellHom c) = (cellHom c).comp σ := by
      apply WithConv.toConv_injective
      rw [comp_cellHom, h1, h2]
      have : toConv ((cellHom c).comp σ) = convPost k A (cellHom c) (cst A u * idA * cst A p) := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        rw [convPost_ofConv_apply]; rfl
      rw [this, map_mul, map_mul, convPost_cst, convPost_cst, hidA]
      exact mul_assoc_middle (Γ := WithConv (A →ₐ[k] CellRing c)) _ _ _ _
    have hden : IsDenom φ (σ f) :=
      hf.map σ.toRingHom τ.toRingHom hτ fun a => congr($hσ a)
    have hmem : φ (σ f) ∈ m := hsm (Ideal.subset_span ⟨σ f, hden, rfl⟩)
    rw [← hχ] at hmem
    apply hχ₀
    rw [← hχτ]
    change χ (τ (cellHom c f)) = 0
    rw [show τ (cellHom c f) = cellHom c (σ f) from congr($hσ f)]
    exact hmem
  · rintro ⟨_, g, hg, rfl⟩
    exact flat_of_isDenom hinj hg

end Comorphism

/-! ### Flatness near a point -/

section FlatAt

variable {R B : Type u} [CommRing R] [CommRing B]

/-- `φ : R → B` is flat on the basic open set `D(b)`. -/
private def FlatAt (φ : R →+* B) (b : B) : Prop :=
  ((algebraMap B (Localization.Away b)).comp φ).Flat

private lemma flatAt_of_away {φ : R →+* B} {b : B} {L : Type u} [CommRing L] [Algebra B L]
    [IsLocalization.Away b L] (h : ((algebraMap B L).comp φ).Flat) : FlatAt φ b := by
  let e := IsLocalization.algEquiv (Submonoid.powers b) L (Localization.Away b)
  have he : algebraMap B (Localization.Away b) = (e : L →+* _).comp (algebraMap B L) :=
    RingHom.ext fun x => (e.commutes x).symm
  rw [FlatAt, he, RingHom.comp_assoc]
  exact h.comp (.of_bijective e.bijective)

private lemma flatAt_of_ker {φ : R →+* B} {b : B} {L : Type u} [CommRing L] (π : B →+* L)
    (hb : IsIdempotentElem b) (hker : RingHom.ker π = Ideal.span {1 - b})
    (hπ : Function.Surjective π) (h : (π.comp φ).Flat) : FlatAt φ b := by
  let _ : Algebra B L := π.toAlgebra
  have : IsLocalization.Away b L := IsLocalization.away_of_isIdempotentElem hb hker hπ
  exact flatAt_of_away (L := L) h

/-- The kernel of `π` is generated by `b` if `π` is universal among homomorphisms killing `b`. -/
private lemma ker_eq_span_of_forall {k : Type u} [Field k] [Algebra k B] {L : Type u} [CommRing L]
    [Algebra k L] (π : B →ₐ[k] L) {b : B} (hb : π b = 0)
    (h : ∀ (Z : Type u) [CommRing Z] [Algebra k Z] (q : B →ₐ[k] Z), q b = 0 →
      ∀ x, π x = 0 → q x = 0) : RingHom.ker π.toRingHom = Ideal.span {b} :=
  le_antisymm (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp
    (h _ (Ideal.Quotient.mkₐ k (Ideal.span {b}))
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self b)) x hx))
    ((Ideal.span_singleton_le_iff_mem _).mpr hb)

/-- Flatness near a point is preserved by automorphisms of source and target. -/
private lemma FlatAt.map {φ : R →+* B} {b : B} (h : FlatAt φ b) (σ : R ≃+* R) (τ : B ≃+* B)
    (e : ∀ a, τ (φ a) = φ (σ a)) : FlatAt φ (τ b) := by
  let L := Localization.Away b
  let f : B →+* L := algebraMap B L
  have hL := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers b) L τ
  rw [Submonoid.map_powers] at hL
  let _ : Algebra B L := (f.comp τ.symm.toRingHom).toAlgebra
  have : IsLocalization.Away (τ b) L := hL
  refine flatAt_of_away (L := L) ?_
  have h1 : (f.comp τ.symm.toRingHom).comp φ = (f.comp φ).comp σ.symm.toRingHom := by
    ext a
    obtain ⟨a, rfl⟩ := σ.surjective a
    change f (τ.symm (φ (σ a))) = f (φ (σ.symm (σ a)))
    rw [← e, τ.symm_apply_apply, σ.symm_apply_apply]
  change ((f.comp τ.symm.toRingHom).comp φ).Flat
  rw [h1]
  exact RingHom.Flat.comp (.of_bijective σ.symm.bijective) h

end FlatAt

/-! ### Translations -/

/-- Any `k`-point of `U_{-λ} × P_λ` can be moved to `(1, 1)` by a translation. -/
private lemma exists_translation_to_one (χ : CellRing c →ₐ[k] k) :
    ∃ (σ : A ≃+* A) (τ : CellRing c ≃+* CellRing c), (∀ a, τ (cellHom c a) = cellHom c (σ a)) ∧
      ∀ a, χ (τ (cellHom c a)) = Coalgebra.counit (R := k) a := by
  let u := (convPost k A χ (univU c))⁻¹
  let p := (convPost k A χ (univP c))⁻¹
  have hu : u ∈ uniSubgroup k k c.neg := inv_mem (convPost_univU_mem c _)
  have hp : p ∈ parSubgroup k k c := inv_mem (convPost_univP_mem c _)
  obtain ⟨τ, h1, h2⟩ := exists_translation c hu hp
  obtain ⟨τ', h1', h2'⟩ := exists_translation c (inv_mem hu) (inv_mem hp)
  have hcst : ∀ g : WithConv (A →ₐ[k] k), cst k g = g := fun g => by
    rw [cst, show Algebra.ofId k k = AlgHom.id k k from Subsingleton.elim _ _, convPost_id]
  let σ : WithConv (A →ₐ[k] k) → WithConv (A →ₐ[k] k) → A →ₐ[k] A := fun u p =>
    (cst A u * toConv (AlgHom.id k A) * cst A p).ofConv
  have hσ : ∀ (T : Type u) [CommRing T] [Algebra k T] (f : A →ₐ[k] T) (u p),
      toConv (f.comp (σ u p)) = cst T u * toConv f * cst T p := fun T _ _ f u p => by
    have h : toConv (f.comp (σ u p)) =
        convPost k A f (cst A u * toConv (AlgHom.id k A) * cst A p) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]; rfl
    have h' : convPost k A f (toConv (AlgHom.id k A)) = toConv f := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]; rfl
    rw [h, map_mul, map_mul, convPost_cst, convPost_cst, h']
  have hinv : ∀ g : WithConv (A →ₐ[k] k), cst A g⁻¹ = (cst A g)⁻¹ :=
    fun g => map_inv (convPost k A (Algebra.ofId k A)) g
  have hσσ : ∀ u p, (σ u p).comp (σ u⁻¹ p⁻¹) = AlgHom.id k A := fun u p => by
    apply WithConv.toConv_injective
    rw [hσ, hinv, hinv]
    change (cst A u)⁻¹ * (cst A u * toConv (AlgHom.id k A) * cst A p) * (cst A p)⁻¹ = _
    group
  have hσσ' : ∀ u p, (σ u⁻¹ p⁻¹).comp (σ u p) = AlgHom.id k A := fun u p => by
    simpa only [inv_inv] using hσσ u⁻¹ p⁻¹
  have h3 := translation_comp c h1 h2 h1' h2'
  have h4 := translation_comp c h1' h2' (by rw [inv_inv]; exact h1) (by rw [inv_inv]; exact h2)
  refine ⟨(AlgEquiv.ofAlgHom _ _ (hσσ u p) (hσσ' u p)).toRingEquiv,
    (AlgEquiv.ofAlgHom τ τ' h3 h4).toRingEquiv, fun a => ?_, fun a => ?_⟩
  · have : τ.comp (cellHom c) = (cellHom c).comp (σ u p) := by
      apply WithConv.toConv_injective
      rw [comp_cellHom, h1, h2, hσ]
      exact mul_assoc_middle (Γ := WithConv (A →ₐ[k] CellRing c)) _ _ _ _
    exact congr($this a)
  · have : toConv ((χ.comp τ).comp (cellHom c)) = 1 := by
      rw [comp_cellHom, ← convPost_convPost, ← convPost_convPost, h1, h2, map_mul, map_mul,
        convPost_cst, convPost_cst, hcst, hcst, inv_mul_cancel, mul_inv_cancel, one_mul]
    exact congr(($this).ofConv a)

/-! ### The cell of the identity component -/

section Identity

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- `G°` is cut out by an idempotent. -/
private lemma exists_idempotent_identityComponentIdeal [_root_.IsReduced A] :
    ∃ e : A, IsIdempotentElem e ∧ identityComponentIdeal k A = Ideal.span {e} := by
  obtain ⟨e, f, hef, h1, hs⟩ := PrimeSpectrum.isClopen_iff_mul_add_zeroLocus.mp
    (isClopen_zeroLocus_identityComponentIdeal k A)
  have he : IsIdempotentElem e := (IsIdempotentElem.of_mul_add hef h1).1
  have hrad := congrArg PrimeSpectrum.vanishingIdeal hs
  rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, ← PrimeSpectrum.zeroLocus_span,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
    (identityComponentIdeal_isPrime k A).isRadical.radical] at hrad
  refine ⟨e, he, hrad.trans (le_antisymm (fun x hx => ?_) Ideal.le_radical)⟩
  obtain ⟨n, hn⟩ := hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hn
  have h0 : f * x = 0 := by
    refine pow_eq_zero_iff (n := n + 1) n.succ_ne_zero |>.mp ?_
    rw [mul_pow, pow_succ x, ← hy, pow_succ f]
    linear_combination f ^ n * y * x * hef
  exact Ideal.mem_span_singleton'.mpr ⟨x, by linear_combination x * h1 - h0⟩

/-- If `e` cuts out `G°`, the closed subscheme `e = 0` of `U_{-λ} × P_λ` is the cell of `G°`. -/
private lemma exists_cellRestrict [_root_.IsReduced A] {e : A}
    (hJ : identityComponentIdeal k A = Ideal.span {e}) :
    ∃ (c₀ : Cocharacter k ((Spec ↧(A ⧸ identityComponentIdeal k A)).asOver (Spec ↧k)))
      (π : CellRing c →ₐ[k] CellRing c₀), Function.Surjective π ∧
      (∀ a, π (cellHom c a) = cellHom c₀ (Ideal.Quotient.mk _ a)) ∧
      ∀ (Z : Type u) [CommRing Z] [Algebra k Z] (q : CellRing c →ₐ[k] Z),
        q (cellHom c e) = 0 → ∀ x, π x = 0 → q x = 0 := by
  let J := identityComponentIdeal k A
  have hc : CocharFactorsThrough J c := cocharFactorsThrough_identityComponentIdeal' c
  let c₀ := cocharRestrict J c hc
  have hU : (dynamicUnipotentIdeal k A c.neg).map (Ideal.Quotient.mk J) =
      dynamicUnipotentIdeal k (A ⧸ J) c₀.neg := by
    rw [map_mk_dynamicUnipotentIdeal J _ (hc.neg J), cocharRestrict_neg]
  have hP : (dynamicParabolicIdeal k A c).map (Ideal.Quotient.mk J) =
      dynamicParabolicIdeal k (A ⧸ J) c₀ := map_mk_dynamicParabolicIdeal J c hc
  -- the restriction map from the cell of `G` to the cell of `G°`
  let πU : (A ⧸ dynamicUnipotentIdeal k A c.neg) →ₐ[k]
      ((A ⧸ J) ⧸ dynamicUnipotentIdeal k (A ⧸ J) c₀.neg) :=
    Ideal.quotientMapₐ _ (Ideal.Quotient.mkₐ k J) (Ideal.map_le_iff_le_comap.mp hU.le)
  let πP : (A ⧸ dynamicParabolicIdeal k A c) →ₐ[k]
      ((A ⧸ J) ⧸ dynamicParabolicIdeal k (A ⧸ J) c₀) :=
    Ideal.quotientMapₐ _ (Ideal.Quotient.mkₐ k J) (Ideal.map_le_iff_le_comap.mp hP.le)
  let π : CellRing c →ₐ[k] CellRing c₀ := Algebra.TensorProduct.map πU πP
  have hπ : Function.Surjective π := by
    refine Algebra.TensorProduct.map_surjective _ _ ?_ ?_ <;>
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  let pull (T : Type u) [CommRing T] [Algebra k T] :=
    pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) T
  have hπU : ∀ a, π ((univU c).ofConv a) = (univU c₀).ofConv (Ideal.Quotient.mk J a) :=
    fun a => (Algebra.TensorProduct.map_tmul _ _ _ _).trans (by rw [map_one]; rfl)
  have hπP : ∀ a, π ((univP c).ofConv a) = (univP c₀).ofConv (Ideal.Quotient.mk J a) :=
    fun a => (Algebra.TensorProduct.map_tmul _ _ _ _).trans (by rw [map_one]; rfl)
  have hπφ : ∀ a, π (cellHom c a) = cellHom c₀ (Ideal.Quotient.mk J a) := by
    have h1 : convPost k A π (univU c) = pull _ (univU c₀) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]; exact hπU a
    have h2 : convPost k A π (univP c) = pull _ (univP c₀) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]; exact hπP a
    have h3 := comp_cellHom c π
    rw [h1, h2, ← map_mul] at h3
    exact fun a => congr(($h3).ofConv a)
  refine ⟨c₀, π, hπ, hπφ, ?_⟩
  -- the kernel of `π`
  intro Z _ _ q hq
  have hlift : ∀ x : WithConv (A →ₐ[k] Z), KillsIdeal k A J x → ∃ y, pull Z y = x :=
    fun x hx => ⟨toConv (Ideal.Quotient.liftₐ J x.ofConv hx), by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl⟩
  have : IsDomain (A ⧸ dynamicUnipotentIdeal k A c.neg) := isDomain_dynamicUnipotent c.neg
  have : (dynamicUnipotentIdeal k A c.neg).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp this
  have hle : J ≤ dynamicUnipotentIdeal k A c.neg := identityComponentIdeal_le_of_isPrime _
  obtain ⟨u, hu⟩ := hlift (convPost k A q (univU c)) fun a ha =>
    kills_convPost (kills_qpt _ _) q a (hle ha)
  obtain ⟨g, hg⟩ := hlift (toConv (q.comp (cellHom c))) fun a ha => by
    change a ∈ identityComponentIdeal k A at ha
    rw [hJ] at ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    change q (cellHom c (b * e)) = 0
    rw [map_mul, map_mul, hq, mul_zero]
  have hp : pull Z (u⁻¹ * g) = convPost k A q (univP c) := by
    rw [map_mul, map_inv, hu, hg, comp_cellHom, inv_mul_cancel_left]
  have hu' : KillsIdeal k (A ⧸ J) (dynamicUnipotentIdeal k (A ⧸ J) c₀.neg) u := by
    rw [← hU]
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
    exact congr(($hu).ofConv a).trans (kills_convPost (kills_qpt _ _) q a ha)
  have hp' : KillsIdeal k (A ⧸ J) (dynamicParabolicIdeal k (A ⧸ J) c₀) (u⁻¹ * g) := by
    rw [← hP]
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
    exact congr(($hp).ofConv a).trans (kills_convPost (kills_qpt _ _) q a ha)
  obtain ⟨ψ, h1, h2⟩ := exists_pair hu' hp'
  have hψ : ψ.comp π = q := by
    refine pair_ext ?_ ?_
    · refine Eq.trans ?_ hu
      rw [← h1]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]
      change _ = (convPost k (A ⧸ J) ψ _).ofConv (Ideal.Quotient.mk J a)
      rw [convPost_ofConv_apply]
      exact congrArg ψ (hπU a)
    · refine Eq.trans ?_ hp
      rw [← h2]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]
      change _ = (convPost k (A ⧸ J) ψ _).ofConv (Ideal.Quotient.mk J a)
      rw [convPost_ofConv_apply]
      exact congrArg ψ (hπP a)
  intro x hx
  rw [← hψ, AlgHom.comp_apply, hx, map_zero]

/-- The open cell is flat on the inverse image of `G°`. -/
private lemma exists_flatAt [_root_.IsReduced A] : ∃ e : A, Coalgebra.counit (R := k) e = 0 ∧
    FlatAt (cellHom c).toRingHom (1 - cellHom c e) := by
  obtain ⟨e, he, hJ⟩ := exists_idempotent_identityComponentIdeal (k := k) (A := A)
  let J := identityComponentIdeal k A
  have heJ : e ∈ J := hJ.ge (Ideal.mem_span_singleton_self e)
  refine ⟨e, identityComponentIdeal_le_ker_counit k A heJ, ?_⟩
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  obtain ⟨c₀, π, hπ, hπφ, hker⟩ := exists_cellRestrict c hJ
  have hπe : π (cellHom c e) = 0 := by
    rw [hπφ, Ideal.Quotient.eq_zero_iff_mem.mpr heJ, map_zero]
  have hkerπ : RingHom.ker π.toRingHom = Ideal.span {1 - (1 - cellHom c e)} := by
    rw [sub_sub_cancel]
    exact ker_eq_span_of_forall π hπe hker
  have : IsLocalization.Away (1 - e) (A ⧸ J) := by
    refine IsLocalization.away_of_isIdempotentElem he.one_sub ?_ Ideal.Quotient.mk_surjective
    rw [sub_sub_cancel, ← hJ]
    exact Ideal.mk_ker
  have hflat : (algebraMap A (A ⧸ J)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers (1 - e)))
  have : IsDomain (A ⧸ J) := isDomain_quotient_identityComponentIdeal k A
  refine flatAt_of_ker π.toRingHom (he.map (cellHom c)).one_sub hkerπ hπ ?_
  rw [show π.toRingHom.comp (cellHom c).toRingHom =
    (cellHom c₀).toRingHom.comp (algebraMap A (A ⧸ J)) from RingHom.ext hπφ]
  exact hflat.comp (cellHom_flat c₀)

private lemma cellHom_flat_of_isReduced [_root_.IsReduced A] : (cellHom c).toRingHom.Flat := by
  have ftq : ∀ I : Ideal A, Algebra.FiniteType k (A ⧸ I) := fun I =>
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have := ftq (dynamicUnipotentIdeal k A c.neg)
  have := ftq (dynamicParabolicIdeal k A c)
  have : Algebra.FiniteType k (CellRing c) := algebraFiniteType_tensorProduct
  obtain ⟨e, he, hflat⟩ := exists_flatAt c
  refine RingHom.Flat.ofLocalizationSpanTarget _ {b | FlatAt (cellHom c).toRingHom b} ?_ fun b => b.2
  by_contra hs
  obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hs
  obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) m
  obtain ⟨σ, τ, hστ, h1⟩ := exists_translation_to_one c χ
  have hmem : τ (1 - cellHom c e) ∈ m := hsm (Ideal.subset_span (hflat.map σ τ hστ))
  rw [← hχ] at hmem
  have h0 : χ (τ (1 - cellHom c e)) = 0 := hmem
  rw [map_sub, map_sub, h1, he, map_one, map_one, sub_zero] at h0
  exact one_ne_zero h0

private lemma isOpenImmersion_Spec_cellHom [_root_.IsReduced A] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (cellHom c).toRingHom)) := by
  have ftq : ∀ I : Ideal A, Algebra.FiniteType k (A ⧸ I) := fun I =>
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have := ftq (dynamicUnipotentIdeal k A c.neg)
  have := ftq (dynamicParabolicIdeal k A c)
  have : Algebra.FiniteType k (CellRing c) := algebraFiniteType_tensorProduct
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have := epi_cellHom c
  have := mono_Spec (CommRingCat.ofHom (cellHom c).toRingHom)
  have : Flat (Spec.map (CommRingCat.ofHom (cellHom c).toRingHom)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact cellHom_flat_of_isReduced c
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (cellHom c).toRingHom)) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    refine RingHom.FinitePresentation.of_finiteType.mp ?_
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k A) ?_
    change ((cellHom c).toRingHom.comp (algebraMap k A)).FiniteType
    rw [show (cellHom c).toRingHom.comp (algebraMap k A) = algebraMap k (CellRing c) from
      (cellHom c).comp_algebraMap]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact IsOpenImmersion.of_flat_of_mono _

end Identity

/-! ### The open cell -/

section Scheme

/-- `U_{-λ} × P_λ`. -/
private noncomputable abbrev cellSource : Over (Spec ↧k) :=
  (dynamicUnipotentScheme k A c.neg).carrier ⊗ (dynamicParabolicScheme k A c).carrier

/-- **The open cell is dense**: a regular function on a connected group which vanishes on `U_{-λ}(k) P_λ(k)` is zero. -/
theorem eq_zero_of_forall_cell [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] {f : A}
    (h : ∀ u p : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u → KillsIdeal k A (dynamicParabolicIdeal k A c) p →
      (u * p).ofConv f = 0) : f = 0 := by
  have ftq : ∀ I : Ideal A, Algebra.FiniteType k (A ⧸ I) := fun I =>
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have := ftq (dynamicUnipotentIdeal k A c.neg)
  have := ftq (dynamicParabolicIdeal k A c)
  have : IsDomain (A ⧸ dynamicUnipotentIdeal k A c.neg) := isDomain_dynamicUnipotent c.neg
  have : IsDomain (A ⧸ dynamicParabolicIdeal k A c) := isDomain_dynamicParabolic c
  have : Algebra.FiniteType k (CellRing c) := algebraFiniteType_tensorProduct
  have : IsDomain (CellRing c) := isDomain_tensorProduct_of_isAlgClosed
  by_contra hf
  have hne : cellHom c f ≠ 0 := fun h0 => hf (cellHom_injective c (h0.trans (map_zero _).symm))
  obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne
  refine hχ ?_
  have h1 := congrArg (fun x : WithConv (A →ₐ[k] k) => x.ofConv f) (comp_cellHom c χ)
  refine h1.trans (h _ _ (kills_convPost (kills_qpt _ _) χ) (kills_convPost (kills_qpt _ _) χ))

/-- **Functions on the parabolic subgroup are rational functions on `G`.** For `E` in the coordinate ring of a connected group `G` there are regular
functions `s ≠ 0` and `b` on `G` with `b(up) = s(up) E(p)` for `u ∈ U_{-λ}(k)` and `p ∈ P_λ(k)`. -/
theorem exists_mul_eq_on_cell [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] (E : A) :
    ∃ s b : A, s ≠ 0 ∧ ∀ u p : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u →
      KillsIdeal k A (dynamicParabolicIdeal k A c) p → (u * p).ofConv b = (u * p).ofConv s * p.ofConv E := by
  have ftq : ∀ I : Ideal A, Algebra.FiniteType k (A ⧸ I) := fun I =>
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have := ftq (dynamicUnipotentIdeal k A c.neg)
  have := ftq (dynamicParabolicIdeal k A c)
  have : IsDomain (A ⧸ dynamicUnipotentIdeal k A c.neg) := isDomain_dynamicUnipotent c.neg
  have : IsDomain (A ⧸ dynamicParabolicIdeal k A c) := isDomain_dynamicParabolic c
  have : Algebra.FiniteType k (CellRing c) := algebraFiniteType_tensorProduct
  have : IsDomain (CellRing c) := isDomain_tensorProduct_of_isAlgClosed
  obtain ⟨f, hf, h⟩ : ∃ f : A, f ≠ 0 ∧ IsDenom (cellHom c).toRingHom f := by
    have := epi_cellHom c
    exact exists_isDenom (cellHom c) (cellHom_injective c)
  obtain ⟨b, n, hb⟩ := h (Algebra.TensorProduct.includeRight (Ideal.Quotient.mk (dynamicParabolicIdeal k A c) E))
  refine ⟨f ^ n, b, pow_ne_zero n hf, fun u p hu hp => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := exists_pair hu hp
  have h3 : ∀ a, ψ (cellHom c a) = (u * p).ofConv a := fun a => by
    have h4 := comp_cellHom c ψ
    rw [univU, univP, h1, h2] at h4
    exact congrArg (fun x : WithConv (A →ₐ[k] k) => x.ofConv a) h4
  have h5 := congrArg ψ hb
  rw [map_mul] at h5
  have h6 : ψ (Algebra.TensorProduct.includeRight (Ideal.Quotient.mk (dynamicParabolicIdeal k A c) E)) = p.ofConv E := by
    have h7 := congrArg (fun x : WithConv (A →ₐ[k] k) => x.ofConv E) h2
    simp only [convPost_ofConv_apply] at h7
    exact h7
  rw [h6] at h5
  exact (h3 b).symm.trans (h5.symm.trans (congrArg (· * p.ofConv E) (h3 (f ^ n))))

/-- **The open cell is open**, in terms of points: if `a` is not zero on `U_{-λ}` then there is a nonzero regular function `b` on the connected
group `G` which vanishes at every point `up` of the open cell with `a(u) = 0`. -/
theorem exists_ne_zero_of_notMem_dynamicUnipotentIdeal_neg [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] {a : A}
    (ha : a ∉ dynamicUnipotentIdeal k A c.neg) :
    ∃ b : A, b ≠ 0 ∧ ∀ u p : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u →
      KillsIdeal k A (dynamicParabolicIdeal k A c) p → u.ofConv a = 0 → (u * p).ofConv b = 0 := by
  have ftq : ∀ I : Ideal A, Algebra.FiniteType k (A ⧸ I) := fun I =>
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have := ftq (dynamicUnipotentIdeal k A c.neg)
  have := ftq (dynamicParabolicIdeal k A c)
  have : IsDomain (A ⧸ dynamicUnipotentIdeal k A c.neg) := isDomain_dynamicUnipotent c.neg
  have : IsDomain (A ⧸ dynamicParabolicIdeal k A c) := isDomain_dynamicParabolic c
  have : IsDomain (CellRing c) := isDomain_tensorProduct_of_isAlgClosed
  let F : CellRing c := Ideal.Quotient.mk _ a ⊗ₜ 1
  have hF : F ≠ 0 := by
    intro h0
    refine ha (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    exact Algebra.TensorProduct.includeLeft_injective (S := k) (A := A ⧸ dynamicUnipotentIdeal k A c.neg)
      (B := A ⧸ dynamicParabolicIdeal k A c) (algebraMap k _).injective (h0.trans (map_zero _).symm)
  have hj := (isOpenImmersion_Spec_cellHom c).base_open
  let j : PrimeSpectrum (CellRing c) → PrimeSpectrum A := PrimeSpectrum.comap (cellHom c).toRingHom
  have hjo : Topology.IsOpenEmbedding j := hj
  have hV : IsOpen (j '' (PrimeSpectrum.basicOpen F : Set (PrimeSpectrum (CellRing c)))) :=
    hjo.isOpenMap _ (PrimeSpectrum.basicOpen F).2
  have hx : j ⊥ ∈ j '' (PrimeSpectrum.basicOpen F : Set (PrimeSpectrum (CellRing c))) :=
    ⟨⊥, fun h => hF ((Submodule.mem_bot _).mp h), rfl⟩
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hxb, hbV⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx hV
  refine ⟨b, fun h0 => hxb (h0 ▸ zero_mem _), fun u p hu hp hua => ?_⟩
  by_contra hne
  obtain ⟨ψ, hψu, hψp⟩ := exists_cellPt c ((killsIdeal_unipotent_iff k u).mp hu) ((killsIdeal_parabolic_iff k p).mp hp)
  have hψ : ∀ x, ψ (cellHom c x) = (u * p).ofConv x := fun x => by
    have h1 := congrArg (fun y : WithConv (A →ₐ[k] k) => y.ofConv x) (comp_cellHom c ψ)
    rw [hψu, hψp] at h1
    exact h1
  let q : PrimeSpectrum (CellRing c) := ⟨RingHom.ker ψ.toRingHom, RingHom.ker_isPrime _⟩
  have hq : j q ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A)) := fun h => hne ((hψ b).symm.trans h)
  obtain ⟨q', hq', he⟩ := hbV hq
  rw [hjo.injective he] at hq'
  refine hq' (?_ : ψ F = 0)
  have h2 := congrArg (fun y : WithConv (A →ₐ[k] k) => y.ofConv a) hψu
  rw [convPost_ofConv_apply, hua] at h2
  exact h2

/-- The multiplication map in terms of points: `(u, p) ↦ up`. -/
theorem lift_cellMul {T : Over (Spec ↧k)} (u : T ⟶ (dynamicUnipotentScheme k A c.neg).carrier)
    (p : T ⟶ (dynamicParabolicScheme k A c).carrier) :
    lift u p ≫ ((dynamicUnipotentScheme k A c.neg).incl ⊗ₘ (dynamicParabolicScheme k A c).incl) ≫
        μ[(Spec ↧A).asOver (Spec ↧k)] =
      (u ≫ (dynamicUnipotentScheme k A c.neg).incl : Points ((Spec ↧A).asOver (Spec ↧k)) T) *
        (p ≫ (dynamicParabolicScheme k A c).incl) := by
  rw [lift_map_assoc, Hom.mul_def]

/-- **The open cell**: `(u, p) ↦ up` is an open immersion `U_{-λ} × P_λ ⟶ G`. -/
theorem isOpenImmersion_cellMul [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] :
    IsOpenImmersion (((dynamicUnipotentScheme k A c.neg).incl ⊗ₘ
      (dynamicParabolicScheme k A c).incl) ≫ μ[(Spec ↧A).asOver (Spec ↧k)]).left := by
  let U := A ⧸ dynamicUnipotentIdeal k A c.neg
  let P := A ⧸ dynamicParabolicIdeal k A c
  let a : (Spec ↧(CellRing c)).asOver (Spec ↧k) ⟶ (dynamicUnipotentScheme k A c.neg).carrier :=
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] P).toRingHom)).asOver (Spec ↧k)
  let b : (Spec ↧(CellRing c)).asOver (Spec ↧k) ⟶ (dynamicParabolicScheme k A c).carrier :=
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : P →ₐ[k] U ⊗[k] P).toRingHom)).asOver (Spec ↧k)
  let e := lift a b
  have he : e.left = (pullbackSpecIso k U P).inv := by
    apply pullback.hom_ext
    · exact (congrArg CommaMorphism.left (lift_fst a b)).trans
        (pullbackSpecIso_inv_fst k U P).symm
    · exact (congrArg CommaMorphism.left (lift_snd a b)).trans
        (pullbackSpecIso_inv_snd k U P).symm
  have : IsIso e.left := by rw [he]; exact (pullbackSpecIso k U P).isIso_inv
  have hm : e ≫ ((dynamicUnipotentScheme k A c.neg).incl ⊗ₘ
      (dynamicParabolicScheme k A c).incl) ≫ μ[(Spec ↧A).asOver (Spec ↧k)] =
      Spec.mapMulEquiv (toConv (cellHom c)) := by
    rw [lift_cellMul]
    change _ = Spec.mapMulEquiv (univU c * univP c)
    rw [map_mul]
    congr 1
    · ext1
      exact (Spec.map_comp _ _).symm
    · ext1
      exact (Spec.map_comp _ _).symm
  have h := congrArg CommaMorphism.left hm
  have hopen : IsOpenImmersion (e.left ≫ (((dynamicUnipotentScheme k A c.neg).incl ⊗ₘ
      (dynamicParabolicScheme k A c).incl) ≫ μ[(Spec ↧A).asOver (Spec ↧k)]).left) := by
    rw [← Over.comp_left, hm]
    exact isOpenImmersion_Spec_cellHom c
  exact (MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion _ _).mp hopen

/-! ### Translates of the open cell -/

/-- For a rational point `g` of `G`, the morphism `(u, p) ↦ g u p` from `U_{-λ} × P_λ` to `G`. -/
noncomputable def cellTranslate (g : kPoints ((Spec ↧A).asOver (Spec ↧k))) :
    (dynamicUnipotentScheme k A c.neg).carrier ⊗ (dynamicParabolicScheme k A c).carrier ⟶
      (Spec ↧A).asOver (Spec ↧k) :=
  (((dynamicUnipotentScheme k A c.neg).incl ⊗ₘ (dynamicParabolicScheme k A c).incl) ≫
    μ[(Spec ↧A).asOver (Spec ↧k)]) ≫
      ((toUnit _ ≫ g : Points ((Spec ↧A).asOver (Spec ↧k)) _) * 𝟙 _)

private lemma comp_translate {T : Over (Spec ↧k)} (g : kPoints ((Spec ↧A).asOver (Spec ↧k)))
    (x : Points ((Spec ↧A).asOver (Spec ↧k)) T) :
    x ≫ ((toUnit _ ≫ g : Points ((Spec ↧A).asOver (Spec ↧k)) _) * 𝟙 _) = (toUnit T ≫ g) * x := by
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit]

/-- `cellTranslate` in terms of points: `(u, p) ↦ g u p`. -/
theorem lift_cellTranslate (g : kPoints ((Spec ↧A).asOver (Spec ↧k))) {T : Over (Spec ↧k)}
    (u : T ⟶ (dynamicUnipotentScheme k A c.neg).carrier)
    (p : T ⟶ (dynamicParabolicScheme k A c).carrier) :
    lift u p ≫ cellTranslate c g =
      (toUnit T ≫ g : Points ((Spec ↧A).asOver (Spec ↧k)) T) *
        (u ≫ (dynamicUnipotentScheme k A c.neg).incl) *
          (p ≫ (dynamicParabolicScheme k A c).incl) := by
  rw [cellTranslate, ← Category.assoc, lift_cellMul, comp_translate, mul_assoc]

/-- **Translates of the open cell**: `(u, p) ↦ g u p` is an open immersion for `g ∈ G(k)`. -/
theorem isOpenImmersion_cellTranslate [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (g : kPoints ((Spec ↧A).asOver (Spec ↧k))) : IsOpenImmersion (cellTranslate c g).left := by
  let t : ∀ _ : kPoints ((Spec ↧A).asOver (Spec ↧k)),
      (Spec ↧A).asOver (Spec ↧k) ⟶ (Spec ↧A).asOver (Spec ↧k) :=
    fun g => (toUnit _ ≫ g : Points ((Spec ↧A).asOver (Spec ↧k)) _) * 𝟙 _
  have ht : ∀ g h, h * g = 1 → t g ≫ t h = 𝟙 _ := fun g h hgh => by
    rw [comp_translate]
    change (toUnit _ ≫ h : Points ((Spec ↧A).asOver (Spec ↧k)) _) * ((toUnit _ ≫ g) * 𝟙 _) = _
    rw [← mul_assoc, ← MonObj.comp_mul, hgh, MonObj.comp_one, one_mul]
  have : IsIso (t g) := ⟨t g⁻¹, ht _ _ (inv_mul_cancel g), ht _ _ (mul_inv_cancel g)⟩
  have : IsIso (t g).left := inferInstanceAs (IsIso ((Over.forget _).map (t g)))
  have := isOpenImmersion_cellMul c
  rw [cellTranslate, Over.comp_left]
  exact MorphismProperty.comp_mem @IsOpenImmersion _ (t g).left inferInstance inferInstance

/-- **The translates `g U_{-λ} P_λ`, `g ∈ G(k)`, cover `G`.** -/
theorem exists_mem_range_cellTranslate [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (x : ((Spec ↧A).asOver (Spec ↧k)).left) :
    ∃ g : WithConv (A →ₐ[k] k), x ∈ Set.range
      (cellTranslate c
        ((baseSpecIsoUnit k).inv ≫ Spec.mapMulEquiv (R := k) (S := A) (T := k) g)).left := by
  let x' : PrimeSpectrum A := x
  obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal x'.asIdeal x'.isPrime.ne_top
  obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) m
  refine ⟨toConv χ, ?_⟩
  set g : kPoints ((Spec ↧A).asOver (Spec ↧k)) :=
    (baseSpecIsoUnit k).inv ≫ Spec.mapMulEquiv (R := k) (S := A) (T := k) (toConv χ) with hg
  have := isOpenImmersion_cellTranslate c g
  have hopen : IsOpen (Set.range (cellTranslate c g).left) :=
    (cellTranslate c g).left.isOpenEmbedding.isOpen_range
  let z : baseSpec k ⟶ cellSource c :=
    lift (1 : Points (dynamicUnipotentScheme k A c.neg).carrier (baseSpec k))
      (1 : Points (dynamicParabolicScheme k A c).carrier (baseSpec k))
  have hz : z ≫ cellTranslate c g = Spec.mapMulEquiv (R := k) (S := A) (T := k) (toConv χ) := by
    rw [lift_cellTranslate, MonObj.one_comp, MonObj.one_comp, mul_one, mul_one, hg,
      ← Category.assoc, toUnit_unique (toUnit (baseSpec k)) (baseSpecIsoUnit k).hom,
      Iso.hom_inv_id, Category.id_comp]
  let o : PrimeSpectrum k := ⊥
  have hy : (cellTranslate c g).left (z.left o) = PrimeSpectrum.comap χ.toRingHom o := by
    have := congrArg (fun f : baseSpec k ⟶ (Spec ↧A).asOver (Spec ↧k) => f.left o) hz
    exact this
  have hspec : x' ⤳ PrimeSpectrum.comap χ.toRingHom o := by
    rw [← PrimeSpectrum.le_iff_specializes]
    change x'.asIdeal ≤ Ideal.comap χ.toRingHom ⊥
    exact hxm.trans hχ.ge
  exact hspec.mem_open hopen ⟨z.left o, hy⟩

end Scheme

end Cell

end GroupScheme

end AlgebraicGeometry
