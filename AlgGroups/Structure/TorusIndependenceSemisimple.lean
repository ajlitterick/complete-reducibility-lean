import AlgGroups.Structure.TorusIndependence
import AlgGroups.Structure.CitedIsogeny
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# Independence of the maximal torus for semisimple groups

Let `G = Spec A` be connected reductive with maximal tori `T' = Spec (A ⧸ I')` and
`T'' = Spec (A ⧸ I'')`. If `G` is semisimple at `T'` (`IsSemisimpleGroup`), then it is semisimple
at `T''`, and the Dynkin type (`IsOfDynkinType`) and simple connectedness (`IsSimplyConnected`)
at `T'` carry over to `T''`.

Conjugacy of maximal tori gives `ψ : X(T'') ≃ X(T')` mapping roots onto roots
(`exists_charLatticeEquiv_image_rootSet`), but says nothing directly about coroots. The proof is
root-datum combinatorics over `ℤ`:

* a root datum on a finite free `ℤ`-module is semisimple (no nonzero vector orthogonal to all
  coroots) iff `X ⧸ ℤΦ` is torsion (`exists_smul_mem_rootSpan_of_semisimple`,
  `semisimple_of_exists_smul_mem_rootSpan`); the second condition only involves roots, so it is
  transported by `ψ`;
* when `X ⧸ ℤΦ` is torsion, coroots are determined by roots (Mathlib's
  `Module.Dual.eq_of_preReflection_mapsTo'`, extended from `ℤΦ` to `X` by torsion-freeness), so
  `ψ` underlies an equivalence of root pairings (`equivOfRootsOfTorsion`), along which bases,
  Cartan matrices and coroot spans are transported.

Main results: `isSemisimpleGroup_of_maxTorus`, `isOfDynkinType_of_maxTorus`,
`isSimplyConnected_of_maxTorus`.
-/

open CategoryTheory AlgebraicGeometry Submodule Set

set_option linter.unusedSectionVars false

universe u

namespace TorusIndependenceSemisimple

section RootDatum

variable {ι ι₂ M M₂ N N₂ : Type*} [Fintype ι] [Fintype ι₂]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂] [AddCommGroup N₂]

/-- A root pairing over `ℤ` is semisimple: no nonzero weight is orthogonal to every coroot. -/
def IsSemisimple (P : RootPairing ι ℤ M N) : Prop :=
  ∀ x : M, (∀ i, P.coroot' i x = 0) → x = 0

/-- Every weight has a nonzero multiple in the root lattice (`M ⧸ ℤΦ` is torsion). -/
def RootSpanTorsion (P : RootPairing ι ℤ M N) : Prop :=
  ∀ x : M, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ P.rootSpan ℤ

/-- **`M ⧸ ℤΦ` torsion implies semisimple** (the root form is nondegenerate on `ℤΦ`). -/
lemma semisimple_of_rootSpanTorsion [Module.IsTorsionFree ℤ M] (P : RootPairing ι ℤ M N)
    (h : RootSpanTorsion P) : IsSemisimple P := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := h x
  have hker : a • x ∈ LinearMap.ker P.RootForm := by
    rw [LinearMap.mem_ker]
    ext z
    rw [RootPairing.rootForm_apply_apply]
    simp only [map_zsmul, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [hx i]
  have h0 : a • x = 0 :=
    (Submodule.disjoint_def.1 P.disjoint_rootSpan_ker_rootForm) _ hax hker
  exact (smul_eq_zero.mp h0).resolve_left ha

/-- **Semisimple implies `M ⧸ ℤΦ` torsion**: the polarization `M → N` is injective with image in
the coroot span, whose rank equals that of the root span. -/
lemma rootSpanTorsion_of_semisimple [Module.Free ℤ M] [Module.Finite ℤ M]
    (P : RootPairing ι ℤ M N) (h : IsSemisimple P) : RootSpanTorsion P := by
  have hinj : Function.Injective P.Polarization := by
    rw [← LinearMap.ker_eq_bot, P.ker_polarization_eq_ker_rootForm, eq_bot_iff]
    intro x hx
    have hxx : P.RootForm x x = 0 := by
      rw [LinearMap.mem_ker] at hx; rw [hx]; rfl
    rw [RootPairing.rootForm_apply_apply] at hxx
    have hsq : ∀ i ∈ Finset.univ, P.coroot' i x * P.coroot' i x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 hxx
    exact (Submodule.mem_bot ℤ).2 (h x fun i => mul_self_eq_zero.1 (hsq i (Finset.mem_univ i)))
  have hrange : LinearMap.range P.Polarization ≤ P.corootSpan ℤ := by
    rintro _ ⟨x, rfl⟩
    rw [RootPairing.Polarization_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span (mem_range_self i))
  have hfinC : Module.Finite ℤ (P.corootSpan ℤ) :=
    Module.Finite.span_of_finite ℤ (finite_range _)
  have h1 : Module.finrank ℤ M ≤ Module.finrank ℤ (P.rootSpan ℤ) := by
    rw [← LinearMap.finrank_range_of_inj hinj, ← P.finrank_corootSpan_eq']
    exact Submodule.finrank_mono hrange
  have h2 := Submodule.finrank_quotient_add_finrank (P.rootSpan ℤ)
  have h0 : Module.finrank ℤ (M ⧸ P.rootSpan ℤ) = 0 := by omega
  intro x
  obtain ⟨a, ha, hax⟩ := (Module.finrank_eq_zero_iff.1 h0) (Submodule.Quotient.mk x)
  refine ⟨a, ha, ?_⟩
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hax

variable (P : RootPairing ι ℤ M N) (Q : RootPairing ι₂ ℤ M₂ N₂) (f : M ≃ₗ[ℤ] M₂) (e : ι ≃ ι₂)
  (hf : ∀ i, f (P.root i) = Q.root (e i))

include hf in
/-- **Coroots are determined by roots when `M ⧸ ℤΦ` is torsion.** If `f : M ≃ M₂` carries the
roots of `P` to those of `Q` (indexed by `e`), then `α_{e i}^∨ ∘ f = α_i^∨`. -/
lemma coroot'_comp_eq [Module.IsTorsionFree ℤ M] (ht : RootSpanTorsion P) (i : ι) :
    Q.coroot' (e i) ∘ₗ f.toLinearMap = P.coroot' i := by
  have hΦ : (range P.root).Finite := finite_range _
  have hx : P.root i ∈ span ℤ (range P.root) := subset_span (mem_range_self i)
  have hf₁ : P.coroot' i (P.root i) = 2 := by simp
  have hg₁ : (Q.coroot' (e i) ∘ₗ f.toLinearMap) (P.root i) = 2 := by
    simp [hf]
  have hf₂ : MapsTo (Module.preReflection (P.root i) (P.coroot' i)) (range P.root)
      (range P.root) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨P.reflectionPerm i j, ?_⟩
    rw [P.root_reflectionPerm, P.reflection_apply, Module.preReflection_apply]
  have hg₂ : MapsTo (Module.preReflection (P.root i) (Q.coroot' (e i) ∘ₗ f.toLinearMap))
      (range P.root) (range P.root) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨e.symm (Q.reflectionPerm (e i) (e j)), ?_⟩
    apply f.injective
    rw [hf, e.apply_symm_apply, Q.root_reflectionPerm, Q.reflection_apply,
      Module.preReflection_apply, map_sub, map_smul, hf]
    simp [hf]
  have key := Module.Dual.eq_of_preReflection_mapsTo' hΦ hx hg₁ hg₂ hf₁ hf₂
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, ha, hax⟩ := ht x
  have h1 := LinearMap.congr_fun key ⟨a • x, hax⟩
  simp only [LinearMap.dualMap_apply, Submodule.coe_subtype, map_zsmul, smul_eq_mul] at h1
  exact mul_left_cancel₀ ha h1

/-- **An equivalence of root pairings from an equivalence of weight lattices matching roots**,
when `M ⧸ ℤΦ` is torsion. -/
noncomputable def equivOfRootsOfTorsion [Module.IsTorsionFree ℤ M] (ht : RootSpanTorsion P) :
    P.Equiv Q where
  weightMap := f
  coweightMap := Q.flip.toPerfPair.trans (f.dualMap.trans P.flip.toPerfPair.symm)
  indexEquiv := e
  weight_coweight_transpose := by ext; simp
  root_weightMap := by ext; simp [hf]
  coroot_coweightMap := by
    funext j
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun (coroot'_comp_eq P Q f e hf ht (e.symm j)) x
    rw [e.apply_symm_apply] at h
    simpa using h
  bijective_weightMap := f.bijective
  bijective_coweightMap := LinearEquiv.bijective _

include hf in
/-- `M ⧸ ℤΦ` torsion is transported along an equivalence matching roots. -/
lemma rootSpanTorsion_of_equiv (ht : RootSpanTorsion P) : RootSpanTorsion Q := by
  have hspan : (P.rootSpan ℤ).map f.toLinearMap = Q.rootSpan ℤ := by
    rw [Submodule.map_span, ← range_comp]
    congr 1
    ext y
    simp only [mem_range, Function.comp_apply, LinearEquiv.coe_toLinearMap, hf]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩
  intro y
  obtain ⟨a, ha, hax⟩ := ht (f.symm y)
  refine ⟨a, ha, ?_⟩
  rw [← hspan]
  exact ⟨a • f.symm y, hax, by simp⟩

end RootDatum

end TorusIndependenceSemisimple

namespace AlgebraicGeometry
namespace GroupScheme

open TorusIndependenceSemisimple

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {I₀ I : Ideal A} [I₀.IsHopfIdeal k] [IsDomain (A ⧸ I₀)] [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
  (hT₀ : IsMaxTorusIdeal k A I₀) (hT : IsMaxTorusIdeal k A I)

/-- If `G` is semisimple at `T₀`, conjugacy of maximal tori gives an equivalence of root data
from `(G, T₀)` to `(G, T)`, and `X(T) ⧸ ℤΦ(T)` is torsion. -/
lemma exists_rootDatumEquiv_of_isSemisimpleGroup (hss : IsSemisimpleGroup I₀ hred hT₀) :
    Nonempty ((reductiveRootDatum I₀ hred hT₀).Equiv (reductiveRootDatum I hred hT)) ∧
      ∀ x : CharLattice k I, ∃ a : ℤ, a ≠ 0 ∧
        a • x ∈ (reductiveRootDatum I hred hT).rootSpan ℤ := by
  classical
  have : Finite (rootSet I₀ hT₀.isTorus) := finite_rootSet_subtype I₀ hT₀
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have : Fintype (rootSet I₀ hT₀.isTorus) := Fintype.ofFinite _
  have : Fintype (rootSet I hT.isTorus) := Fintype.ofFinite _
  have : Module.Free ℤ (CharLattice k I₀) := free_charLattice I₀ hT₀.isTorus
  have : Module.Finite ℤ (CharLattice k I₀) := moduleFinite_charLattice I₀ hT₀.isTorus
  obtain ⟨ψ, hψ⟩ := exists_charLatticeEquiv_image_rootSet (k := k) hT₀ hT
  set P := reductiveRootDatum I₀ hred hT₀
  set Q := reductiveRootDatum I hred hT
  let f : CharLattice k I₀ ≃ₗ[ℤ] CharLattice k I := ψ.symm.toIntLinearEquiv
  have hmem : ∀ a, a ∈ rootSet I₀ hT₀.isTorus ↔ ψ.symm a ∈ rootSet I hT.isTorus := by
    intro a
    rw [← hψ]
    constructor
    · rintro ⟨b, hb, rfl⟩; simpa using hb
    · intro h; exact ⟨_, h, by simp⟩
  let e : rootSet I₀ hT₀.isTorus ≃ rootSet I hT.isTorus := ψ.symm.toEquiv.subtypeEquiv hmem
  have hf : ∀ i, f (P.root i) = Q.root (e i) := fun i => rfl
  have ht : RootSpanTorsion P := rootSpanTorsion_of_semisimple P hss
  exact ⟨⟨equivOfRootsOfTorsion P Q f e hf ht⟩, rootSpanTorsion_of_equiv P Q f e hf ht⟩

/-- **Semisimplicity does not depend on the maximal torus.** -/
theorem isSemisimpleGroup_of_maxTorus (hss : IsSemisimpleGroup I₀ hred hT₀) :
    IsSemisimpleGroup I hred hT := by
  have : Fintype (rootSet I hT.isTorus) :=
    @Fintype.ofFinite _ (finite_rootSet_subtype I hT)
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  exact semisimple_of_rootSpanTorsion _
    (exists_rootDatumEquiv_of_isSemisimpleGroup hred hT₀ hT hss).2

/-- **For semisimple groups the Dynkin type does not depend on the maximal torus.** -/
theorem isOfDynkinType_of_maxTorus (hss : IsSemisimpleGroup I₀ hred hT₀) {t : SimpleDynkinType}
    (ht : IsOfDynkinType I₀ hred hT₀ t) : IsOfDynkinType I hred hT t := by
  classical
  obtain ⟨⟨E⟩, -⟩ := exists_rootDatumEquiv_of_isSemisimpleGroup hred hT₀ hT hss
  obtain ⟨b, e₀, he₀⟩ := ht
  refine ⟨b.map E, e₀.trans (b.supportMapEquiv E), ?_⟩
  rw [RootPairing.Base.map_equiv_cartanMatrix, ← he₀]
  ext s u
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- **For semisimple groups simple connectedness does not depend on the maximal torus.** -/
theorem isSimplyConnected_of_maxTorus (hss : IsSemisimpleGroup I₀ hred hT₀)
    (hsc : IsSimplyConnected I₀ hred hT₀) : IsSimplyConnected I hred hT := by
  obtain ⟨⟨E⟩, -⟩ := exists_rootDatumEquiv_of_isSemisimpleGroup hred hT₀ hT hss
  have hrange : Set.range (reductiveRootDatum I₀ hred hT₀).coroot =
      E.coweightMap '' Set.range (reductiveRootDatum I hred hT).coroot := by
    rw [← Set.range_comp, E.coroot_coweightMap, Set.range_comp, E.indexEquiv.symm.range_eq_univ,
      Set.image_univ]
  have hinj : Function.Injective E.coweightMap := E.bijective_coweightMap.1
  unfold IsSimplyConnected at hsc ⊢
  rw [hrange, ← Submodule.map_span] at hsc
  rw [← Submodule.comap_map_eq_of_injective hinj (span ℤ _), hsc, Submodule.comap_top]

end GroupScheme
end AlgebraicGeometry
