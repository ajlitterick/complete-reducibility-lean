import AlgGroups.Structure.MatrixGroup.RootDatumOfModel

/-!
# The root datum of a group whose roots match a lattice model

Let `G = Spec A` be a connected reductive group with maximal torus `T = Spec (A ⧸ I)`, and suppose that under some isomorphism `φ : X(T) ≃ ℤ^n` the
root set of `(G, T)` is carried onto a given finite set `Φ` with given vectors `cor v ∈ ℤ^n` (`v ∈ Φ`) such that `x ↦ x - (x ⬝ cor v) v` preserves `Φ`.

* `LatticeModel n t`: such a set with simple roots `simple i` and Cartan matrix of type `t`. In contrast to `ClassicalRoots.Model`, the coroots are part
  of the data and need not be proportional to the roots.
* `LatticeModel.isOfDynkinType_of_model`: `(G, T)` has type `t`.
* `LatticeModel.isSimplyConnected_of_model`: `G` is simply connected if the vectors `cor v` span `ℤ^n`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- A finite root system in `ℤ^n` with a base of type `t`. -/
structure LatticeModel (n : ℕ) (t : SimpleDynkinType) where
  /-- The root set. -/
  Φ : Set (Fin n → ℤ)
  /-- The coroots, as vectors for the dot product. -/
  cor : (Fin n → ℤ) → Fin n → ℤ
  /-- The simple roots. -/
  simple : Fin n → Fin n → ℤ
  /-- The indexing of the simple roots by the nodes of the Dynkin diagram of `t`. -/
  e : Fin t.rank ≃ Fin n
  refl_mem : ∀ v ∈ Φ, ∀ x ∈ Φ, x - (x ⬝ᵥ cor v) • v ∈ Φ
  pairing_self : ∀ v ∈ Φ, v ⬝ᵥ cor v = 2
  span : ∀ x : Fin n → ℤ, ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ Φ
  simple_mem : ∀ i, simple i ∈ Φ
  simple_li : LinearIndependent ℤ simple
  pairing_simple_le : ∀ i j, i ≠ j → simple i ⬝ᵥ cor (simple j) ≤ 0
  mem_span_simple : ∀ v ∈ Φ, v ∈ Submodule.span ℤ (Set.range simple)
  coroot_mem_span : ∀ v ∈ Φ, cor v ∈ Submodule.span ℤ (Set.range fun i => cor (simple i))
  cartan : ∀ i j, simple (e i) ⬝ᵥ cor (simple (e j)) = t.cartanMatrix i j

open ClassicalRoots (eps sum_smul_eps)

set_option linter.unusedSectionVars false

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {n : ℕ} {t : SimpleDynkinType}
variable (M : LatticeModel n t) (φ : CharLattice k I ≃+ (Fin n → ℤ))

/-- If `φ` carries the root set onto the model, the root set is the preimage of the model. -/
lemma LatticeModel.rootSet_eq_preimage_of_image_eq (hΦ : φ '' rootSet I hT.isTorus = M.Φ) :
    rootSet I hT.isTorus = φ ⁻¹' M.Φ := by
  rw [← hΦ]; exact (φ.injective.preimage_image _).symm

/-- **The coroots of `reductiveRootDatum` are the model coroots.**  If an isomorphism
`φ : X(T) ≃ ℤ^n` carries the root set of `(G, T)` onto the root set of the classical model `M`, then
`α^∨(x) = φ x ⬝ coroot (φ α)`. -/
theorem LatticeModel.reductiveRootDatum_coroot_eq_dot (hΦ : φ '' rootSet I hT.isTorus = M.Φ)
    (α : rootSet I hT.isTorus) :
    (reductiveRootDatum I hred hT).coroot α = dotChar I φ (M.cor (φ α.1)) := by
  have hpre := LatticeModel.rootSet_eq_preimage_of_image_eq I hT M φ hΦ
  have hαΦ : φ α.1 ∈ M.Φ := by rw [← hΦ]; exact ⟨α.1, α.2, rfl⟩
  have hspan : ∀ x : CharLattice k I, ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ (φ ⁻¹' M.Φ) := by
    intro x
    obtain ⟨m, hm, h2⟩ := M.span (φ x)
    refine ⟨m, hm, ?_⟩
    have := symm_mem_span I φ (S := φ ⁻¹' M.Φ) (T := M.Φ)
      (fun w hw => Submodule.subset_span (by simpa using hw)) _ h2
    have e : φ.symm (m • φ x) = m • x := by rw [map_zsmul, AddEquiv.symm_apply_apply]
    rwa [e] at this
  have ha : dotChar I φ (M.cor (φ α.1)) α.1 = 2 := M.pairing_self _ hαΦ
  have hma : Set.MapsTo (fun x => x - dotChar I φ (M.cor (φ α.1)) x • α.1)
      (φ ⁻¹' M.Φ) (φ ⁻¹' M.Φ) := by
    intro x hx
    have : φ (x - dotChar I φ (M.cor (φ α.1)) x • α.1) = φ x - (φ x ⬝ᵥ M.cor (φ α.1)) • φ α.1 := by
      simp [map_zsmul]
    show φ _ ∈ M.Φ
    rw [this]
    exact M.refl_mem _ hαΦ _ hx
  exact (reductiveRootDatum_coroot_eq_of_mapsTo I hred hT (φ ⁻¹' M.Φ) hpre hspan
    (α := α.1) (a := dotChar I φ (M.cor (φ α.1))) hαΦ ha hma).symm

/-- The pairing of `reductiveRootDatum` is the model pairing. -/
theorem LatticeModel.reductiveRootDatum_pairing_eq_model (hΦ : φ '' rootSet I hT.isTorus = M.Φ)
    (α β : rootSet I hT.isTorus) :
    (reductiveRootDatum I hred hT).pairing α β = φ α.1 ⬝ᵥ M.cor (φ β.1) := by
  rw [reductiveRootDatum_pairing_eq_coroot_root, LatticeModel.reductiveRootDatum_coroot_eq_dot I hred hT M φ hΦ]
  rfl

/-- **Dynkin type from a model.**  If `φ : X(T) ≃ ℤ^n` carries the root set of `(G, T)` onto the root
set of a classical model `M` of type `t`, then `(G, T)` is of Dynkin type `t`. -/
theorem LatticeModel.isOfDynkinType_of_model (hΦ : φ '' rootSet I hT.isTorus = M.Φ) :
    IsOfDynkinType I hred hT t := by
  classical
  have : (reductiveRootDatum I hred hT).IsCrystallographic :=
    isCrystallographic_reductiveRootDatum I hred hT
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  set P := reductiveRootDatum I hred hT with hP
  have hpre := LatticeModel.rootSet_eq_preimage_of_image_eq I hT M φ hΦ
  have hmem : ∀ i, φ.symm (M.simple i) ∈ rootSet I hT.isTorus := fun i => by
    rw [hpre]; show φ (φ.symm _) ∈ M.Φ
    rw [AddEquiv.apply_symm_apply]; exact M.simple_mem i
  let sIdx : Fin n → rootSet I hT.isTorus := fun i => ⟨φ.symm (M.simple i), hmem i⟩
  have hinj : Function.Injective sIdx := fun a b h => M.simple_li.injective
    (φ.symm.injective (congrArg Subtype.val h))
  have hφs : ∀ i, φ (sIdx i).1 = M.simple i := fun i => AddEquiv.apply_symm_apply φ _
  let s : Finset (rootSet I hT.isTorus) := Finset.univ.image sIdx
  have hscoe : (s : Set (rootSet I hT.isTorus)) = sIdx '' Set.univ := by simp [s]
  have hroot : ∀ α : rootSet I hT.isTorus, P.root α = α.1 := fun _ => rfl
  have hα : ∀ α : rootSet I hT.isTorus, φ α.1 ∈ M.Φ := fun α => by
    rw [← hΦ]; exact ⟨α.1, α.2, rfl⟩
  -- the four hypotheses of `mkOfPairwiseLEZero`
  have h₀ : LinearIndepOn ℤ P.root (s : Set (rootSet I hT.isTorus)) := by
    rw [hscoe]
    refine LinearIndepOn.image_of_comp sIdx P.root ?_
    have : LinearIndependent ℤ (P.root ∘ sIdx) :=
      M.simple_li.map' φ.symm.toIntLinearEquiv.toLinearMap (LinearEquiv.ker _)
    exact this.linearIndepOn_univ
  have h₁ : (s : Set (rootSet I hT.isTorus)).Pairwise fun i j => P.pairingIn ℤ i j ≤ 0 := by
    intro i hi j hj hij
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
    have hab : a ≠ b := fun h => hij (by rw [h])
    have h1 : P.pairingIn ℤ (sIdx a) (sIdx b) = P.pairing (sIdx a) (sIdx b) := by
      have := P.algebraMap_pairingIn ℤ (sIdx a) (sIdx b)
      simpa using this
    rw [h1, LatticeModel.reductiveRootDatum_pairing_eq_model I hred hT M φ hΦ, hφs, hφs]
    exact M.pairing_simple_le a b hab
  have h₂ : ∀ i, P.coroot i ∈ Submodule.span ℤ (P.coroot '' (s : Set (rootSet I hT.isTorus))) := by
    intro i
    rw [LatticeModel.reductiveRootDatum_coroot_eq_dot I hred hT M φ hΦ]
    refine dotChar_mem_span I φ ?_ _ (M.coroot_mem_span _ (hα i))
    rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ⟨sIdx a, by simp [s], ?_⟩
    rw [LatticeModel.reductiveRootDatum_coroot_eq_dot I hred hT M φ hΦ, hφs]
  have h₃ : ∀ i, P.root i ∈ Submodule.span ℤ (P.root '' (s : Set (rootSet I hT.isTorus))) := by
    intro i
    have := symm_mem_span I φ (T := Set.range M.simple)
      (S := P.root '' (s : Set (rootSet I hT.isTorus))) ?_ _ (M.mem_span_simple _ (hα i))
    · rwa [AddEquiv.symm_apply_apply, ← hroot] at this
    · rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨sIdx a, by simp [s], rfl⟩
  let b := RootPairing.Base.mkOfPairwiseLEZero P h₀ h₁ h₂ h₃
  have hb : b.support = s := RootPairing.Base.mkOfPairwiseLEZero_support P h₀ h₁ h₂ h₃
  let f : Fin n → b.support := fun a => ⟨sIdx a, by rw [hb]; simp [s]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a c h => hinj (congrArg Subtype.val h), fun x => ?_⟩
    have hx : x.1 ∈ s := hb ▸ x.2
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨b, M.e.trans (Equiv.ofBijective f hf), ?_⟩
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [← M.cartan i j]
  change P.pairingIn ℤ (sIdx (M.e i)) (sIdx (M.e j)) = _
  have h1 : P.pairingIn ℤ (sIdx (M.e i)) (sIdx (M.e j)) =
      P.pairing (sIdx (M.e i)) (sIdx (M.e j)) := by
    have := P.algebraMap_pairingIn ℤ (sIdx (M.e i)) (sIdx (M.e j))
    simpa using this
  rw [h1, LatticeModel.reductiveRootDatum_pairing_eq_model I hred hT M φ hΦ, hφs, hφs]

/-- **Simple connectedness from a model.**  Under the hypotheses of `LatticeModel.isOfDynkinType_of_model`, if
the model coroots span `ℤ^n` then `G` is simply connected. -/
theorem LatticeModel.isSimplyConnected_of_model (hΦ : φ '' rootSet I hT.isTorus = M.Φ)
    (hcor : Submodule.span ℤ (M.cor '' M.Φ) = ⊤) : IsSimplyConnected I hred hT := by
  unfold IsSimplyConnected
  rw [eq_top_iff]
  intro y _
  set w : Fin n → ℤ := fun i => y (φ.symm (eps i)) with hw
  have hy : y = dotChar I φ w := by
    refine AddMonoidHom.ext fun x => ?_
    have hx : x = φ.symm (∑ i, φ x i • eps i) := by rw [sum_smul_eps]; simp
    show y x = φ x ⬝ᵥ w
    calc y x = y (φ.symm (∑ i, φ x i • eps i)) := by rw [← hx]
      _ = ∑ i, φ x i * w i := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, map_zsmul, smul_eq_mul]
      _ = φ x ⬝ᵥ w := rfl
  rw [hy]
  refine dotChar_mem_span I φ ?_ w (by rw [hcor]; trivial)
  rintro _ ⟨β, hβ, rfl⟩
  have hαmem : φ.symm β ∈ rootSet I hT.isTorus := by
    rw [LatticeModel.rootSet_eq_preimage_of_image_eq I hT M φ hΦ]
    show φ (φ.symm β) ∈ M.Φ
    rwa [AddEquiv.apply_symm_apply]
  have := LatticeModel.reductiveRootDatum_coroot_eq_dot I hred hT M φ hΦ ⟨φ.symm β, hαmem⟩
  simp only [AddEquiv.apply_symm_apply] at this
  rw [← this]
  exact Submodule.subset_span ⟨_, rfl⟩

end GroupScheme
end AlgebraicGeometry
