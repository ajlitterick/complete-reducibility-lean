import AlgGroups.Structure.BialgEquivTransport
import AlgGroups.Structure.MatrixGroup.ChangeOfBasis
import AlgGroups.Structure.Classical.SymplecticConnected
import AlgGroups.Structure.Classical.SymplecticType
import AlgGroups.Structure.Classical.OrthogonalSmall

/-!
# The Dynkin types of `GL(V)`, `SL(V)`, `Sp(V)` and `SO(V)`

Let `k` be algebraically closed of any characteristic. The results hold for an arbitrary nondegenerate
alternating form `ω`, or nonsingular quadratic form `q`, on `k^n`, and for an arbitrary maximal torus.
The dimension of the space is written `card n`.

* `isOfDynkinType_gl_of_isMaxTorus`, `isOfDynkinType_sl_of_isMaxTorus`: `GL_{n+1}` and `SL_{n+1}` have
  type `A_n`.
* `isDomain_sp`, `isReductive_sp`, `isOfDynkinType_sp_of_card`, `isSimplyConnected_sp_of_card`: `Sp(ω)`
  is connected, reductive, of type `C_m` and simply connected, where `dim = 2m`, `m ≥ 1`.
* `isReductive_so`, `isOfDynkinType_so_even`, `isOfDynkinType_so_odd`: `SO(q)` is connected reductive,
  of type `D_m` if `dim = 2m`, `m ≥ 2`, and `B_m` if `dim = 2m + 1`, `m ≥ 1`.
* `exists_charLattice_equiv_{sp,so_even,so_odd}`: `X(T) ≃ ℤ^m`, carrying the roots to the standard root
  set, with no restriction on `m`; so the rank is `m`. `rootSet_so_two`: `SO_2` has no roots.
* Low rank, in the standard labels: `Sp_2` and `SO_3` have type `A_1`, `Sp_4` has type `B_2`, `SO_6` has
  type `A_3`. For `SO_4` the type `.D 2` has Cartan matrix `2I`, i.e. `A_1 × A_1`
  (`cartanMatrix_D_two`).

In odd dimension and characteristic `2`, `IsNonsingular` allows the one-dimensional radical of the polar
form. In characteristic `≠ 2` it is the usual nondegeneracy
(`isNonsingular_of_polarBilin_nondegenerate`).
-/

universe u

open CategoryTheory AlgebraicGeometry Module ClassicalForms ClassicalRoots
open scoped Matrix

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### Transport to an arbitrary maximal torus of an isomorphic group -/

section Transport

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [IsDomain B] (E : A ≃ₐc[k] B) {I₀ : Ideal A} [I₀.IsHopfIdeal k] [IsDomain (A ⧸ I₀)]
  {I : Ideal B} [I.IsHopfIdeal k] [IsDomain (B ⧸ I)]

include E in
theorem isOfDynkinType_of_bialgEquiv {hredA : IsReductive k ((Spec ↧A).asOver (Spec ↧k))}
    {hT₀ : IsMaxTorusIdeal k A I₀} {t : SimpleDynkinType} (h : IsOfDynkinType I₀ hredA hT₀ t)
    (hredB : IsReductive k ((Spec ↧B).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k B I) :
    IsOfDynkinType I hredB hT t := by
  have hopf := isHopfIdeal_map_bialgEquiv E I₀
  have hiff := mem_map_bialgEquiv_iff' E I₀
  have hdom := isDomain_quotient_of_iff E I₀ _ hiff
  exact isOfDynkinType_of_isMaxTorus (hT₀ := isMaxTorusIdeal_of_iff E I₀ _ hiff hT₀) hT
    (isOfDynkinType_of_iff E I₀ _ hiff _ _ _ _ h)

include E in
theorem isSimplyConnected_of_bialgEquiv {hredA : IsReductive k ((Spec ↧A).asOver (Spec ↧k))}
    {hT₀ : IsMaxTorusIdeal k A I₀} (h : IsSimplyConnected I₀ hredA hT₀)
    (hredB : IsReductive k ((Spec ↧B).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k B I) :
    IsSimplyConnected I hredB hT := by
  have hopf := isHopfIdeal_map_bialgEquiv E I₀
  have hiff := mem_map_bialgEquiv_iff' E I₀
  have hdom := isDomain_quotient_of_iff E I₀ _ hiff
  exact isSimplyConnected_of_isMaxTorus (hT₀ := isMaxTorusIdeal_of_iff E I₀ _ hiff hT₀) hT
    (isSimplyConnected_of_iff E I₀ _ hiff _ _ _ _ h)

omit [Algebra.FiniteType k A] [IsDomain A] in
include E in
theorem exists_charLattice_equiv_of_bialgEquiv (hT₀ : IsMaxTorusIdeal k A I₀) {m : ℕ}
    (φ₀ : CharLattice k I₀ ≃+ (Fin m → ℤ)) {Φ : Set (Fin m → ℤ)}
    (hφ₀ : φ₀ '' rootSet I₀ hT₀.isTorus = Φ) (hT : IsMaxTorusIdeal k B I) :
    ∃ φ : CharLattice k I ≃+ (Fin m → ℤ), φ '' rootSet I hT.isTorus = Φ := by
  have hopf := isHopfIdeal_map_bialgEquiv E I₀
  have hiff := mem_map_bialgEquiv_iff' E I₀
  have hdom := isDomain_quotient_of_iff E I₀ _ hiff
  have hT₁ := isMaxTorusIdeal_of_iff E I₀ _ hiff hT₀
  obtain ⟨ψ, hψ⟩ := exists_charLatticeEquiv_image_rootSet (k := k) hT₁ hT
  let χ := charLatticeEquivOfIff E I₀ _ hiff
  have hχ : χ '' rootSet I₀ hT₀.isTorus = rootSet _ hT₁.isTorus :=
    charLatticeEquivOfIff_image_rootSet E I₀ _ hiff _ _
  refine ⟨(ψ.trans χ.symm).trans φ₀, ?_⟩
  rw [← hφ₀]
  have h1 : rootSet I₀ hT₀.isTorus = χ.symm '' (ψ '' rootSet I hT.isTorus) := by
    rw [hψ, ← hχ, Set.image_image]; simp
  rw [h1, Set.image_image, Set.image_image]; rfl

/-- Changing the name and the numbering of a Dynkin type. -/
lemma IsOfDynkinType.relabel {hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))}
    {hT : IsMaxTorusIdeal k A I₀} {t t' : SimpleDynkinType} (h : IsOfDynkinType I₀ hred hT t)
    (f : Fin t'.rank ≃ Fin t.rank) (hf : t.cartanMatrix.submatrix f f = t'.cartanMatrix) :
    IsOfDynkinType I₀ hred hT t' := by
  obtain ⟨b, e, he⟩ := h
  exact ⟨b, f.trans e, by rw [← hf, ← he]; rfl⟩

end Transport

lemma cartanMatrix_D_two : (SimpleDynkinType.D 2).cartanMatrix =
    Matrix.diagonal (fun _ : Fin 2 => (2 : ℤ)) := by
  change CartanMatrix.DBourbaki 2 = _
  decide

/-! ### `GL_n` and `SL_n` -/

section Linear

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **`GL_{n+1}` has type `A_n`**, for every maximal torus. -/
theorem isOfDynkinType_gl_of_isMaxTorus (n : ℕ) {I : Ideal (GLHopf k (Fin (n + 1)))} [I.IsHopfIdeal k]
    [IsDomain (GLHopf k (Fin (n + 1)) ⧸ I)] (hT : IsMaxTorusIdeal k _ I) :
    IsOfDynkinType I (glHopf_isReductive k (n + 1)) hT (.A n) :=
  isOfDynkinType_of_isMaxTorus hT (isOfDynkinType_gl k n)

/-- **`SL_{n+1}` has type `A_n`**, for every maximal torus. -/
theorem isOfDynkinType_sl_of_isMaxTorus (n : ℕ)
    {I : Ideal (GLHopf k (Fin (n + 1)) ⧸ slGroupIdeal k (Fin (n + 1)))} [I.IsHopfIdeal k]
    [IsDomain ((GLHopf k (Fin (n + 1)) ⧸ slGroupIdeal k (Fin (n + 1))) ⧸ I)]
    (hT : IsMaxTorusIdeal k _ I) :
    IsOfDynkinType I (isReductive_sl k (n + 1)) hT (.A n) :=
  isOfDynkinType_of_isMaxTorus hT (isOfDynkinType_sl k n)

/-- **`SL_{n+1}` is simply connected**, for every maximal torus. -/
theorem isSimplyConnected_sl_of_isMaxTorus (n : ℕ)
    {I : Ideal (GLHopf k (Fin (n + 1)) ⧸ slGroupIdeal k (Fin (n + 1)))} [I.IsHopfIdeal k]
    [IsDomain ((GLHopf k (Fin (n + 1)) ⧸ slGroupIdeal k (Fin (n + 1))) ⧸ I)]
    (hT : IsMaxTorusIdeal k _ I) :
    IsSimplyConnected I (isReductive_sl k (n + 1)) hT :=
  isSimplyConnected_of_isMaxTorus hT (isSimplyConnected_sl k n)

end Linear

/-! ### Isometric forms have isomorphic groups -/

section Isometry

variable {k : Type u} [Field k] {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  (e : (m → k) ≃ₗ[k] (n → k))

lemma toMatrix_symm_mul : LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap =
    1 := by
  rw [← LinearMap.toMatrix'_comp]; simp

lemma toMatrix_mul_symm : LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap =
    1 := by
  rw [← LinearMap.toMatrix'_comp]; simp

lemma conjGL_mulVec (g : Matrix.GeneralLinearGroup m k) (v : m → k) :
    (conjGL (toMatrix_symm_mul e) (toMatrix_mul_symm e) g : Matrix n n k) *ᵥ e v =
      e ((g : Matrix m m k) *ᵥ v) := by
  rw [conjGL_coe, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec]
  simp

/-- If `e` carries `S'` to `S`, the identity components of the closures of `S'` and `S` are
isomorphic. -/
theorem nonempty_bialgEquiv_of_conj [IsAlgClosed k] {S : Subgroup (Matrix.GeneralLinearGroup n k)}
    {S' : Subgroup (Matrix.GeneralLinearGroup m k)}
    (h : ∀ g, g ∈ S' ↔ conjGL (toMatrix_symm_mul e) (toMatrix_mul_symm e) g ∈ S)
    (I : Ideal (GLHopf k n)) (I' : Ideal (GLHopf k m)) [I.IsHopfIdeal k] [I'.IsHopfIdeal k]
    (hI : I = matrixIdentityIdeal k n S) (hI' : I' = matrixIdentityIdeal k m S') :
    Nonempty ((GLHopf k m ⧸ I') ≃ₐc[k] (GLHopf k n ⧸ I)) :=
  ⟨(quotEquivOfIff (glChange (toMatrix_symm_mul e) (toMatrix_mul_symm e)) I I' fun a => by
    rw [hI, hI']; exact mem_matrixIdentityIdeal_glChange_iff _ _ h a).symm⟩

lemma mem_spGroup_conj_iff {ω' : LinearMap.BilinForm k (m → k)} {ω : LinearMap.BilinForm k (n → k)}
    (he : ∀ x y, ω (e x) (e y) = ω' x y) (g : Matrix.GeneralLinearGroup m k) :
    g ∈ spGroup k m ω' ↔
      conjGL (toMatrix_symm_mul e) (toMatrix_mul_symm e) g ∈ spGroup k n ω := by
  rw [mem_spGroup_iff, mem_spGroup_iff, e.surjective.forall₂]
  simp only [conjGL_mulVec, he]

lemma mem_oGroup_conj_iff {q' : QuadraticForm k (m → k)} {q : QuadraticForm k (n → k)}
    (he : ∀ x, q (e x) = q' x) (g : Matrix.GeneralLinearGroup m k) :
    g ∈ oGroup k m q' ↔
      conjGL (toMatrix_symm_mul e) (toMatrix_mul_symm e) g ∈ oGroup k n q := by
  rw [Orth.mem_oGroup_iff, Orth.mem_oGroup_iff, e.surjective.forall]
  simp only [conjGL_mulVec, he]

end Isometry

/-! ### `Sp(ω)` -/

section Symplectic

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
  {ω : LinearMap.BilinForm k (n → k)}

/-- `Sp(ω)` is isomorphic to the standard symplectic group; in particular `dim` is even. -/
theorem exists_sp_bialgEquiv (hω : ω.IsAlt) (hnd : ω.Nondegenerate) :
    ∃ m, Fintype.card n = 2 * m ∧
      Nonempty ((GLHopf k (Fin m ⊕ Fin m) ⧸ spConnIdeal (Fin m) k) ≃ₐc[k]
        (GLHopf k n ⧸ spIdeal k n ω)) := by
  obtain ⟨m, hm, e, he⟩ := exists_linearEquiv_ωStd hω hnd.1
  rw [finrank_fintype_fun_eq_card] at hm
  exact ⟨m, hm, nonempty_bialgEquiv_of_conj e (mem_spGroup_conj_iff e he) _ _
    (spIdeal_eq_matrixIdentityIdeal hω hnd.1) rfl⟩

lemma nonempty_sp_bialgEquiv (hω : ω.IsAlt) (hnd : ω.Nondegenerate) {m : ℕ}
    (hm : Fintype.card n = 2 * m) :
    Nonempty ((GLHopf k (Fin m ⊕ Fin m) ⧸ spConnIdeal (Fin m) k) ≃ₐc[k]
      (GLHopf k n ⧸ spIdeal k n ω)) := by
  obtain ⟨m', hm', h⟩ := exists_sp_bialgEquiv hω hnd
  obtain rfl : m = m' := by omega
  exact h

/-- **`Sp(ω)` is connected.** -/
theorem isDomain_sp (hω : ω.IsAlt) (hnd : ω.Nondegenerate) :
    IsDomain (GLHopf k n ⧸ spIdeal k n ω) := by
  obtain ⟨m, -, ⟨E⟩⟩ := exists_sp_bialgEquiv hω hnd
  exact E.symm.toAlgEquiv.toMulEquiv.isDomain _

/-- **`Sp(ω)` is reductive.** -/
theorem isReductive_sp (hω : ω.IsAlt) (hnd : ω.Nondegenerate) :
    IsReductive k ((Spec ↧(GLHopf k n ⧸ spIdeal k n ω)).asOver (Spec ↧k)) := by
  obtain ⟨m, -, ⟨E⟩⟩ := exists_sp_bialgEquiv hω hnd
  have := isDomain_sp hω hnd
  exact (isReductive_iff_of_bialgEquiv E).1 (isReductive_spConn k m)

variable [IsDomain (GLHopf k n ⧸ spIdeal k n ω)] {I : Ideal (GLHopf k n ⧸ spIdeal k n ω)}
  [I.IsHopfIdeal k] [IsDomain ((GLHopf k n ⧸ spIdeal k n ω) ⧸ I)]

/-- `X(T) ≃ ℤ^m`, carrying the roots of `Sp(ω)` to those of `C_m`, for every `m ≥ 0`. -/
theorem exists_charLattice_equiv_sp (hω : ω.IsAlt) (hnd : ω.Nondegenerate) {m : ℕ}
    (hm : Fintype.card n = 2 * m) (hT : IsMaxTorusIdeal k _ I) :
    ∃ φ : CharLattice k I ≃+ (Fin m → ℤ), φ '' rootSet I hT.isTorus = (PhiC m : Set (Fin m → ℤ)) := by
  obtain ⟨E⟩ := nonempty_sp_bialgEquiv hω hnd hm
  have := (isMaxTorusIdeal_map_spTorusIdeal k m).isDomain
  exact exists_charLattice_equiv_of_bialgEquiv E (isMaxTorusIdeal_map_spTorusIdeal k m) (spPsi k m)
    spPsi_image_rootSet hT

/-- **`Sp(ω)` has type `C_m`**, `dim = 2m`, `m ≥ 1`. -/
theorem isOfDynkinType_sp_of_card (hω : ω.IsAlt) (hnd : ω.Nondegenerate) {m : ℕ}
    (hm : Fintype.card n = 2 * m) (hm1 : 1 ≤ m) (hT : IsMaxTorusIdeal k _ I) :
    IsOfDynkinType I (isReductive_sp hω hnd) hT (.C m) := by
  obtain ⟨E⟩ := nonempty_sp_bialgEquiv hω hnd hm
  have := (isMaxTorusIdeal_map_spTorusIdeal k m).isDomain
  exact isOfDynkinType_of_bialgEquiv E (isOfDynkinType_sp k m hm1) _ hT

/-- **`Sp(ω)` is simply connected.** -/
theorem isSimplyConnected_sp_of_card (hω : ω.IsAlt) (hnd : ω.Nondegenerate) {m : ℕ}
    (hm : Fintype.card n = 2 * m) (hm1 : 1 ≤ m) (hT : IsMaxTorusIdeal k _ I) :
    IsSimplyConnected I (isReductive_sp hω hnd) hT := by
  obtain ⟨E⟩ := nonempty_sp_bialgEquiv hω hnd hm
  have := (isMaxTorusIdeal_map_spTorusIdeal k m).isDomain
  exact isSimplyConnected_of_bialgEquiv E (isSimplyConnected_sp k m hm1) _ hT

/-- `Sp_2` has type `A_1`. -/
theorem isOfDynkinType_sp_two (hω : ω.IsAlt) (hnd : ω.Nondegenerate) (hm : Fintype.card n = 2)
    (hT : IsMaxTorusIdeal k _ I) : IsOfDynkinType I (isReductive_sp hω hnd) hT (.A 1) :=
  (isOfDynkinType_sp_of_card hω hnd (m := 1) hm le_rfl hT).relabel (Equiv.refl (Fin 1)) (by decide)

/-- `Sp_4` has type `B_2`. -/
theorem isOfDynkinType_sp_four (hω : ω.IsAlt) (hnd : ω.Nondegenerate) (hm : Fintype.card n = 4)
    (hT : IsMaxTorusIdeal k _ I) : IsOfDynkinType I (isReductive_sp hω hnd) hT (.B 2) :=
  (isOfDynkinType_sp_of_card hω hnd (m := 2) hm (by norm_num) hT).relabel
    (show Fin 2 ≃ Fin 2 from Equiv.swap 0 1) (by decide)

end Symplectic

/-! ### `SO(q)` -/

section Orthogonal

open Orth

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {q : QuadraticForm k (n → k)}

omit [Fintype n] [DecidableEq n] in
lemma isNonsingular_of_polarBilin_nondegenerate (h : q.polarBilin.Nondegenerate) :
    q.IsNonsingular := fun v _ hv => h.1 v fun y => by rw [hv]; rfl

variable [IsAlgClosed k]

/-- `SO(q)` is isomorphic to a standard special orthogonal group. -/
theorem exists_so_bialgEquiv (hq : q.IsNonsingular) :
    ∃ m, (Fintype.card n = 2 * m ∧
        Nonempty ((GLHopf k (Fin m ⊕ Fin m) ⧸ soD k m) ≃ₐc[k] (GLHopf k n ⧸ soIdeal k n q))) ∨
      (Fintype.card n = 2 * m + 1 ∧
        Nonempty ((GLHopf k (Option (Fin m ⊕ Fin m)) ⧸ soB k m) ≃ₐc[k]
          (GLHopf k n ⧸ soIdeal k n q))) := by
  obtain ⟨m, ⟨hm, e, he⟩ | ⟨hm, e, he⟩⟩ := exists_linearEquiv_qD_or_qB hq <;>
    rw [finrank_fintype_fun_eq_card] at hm
  · exact ⟨m, Or.inl ⟨hm, nonempty_bialgEquiv_of_conj e (mem_oGroup_conj_iff e he) _ _ rfl rfl⟩⟩
  · exact ⟨m, Or.inr ⟨hm, nonempty_bialgEquiv_of_conj e (mem_oGroup_conj_iff e he) _ _ rfl rfl⟩⟩

lemma nonempty_so_even_bialgEquiv (hq : q.IsNonsingular) {m : ℕ} (hm : Fintype.card n = 2 * m) :
    Nonempty ((GLHopf k (Fin m ⊕ Fin m) ⧸ soD k m) ≃ₐc[k] (GLHopf k n ⧸ soIdeal k n q)) := by
  obtain ⟨m', ⟨hm', h⟩ | ⟨hm', -⟩⟩ := exists_so_bialgEquiv hq
  · obtain rfl : m = m' := by omega
    exact h
  · omega

lemma nonempty_so_odd_bialgEquiv (hq : q.IsNonsingular) {m : ℕ} (hm : Fintype.card n = 2 * m + 1) :
    Nonempty ((GLHopf k (Option (Fin m ⊕ Fin m)) ⧸ soB k m) ≃ₐc[k] (GLHopf k n ⧸ soIdeal k n q)) := by
  obtain ⟨m', ⟨hm', -⟩ | ⟨hm', h⟩⟩ := exists_so_bialgEquiv hq
  · omega
  · obtain rfl : m = m' := by omega
    exact h

/-- **`SO(q)` is reductive**, in every dimension. (It is connected by definition.) -/
theorem isReductive_so (hq : q.IsNonsingular) :
    IsReductive k ((Spec ↧(GLHopf k n ⧸ soIdeal k n q)).asOver (Spec ↧k)) := by
  obtain ⟨m, ⟨-, ⟨E⟩⟩ | ⟨-, ⟨E⟩⟩⟩ := exists_so_bialgEquiv hq
  · exact (isReductive_iff_of_bialgEquiv E).1 (isReductive_soD_all m)
  · exact (isReductive_iff_of_bialgEquiv E).1 (isReductive_soB_all m)

variable {I : Ideal (GLHopf k n ⧸ soIdeal k n q)} [I.IsHopfIdeal k]
  [IsDomain ((GLHopf k n ⧸ soIdeal k n q) ⧸ I)]

/-- `X(T) ≃ ℤ^m`, carrying the roots of `SO(q)`, `dim = 2m`, to those of `D_m`, for every `m ≥ 0`. -/
theorem exists_charLattice_equiv_so_even (hq : q.IsNonsingular) {m : ℕ}
    (hm : Fintype.card n = 2 * m) (hT : IsMaxTorusIdeal k _ I) :
    ∃ φ : CharLattice k I ≃+ (Fin m → ℤ), φ '' rootSet I hT.isTorus = (PhiD m : Set (Fin m → ℤ)) := by
  obtain ⟨E⟩ := nonempty_so_even_bialgEquiv hq hm
  exact exists_charLattice_equiv_of_bialgEquiv E (isMaxTorusIdeal_torusIdealD k m) (charEquivD k m)
    image_rootSet_qD hT

/-- `X(T) ≃ ℤ^m`, carrying the roots of `SO(q)`, `dim = 2m + 1`, to those of `B_m`, for every
`m ≥ 0`. -/
theorem exists_charLattice_equiv_so_odd (hq : q.IsNonsingular) {m : ℕ}
    (hm : Fintype.card n = 2 * m + 1) (hT : IsMaxTorusIdeal k _ I) :
    ∃ φ : CharLattice k I ≃+ (Fin m → ℤ), φ '' rootSet I hT.isTorus = (PhiB m : Set (Fin m → ℤ)) := by
  obtain ⟨E⟩ := nonempty_so_odd_bialgEquiv hq hm
  exact exists_charLattice_equiv_of_bialgEquiv E (isMaxTorusIdeal_torusIdealB k m) (charEquivB k m)
    image_rootSet_qB hT

/-- **`SO(q)` has type `D_m`**, `dim = 2m`, `m ≥ 2` (`D_2 = A_1 × A_1`). -/
theorem isOfDynkinType_so_even (hq : q.IsNonsingular) {m : ℕ} (hm : Fintype.card n = 2 * m)
    (hm2 : 2 ≤ m) (hT : IsMaxTorusIdeal k _ I) :
    IsOfDynkinType I (isReductive_so hq) hT (.D m) := by
  obtain ⟨E⟩ := nonempty_so_even_bialgEquiv hq hm
  exact isOfDynkinType_of_bialgEquiv E (isOfDynkinType_soD_two_le m hm2) _ hT

/-- **`SO(q)` has type `B_m`**, `dim = 2m + 1`, `m ≥ 1`. -/
theorem isOfDynkinType_so_odd (hq : q.IsNonsingular) {m : ℕ} (hm : Fintype.card n = 2 * m + 1)
    (hm1 : 1 ≤ m) (hT : IsMaxTorusIdeal k _ I) :
    IsOfDynkinType I (isReductive_so hq) hT (.B m) := by
  obtain ⟨E⟩ := nonempty_so_odd_bialgEquiv hq hm
  exact isOfDynkinType_of_bialgEquiv E (isOfDynkinType_soB k m hm1) _ hT

/-- `SO_2` has no roots: it is a torus. -/
theorem rootSet_so_two (hq : q.IsNonsingular) (hm : Fintype.card n = 2)
    (hT : IsMaxTorusIdeal k _ I) : rootSet I hT.isTorus = ∅ := by
  obtain ⟨φ, hφ⟩ := exists_charLattice_equiv_so_even hq (m := 1) hm hT
  rw [← Set.image_eq_empty (f := φ), hφ, Set.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨i, j, hij, -⟩ := mem_PhiD.1 (Finset.mem_coe.1 hv)
  exact hij (Subsingleton.elim i j)

/-- `SO_3` has type `A_1`. -/
theorem isOfDynkinType_so_three (hq : q.IsNonsingular) (hm : Fintype.card n = 3)
    (hT : IsMaxTorusIdeal k _ I) : IsOfDynkinType I (isReductive_so hq) hT (.A 1) :=
  (isOfDynkinType_so_odd hq (m := 1) hm le_rfl hT).relabel (Equiv.refl (Fin 1)) (by decide)

/-- `SO_6` has type `A_3`. -/
theorem isOfDynkinType_so_six (hq : q.IsNonsingular) (hm : Fintype.card n = 6)
    (hT : IsMaxTorusIdeal k _ I) : IsOfDynkinType I (isReductive_so hq) hT (.A 3) :=
  (isOfDynkinType_so_even hq (m := 3) hm (by norm_num) hT).relabel
    (show Fin 3 ≃ Fin 3 from Equiv.swap 0 1) (by decide)

end Orthogonal

end GroupScheme
end AlgebraicGeometry
