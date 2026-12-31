import AlgGroups.Foundations.Algebra.RationalImage
import AlgGroups.Structure.Tori.RegularMatrix.Functions

/-! # Galois fixed matrices in a dominant family over an infinite field -/

open AlgebraicGeometry WithConv Polynomial
open scoped Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k : Type u} [Field k] {n : Type} [Fintype n]
local notation "Mat" => Matrix n n k

private theorem coordinates (W : Submodule k Mat) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → n × n),
      Function.Bijective (fun X : W => fun i => X.val (a i).1 (a i).2) := by
  classical
  let e : n × n → Module.Dual k W :=
    fun p => Matrix.entryLinearMap k k p.1 p.2 ∘ₗ W.subtype
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' k e
  have hz : (Submodule.span k (Set.range e)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hX
    rw [Submodule.mem_bot]
    apply Subtype.ext
    ext i j
    exact (Submodule.mem_dualCoannihilator X).mp hX _ (Submodule.subset_span ⟨(i,j),rfl⟩)
  have ht : Submodule.span k (Set.range (e ∘ a)) = ⊤ := by
    rw [hspan,← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span k (Set.range e)),hz,
      Submodule.dualAnnihilator_bot]
  let b := Module.Basis.mk hli ht.ge
  have := Finite.of_injective a ha
  refine ⟨κ,Fintype.ofFinite κ,a,?_,?_⟩
  · intro X Y h
    apply (Module.evalEquiv k W).injective
    apply b.ext
    intro i
    rw [show b i = e (a i) from Module.Basis.mk_apply _ _ _]
    exact congrFun h i
  · intro x
    obtain ⟨X,hX⟩ := (Module.evalEquiv k W).surjective (b.constr k x)
    refine ⟨X,funext fun i => ?_⟩
    have he := (congrArg (fun g : Module.Dual k (Module.Dual k W) => g (b i)) hX).trans
      (b.constr_basis k x i)
    rw [show b i = e (a i) from Module.Basis.mk_apply _ _ _] at he
    exact he

variable [IsAlgClosed k] {R : Type u} [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [IsDomain R]

theorem rational_matrix (F : Type u) [Field F] [Algebra F k] [Infinite F]
    (W : Submodule k Mat) (hs : ∀ γ : k ≃ₐ[F] k, ∀ X ∈ W, γ.mapMatrix X ∈ W)
    (Z : Matrix n n R) (hw : ∀ z : R →ₐ[k] k, Z.map z ∈ W)
    (D : Mat) (h : ∀ Y ∈ W, ∃ U : Matrix n n k[X], U.map (evalRingHom 0) = Y ∧
      ∀ s : k, ∃ z : R →ₐ[k] k, D + s • U.map (evalRingHom s) = Z.map z)
    (r : R) (hr : r ≠ 0) :
    ∃ z : R →ₐ[k] k, z r ≠ 0 ∧ ∀ γ : k ≃ₐ[F] k, γ.mapMatrix (Z.map z) = Z.map z := by
  obtain ⟨κ,_,a,ha⟩ := coordinates W
  let f := fun i => Z (a i).1 (a i).2
  let d := fun i => D (a i).1 (a i).2
  have hv : ∀ x : κ → k, ∃ v : κ → k[X],
      (∀ i, (v i).coeff 0 = d i) ∧ (∀ i, (v i).coeff 1 = x i) ∧
      ∀ s : k, ∃ z : R →ₐ[k] k, ∀ i, (v i).eval s = z (f i) := by
    intro x
    obtain ⟨Y,rfl⟩ := ha.2 x
    obtain ⟨U,hU,hu⟩ := h Y Y.property
    refine ⟨fun i => C (d i) + X * U (a i).1 (a i).2,?_,?_,fun s => ?_⟩
    · intro i
      simp
    · intro i
      dsimp only
      rw [coeff_add,coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0),zero_add,coeff_X_mul,coeff_zero_eq_eval_zero,← hU]
      rfl
    obtain ⟨z,hz⟩ := hu s
    refine ⟨z,fun i => ?_⟩
    dsimp only
    rw [eval_add,eval_C,eval_mul,eval_X]
    exact congrArg (fun X : Mat => X (a i).1 (a i).2) hz
  obtain ⟨z,hz,he⟩ := rational_in_image F f d hv r hr
  refine ⟨z,hz,fun γ => ?_⟩
  exact congrArg Subtype.val (ha.1 (a₁ := ⟨_,hs γ _ (hw z)⟩) (a₂ := ⟨_,hw z⟩)
    (funext fun i => by
      change γ (z (f i)) = z (f i)
      obtain ⟨y,hy⟩ := he i
      rw [← hy,γ.commutes]))

end AlgebraicGeometry.GroupScheme.StableTorus
