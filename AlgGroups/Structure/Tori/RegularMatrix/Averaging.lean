import AlgGroups.Structure.Tori.RegularMatrix.CharacterShift
import AlgGroups.Structure.Tori.RegularMatrix.Functions

/-! # The torus fixed subspace surjects onto the quotient by the Lie algebra -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {n : Type} [Fintype n] [DecidableEq n]
  (m : GLHopf k n →ₐc[k] A) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "Mat" => Matrix n n k
local notation "T" => (A ⧸ I)
local notation "V" => killSubgroup (k := k) I
local notation "inc" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

omit [Algebra.FiniteType k A] [IsDomain (A ⧸ I)] in
private theorem exists_average (ht : IsTorus k (Spec[k] T)) :
    ∃ L : T →ₗ[k] k, L 1 = 1 ∧
      ∀ t : WithConv (T →ₐ[k] k), ∀ a, L (leftTransAlgHom t a) = L a := by
  classical
  let f : CharLattice k I → k := fun x => if x = 0 then 1 else 0
  let e := torusCharEquiv I ht
  let L := functional I ht f
  have hz : L 1 = 1 := (functional_char I ht f 0).trans (by simp [f])
  refine ⟨L,hz,fun t a => ?_⟩
  obtain ⟨p,rfl⟩ : ∃ p,e.symm p = a := e.symm.surjective a
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add]
  | single x r =>
    have hx : e.symm (AddMonoidAlgebra.single x r) = r • (Additive.toMul x).val := by
      apply (show Function.Injective e from e.injective)
      rw [BialgEquiv.apply_symm_apply,map_smul,show e _ = _ from
        torusCharEquiv_groupLike I ht (Additive.toMul x),
        AddMonoidAlgebra.smul_single,smul_eq_mul,mul_one]
      rfl
    rw [hx,map_smul,map_smul,map_smul]
    by_cases h : x = 0
    · subst x
      change r • L (leftTransAlgHom t 1) = r • L 1
      rw [map_one]
    have he : leftTransAlgHom t (Additive.toMul x).val =
        t.ofConv (Additive.toMul x).val • (Additive.toMul x).val := by
      rw [← AlgHom.toLinearMap_apply,leftTransAlgHom_toLinearMap,LinearMap.comp_apply,
        LinearMap.comp_apply,(Additive.toMul x).isGroupLikeElem_val.comul_eq_tmul_self]
      simp
    have hl : L (Additive.toMul x).val = 0 := (functional_char I ht f _).trans (by simp [f,h])
    rw [he,map_smul,hl,smul_zero]

private theorem average_fixed (L : T →ₗ[k] k)
    (hl : ∀ t : WithConv (T →ₐ[k] k), ∀ a, L (leftTransAlgHom t a) = L a)
    (X : Mat) (Z : Matrix n n T)
    (hz : ∀ t : WithConv (T →ₐ[k] k), Z.map t.ofConv = act m (inc t) X)
    (g : Pt) (hg : g ∈ V) : act m g (Z.map L) = Z.map L := by
  obtain ⟨t,rfl⟩ := exists_kPointsPullHom_mk_eq I ((mem_killSubgroup_iff _ _).mp hg)
  ext i j
  let φ : Mat →ₗ[k] k := {
    toFun := fun Y => act m (inc t) Y i j
    map_add' := fun x y => by rw [map_add]; rfl
    map_smul' := fun a x => by rw [map_smul]; rfl }
  have he : linearEntry φ Z = leftTransAlgHom t (Z i j) := by
    apply eq_of_forall_point (k := k)
    intro s
    rw [← AlgHom.toLinearMap_apply,linearEntry_spec]
    change φ (Z.map s.ofConv) = (s.ofConv.comp (leftTransAlgHom t)) (Z i j)
    rw [hz,comp_leftTransAlgHom]
    change act m (inc t) (act m (inc s) X) i j = Z.map (t*s).ofConv i j
    rw [hz,map_mul,act_mul]
  change φ (Z.map L) = L (Z i j)
  rw [← linearEntry_spec,he,hl]

theorem fixed_plus_tangent (ht : IsTorus k (Spec[k] T)) {X : Mat} (hx : X ∈ space m) :
    ∃ Y ∈ fixed m V, ∃ x, X = Y + tangent m x := by
  obtain ⟨L,h1,hl⟩ := exists_average I ht
  let Z := (orbit m X).map (Ideal.Quotient.mk I)
  have hz (t : WithConv (T →ₐ[k] k)) : Z.map t.ofConv = act m (inc t) X :=
    eval_orbit m X (inc t)
  let B := Z - X.map (algebraMap k T)
  have hB (ℓ : T →ₗ[k] k) (hℓ : ℓ 1 = 1) : B.map ℓ = Z.map ℓ - X := by
    ext i j
    change ℓ (Z i j - algebraMap k T (X i j)) = ℓ (Z i j) - X i j
    rw [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,hℓ,smul_eq_mul,mul_one]
  have h : Z.map L - X ∈ LinearMap.range (tangent m) := by
    rw [← hB L h1]
    apply map_mem_of_points
    intro g
    change B.map g.toLinearMap ∈ _
    rw [hB _ (map_one g)]
    change Z.map (toConv g).ofConv - X ∈ _
    rw [hz]
    exact hx _
  obtain ⟨x,hx'⟩ := h
  have hY : Z.map L ∈ space m := by
    rw [← sub_add_cancel (Z.map L) X,← hx']
    exact (space m).add_mem (tangent_mem m x) hx
  exact ⟨Z.map L,⟨hY,average_fixed m I L hl X Z hz⟩,-x,by rw [map_neg,hx',neg_sub,
    add_sub_cancel]⟩

end AlgebraicGeometry.GroupScheme.StableTorus
