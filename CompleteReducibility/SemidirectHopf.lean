import AlgGroups.Structure.LinearlyReductive
import AlgGroups.Structure.UnipotentRadicalParabolic
import AlgGroups.Structure.SolvableTori

/-!
# Semidirect products of affine algebraic groups

Let `S = Spec B` act on `G = Spec A` by automorphisms, all reduced and of finite type over `k = k̄`. The semidirect product `G ⋊ S` is constructed as an affine
algebraic group, with coordinate ring `A ⊗ B`. The Hopf algebra axioms are checked on `k`-points.

* `hopfAlgebraOfPoints`: a Hopf algebra structure on a reduced algebra of finite type, from algebra maps which define a group structure on the `k`-points.
* `SemidirectRing hα`: the ring `A ⊗ B` with the Hopf algebra structure of `G ⋊ S`, where `(g, s) (h, t) = (g (s · h), s t)`.
* `semiPt g s`: the point `(g, s)`, with `semiPt_mul`, `semiPt_one`, `exists_semiPt`.
* `semiInl`, `semiInr`, `semiProj`: the comorphisms of `G → G ⋊ S`, `S → G ⋊ S` and `G ⋊ S → S`.
* `isReductive_of_extension`: an extension of a reductive group by a reductive group is reductive; the groups may be disconnected.
* `isReductive_semidirect`: `G ⋊ S` is reductive if `G` and `S` are.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Hopf algebras from groups of points -/

section Points

/-- Algebra maps into a reduced algebra of finite type are determined by the `k`-points. -/
theorem algHom_ext_of_forall_points {E F : Type u} [CommRing E] [Algebra k E] [CommRing F] [Algebra k F] [Algebra.FiniteType k F] [_root_.IsReduced F]
    {f g : E →ₐ[k] F} (h : ∀ p : F →ₐ[k] k, p.comp f = p.comp g) : f = g := by
  apply AlgHom.ext; intro a
  rw [← sub_eq_zero]
  exact (isNilpotent_of_forall_algHom_eq_zero (k := k) fun p => by rw [map_sub, sub_eq_zero]; exact AlgHom.congr_fun (h p) a).eq_zero

omit [IsAlgClosed k] in
/-- The points of a tensor product are pairs of points. -/
lemma exists_lift_eq {E F : Type u} [CommRing E] [Algebra k E] [CommRing F] [Algebra k F] (h : E ⊗[k] F →ₐ[k] k) :
    ∃ (p : E →ₐ[k] k) (q : F →ₐ[k] k), h = Algebra.TensorProduct.lift p q fun _ _ => Commute.all _ _ :=
  ⟨h.comp Algebra.TensorProduct.includeLeft, h.comp Algebra.TensorProduct.includeRight, by ext <;> simp⟩

variable {E : Type u} [CommRing E] [Algebra k E]

/-- The product of two points defined by a comultiplication. -/
noncomputable def ptMul (Δ : E →ₐ[k] E ⊗[k] E) (p q : E →ₐ[k] k) : E →ₐ[k] k := (Algebra.TensorProduct.lift p q fun _ _ => Commute.all _ _).comp Δ

variable [Algebra.FiniteType k E] [_root_.IsReduced E]

/-- A Hopf algebra structure from algebra maps which define a group structure on the `k`-points. -/
noncomputable abbrev bialgebraOfPoints (Δ : E →ₐ[k] E ⊗[k] E) (ε : E →ₐ[k] k)
    (hassoc : ∀ p q r, ptMul Δ (ptMul Δ p q) r = ptMul Δ p (ptMul Δ q r)) (hone : ∀ p, ptMul Δ ε p = p) (hone' : ∀ p, ptMul Δ p ε = p) : Bialgebra k E :=
  have _ : Algebra.FiniteType k (E ⊗[k] E) := algebraFiniteType_tensorProduct (k := k)
  have _ : _root_.IsReduced (E ⊗[k] E) := isReduced_tensorProduct_of_isAlgClosed
  have _ : Algebra.FiniteType k (E ⊗[k] (E ⊗[k] E)) := algebraFiniteType_tensorProduct (k := k)
  have _ : _root_.IsReduced (E ⊗[k] (E ⊗[k] E)) := isReduced_tensorProduct_of_isAlgClosed
  have _ : Algebra.FiniteType k (k ⊗[k] E) := algebraFiniteType_tensorProduct (k := k)
  have _ : _root_.IsReduced (k ⊗[k] E) := isReduced_tensorProduct_of_isAlgClosed
  have _ : Algebra.FiniteType k (E ⊗[k] k) := algebraFiniteType_tensorProduct (k := k)
  have _ : _root_.IsReduced (E ⊗[k] k) := isReduced_tensorProduct_of_isAlgClosed
  Bialgebra.ofAlgHom Δ ε
    (algHom_ext_of_forall_points fun h => by
      obtain ⟨p, h', rfl⟩ := exists_lift_eq h
      obtain ⟨q, r, rfl⟩ := exists_lift_eq h'
      have h1 : ((Algebra.TensorProduct.lift p (Algebra.TensorProduct.lift q r fun _ _ => Commute.all _ _) fun _ _ => Commute.all _ _).comp
          (Algebra.TensorProduct.assoc k k k E E E).toAlgHom).comp (Algebra.TensorProduct.map Δ (.id k E)) =
          Algebra.TensorProduct.lift (ptMul Δ p q) r fun _ _ => Commute.all _ _ := by
        have h2 : (Algebra.TensorProduct.lift p (Algebra.TensorProduct.lift q r fun _ _ => Commute.all _ _) fun _ _ => Commute.all _ _).comp
            (Algebra.TensorProduct.assoc k k k E E E).toAlgHom =
            Algebra.TensorProduct.lift (Algebra.TensorProduct.lift p q fun _ _ => Commute.all _ _) r fun _ _ => Commute.all _ _ := by
          ext
          · simp
          · simp
          · simp [Algebra.TensorProduct.one_def]
        rw [h2]
        apply Algebra.TensorProduct.ext'
        intro a b
        simp [ptMul]
      have h3 : (Algebra.TensorProduct.lift p (Algebra.TensorProduct.lift q r fun _ _ => Commute.all _ _) fun _ _ => Commute.all _ _).comp
          (Algebra.TensorProduct.map (.id k E) Δ) = Algebra.TensorProduct.lift p (ptMul Δ q r) fun _ _ => Commute.all _ _ := by
        apply Algebra.TensorProduct.ext'
        intro a b
        simp [ptMul]
      rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, h1, ← AlgHom.comp_assoc, h3]
      exact hassoc p q r)
    (algHom_ext_of_forall_points fun h => by
      obtain ⟨e, p, rfl⟩ := exists_lift_eq h
      obtain rfl : e = AlgHom.id k k := Subsingleton.elim _ _
      have h1 : (Algebra.TensorProduct.lift (AlgHom.id k k) p fun _ _ => Commute.all _ _).comp (Algebra.TensorProduct.map ε (.id k E)) =
          Algebra.TensorProduct.lift ε p fun _ _ => Commute.all _ _ := by
        apply Algebra.TensorProduct.ext'
        intro a b
        simp
      rw [← AlgHom.comp_assoc, h1]
      refine (hone p).trans ?_
      ext a
      simp)
    (algHom_ext_of_forall_points fun h => by
      obtain ⟨p, e, rfl⟩ := exists_lift_eq h
      obtain rfl : e = AlgHom.id k k := Subsingleton.elim _ _
      have h1 : (Algebra.TensorProduct.lift p (AlgHom.id k k) fun _ _ => Commute.all _ _).comp (Algebra.TensorProduct.map (.id k E) ε) =
          Algebra.TensorProduct.lift p ε fun _ _ => Commute.all _ _ := by
        apply Algebra.TensorProduct.ext'
        intro a b
        simp
      rw [← AlgHom.comp_assoc, h1]
      refine (hone' p).trans ?_
      ext a
      simp)

/-- A Hopf algebra structure on a reduced algebra of finite type, from algebra maps `Δ`, `ε`, `σ` which define a group structure on the `k`-points. -/
noncomputable abbrev hopfAlgebraOfPoints (Δ : E →ₐ[k] E ⊗[k] E) (ε : E →ₐ[k] k) (σ : E →ₐ[k] E)
    (hassoc : ∀ p q r, ptMul Δ (ptMul Δ p q) r = ptMul Δ p (ptMul Δ q r)) (hone : ∀ p, ptMul Δ ε p = p) (hone' : ∀ p, ptMul Δ p ε = p)
    (hinv : ∀ p : E →ₐ[k] k, ptMul Δ (p.comp σ) p = ε) (hinv' : ∀ p : E →ₐ[k] k, ptMul Δ p (p.comp σ) = ε) : HopfAlgebra k E :=
  letI := bialgebraOfPoints Δ ε hassoc hone hone'
  HopfAlgebra.ofAlgHom σ
    (algHom_ext_of_forall_points fun p => by
      rw [← AlgHom.comp_assoc]
      have h1 : p.comp (Algebra.TensorProduct.lift σ (.id k E) fun _ => Commute.all _) = Algebra.TensorProduct.lift (p.comp σ) p fun _ _ => Commute.all _ _ := by
        apply Algebra.TensorProduct.ext'
        intro a b
        exact (congrArg p (Algebra.TensorProduct.lift_tmul σ (AlgHom.id k E) (fun _ _ => Commute.all _ _) a b)).trans (map_mul p _ _)
      rw [h1]
      refine (hinv p).trans ?_
      ext a
      change ε a = p (algebraMap k E (ε a))
      rw [AlgHom.commutes]; rfl)
    (algHom_ext_of_forall_points fun p => by
      rw [← AlgHom.comp_assoc]
      have h1 : p.comp (Algebra.TensorProduct.lift (.id k E) σ fun _ _ => Commute.all _ _) = Algebra.TensorProduct.lift p (p.comp σ) fun _ _ => Commute.all _ _ := by
        apply Algebra.TensorProduct.ext'
        intro a b
        exact (congrArg p (Algebra.TensorProduct.lift_tmul (AlgHom.id k E) σ (fun _ _ => Commute.all _ _) a b)).trans (map_mul p _ _)
      rw [h1]
      refine (hinv' p).trans ?_
      ext a
      change ε a = p (algebraMap k E (ε a))
      rw [AlgHom.commutes]; rfl)

end Points

/-! ### The semidirect product -/

section Semidirect

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {α : A →ₐ[k] B ⊗[k] A}

/-- The coordinate ring `A ⊗ B` of the semidirect product `G ⋊ S`. -/
def SemidirectRing (_ : IsActionByAutomorphisms α) : Type u := A ⊗[k] B

variable (hα : IsActionByAutomorphisms α)

noncomputable instance : CommRing (SemidirectRing hα) := inferInstanceAs (CommRing (A ⊗[k] B))
noncomputable instance : Algebra k (SemidirectRing hα) := inferInstanceAs (Algebra k (A ⊗[k] B))

instance [Algebra.FiniteType k A] [Algebra.FiniteType k B] : Algebra.FiniteType k (SemidirectRing hα) :=
  algebraFiniteType_tensorProduct (k := k) (A := A) (B := B)

instance [Algebra.FiniteType k A] [_root_.IsReduced A] [_root_.IsReduced B] : _root_.IsReduced (SemidirectRing hα) :=
  isReduced_tensorProduct_of_isAlgClosed (k := k) (A := A) (B := B)

/-- The inclusion `A → A ⊗ B`. -/
noncomputable def semiL : A →ₐ[k] SemidirectRing hα := (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)

/-- The inclusion `B → A ⊗ B`. -/
noncomputable def semiR : B →ₐ[k] SemidirectRing hα := (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)

/-- The point `(g, s)`, as an algebra map. -/
noncomputable def semiHom (g : WithConv (A →ₐ[k] k)) (s : WithConv (B →ₐ[k] k)) : SemidirectRing hα →ₐ[k] k :=
  (Algebra.TensorProduct.lift g.ofConv s.ofConv fun _ _ => Commute.all _ _ : A ⊗[k] B →ₐ[k] k)

/-- An algebra map from `A ⊗ B`. -/
noncomputable def semiLift {R : Type u} [CommRing R] [Algebra k R] (f : A →ₐ[k] R) (g : B →ₐ[k] R) : SemidirectRing hα →ₐ[k] R :=
  (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _ : A ⊗[k] B →ₐ[k] R)

omit [IsAlgClosed k] in
lemma semiHom_ext {R : Type u} [CommRing R] [Algebra k R] {f g : SemidirectRing hα →ₐ[k] R} (h1 : f.comp (semiL hα) = g.comp (semiL hα))
    (h2 : f.comp (semiR hα) = g.comp (semiR hα)) : f = g :=
  Algebra.TensorProduct.ext (R := k) (S := k) (A := A) (B := B) h1 h2

omit [IsAlgClosed k] in
@[simp] lemma semiHom_comp_semiL (g : WithConv (A →ₐ[k] k)) (s : WithConv (B →ₐ[k] k)) : (semiHom hα g s).comp (semiL hα) = g.ofConv :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _

omit [IsAlgClosed k] in
@[simp] lemma semiHom_comp_semiR (g : WithConv (A →ₐ[k] k)) (s : WithConv (B →ₐ[k] k)) : (semiHom hα g s).comp (semiR hα) = s.ofConv :=
  Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => Commute.all _ _

omit [IsAlgClosed k] in
@[simp] lemma semiLift_comp_semiL {R : Type u} [CommRing R] [Algebra k R] (f : A →ₐ[k] R) (g : B →ₐ[k] R) : (semiLift hα f g).comp (semiL hα) = f :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _

omit [IsAlgClosed k] in
@[simp] lemma semiLift_comp_semiR {R : Type u} [CommRing R] [Algebra k R] (f : A →ₐ[k] R) (g : B →ₐ[k] R) : (semiLift hα f g).comp (semiR hα) = g :=
  Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => Commute.all _ _

omit [IsAlgClosed k] in
lemma exists_semiHom (p : SemidirectRing hα →ₐ[k] k) : ∃ g s, p = semiHom hα g s :=
  ⟨toConv (p.comp (semiL hα)), toConv (p.comp (semiR hα)), semiHom_ext hα (by simp) (by simp)⟩

/-- The comultiplication of `G ⋊ S`: `(g, s) (h, t) = (g (s · h), s t)`. -/
noncomputable def semiComul : SemidirectRing hα →ₐ[k] SemidirectRing hα ⊗[k] SemidirectRing hα :=
  semiLift hα
    ((Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft.comp (semiL hα))
      ((Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft.comp (semiR hα)) (Algebra.TensorProduct.includeRight.comp (semiL hα))
        fun _ _ => Commute.all _ _).comp α) fun _ _ => Commute.all _ _).comp (Bialgebra.comulAlgHom k A))
    ((Algebra.TensorProduct.map (semiR hα) (semiR hα)).comp (Bialgebra.comulAlgHom k B))

/-- The antipode of `G ⋊ S`: `(g, s)⁻¹ = (s⁻¹ · g⁻¹, s⁻¹)`. -/
noncomputable def semiAntipode : SemidirectRing hα →ₐ[k] SemidirectRing hα :=
  semiLift hα
    ((Algebra.TensorProduct.lift ((semiR hα).comp (HopfAlgebra.antipodeAlgHom k B)) ((semiL hα).comp (HopfAlgebra.antipodeAlgHom k A))
      fun _ _ => Commute.all _ _).comp α)
    ((semiR hα).comp (HopfAlgebra.antipodeAlgHom k B))

omit [IsAlgClosed k] in
lemma ofConv_mul_eq {D : Type u} [CommRing D] [HopfAlgebra k D] (x y : WithConv (D →ₐ[k] k)) :
    (x * y).ofConv = (Algebra.TensorProduct.lift x.ofConv y.ofConv fun _ _ => Commute.all _ _).comp (Bialgebra.comulAlgHom k D) := by
  rw [AlgHom.convMul_def]
  change ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map x.ofConv y.ofConv)).comp _ = _
  congr 1
  apply Algebra.TensorProduct.ext'
  intro a b
  simp

omit [IsAlgClosed k] in
lemma ptMul_semiHom (g h : WithConv (A →ₐ[k] k)) (s t : WithConv (B →ₐ[k] k)) :
    ptMul (semiComul hα) (semiHom hα g s) (semiHom hα h t) = semiHom hα (g * actPt α s h) (s * t) := by
  apply semiHom_ext hα
  · rw [ptMul, AlgHom.comp_assoc, semiComul, semiLift_comp_semiL, semiHom_comp_semiL, ofConv_mul_eq, ← AlgHom.comp_assoc]
    congr 1
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro a
      have h5 := AlgHom.congr_fun (semiHom_comp_semiL hα g s) a
      rw [AlgHom.comp_apply] at h5
      simp [h5]
    · have h1 : (Algebra.TensorProduct.lift (semiHom hα g s) (semiHom hα h t) fun _ _ => Commute.all _ _).comp
          (Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft.comp (semiR hα)) (Algebra.TensorProduct.includeRight.comp (semiL hα))
            fun _ _ => Commute.all _ _) = Algebra.TensorProduct.lift s.ofConv h.ofConv fun _ _ => Commute.all _ _ := by
        apply Algebra.TensorProduct.ext'
        intro b a
        have h2 := AlgHom.congr_fun (semiHom_comp_semiR hα g s) b
        have h3 := AlgHom.congr_fun (semiHom_comp_semiL hα h t) a
        simp only [AlgHom.comp_apply] at h2 h3
        simp [h2, h3]
      apply AlgHom.ext; intro a
      have h4 := AlgHom.congr_fun h1 (α a)
      simpa [actPt] using h4
  · rw [ptMul, AlgHom.comp_assoc, semiComul, semiLift_comp_semiR, semiHom_comp_semiR, ofConv_mul_eq, ← AlgHom.comp_assoc]
    congr 1
    apply Algebra.TensorProduct.ext'
    intro a b
    have h2 := AlgHom.congr_fun (semiHom_comp_semiR hα g s) a
    have h3 := AlgHom.congr_fun (semiHom_comp_semiR hα h t) b
    simp only [AlgHom.comp_apply] at h2 h3
    simp [h2, h3]

omit [IsAlgClosed k] in
lemma ofConv_inv_eq {D : Type u} [CommRing D] [HopfAlgebra k D] (x : WithConv (D →ₐ[k] k)) :
    (x⁻¹).ofConv = x.ofConv.comp (HopfAlgebra.antipodeAlgHom k D) := rfl

omit [IsAlgClosed k] in
lemma semiHom_comp_antipode (g : WithConv (A →ₐ[k] k)) (s : WithConv (B →ₐ[k] k)) :
    (semiHom hα g s).comp (semiAntipode hα) = semiHom hα (actPt α s⁻¹ g⁻¹) s⁻¹ := by
  apply semiHom_ext hα
  · rw [AlgHom.comp_assoc, semiAntipode, semiLift_comp_semiL, semiHom_comp_semiL, ← AlgHom.comp_assoc]
    change _ = (Algebra.TensorProduct.lift _ _ _).comp α
    congr 1
    apply Algebra.TensorProduct.ext'
    intro b a
    have h2 := AlgHom.congr_fun (semiHom_comp_semiR hα g s) (HopfAlgebra.antipodeAlgHom k B b)
    have h3 := AlgHom.congr_fun (semiHom_comp_semiL hα g s) (HopfAlgebra.antipodeAlgHom k A a)
    simp only [AlgHom.comp_apply] at h2 h3
    rw [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_mul, AlgHom.comp_apply, AlgHom.comp_apply, h2, h3]
    rfl
  · rw [AlgHom.comp_assoc, semiAntipode, semiLift_comp_semiR, semiHom_comp_semiR, ← AlgHom.comp_assoc, semiHom_comp_semiR]
    rfl

omit [IsAlgClosed k] in
include hα in
lemma actPt_one (s : WithConv (B →ₐ[k] k)) : actPt α s (1 : WithConv (A →ₐ[k] k)) = 1 := map_one (hα.actHom s)

variable [Algebra.FiniteType k A] [_root_.IsReduced A] [Algebra.FiniteType k B] [_root_.IsReduced B]

/-- The Hopf algebra structure of `G ⋊ S`. -/
noncomputable instance : HopfAlgebra k (SemidirectRing hα) :=
  hopfAlgebraOfPoints (semiComul hα) (semiHom hα 1 1) (semiAntipode hα)
    (fun p q r => by
      obtain ⟨g, s, rfl⟩ := exists_semiHom hα p
      obtain ⟨h, t, rfl⟩ := exists_semiHom hα q
      obtain ⟨l, w, rfl⟩ := exists_semiHom hα r
      simp only [ptMul_semiHom, hα.act_mul, hα.mul_act, mul_assoc])
    (fun p => by
      obtain ⟨g, s, rfl⟩ := exists_semiHom hα p
      rw [ptMul_semiHom, hα.one_act, one_mul, one_mul])
    (fun p => by
      obtain ⟨g, s, rfl⟩ := exists_semiHom hα p
      rw [ptMul_semiHom, actPt_one hα, mul_one, mul_one])
    (fun p => by
      obtain ⟨g, s, rfl⟩ := exists_semiHom hα p
      rw [semiHom_comp_antipode, ptMul_semiHom, ← hα.act_mul, inv_mul_cancel, inv_mul_cancel, actPt_one hα])
    (fun p => by
      obtain ⟨g, s, rfl⟩ := exists_semiHom hα p
      rw [semiHom_comp_antipode, ptMul_semiHom, ← hα.mul_act, mul_inv_cancel, hα.one_act, mul_inv_cancel])

/-- The point `(g, s)` of `G ⋊ S`. -/
noncomputable def semiPt (g : WithConv (A →ₐ[k] k)) (s : WithConv (B →ₐ[k] k)) : WithConv (SemidirectRing hα →ₐ[k] k) := toConv (semiHom hα g s)

lemma semiPt_mul (g h : WithConv (A →ₐ[k] k)) (s t : WithConv (B →ₐ[k] k)) :
    semiPt hα g s * semiPt hα h t = semiPt hα (g * actPt α s h) (s * t) := by
  apply WithConv.ofConv_injective
  rw [ofConv_mul_eq]
  exact ptMul_semiHom hα g h s t

lemma semiPt_one : semiPt hα 1 1 = 1 := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] [Algebra.FiniteType k B] [_root_.IsReduced B] in
lemma exists_semiPt (p : WithConv (SemidirectRing hα →ₐ[k] k)) : ∃ g s, p = semiPt hα g s := by
  obtain ⟨g, s, h⟩ := exists_semiHom hα p.ofConv
  exact ⟨g, s, WithConv.ofConv_injective h⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] [Algebra.FiniteType k B] [_root_.IsReduced B] in
lemma semiPt_injective {g h : WithConv (A →ₐ[k] k)} {s t : WithConv (B →ₐ[k] k)} (e : semiPt hα g s = semiPt hα h t) : g = h ∧ s = t := by
  have e' : semiHom hα g s = semiHom hα h t := congrArg WithConv.ofConv e
  constructor
  · apply WithConv.ofConv_injective; rw [← semiHom_comp_semiL hα g s, e', semiHom_comp_semiL]
  · apply WithConv.ofConv_injective; rw [← semiHom_comp_semiR hα g s, e', semiHom_comp_semiR]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] [Algebra.FiniteType k B] [_root_.IsReduced B] in
lemma semiInl_aux (g : WithConv (A →ₐ[k] k)) :
    toConv (g.ofConv.comp (semiLift hα (.id k A) ((Algebra.ofId k A).comp (Bialgebra.counitAlgHom k B)))) = semiPt hα g 1 := by
  apply WithConv.ofConv_injective
  apply semiHom_ext hα
  · refine (AlgHom.comp_assoc _ _ _).trans ?_
    rw [semiLift_comp_semiL]
    exact (semiHom_comp_semiL hα g 1).symm
  · refine (AlgHom.comp_assoc _ _ _).trans ?_
    rw [semiLift_comp_semiR]
    refine Eq.trans ?_ (semiHom_comp_semiR hα g 1).symm
    apply AlgHom.ext; intro b
    exact AlgHom.commutes g.ofConv _

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] [Algebra.FiniteType k B] [_root_.IsReduced B] in
lemma semiInr_aux (s : WithConv (B →ₐ[k] k)) :
    toConv (s.ofConv.comp (semiLift hα ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k A)) (.id k B))) = semiPt hα 1 s := by
  apply WithConv.ofConv_injective
  apply semiHom_ext hα
  · refine (AlgHom.comp_assoc _ _ _).trans ?_
    rw [semiLift_comp_semiL]
    refine Eq.trans ?_ (semiHom_comp_semiL hα 1 s).symm
    apply AlgHom.ext; intro b
    exact AlgHom.commutes s.ofConv _
  · refine (AlgHom.comp_assoc _ _ _).trans ?_
    rw [semiLift_comp_semiR]
    exact (semiHom_comp_semiR hα 1 s).symm

/-- The comorphism of `G → G ⋊ S`. -/
noncomputable def semiInl : SemidirectRing hα →ₐc[k] A :=
  mkBialgHom_of_kPoints_isMonHom (semiLift hα (.id k A) ((Algebra.ofId k A).comp (Bialgebra.counitAlgHom k B)))
    (by rw [semiInl_aux hα 1, ← semiPt_one hα])
    (fun x y => by
      rw [semiInl_aux, semiInl_aux, semiInl_aux]
      change _ = semiPt hα x 1 * semiPt hα y 1
      rw [semiPt_mul, hα.one_act, mul_one])

/-- The comorphism of `S → G ⋊ S`. -/
noncomputable def semiInr : SemidirectRing hα →ₐc[k] B :=
  mkBialgHom_of_kPoints_isMonHom (semiLift hα ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k A)) (.id k B))
    (by rw [semiInr_aux hα 1, ← semiPt_one hα])
    (fun x y => by
      rw [semiInr_aux, semiInr_aux, semiInr_aux]
      change _ = semiPt hα 1 x * semiPt hα 1 y
      rw [semiPt_mul, actPt_one hα, mul_one])

/-- The comorphism of `G ⋊ S → S`. -/
noncomputable def semiProj : B →ₐc[k] SemidirectRing hα :=
  mkBialgHom_of_kPoints_isMonHom (semiR hα)
    (by
      rw [← semiPt_one hα]; apply WithConv.ofConv_injective
      exact semiHom_comp_semiR hα 1 1)
    (fun x y => by
      obtain ⟨g, s, rfl⟩ := exists_semiPt hα x
      obtain ⟨h, t, rfl⟩ := exists_semiPt hα y
      rw [semiPt_mul]
      have e : ∀ g s, toConv ((semiPt hα g s).ofConv.comp (semiR hα)) = s := fun g s => WithConv.ofConv_injective (semiHom_comp_semiR hα g s)
      rw [e, e, e])

lemma kPointsPullHom_semiInl (g : WithConv (A →ₐ[k] k)) : kPointsPullHom (k := k) (semiInl hα) g = semiPt hα g 1 := semiInl_aux hα g

lemma kPointsPullHom_semiInr (s : WithConv (B →ₐ[k] k)) : kPointsPullHom (k := k) (semiInr hα) s = semiPt hα 1 s := semiInr_aux hα s

lemma kPointsPullHom_semiProj (g : WithConv (A →ₐ[k] k)) (s : WithConv (B →ₐ[k] k)) : kPointsPullHom (k := k) (semiProj hα) (semiPt hα g s) = s :=
  WithConv.ofConv_injective (semiHom_comp_semiR hα g s)

lemma semiInl_surjective : Function.Surjective (semiInl hα) := fun a => ⟨semiL hα a, AlgHom.congr_fun (semiLift_comp_semiL hα _ _) a⟩

end Semidirect

/-! ### Extensions of reductive groups -/

/-- **An extension of reductive groups is reductive.** Let `1 → N → E → S → 1` be given by a surjection `f : D → A` and a map `p : B → D`, exact at `E` and `S`
on `k`-points. If `N` and `S` are reductive then so is `E`. The groups may be disconnected. -/
theorem isReductive_of_extension {A B D : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B] [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D] [_root_.IsReduced D]
    (f : D →ₐc[k] A) (hf : Function.Surjective f) (p : B →ₐc[k] D) (hp : Function.Surjective (kPointsPullHom (k := k) p))
    (hexact : ∀ x : WithConv (D →ₐ[k] k), kPointsPullHom (k := k) p x = 1 → ∃ y, kPointsPullHom (k := k) f y = x)
    (hA : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hB : IsReductive k ((Spec ↧B).asOver (Spec ↧k))) :
    IsReductive k ((Spec ↧D).asOver (Spec ↧k)) := by
  set R := unipotentRadicalIdeal k D with hR
  obtain ⟨hdom, hnorm, hunip, -⟩ := unipotentRadical_spec (k := k) (A := D)
  have hdomR : IsDomain (D ⧸ R) := hdom
  have hRP : R.IsPrime := (Ideal.Quotient.isDomain_iff_prime R).1 hdomR
  have hunipR : IsUnipotent k ((Spec ↧(D ⧸ R)).asOver (Spec ↧k)) := hunip
  -- the image of the radical in `S`
  let q : B →ₐc[k] (D ⧸ R) := (Bialgebra.Quotient.mkBialgHom (R := k) R).comp p
  let P : Ideal B := RingHom.ker q.toAlgHom.toRingHom
  have hPH : P.IsHopfIdeal k := isHopfIdeal_ker_bialgHom q
  have hPP : P.IsPrime := RingHom.ker_isPrime _
  have hPd : IsDomain (B ⧸ P) := Ideal.Quotient.isDomain P
  have hPU : IsUnipotent k ((Spec ↧(B ⧸ P)).asOver (Spec ↧k)) := isUnipotent_image_of_bialgHom q hunipR
  have hPpts : ∀ x : WithConv (D →ₐ[k] k), KillsIdeal k D R x → KillsIdeal k B P (kPointsPullHom (k := k) p x) := fun x hx b hb =>
    hx (p b) (Ideal.Quotient.eq_zero_iff_mem.1 hb)
  have hPsurj : ∀ y : WithConv (B →ₐ[k] k), KillsIdeal k B P y → ∃ x, KillsIdeal k D R x ∧ kPointsPullHom (k := k) p x = y := by
    intro y hy
    obtain ⟨y₀, rfl⟩ := exists_kPointsPullHom_mk_eq P hy
    let q' : (B ⧸ P) →ₐc[k] (D ⧸ R) := quotLiftBialgHom P q fun a ha => ha
    have hq' : Function.Injective q' := RingHom.kerLift_injective q.toAlgHom.toRingHom
    obtain ⟨z, rfl⟩ := kPointsPullHom_surjective_of_injective (k := k) q' hq' y₀
    exact ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) R) z, killsIdeal_kPointsPullHom_mk R z, rfl⟩
  have hPN : (ClosedSubgroupScheme.ofHopfIdeal k B P).IsNormal := by
    apply isNormal_ofHopfIdeal_of_conj
    intro s y hy
    obtain ⟨x, hx, rfl⟩ := hPsurj y hy
    obtain ⟨g, rfl⟩ := hp s
    rw [← map_inv, ← map_mul, ← map_mul]
    exact hPpts _ (killsIdeal_conj_of_isNormal R hnorm g hx)
  have hPle : unipotentRadicalIdeal k B ≤ P := by
    obtain ⟨-, -, -, hmax⟩ := unipotentRadical_spec (k := k) (A := B)
    exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp (hmax P hPd hPN hPU)
  rw [isReductive_iff_unipotentRadical_trivial] at hB
  -- so the radical lies in `N`
  let K : Ideal D := RingHom.ker f.toAlgHom.toRingHom
  have hKH : K.IsHopfIdeal k := isHopfIdeal_ker_bialgHom f
  let e : (D ⧸ K) ≃ₐc[k] A := quotBialgEquivOfSurjective K f hf fun a => Iff.rfl
  have hKr : _root_.IsReduced (D ⧸ K) := isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  have hKred : IsReductive k ((Spec ↧(D ⧸ K)).asOver (Spec ↧k)) := isReductive_of_bialgEquiv e hA
  have hKR : K ≤ R := by
    intro a ha
    rw [← vanishingIdeal_killSubgroup (k := k) R, mem_vanishingIdeal_iff]
    intro x hx
    have h1 := hPpts x ((mem_killSubgroup_iff _ x).1 hx)
    have h2 : kPointsPullHom (k := k) p x = 1 := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
      have h3 : b - algebraMap k B (Coalgebra.counit (R := k) b) ∈ unipotentRadicalIdeal k B := by
        rw [hB, RingHom.mem_ker]
        change Bialgebra.counitAlgHom k B _ = 0
        rw [map_sub, AlgHom.commutes]
        exact sub_self _
      have h4 := h1 _ (hPle h3)
      rw [map_sub, sub_eq_zero, AlgHom.commutes] at h4
      exact h4
    obtain ⟨y, rfl⟩ := hexact x h2
    change y.ofConv (f a) = 0
    rw [show f a = 0 from ha, map_zero]
  have h1 := unipotentRadicalIdealOf_le (k := k) hKR hunipR fun h x _ hx => killsIdeal_conj_of_isNormal R hnorm h hx
  rw [(isReductive_iff_unipotentRadicalIdealOf_eq (k := k) K).1 hKred] at h1
  rw [isReductive_iff_unipotentRadical_trivial]
  exact le_antisymm (fun a ha => killsIdeal_one (k := k) R a ha) h1

/-- `G ⋊ S` is reductive if `G` and `S` are. -/
theorem isReductive_semidirect {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {α : A →ₐ[k] B ⊗[k] A}
    [Algebra.FiniteType k A] [_root_.IsReduced A] [Algebra.FiniteType k B] [_root_.IsReduced B] (hα : IsActionByAutomorphisms α)
    (hA : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hB : IsReductive k ((Spec ↧B).asOver (Spec ↧k))) :
    IsReductive k ((Spec ↧(SemidirectRing hα)).asOver (Spec ↧k)) := by
  refine isReductive_of_extension (semiInl hα) (semiInl_surjective hα) (semiProj hα) (fun s => ⟨semiPt hα 1 s, kPointsPullHom_semiProj hα 1 s⟩) (fun x hx => ?_) hA hB
  obtain ⟨g, s, rfl⟩ := exists_semiPt hα x
  rw [kPointsPullHom_semiProj] at hx
  exact ⟨g, by rw [kPointsPullHom_semiInl, hx]⟩

end GroupScheme
end AlgebraicGeometry
