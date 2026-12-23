import CompleteReducibility.CharZeroSemisimple
import CompleteReducibility.DisconnectedKempf
import CompleteReducibility.LinearlyReductiveExtension
import CompleteReducibility.ReductivePair
import CompleteReducibility.ClassicalGCR
import CompleteReducibility.SurjectiveCR
import AlgGroups.Structure.LinearlyReductive
import AlgGroups.Structure.Transporter.Exp
import ReductiveReps.ComodulePoints
import AlgGroups.Structure.Kempf.KempfTheorem
import AlgGroups.Structure.MatrixGroup.AdMatrix

/-!
# Images of linearly reductive groups are completely reducible

Let `k` be an algebraically closed field and `S = Spec C` an affine algebraic group such that every submodule of a finite-dimensional rational module of `S(k)`
has a complement (`HasComplements C`); for instance `S` linearly reductive (`IsLinearlyReductive.hasComplements`).

* `lieFixed_inf_le_lieCentralizerRed_GL`: for a subgroup `J` of `GL_n(k)` and a cocharacter `c`, the `J`-fixed vectors of `Lie U_c` are tangent to `C_{GL_n}(J)`.
* `exists_uniSubgroup_conj_eq_limitMapPoints_of_hasComplements`: let `π : S → G` be a homomorphism to an affine algebraic group `G`, not assumed reductive, with
  image in `P_c`. Then some `r ∈ U_c(k)` satisfies `r π(x) r⁻¹ = lim π(x)` for all `x ∈ S(k)`. This is the vanishing of `H¹(S, U_c)`.
* `isGCompletelyReducible_range_of_hasComplements`: so `π(S(k))` is `G`-completely reducible.
* `isReductive_of_hasComplements`: `S` is reductive.

Proof. We embed `G` in `GL_n`. The image of `S` is `GL_n`-completely reducible, since `k^n` is semisimple, and `Lie(U_c ∩ G)` has a complement in `Lie(U_c)` which
is stable under the limit of the image of `S`. So `exists_conj_eq_limitImage_of_dim_eq` applies.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Polynomial
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Fixed vectors of the unipotent radical in `GL_n` -/

section FixedVectors

variable {n : Type} [Fintype n] [DecidableEq n]

omit [IsAlgClosed k] in
/-- The invariant derivation of `D ∈ Lie GL_n` is right multiplication by the matrix of `D`. -/
lemma invDeriv_pow_glX (D : PointDerivation k (GLHopf k n)) (m : ℕ) (i j : n) :
    (invDeriv D ^ m) (glX k n i j) = ∑ l, (PointDerivation.glToMatrix D ^ m) l j • glX k n i l := by
  have h1 : ∀ i j, invDeriv D (glX k n i j) = ∑ l, PointDerivation.glToMatrix D l j • glX k n i l := fun i j => by
    rw [invDeriv_eq_rid, show Coalgebra.comul (R := k) (glX k n i j) = _ from glComul_glX k n i j, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]; rfl
  induction m generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    simp only [map_smul, h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul, pow_succ', Matrix.mul_apply]
    exact congrArg (· • _) (Finset.sum_congr rfl fun a _ => mul_comm _ _)

omit [IsAlgClosed k] in
/-- The matrix of an element of `Lie U_c` is nilpotent. -/
lemma isNilpotent_glToMatrix (c : Cocharacter k ((Spec ↧(GLHopf k n)).asOver (Spec ↧k))) {D : PointDerivation k (GLHopf k n)}
    (hD : D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k (GLHopf k n) c)) : IsNilpotent (PointDerivation.glToMatrix D) := by
  classical
  choose N hN using fun p : n × n => isLocNil_of_mem_pointDerivationKill c hD (glX k n p.1 p.2)
  refine ⟨Finset.univ.sup N, ?_⟩
  ext i j
  have h1 := hN (i, j) (Finset.univ.sup N) (Finset.le_sup (f := N) (Finset.mem_univ (i, j)))
  rw [invDeriv_pow_glX, map_sum] at h1
  have h2 : ∀ l, Coalgebra.counit (R := k) (glX k n i l) = if i = l then (1 : k) else 0 := fun l => glCounit_glX k n i l
  simpa [h2] using h1

omit [IsAlgClosed k] in
/-- For a subgroup `J` of `GL_n(k)`, the `J`-fixed vectors of `Lie U_c` are tangent to the centraliser of `J`. -/
theorem lieFixed_inf_le_lieCentralizerRed_GL (c : Cocharacter k ((Spec ↧(GLHopf k n)).asOver (Spec ↧k)))
    (J : Subgroup (WithConv (GLHopf k n →ₐ[k] k))) :
    lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k (GLHopf k n) c) ≤ lieCentralizerRed J := by
  classical
  rintro D ⟨hDJ, hD⟩
  set W := PointDerivation.glToMatrix D with hW
  -- the curve `1 + X W`
  let M : Matrix n n k[X] := 1 + (X : k[X]) • W.map C
  have hM : IsUnit M := by
    refine IsNilpotent.isUnit_one_add ?_
    obtain ⟨N, hN⟩ := isNilpotent_glToMatrix c hD
    refine ⟨N, ?_⟩
    rw [smul_pow, ← Matrix.map_pow, hN]
    simp
  let ψ : GLHopf k n →ₐ[k] k[X] := ((GLHopf.pointsEquiv k k[X] n).symm hM.unit).ofConv
  have hψ : ∀ i j, ψ (glX k n i j) = M i j := fun i j =>
    congrArg (fun g : Matrix.GeneralLinearGroup n k[X] => g.val i j) ((GLHopf.pointsEquiv k k[X] n).apply_symm_apply hM.unit)
  have hMij : ∀ i j, M i j = (if i = j then 1 else 0) + X * C (W i j) := fun i j => by
    simp [M, Matrix.one_apply]
  have h0 : ∀ a, (ψ a).coeff 0 = Coalgebra.counit (R := k) a := by
    have h1 : (Polynomial.aeval (0 : k)).comp ψ = Bialgebra.counitAlgHom k (GLHopf k n) := by
      refine glHopf_algHom_ext k n fun i j => ?_
      rw [AlgHom.comp_apply, hψ, hMij, show Bialgebra.counitAlgHom k (GLHopf k n) (glX k n i j) = _ from glCounit_glX k n i j]
      split_ifs <;> simp
    intro a
    rw [← show _ = Coalgebra.counit (R := k) a from AlgHom.congr_fun h1 a, Polynomial.coeff_zero_eq_aeval_zero]
    rfl
  have hJ : ∀ g ∈ J, ∀ a, ψ (conjAlgEquiv g a) = ψ a := by
    intro g hg
    set P := ptMatrix (BialgHom.id k (GLHopf k n)) g with hP
    have h1 : P * W * P⁻¹ = W := by rw [hP, hW, ← glToMatrix_Ad, hDJ g hg]
    have h2 : P * P⁻¹ = 1 := by rw [hP, ← ptMatrix_inv, ptMatrix_mul_inv]
    have h3 : P.map C * M * P⁻¹.map C = M := by
      simp only [M, mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, h1, h2]
      simp
    have h4 : ψ.comp (conjAlgEquiv g).toAlgHom = ψ := by
      refine glHopf_algHom_ext k n fun i j => ?_
      have h5 : conjAlgEquiv g (glX k n i j) = ∑ l, (∑ a, algebraMap k _ (P i a) * glX k n a l) * algebraMap k _ (P⁻¹ l j) := by
        have hr := rightTrans_glX (BialgHom.id k (GLHopf k n)) g⁻¹ i j
        simp only [BialgHom.id_apply] at hr
        rw [conjAlgEquiv_apply, hr, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hl := leftTrans_glX (BialgHom.id k (GLHopf k n)) g i l
        simp only [BialgHom.id_apply] at hl
        rw [map_mul, AlgHom.commutes, hl, hP, ← ptMatrix_inv]
        rfl
      change ψ (conjAlgEquiv g (glX k n i j)) = ψ (glX k n i j)
      rw [h5, hψ]
      conv_rhs => rw [← h3]
      simp only [map_sum, map_mul, AlgHom.commutes, hψ, Matrix.mul_apply, Matrix.map_apply]
      rfl
    exact fun a => AlgHom.congr_fun h4 a
  have h5 := curveTangent_mem_lieCentralizerRed J ψ h0 hJ
  have h6 : curveTangent ψ h0 = D := by
    refine PointDerivation.glToMatrix_injective ?_
    ext i j
    rw [PointDerivation.glToMatrix_apply, curveTangent_apply, hψ, hMij]
    split_ifs <;> simp [hW, Polynomial.coeff_one]
  rwa [h6] at h5

end FixedVectors

/-! ### Closed subgroups given by surjections of Hopf algebras -/

section Surjection

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {p : B →ₐc[k] A} (hp : Function.Surjective p)
include hp

omit [IsAlgClosed k] in
lemma injective_kPointsPullHom_of_surjective : Function.Injective (kPointsPullHom (k := k) p) := fun g h hgh => by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  obtain ⟨b, rfl⟩ := hp a
  exact congrArg (fun z : WithConv (B →ₐ[k] k) => z.ofConv b) hgh

omit [IsAlgClosed k] in
/-- A point which kills the kernel of `p : B → A` comes from `A`. -/
lemma exists_kPointsPullHom_eq_of_surj_of_forall {r : WithConv (B →ₐ[k] k)} (hr : ∀ b, p b = 0 → r.ofConv b = 0) : ∃ s, kPointsPullHom (k := k) p s = r := by
  have h1 : ∀ x y, p x = p y → r.ofConv x = r.ofConv y := fun x y h => by
    rw [← sub_eq_zero, ← map_sub]; exact hr _ (by rw [map_sub, h, sub_self])
  have h2 : ∀ a, p (Function.surjInv hp a) = a := Function.surjInv_eq hp
  refine ⟨WithConv.toConv
    { toFun := fun a => r.ofConv (Function.surjInv hp a)
      map_one' := (h1 _ 1 (by rw [h2, map_one])).trans (map_one _)
      map_mul' := fun x y => (h1 _ (Function.surjInv hp x * Function.surjInv hp y) (by rw [h2, map_mul, h2, h2])).trans (map_mul _ _ _)
      map_zero' := (h1 _ 0 (by rw [h2, map_zero])).trans (map_zero _)
      map_add' := fun x y => (h1 _ (Function.surjInv hp x + Function.surjInv hp y) (by rw [h2, map_add, h2, h2])).trans (map_add _ _ _)
      commutes' := fun c => (h1 _ (algebraMap k B c) (by rw [h2, AlgHomClass.commutes])).trans (AlgHom.commutes _ _) }, ?_⟩
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
  exact h1 _ _ (h2 (p b))

omit [IsAlgClosed k] in
/-- `U_λ(A) = U_{λ'}(B) ∩ A` on points. -/
lemma kPointsPullHom_mem_uniSubgroup_cocharPush_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (s : WithConv (A →ₐ[k] k)) :
    kPointsPullHom (k := k) p s ∈ uniSubgroup k k (cocharPush p c) ↔ s ∈ uniSubgroup k k c := by
  refine ⟨fun h1 => ?_, kPointsPullHom_mem_uniSubgroup_cocharPush p c⟩
  have h2 : s ∈ parSubgroup k k c := (kPointsPullHom_mem_parSubgroup_cocharPush_iff p hp c s).1 (LinearlyReductiveExtension.uni_le_par _ h1)
  have h3 := limitMapPoints_inv_mul_mem_uniSubgroup c h2
  have h4 := kPointsPullHom_mem_uniSubgroup_cocharPush p c h3
  have h5 := kPointsPullHom_mem_leviSubgroup_cocharPush p c (limitMapPoints_mem_leviSubgroup c ⟨s, h2⟩)
  rw [map_mul, map_inv] at h4
  have h6 := mul_mem h4 (inv_mem h1)
  rw [mul_inv_cancel_right] at h6
  have h7 := inv_eq_one.1 (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup _ (inv_mem h5) h6)
  have h8 := injective_kPointsPullHom_of_surjective hp (h7.trans (map_one (kPointsPullHom (k := k) p)).symm)
  rwa [h8, inv_one, one_mul] at h3

end Surjection

omit [IsAlgClosed k] in
/-- For `u ∈ U_c` and `x ∈ P_c` with `u x u⁻¹ ∈ L_c`, the element `u x u⁻¹` is the limit of `x`. -/
lemma conj_eq_limitMapPoints {A : Type u} [CommRing A] [HopfAlgebra k A] (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {s x : WithConv (A →ₐ[k] k)}
    (hs : s ∈ uniSubgroup k k c) (hx : x ∈ parSubgroup k k c) (h1 : s * x * s⁻¹ ∈ leviSubgroup k k c) : s * x * s⁻¹ = limitMapPoints c ⟨x, hx⟩ := by
  have h2 := limitMapPoints_inv_mul_mem_uniSubgroup c hx
  set l := limitMapPoints c ⟨x, hx⟩ with hl
  have h3 : l ∈ leviSubgroup k k c := limitMapPoints_mem_leviSubgroup c _
  have h4 : l⁻¹ * (s * x * s⁻¹) ∈ uniSubgroup k k c := by
    have h5 : l⁻¹ * (s * x * s⁻¹) = (l⁻¹ * s * l⁻¹⁻¹) * (l⁻¹ * x) * s⁻¹ := by group
    rw [h5]
    exact mul_mem (mul_mem (conj_mem_uniSubgroup_of_mem_parSubgroup c (leviSubgroup_le_parSubgroup_kPoints c (inv_mem h3)) hs) h2) (inv_mem hs)
  exact (inv_mul_eq_one.1 (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c (mul_mem (inv_mem h3) h1) h4)).symm

/-! ### Conjugation into the Levi subgroup -/

section Conjugation

variable {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- The image in `GL_n` of a group with completely reducible modules is `GL_n`-completely reducible. -/
theorem isGCompletelyReducible_GL_of_hasComplements (hC : HasComplements (k := k) C) {n : ℕ} (f : GLHopf k (Fin n) →ₐc[k] C) :
    IsGCompletelyReducible k (GLHopf k (Fin n))
      ((kPointsPullHom (k := k) f).range.map (Spec.mapMulEquiv (R := k) (S := GLHopf k (Fin n)) (T := k)).toMonoidHom) := by
  have h1 := (GL.isGCompletelyReducible_iff_isSemisimpleRepresentation
    (K := k) (n := Fin n) ((kPointsPullHom (k := k) f).range.map (GLHopf.pointsEquiv k k (Fin n)).toMonoidHom)).2 ?_
  · rw [Subgroup.map_map] at h1
    have : (GL.ofMatrix k).toMonoidHom.comp (GLHopf.pointsEquiv k k (Fin n)).toMonoidHom =
        (Spec.mapMulEquiv (R := k) (S := GLHopf k (Fin n)) (T := k)).toMonoidHom := by
      ext y
      simp [GL.ofMatrix]
    rwa [this] at h1
  · have hact : ∀ (x : WithConv (C →ₐ[k] k)) (v : Fin n → k),
        stdRep f x v = ((GLHopf.pointsEquiv k k (Fin n) (kPointsPullHom (k := k) f x) : Matrix.GeneralLinearGroup (Fin n) k) :
          Matrix (Fin n) (Fin n) k).mulVec v := fun x v => by
      ext i
      rw [stdRep_apply]; rfl
    refine ⟨fun U => ?_⟩
    obtain ⟨N, hN, hc⟩ := hC n (stdRep f) (isRational_stdRep f) U.toSubmodule fun g w hw => by
      rw [hact]
      exact U.apply_mem_toSubmodule ⟨_, _, ⟨g, rfl⟩, rfl⟩ hw
    refine ⟨⟨N, ?_⟩, ?_⟩
    · rintro ⟨_, _, ⟨g, rfl⟩, rfl⟩ w hw
      have h2 := hN g w hw
      rw [hact] at h2
      exact h2
    · rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hc ⊢
      exact ⟨Subrepresentation.toSubmodule_injective hc.1, Subrepresentation.toSubmodule_injective hc.2⟩

/-- The case of a closed subgroup `Spec (GLHopf k n ⧸ K)` of `GL_n`. -/
theorem exists_conj_eq_limitImage_GL (hC : HasComplements (k := k) C) {n : ℕ} (f : GLHopf k (Fin n) →ₐc[k] C)
    (K : Ideal (GLHopf k (Fin n))) [K.IsHopfIdeal k] [_root_.IsReduced (GLHopf k (Fin n) ⧸ K)]
    (hK : ∀ x, KillsIdeal k (GLHopf k (Fin n)) K (kPointsPullHom (k := k) f x))
    (c : Cocharacter k ((Spec ↧(GLHopf k (Fin n))).asOver (Spec ↧k))) (hc : CocharFactorsThrough K c)
    (hP : (kPointsPullHom (k := k) f).range ≤ parSubgroup k k c) :
    ∃ r, KillsIdeal k (GLHopf k (Fin n)) (K ⊔ dynamicUnipotentIdeal k (GLHopf k (Fin n)) c) r ∧
      conjSubgroup r (kPointsPullHom (k := k) f).range = limitImage c (kPointsPullHom (k := k) f).range := by
  have hred := isReductive_GLScheme k (Fin n)
  let Y := PointDerivation k (GLHopf k (Fin n))
  -- `S(k)` acts on `Lie GL_n` through the limit map
  let lim : WithConv (C →ₐ[k] k) →* WithConv (GLHopf k (Fin n) →ₐ[k] k) :=
    (limitMapPoints c).comp ((kPointsPullHom (k := k) f).codRestrict (parSubgroup k k c) fun x => hP ⟨x, rfl⟩)
  let ρ : Representation k (WithConv (C →ₐ[k] k)) Y := (AdRep k (GLHopf k (Fin n))).comp lim
  have hρ : IsRational ρ := fun φ v => by
    obtain ⟨a, ha⟩ := isRationalRep_Ad (k := k) (A := GLHopf k (Fin n)) φ v
    refine ⟨f (dynCoeff k c 0 a), fun x => ?_⟩
    exact (ha (lim x)).trans (limitMapPoints_ofConv_apply c _ a)
  have hlim : ∀ j ∈ limitImage c (kPointsPullHom (k := k) f).range, ∃ x, lim x = j := fun j hj => by
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := (mem_limitImage_iff c hP j).1 hj
    exact ⟨x, rfl⟩
  have hlimL : ∀ x, lim x ∈ leviSubgroup k k c := fun x => limitMapPoints_mem_leviSubgroup c _
  have hlimK : ∀ x, KillsIdeal k _ K (lim x) := fun x => killsIdeal_limitMapPoints c K hc _ (hK x)
  have hQ : ∀ x, ∀ D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k _ c), Ad (lim x) D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k _ c) :=
    fun x D hD => Ad_mem_pointDerivationKill_dynamicUnipotent (hlimL x) hD
  have hKK : ∀ x, ∀ D ∈ pointDerivationKill (k := k) K, Ad (lim x) D ∈ pointDerivationKill (k := k) K := fun x D hD =>
    fun a ha => hD _ (conjAlgEquiv_mem K (hlimK x) ha)
  obtain ⟨V, hV, hcV⟩ := hC.exists_isCompl hρ (pointDerivationKill (k := k) (K ⊔ dynamicUnipotentIdeal k _ c)) fun x D hD => by
    rw [pointDerivationKill_sup] at hD ⊢
    exact ⟨hKK x D hD.1, hQ x D hD.2⟩
  have hle : pointDerivationKill (k := k) (K ⊔ dynamicUnipotentIdeal k _ c) ≤ pointDerivationKill (k := k) (dynamicUnipotentIdeal k _ c) := by
    rw [pointDerivationKill_sup]; exact inf_le_right
  refine exists_conj_eq_limitImage_of_dim_eq c hred K hc _ hP (by rintro _ ⟨x, rfl⟩; exact hK x) (isGCompletelyReducible_GL_of_hasComplements hC f)
    (V ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k _ c)) ?_ ?_ ?_ ?_
  · rw [eq_bot_iff, ← hcV.inf_eq_bot]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)
  · rw [sup_comm, ← sup_inf_assoc_of_le _ hle, hcV.sup_eq_top, top_inf_eq]
  · intro j hj D hD
    obtain ⟨x, rfl⟩ := hlim j hj
    exact ⟨hV x D hD.1, hQ x D hD.2⟩
  · exact algDim_fixedUnipotent_eq_finrank_lieFixed_of_lieFixed_le_lieCentralizerRed (limitImage_le_leviSubgroup c _)
      (lieFixed_inf_le_lieCentralizerRed_GL c _)

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

omit [Algebra.FiniteType k A] [_root_.IsReduced A] in
private lemma exists_uniSubgroup_conj_aux (hC : HasComplements (k := k) C) (f : A →ₐc[k] C) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hP : ∀ x, kPointsPullHom (k := k) f x ∈ parSubgroup k k c) {n : ℕ} (p : GLHopf k (Fin n) →ₐc[k] A) (hp : Function.Surjective p)
    (K : Ideal (GLHopf k (Fin n))) [K.IsHopfIdeal k] [_root_.IsReduced (GLHopf k (Fin n) ⧸ K)] (hK0 : ∀ a ∈ K, p a = 0) (hK1 : ∀ a, p a = 0 → a ∈ K) :
    ∃ r ∈ uniSubgroup k k c, ∀ x, r * kPointsPullHom (k := k) f x * r⁻¹ ∈ leviSubgroup k k c := by
  have hcomp : ∀ x, kPointsPullHom (k := k) (f.comp p) x = kPointsPullHom (k := k) p (kPointsPullHom (k := k) f x) := fun x => rfl
  obtain ⟨r, hr, hrX⟩ := exists_conj_eq_limitImage_GL hC (f.comp p) K (fun x a ha => by
      change x.ofConv (f (p a)) = 0
      rw [hK0 a ha, map_zero, map_zero]) (cocharPush p c)
    (fun a ha => by rw [cocharAlg_cocharPush, hK0 a ha, map_zero])
    (by
      rintro _ ⟨x, rfl⟩
      rw [hcomp]
      exact kPointsPullHom_mem_parSubgroup_cocharPush p c (hP x))
  obtain ⟨s, rfl⟩ := exists_kPointsPullHom_eq_of_surj_of_forall (k := k) hp (r := r) fun a ha => hr a (Ideal.mem_sup_left (hK1 a ha))
  have hsU : s ∈ uniSubgroup k k c := (kPointsPullHom_mem_uniSubgroup_cocharPush_iff hp c s).1
    ((killsIdeal_unipotent_iff k _).1 fun a ha => hr a (Ideal.mem_sup_right ha))
  refine ⟨s, hsU, fun x => ?_⟩
  rw [← kPointsPullHom_mem_leviSubgroup_cocharPush_iff p hp c]
  refine limitImage_le_leviSubgroup _ (kPointsPullHom (k := k) (f.comp p)).range ?_
  rw [← hrX, map_mul, map_mul, map_inv]
  exact ⟨kPointsPullHom (k := k) (f.comp p) x, ⟨x, rfl⟩, by rw [hcomp]; rfl⟩

/-- **Vanishing of `H¹(S, U_c)` for `S` linearly reductive.** Let `π : S → G` be a homomorphism of affine algebraic groups with image in `P_c`, where the rational
modules of `S(k)` are completely reducible. Then some `r ∈ U_c(k)` satisfies `r π(x) r⁻¹ = lim π(x)` for all `x ∈ S(k)`. The group `G` need not be reductive. -/
theorem exists_uniSubgroup_conj_eq_limitMapPoints_of_hasComplements (hC : HasComplements (k := k) C) (f : A →ₐc[k] C)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hP : ∀ x, kPointsPullHom (k := k) f x ∈ parSubgroup k k c) :
    ∃ r ∈ uniSubgroup k k c, ∀ x, r * kPointsPullHom (k := k) f x * r⁻¹ = limitMapPoints c ⟨_, hP x⟩ := by
  obtain ⟨n, p, hp⟩ := exists_surjective_glHopf (k := k) A
  have hKH : (RingHom.ker p.toAlgHom.toRingHom).IsHopfIdeal k := isHopfIdeal_ker_bialgHom p
  have hKr : _root_.IsReduced (GLHopf k (Fin n) ⧸ RingHom.ker p.toAlgHom.toRingHom) :=
    isReduced_of_injective (RingHom.kerLift p.toAlgHom.toRingHom) (RingHom.kerLift_injective _)
  obtain ⟨r, hr, h⟩ := exists_uniSubgroup_conj_aux hC f c hP p hp (RingHom.ker p.toAlgHom.toRingHom) (fun a ha => ha) (fun a ha => ha)
  exact ⟨r, hr, fun x => conj_eq_limitMapPoints c hr (hP x) (h x)⟩

/-- **The image of a linearly reductive group in any affine algebraic group `G` is `G`-completely reducible.** -/
theorem isGCompletelyReducible_range_of_hasComplements (hC : HasComplements (k := k) C) (f : A →ₐc[k] C) :
    IsGCompletelyReducible k A ((kPointsPullHom (k := k) f).range.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_forall_conj_le_leviSubgroup fun c hc => ?_
  obtain ⟨r, hr, h⟩ := exists_uniSubgroup_conj_eq_limitMapPoints_of_hasComplements hC f c fun x => hc ⟨x, rfl⟩
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  change r * _ * r⁻¹ ∈ _
  rw [h]
  exact limitMapPoints_mem_leviSubgroup c _

/-- An affine algebraic group whose rational modules are completely reducible is reductive. -/
theorem isReductive_of_hasComplements (hA : HasComplements (k := k) A) : IsReductive k ((Spec ↧A).asOver (Spec ↧k)) := by
  obtain ⟨n, p, hp⟩ := exists_surjective_glHopf (k := k) A
  let K : Ideal (GLHopf k (Fin n)) := RingHom.ker p.toAlgHom.toRingHom
  have hKH : K.IsHopfIdeal k := isHopfIdeal_ker_bialgHom p
  let e : (GLHopf k (Fin n) ⧸ K) ≃ₐc[k] A := quotBialgEquivOfSurjective K p hp fun a => Iff.rfl
  have hKr : _root_.IsReduced (GLHopf k (Fin n) ⧸ K) := isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  refine isReductive_of_bialgEquiv e.symm (isReductive_of_semisimple_natural K fun W hW => ?_)
  have hact : ∀ (x : WithConv (A →ₐ[k] k)) (v : Fin n → k), stdRep p x v = (pointMatrix (kPointsPullHom (k := k) p x)).mulVec v := fun x v => by
    ext i
    rw [stdRep_apply]; rfl
  obtain ⟨N, hN, hc⟩ := hA n (stdRep p) (isRational_stdRep p) W fun g w hw => by
    rw [hact]
    exact hW _ (fun a ha => by change g.ofConv (p a) = 0; rw [show p a = 0 from ha, map_zero]) w hw
  refine ⟨N, hc, fun g hg w hw => ?_⟩
  obtain ⟨g', hg'⟩ := exists_kPointsPullHom_eq_of_surj_of_forall (k := k) hp (r := g) fun a ha => hg a ha
  rw [← hg', ← hact]
  exact hN g' w hw

end Conjugation

/-! ### Linearly reductive groups -/

section Rational

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- A regular function on a reduced group which vanishes at all points is zero. -/
theorem eq_zero_of_forall_ofConv_of_isReduced {a : A} (h : ∀ g : WithConv (A →ₐ[k] k), g.ofConv a = 0) : a = 0 := by
  have : _root_.IsReduced (A ⧸ (⊥ : Ideal A)) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.isRadical_iff_quotient_reduced _ |>.2
    (isReduced_of_injective (RingEquiv.quotientBot A).toRingHom (RingEquiv.quotientBot A).injective))
  exact (Submodule.mem_bot A).1 (mem_of_forall_killsIdeal (k := k) (⊥ : Ideal A) (a := a) fun g _ => h g)

/-- A tensor in `V ⊗ A` which vanishes at all points of the second factor is zero. -/
theorem tensor_eq_zero_of_points_of_isReduced {V : Type*} [AddCommGroup V] [Module k V] {z : V ⊗[k] A}
    (h : ∀ g : WithConv (A →ₐ[k] k), TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V z) = 0) : z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  let e := b.baseChange A
  have h1 : TensorProduct.comm k V A z = 0 := by
    refine e.repr.injective (Finsupp.ext fun i => ?_)
    rw [map_zero, zero_apply]
    refine eq_zero_of_forall_ofConv_of_isReduced (k := k) fun g => ?_
    have h2 : ∀ z : V ⊗[k] A, g.ofConv (e.repr (TensorProduct.comm k V A z) i) = b.repr (TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V z)) i := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul v a =>
        simp [e, Module.Basis.baseChange_repr_tmul, mul_comm]
      | add x y hx hy => simp only [map_add, add_apply, hx, hy]
    rw [h2, h]; simp
  exact (TensorProduct.comm k V A).injective (h1.trans (map_zero _).symm)

/-- A finite-dimensional rational representation comes from a comodule. -/
theorem exists_comodule_of_isRational {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ) {m : ℕ}
    (b : Module.Basis (Fin m) k V) : ∃ C : Comodule k A V, ∀ g, C.rep g = ρ g := by
  classical
  choose F hF using fun i j => hρ (b.coord i) (b j)
  have hb : ∀ g j, ρ g (b j) = ∑ i, g.ofConv (F i j) • b i := fun g j => by
    conv_lhs => rw [← b.sum_repr (ρ g (b j))]
    exact Finset.sum_congr rfl fun i _ => by rw [← hF]; rfl
  let c : V →ₗ[k] V ⊗[k] A := b.constr k fun j => ∑ i, b i ⊗ₜ F i j
  have hc : ∀ j, c (b j) = ∑ i, b i ⊗ₜ F i j := fun j => b.constr_basis k _ j
  have hcρ : ∀ (g : WithConv (A →ₐ[k] k)) v, TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V (c v)) = ρ g v := fun g => by
    have : (TensorProduct.rid k V).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor V ∘ₗ c = ρ g := b.ext fun j => by
      simp [hc, hb]
    exact fun v => LinearMap.congr_fun this v
  have hcomul : ∀ i j, Coalgebra.comul (R := k) (F i j) = ∑ l, F i l ⊗ₜ[k] F l j := fun i j => by
    rw [← sub_eq_zero]
    refine tensor_eq_zero_of_points_of_isReduced (k := k) fun h => ?_
    refine eq_zero_of_forall_ofConv_of_isReduced (k := k) fun g => ?_
    have h1 : ∀ z : A ⊗[k] A, g.ofConv (TensorProduct.rid k A (h.ofConv.toLinearMap.lTensor A z)) =
        Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map g.ofConv h.ofConv z) := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul x y => simp [mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    have h2 : (g * h).ofConv (F i j) = Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map g.ofConv h.ofConv (Coalgebra.comul (R := k) (F i j))) := by
      rw [AlgHom.convMul_def]; rfl
    rw [map_sub, map_sub, map_sub, h1, h1, ← h2, ← hF, map_mul, mul_apply_eq_comp, hb h, map_sum, map_sum, map_sum, map_sum, ← sub_self (∑ l, g.ofConv (F i l) * h.ofConv (F l j))]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by rw [map_smul, map_smul, hF, smul_eq_mul, mul_comm]
  have hcounit : ∀ i j, Coalgebra.counit (R := k) (F i j) = if i = j then 1 else 0 := fun i j => by
    have h1 := hF i j 1
    rw [map_one] at h1
    have h2 : (1 : WithConv (A →ₐ[k] k)).ofConv (F i j) = Coalgebra.counit (R := k) (F i j) := rfl
    rw [← h2, ← h1]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  let C : Comodule k A V :=
    { coact := c
      coassoc := b.ext fun j => by
        simp only [LinearMap.comp_apply, hc, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul, hcomul, TensorProduct.tmul_sum,
          LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul]
        rw [Finset.sum_comm]
      counit := b.ext fun j => by
        simp [hc, hcounit] }
  exact ⟨C, fun g => LinearMap.ext fun v => hcρ g v⟩

end Rational

/-- The rational modules of the group of points of a linearly reductive group are completely reducible. -/
theorem IsLinearlyReductive.hasComplements {C : Type u} [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C] [_root_.IsReduced C]
    (h : IsLinearlyReductive k C) : HasComplements (k := k) C := by
  intro m ρ hρ S hS
  obtain ⟨V, hV⟩ := exists_comodule_of_isRational hρ (Pi.basisFun k (Fin m))
  obtain ⟨N, hN, hc⟩ := h (Fin m → k) V.coact ⟨V.coassoc, V.counit⟩ S
    (subcomodule_of_invariant_kPoints V S fun g u hu => by
      have h1 := hS g u hu
      rw [← hV] at h1
      exact h1)
  refine ⟨N, fun g w hw => ?_, hc⟩
  rw [← hV]
  exact Comodule.Subcomodule.rep_mem (ρ := V) ⟨N, hN⟩ g hw

end GroupScheme
end AlgebraicGeometry
