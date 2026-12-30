import AlgGroups.Foundations.Algebra.GenericFibreMatrices
import AlgGroups.Foundations.Algebra.FibreCharacters

/-! # Extending points with a prescribed nonvanishing condition -/

open scoped TensorProduct nonZeroDivisors

universe u

namespace GenericFibre

open AlgebraicGeometry.GroupScheme

variable {k R B : Type u} [Field k] [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  {d : R} {n : ℕ} (φ : B →ₐ[R] Matrix (Fin n) (Fin n) (Localization.Away d))

noncomputable def atPoint (p : R →ₐ[k] k) (hp : p d ≠ 0) : Localization.Away d →ₐ[k] k :=
  { toRingHom := IsLocalization.Away.lift d (g := p.toRingHom) (isUnit_iff_ne_zero.mpr hp)
    commutes' := fun r => by
      change IsLocalization.Away.lift d (g := p.toRingHom) (isUnit_iff_ne_zero.mpr hp)
        (algebraMap k (Localization.Away d) r) = _
      rw [IsScalarTower.algebraMap_apply k R (Localization.Away d),IsLocalization.Away.lift_eq]
      exact p.commutes r }

lemma atPoint_apply (p : R →ₐ[k] k) (hp : p d ≠ 0) (r : R) :
    atPoint p hp (algebraMap R _ r) = p r :=
  IsLocalization.Away.lift_eq d (g := p.toRingHom) (isUnit_iff_ne_zero.mpr hp) r

noncomputable def fibre (p : R →ₐ[k] k) (hp : p d ≠ 0) : B →ₐ[k] Matrix (Fin n) (Fin n) k :=
  (atPoint p hp).mapMatrix.comp (φ.restrictScalars k)

lemma fibre_scalar (p : R →ₐ[k] k) (hp : p d ≠ 0) (r : R) :
    fibre φ p hp (algebraMap R B r) = algebraMap k (Matrix (Fin n) (Fin n) k) (p r) := by
  change (φ (algebraMap R B r)).map (atPoint p hp) = _
  rw [φ.commutes]
  ext i j
  simp only [Matrix.map_apply,Matrix.algebraMap_matrix_apply]
  split
  · exact atPoint_apply p hp r
  exact map_zero _

lemma restrict_eq (p : R →ₐ[k] k) (hp : p d ≠ 0)
    {q : B →ₐ[k] k} (hq : RingHom.ker (fibre φ p hp).toRingHom ≤ RingHom.ker q.toRingHom) :
    ∀ r, q (algebraMap R B r) = p r := by
  intro r
  have he : q (algebraMap R B r - algebraMap k B (p r)) = 0 := by
    apply hq
    change fibre φ p hp (algebraMap R B r - algebraMap k B (p r)) = 0
    rw [map_sub,fibre_scalar,AlgHom.commutes,sub_self]
  rw [map_sub,AlgHom.commutes,sub_eq_zero] at he
  exact he

/-- A matrix nonvanishing condition on a fibre persists on an open
neighbourhood in the base. -/
lemma persists (p : R →ₐ[k] k) (hp : p d ≠ 0) {M : Matrix (Fin n) (Fin n) (Localization.Away d)}
    (hm : M.map (atPoint p hp) ≠ 0) :
    ∃ a : R, p a ≠ 0 ∧ ∀ y : R →ₐ[k] k, y a ≠ 0 →
      ∃ hy : y d ≠ 0, M.map (atPoint y hy) ≠ 0 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, atPoint p hp (M i j) ≠ 0 := by
    by_contra! ht
    exact hm (Matrix.ext ht)
  obtain ⟨m,r,hr⟩ := IsLocalization.Away.surj d (M i j)
  have h (z : R →ₐ[k] k) (hz : z d ≠ 0) :
      atPoint z hz (M i j) * z d ^ m = z r := by
    have h := congrArg (atPoint z hz) hr
    rwa [map_mul,map_pow,atPoint_apply,atPoint_apply] at h
  refine ⟨r*d,by rw [map_mul,← h p hp]; exact mul_ne_zero (mul_ne_zero hij (pow_ne_zero _ hp)) hp,?_⟩
  intro y hy
  rw [map_mul,mul_ne_zero_iff] at hy
  refine ⟨hy.2,fun he => hy.1 ?_⟩
  have hz : atPoint y hy.2 (M i j) = 0 := congrArg (fun X => X i j) he
  rw [← h y hy.2,hz,zero_mul]

variable [IsAlgClosed k] [Algebra.FiniteType k B]

theorem lift_on_open (p : R →ₐ[k] k) (hp : p d ≠ 0)
    {q : B →ₐ[k] k} (hq : RingHom.ker (fibre φ p hp).toRingHom ≤ RingHom.ker q.toRingHom)
    (b : B) (hb : q b ≠ 0) :
    ∃ a : R, p a ≠ 0 ∧ ∀ y : R →ₐ[k] k, y a ≠ 0 →
      ∃ z : B →ₐ[k] k, (∀ r, z (algebraMap R B r) = y r) ∧ z b ≠ 0 := by
  have he (y : R →ₐ[k] k) (hy : y d ≠ 0) :
      (φ (b^n)).map (atPoint y hy) = (fibre φ y hy b)^n :=
    map_pow (fibre φ y hy) b n
  have h := (character_iff_pow (fibre φ p hp) b).mp ⟨q,hq,hb⟩
  rw [← he] at h
  obtain ⟨a,ha,ht⟩ := persists p hp h
  refine ⟨a,ha,fun y hy => ?_⟩
  obtain ⟨hy',hne⟩ := ht y hy
  rw [he] at hne
  obtain ⟨z,hz,hb⟩ := (character_iff_pow _ _).mpr hne
  exact ⟨z,restrict_eq φ y hy' hz,hb⟩

end GenericFibre
