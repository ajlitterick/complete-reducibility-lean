import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Supplement.Coordinates

/-! # Multiplication and inversion on the two charts

The nonidentity component acts by inversion on the first factor, and
the square of its representative is (1,a).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {R S : Type u} [CommRing R] [CommRing S]

noncomputable def send (f : R →* S) (p : Data R) : Data S :=
  (p.1,Units.map f p.2.1,Units.map f p.2.2)

noncomputable def op (a : Rˣ) (p q : Data R) : Data R :=
  (xor p.1 q.1,p.2.1 * (if p.1 then q.2.1⁻¹ else q.2.1),
    p.2.2 * q.2.2 * (if p.1 && q.1 then a else 1))

noncomputable def rev (a : Rˣ) (p : Data R) : Data R :=
  (p.1,if p.1 then p.2.1 else p.2.1⁻¹,p.2.2⁻¹ * (if p.1 then a⁻¹ else 1))

theorem send_op (f : R →* S) (a : Rˣ) (p q : Data R) :
    send f (op a p q) = op (Units.map f a) (send f p) (send f q) := by
  cases hp : p.1 <;> cases hq : q.1 <;> simp [send,op,hp,hq]

theorem send_rev (f : R →* S) (a : Rˣ) (p : Data R) :
    send f (rev a p) = rev (Units.map f a) (send f p) := by
  cases hp : p.1 <;> simp [send,rev,hp]

theorem op_assoc (a : Rˣ) (p q r : Data R) :
    op a (op a p q) r = op a p (op a q r) := by
  rcases p with ⟨i,u,v⟩
  rcases q with ⟨j,x,y⟩
  rcases r with ⟨l,w,z⟩
  cases i <;> cases j <;> cases l <;>
    simp [op,mul_comm,mul_left_comm,mul_assoc]

theorem op_left (a : Rˣ) (p : Data R) : op a (false,1,1) p = p := by simp [op]
theorem op_right (a : Rˣ) (p : Data R) : op a p (false,1,1) = p := by simp [op]

theorem rev_left (a : Rˣ) (p : Data R) : op a (rev a p) p = (false,1,1) := by
  rcases p with ⟨i,u,v⟩
  cases i <;> simp [op,rev,mul_comm]

theorem rev_right (a : Rˣ) (p : Data R) : op a p (rev a p) = (false,1,1) := by
  rcases p with ⟨i,u,v⟩
  cases i <;> simp [op,rev,mul_comm]

variable [Algebra F R] [Algebra F S] (a : Fˣ)

noncomputable def scalar (S : Type u) [CommRing S] [Algebra F S] : Sˣ :=
  Units.map (algebraMap F S) a

theorem scalar_map (f : R →ₐ[F] S) : Units.map f (scalar a R) = scalar a S :=
  Units.ext (f.commutes a.val)

noncomputable def U : (Coords a)ˣ := Units.map (diag a)
  (Units.map (Algebra.TensorProduct.includeLeft : GmHopf F →ₐ[F] D F).toRingHom.toMonoidHom (GmHopf.TUnit F))
noncomputable def V : (Coords a)ˣ := Units.map (diag a)
  (Units.map (Algebra.TensorProduct.includeRight : GmHopf F →ₐ[F] D F).toRingHom.toMonoidHom (GmHopf.TUnit F))

theorem point_U (p : Data R) : Units.map (point a p) (U a) = p.2.1 := by
  apply Units.ext
  change point a p (diag a (LaurentPolynomial.T 1 ⊗ₜ[F] (1 : GmHopf F))) = _
  simp [point,torusPoint,Algebra.TensorProduct.productMap_apply_tmul]

theorem point_V (p : Data R) : Units.map (point a p) (V a) = p.2.2 := by
  apply Units.ext
  change point a p (diag a ((1 : GmHopf F) ⊗ₜ[F] LaurentPolynomial.T 1)) = _
  simp [point,torusPoint,Algebra.TensorProduct.productMap_apply_tmul]

noncomputable def generic (i : Bool) : Data (Coords a) := (i,U a,V a)

theorem send_generic (p : Data R) :
    send (point a p) (generic a p.1) = p :=
  Prod.ext rfl (Prod.ext (point_U a p) (point_V a p))

theorem point_injective [Nontrivial R] : Function.Injective (point (R := R) a) := by
  intro p q h
  have hi : p.1 = q.1 := by
    have h' := congrArg (fun f => f (tag a)) h
    simp only [point_tag] at h'
    cases hp : p.1 <;> cases hq : q.1 <;> simp_all
  exact (send_generic a p).symm.trans (by rw [h,hi,send_generic])

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction
