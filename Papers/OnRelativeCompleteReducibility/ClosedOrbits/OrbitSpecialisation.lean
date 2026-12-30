import Papers.OnRelativeCompleteReducibility.ClosedOrbits.OrbitMatrixWords
import AlgGroups.Foundations.Algebra.AlgebraDescent

/-! # The quotient of generated algebras attached to an orbit specialisation -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u w

namespace AlgebraicGeometry.GroupScheme

open DisconnectedKempf

namespace RelativeOrbit

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {I : Type w}
  {v w x : I → WithConv (A →ₐ[k] k)}
  {n : ℕ} {S : Subgroup (WithConv (A →ₐ[k] k))}
  (f : GLHopf k (Fin n) →ₐc[k] A)

noncomputable def evaluate (v : I → WithConv (A →ₐ[k] k)) :
    words I f →ₐ[k] algebra f v :=
  ((Pi.evalAlgHom k (fun _ => Matrix (Fin n) (Fin n) k) v).comp (words I f).val).codRestrict
    (algebra f v) (by
      intro M
      rw [← eval_words]
      exact ⟨M.val,M.property,rfl⟩)

lemma evaluate_surjective (v : I → WithConv (A →ₐ[k] k)) :
    Function.Surjective (evaluate f v) := by
  rintro ⟨M,hm⟩
  rw [← eval_words] at hm
  obtain ⟨N,hn,rfl⟩ := hm
  exact ⟨⟨N,hn⟩,rfl⟩

theorem existsUnique_specialisation (hx : InClosure S v x) :
    ∃! u : algebra f v →ₐ[k] algebra f x, u.comp (evaluate f v) = evaluate f x := by
  apply AlgHom.existsUnique_comp_of_surjective _ (evaluate_surjective f v)
  intro M N he
  exact Subtype.ext (words_specialise hx M.property N.property (congrArg Subtype.val he))

/-- The quotient between the two concrete matrix algebras takes
the original generators to the corresponding specialised ones. -/
noncomputable def specialise (hx : InClosure S v x) : algebra f v →ₐ[k] algebra f x :=
  (existsUnique_specialisation f hx).exists.choose

lemma specialise_evaluate (hx : InClosure S v x) (M : words I f) :
    specialise f hx (evaluate f v M) = evaluate f x M :=
  AlgHom.congr_fun (existsUnique_specialisation f hx).exists.choose_spec M

lemma specialise_surjective (hx : InClosure S v x) :
    Function.Surjective (specialise f hx) := by
  intro M
  obtain ⟨N,rfl⟩ := evaluate_surjective f x M
  exact ⟨_,specialise_evaluate f hx N⟩

lemma finrank_le (hx : InClosure S v x) :
    Module.finrank k (algebra f x) ≤ Module.finrank k (algebra f v) :=
  LinearMap.finrank_le_finrank_of_surjective
    (show Function.Surjective (specialise f hx).toLinearMap from specialise_surjective f hx)

noncomputable def generator (v : I → WithConv (A →ₐ[k] k)) (i : I) : algebra f v :=
  ⟨mat f (v i),Algebra.subset_adjoin ⟨i,rfl⟩⟩

lemma specialise_generator (hx : InClosure S v x) (i : I) :
    specialise f hx (generator f v i) = generator f x i :=
  specialise_evaluate f hx ⟨fun z => mat f (z i),Algebra.subset_adjoin ⟨i,rfl⟩⟩

/-- The image in the full matrix algebra. -/
noncomputable def substitution (hx : InClosure S v x) :
    algebra f v →ₐ[k] Matrix (Fin n) (Fin n) k :=
  (algebra f x).val.comp (specialise f hx)

lemma substitution_apply (hx : InClosure S v x) (i : I) :
    substitution f hx (generator f v i) = mat f (x i) := by
  rw [substitution,AlgHom.comp_apply,specialise_generator]
  rfl

theorem substitution_trans (hx : InClosure S v x) (hw : InClosure S x w) :
    (specialise f hw).comp (specialise f hx) = specialise f (hx.trans hw) := by
  apply AlgHom.ext
  intro M
  obtain ⟨M,rfl⟩ := evaluate_surjective f v M
  rw [AlgHom.comp_apply,specialise_evaluate,specialise_evaluate,specialise_evaluate]

end RelativeOrbit

end AlgebraicGeometry.GroupScheme
