import Mathlib.Algebra.Algebra.Hom

/-! # Descent of homomorphisms of associative algebras along a surjection -/

namespace AlgHom

variable {k A B C : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Semiring C]
  [Algebra k A] [Algebra k B] [Algebra k C]

/-- A fibrewise constant algebra homomorphism factors uniquely
through a surjection, also for noncommutative semirings. -/
theorem existsUnique_comp_of_surjective (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (g : A →ₐ[k] C) (h : ∀ a b, f a = f b → g a = g b) :
    ∃! u : B →ₐ[k] C, u.comp f = g := by
  obtain ⟨s,hs⟩ := hf.hasRightInverse
  have he (a : A) : g (s (f a)) = g a := h _ _ (hs _)
  let u : B →ₐ[k] C :=
    { toFun := fun b => g (s b)
      map_zero' := by rw [← map_zero f,he,map_zero]
      map_one' := by rw [← map_one f,he,map_one]
      map_add' := by
        intro x y
        obtain ⟨a,rfl⟩ := hf x
        obtain ⟨b,rfl⟩ := hf y
        rw [← map_add,he,he,he,map_add]
      map_mul' := by
        intro x y
        obtain ⟨a,rfl⟩ := hf x
        obtain ⟨b,rfl⟩ := hf y
        rw [← map_mul,he,he,he,map_mul]
      commutes' := fun r => by rw [← f.commutes,he,g.commutes] }
  refine ⟨u,AlgHom.ext he,?_⟩
  intro v hv
  ext b
  obtain ⟨a,rfl⟩ := hf b
  exact (AlgHom.congr_fun hv a).trans (he a).symm

end AlgHom
