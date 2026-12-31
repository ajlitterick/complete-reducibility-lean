import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Summand

/-! # The criterion on W₁ or W₂ for a normaliser of the corresponding block group -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

open Subgroup

namespace Summand

variable {D : ClassicalForm k W} {E : ClassicalForm k X}

omit [IsAlgClosed k] in
lemma left (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate) (h : SameKind D E) :
    Summand D E (orthSum hd he h) (LinearEquiv.refl k (W × X)) :=
  ⟨he,fun _ _ => rfl,fun _ => rfl⟩

omit [IsAlgClosed k] in
lemma right (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate) (h : SameKind D E) :
    Summand E D (orthSum hd he h) (LinearEquiv.prodComm k X W) :=
  ⟨hd,fun _ _ => add_comm _ _,fun _ => add_comm _ _⟩

variable {Y : Type*} [AddCommGroup Y] [Module k Y] {J : ClassicalForm k Y}
  {m : ℕ} {b : W ≃ₗ[k] (Fin m → k)} {a : (W × X) ≃ₗ[k] Y}
  (h : Summand D E J a) (s : SimpleAction D (natural D b))
  {H : Subgroup (Y ≃ₗ[k] Y)}
  (hi : H ≤ isometries J) (hn : H ≤ normalizer ((classical D b).map (block a) : Set _))

private def cut (a : (W × X) ≃ₗ[k] Y) (n : Y ≃ₗ[k] Y) : W →ₗ[k] W :=
  (LinearMap.fst k W X).comp (a.symm.toLinearMap.comp (n.toLinearMap.comp
    (a.toLinearMap.comp (LinearMap.inl k W X))))

include h s hi hn

private lemma cut_action (n : H) (x : W) : n.val (a (x,0)) = a (cut a n.val x,0) := by
  obtain ⟨y,hy⟩ := h.active s (hi n.property) (hn n.property) x
  simp [cut,hy]

private lemma cut_mul (n m : H) (x : W) :
    cut a n.val (cut a m.val x) = cut a (n*m).val x := by
  have he := h.cut_action s hi hn (n*m) x
  change n.val (m.val (a (x,0))) = _ at he
  rw [h.cut_action s hi hn m,h.cut_action s hi hn n] at he
  have he' := a.injective he
  have he'' := congrArg Prod.fst he'
  exact he''

omit h s hi hn [IsAlgClosed k] in
private lemma cut_one (a : (W × X) ≃ₗ[k] Y) (x : W) : cut a 1 x = x := by simp [cut]

/-- The restriction to the distinguished summand. -/
def onBlock : H →* (W ≃ₗ[k] W) where
  toFun n :=
    { toLinearMap := cut a n.val
      invFun := cut a (n⁻¹).val
      left_inv := fun x => (h.cut_mul s hi hn n⁻¹ n x).trans
        (by rw [inv_mul_cancel]; exact cut_one a _)
      right_inv := fun x => (h.cut_mul s hi hn n n⁻¹ x).trans
        (by rw [mul_inv_cancel]; exact cut_one a _) }
  map_one' := LinearEquiv.ext (cut_one a)
  map_mul' x y := LinearEquiv.ext fun z => (h.cut_mul s hi hn x y z).symm

lemma acts (n : H) (x : W) : n.val (a (x,0)) = a (h.onBlock s hi hn n x,0) :=
  h.cut_action s hi hn n x

lemma preserves (n : H) : h.onBlock s hi hn n ∈ isometries D := by
  constructor
  · intro x y
    have he := (hi n.property).1 (a (x,0)) (a (y,0))
    simpa [h.acts s hi hn, h.bil] using he
  · intro x
    have he := (hi n.property).2 (a (x,0))
    simpa [h.acts s hi hn, h.quad] using he

lemma modulo (n : H) :
    (block a (h.onBlock s hi hn n))⁻¹ * n.val ∈ centralizer ((classical D b).map (block a) : Set _) := by
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨t,_,ht⟩ := (mem_normalizer_iff.mp (hn n.property) _).mp
    (show block a g ∈ (classical D b).map (block a) from ⟨g,hg,rfl⟩)
  have he : n.val * block a g = block a t * n.val := by rw [ht]; group
  have ht' : h.onBlock s hi hn n * g = t * h.onBlock s hi hn n := by
    apply LinearEquiv.ext
    intro x
    have hh := DFunLike.congr_fun he (a (x,0))
    rw [mul_apply_eq_comp, mul_apply_eq_comp, block_apply,h.acts s hi hn,
      h.acts s hi hn,block_apply] at hh
    exact congrArg Prod.fst (a.injective hh)
  have ht'' := congrArg (block a) ht'
  rw [map_mul,map_mul] at ht''
  have he' : block a g * (block a (h.onBlock s hi hn n))⁻¹ =
      (block a (h.onBlock s hi hn n))⁻¹ * block a t := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc,ht'',mul_inv_cancel_right]
  rw [← mul_assoc, he', mul_assoc, mul_assoc, he]

omit hi in
/-- Example 3.10, last paragraph for i = 1 or 2. The action of H on
the chosen summand suffices for the relative test, including when an
element of the normaliser acts as an outer automorphism. -/
theorem relative_iff_onBlock (e : Y ≃ₗ[k] (Fin d → k))
    (hr : ClassicalReductive J e) (hh : H ≤ classical J e) :
    Relative J e ((classical D b).map (block a)) H ↔
      NullTest D (linear (h.onBlock s (hh.trans (classical_le J e)) hn).range.subtype) :=
  BlockEmbedding.relative_iff_action e (block_embedding b a) D J hr (h.block_le b e) hh _
    (h.preserves s _ hn) (h.modulo s _ hn)

end Summand

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
