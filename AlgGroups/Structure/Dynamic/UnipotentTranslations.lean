import AlgGroups.Structure.Borel.JordanKolchin

/-!
# Invariant regular functions for unipotent translations

A dense open double coset of point subgroups consisting of unipotent
elements fills a connected affine group. Apply the common fixed vector
theorem separately to the two translation actions on regular functions.
The point subgroups need not be closed.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section Fixed

variable {k : Type u} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Unipotence descends to an invariant subrepresentation. -/
theorem IsUnipotentElem.of_injective_intertwiner {a : V ≃ₗ[k] V} {b : W ≃ₗ[k] W}
    (hb : IsUnipotentElem b) (f : V →ₗ[k] W) (hf : Function.Injective f)
    (h : ∀ x, f (a x) = b (f x)) : IsUnipotentElem a := by
  have hh (n : ℕ) (x : V) :
      f (((a.toLinearMap - 1) ^ n) x) = ((b.toLinearMap - 1) ^ n) (f x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.sub_apply, map_sub, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        h, ih, one_apply_eq_self, one_apply_eq_self, ih]
  obtain ⟨n, hn⟩ := hb
  refine ⟨n, LinearMap.ext fun x => hf ?_⟩
  rw [hh, hn, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Kolchin's fixed vector theorem in a nonzero invariant subspace. -/
theorem exists_fixed_in_submodule [IsAlgClosed k] [FiniteDimensional k V]
    {G : Type*} [Group G] (ρ : G →* (V ≃ₗ[k] V))
    (hu : ∀ g, IsUnipotentElem (ρ g)) (E : Submodule k V) (he : E ≠ ⊥)
    (hs : ∀ g x, x ∈ E → ρ g x ∈ E) :
    ∃ x ∈ E, x ≠ 0 ∧ ∀ g, ρ g x = x := by
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr he
  have hmap (g : G) : E.map (ρ g).toLinearMap = E := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hs g x hx
    · intro x hx
      refine ⟨ρ g⁻¹ x, hs _ _ hx, ?_⟩
      rw [LinearEquiv.coe_toLinearMap, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
  let σ (g : G) := LinearEquiv.ofSubmodules (ρ g) E E (hmap g)
  have happ (g : G) (x : E) : E.subtype (σ g x) = ρ g (E.subtype x) := rfl
  have hmul : ∀ a ∈ Set.range σ, ∀ b ∈ Set.range σ, a * b ∈ Set.range σ := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    refine ⟨g * h, LinearEquiv.ext fun x => E.subtype_injective ?_⟩
    rw [mul_apply_eq_comp, happ, happ, happ, map_mul, mul_apply_eq_comp]
  obtain ⟨v, hv, hf⟩ := kolchin_exists_common_fixed_vec (Set.range σ) hmul (by
    rintro _ ⟨g, rfl⟩
    exact (hu g).of_injective_intertwiner E.subtype E.subtype_injective (happ g))
  exact ⟨v, v.property, fun h => hv (Subtype.ext h),
    fun g => congrArg Subtype.val (hf (σ g) ⟨g, rfl⟩)⟩

end Fixed

/-- A regular function taking at most one nonzero value is constant on
an irreducible affine variety. -/
theorem eq_algebraMap_of_unique_nonzero_value {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsDomain A]
    {a : A} (ha : a ≠ 0) {b : k} (h : ∀ x : A →ₐ[k] k, x a ≠ 0 → x a = b) :
    a = algebraMap k A b := by
  by_contra he
  obtain ⟨x, hx⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (mul_ne_zero ha (sub_ne_zero.mpr he))
  rw [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, mul_ne_zero_iff] at hx
  exact hx.2 (sub_eq_zero.mpr (h x hx.1))

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]

/-- An invariant subspace of regular functions contains a nonzero
right-invariant function if all translating points are unipotent. -/
theorem exists_right_invariant (S : Subgroup (WithConv (A →ₐ[k] k)))
    (hu : ∀ g ∈ S, IsUnipotentPoint g)
    (E : Submodule k A) {a : A} (ha : a ∈ E) (hne : a ≠ 0)
    (hs : ∀ g ∈ S, ∀ x ∈ E, rightTransAlgHom g x ∈ E) :
    ∃ f ∈ E, f ≠ 0 ∧ ∀ g ∈ S, ∀ x : WithConv (A →ₐ[k] k), (x * g).ofConv f = x.ofConv f := by
  obtain ⟨W, hW, haw⟩ := (regularComodule k A).exists_fg_subcomodule_mem a
  let V := E.comap W.toSubmodule.subtype
  have hv : V ≠ ⊥ := by
    intro h
    have hmem : (⟨a, haw⟩ : W.toSubmodule) ∈ V := ha
    rw [h, Submodule.mem_bot] at hmem
    exact hne (congrArg Subtype.val hmem)
  let ρ := W.toComodule.toAutHom.comp S.subtype
  have hρ (g : S) : IsUnipotentElem (ρ g) :=
    (isUnipotentPoint_iff_forall_subcomodule _).mp (hu _ g.property) W
  have hstable (g : S) (x : W.toSubmodule) (hx : x ∈ V) : ρ g x ∈ V := by
    change (W.toComodule.toAutHom g.val x : A) ∈ E
    rw [regularSubcomodule_toAutHom_apply]
    exact hs _ g.property _ hx
  obtain ⟨v, hv, hne', hf⟩ := exists_fixed_in_submodule ρ hρ V hv hstable
  refine ⟨v, hv, fun h => hne' (Subtype.ext h), ?_⟩
  intro g hg x
  have he := regularSubcomodule_toAutHom_apply W g v
  have hv' : rightTransAlgHom g v.val = v.val :=
    he.symm.trans (congrArg Subtype.val (hf ⟨g, hg⟩))
  rw [← comp_rightTransAlgHom, AlgHom.comp_apply, hv']

/-- If XY contains a nonempty basic open then XY is the entire group.
Here X,Y are arbitrary subgroups of unipotent points. First take a
nonzero right Y-invariant function supported in XY. Invert, and take
a nonzero right X-invariant function in the left Y-fixed subspace with
support in YX. It is constant on its support, hence everywhere. -/
theorem exists_mul_of_basicOpen_of_unipotent [Algebra.FiniteType k A] [IsDomain A]
    (X Y : Subgroup (WithConv (A →ₐ[k] k)))
    (hx : ∀ g ∈ X, IsUnipotentPoint g) (hy : ∀ g ∈ Y, IsUnipotentPoint g)
    {a : A} (ha : a ≠ 0)
    (h : ∀ g : WithConv (A →ₐ[k] k), g.ofConv a ≠ 0 → ∃ x ∈ X, ∃ y ∈ Y, g = x * y)
    (g : WithConv (A →ₐ[k] k)) : ∃ x ∈ X, ∃ y ∈ Y, g = x * y := by
  let D (z : WithConv (A →ₐ[k] k)) := ∃ x ∈ X, ∃ y ∈ Y, z = x * y
  let E : Submodule k A := {
    carrier := {f | ∀ z, ¬D z → z.ofConv f = 0}
    zero_mem' := fun z _ => map_zero _
    add_mem' := fun ha hb z hz => by rw [map_add, ha z hz, hb z hz, zero_add]
    smul_mem' := fun r _ he z hz => by rw [map_smul, he z hz, smul_zero] }
  have hE (y) (hY : y ∈ Y) (f) (hf : f ∈ E) : rightTransAlgHom y f ∈ E := by
    intro z hz
    change (z.ofConv.comp (rightTransAlgHom y)) f = 0
    rw [comp_rightTransAlgHom]
    apply hf
    rintro ⟨v, hv, w, hw, he⟩
    exact hz ⟨v, hv, w * y⁻¹, mul_mem hw (inv_mem hY), by
      rw [← mul_assoc, ← he, mul_inv_cancel_right]⟩
  have ha' : a ∈ E := fun z hz => Classical.byContradiction fun he => hz (h z he)
  obtain ⟨f, hf, hf0, hfy⟩ := exists_right_invariant Y hy E ha' ha hE
  let F : Submodule k A := {
    carrier := {b | (∀ z, ¬D z⁻¹ → z.ofConv b = 0) ∧
      ∀ y ∈ Y, ∀ z : WithConv (A →ₐ[k] k), (y * z).ofConv b = z.ofConv b}
    zero_mem' := ⟨fun z _ => map_zero _, fun _ _ _ => by simp⟩
    add_mem' := fun hu hv => ⟨fun z hz => by rw [map_add, hu.1 z hz, hv.1 z hz, zero_add],
      fun y hy' z => by rw [map_add, map_add, hu.2 y hy', hv.2 y hy']⟩
    smul_mem' := fun r _ hu => ⟨fun z hz => by rw [map_smul, hu.1 z hz, smul_zero],
      fun y hy' z => by rw [map_smul, map_smul, hu.2 y hy']⟩ }
  have hF (x) (hX : x ∈ X) (b) (hb : b ∈ F) : rightTransAlgHom x b ∈ F := by
    constructor
    · intro z hz
      change (z.ofConv.comp (rightTransAlgHom x)) b = 0
      rw [comp_rightTransAlgHom]
      apply hb.1
      rintro ⟨v, hv, w, hw, he⟩
      exact hz ⟨x * v, mul_mem hX hv, w, hw, by
        rw [mul_assoc, ← he, mul_inv_rev, mul_inv_cancel_left]⟩
    · intro y hY z
      change ((y * z).ofConv.comp (rightTransAlgHom x)) b = (z.ofConv.comp (rightTransAlgHom x)) b
      rw [comp_rightTransAlgHom, comp_rightTransAlgHom, mul_assoc]
      exact hb.2 y hY _
  have hinv (x : WithConv (A →ₐ[k] k)) : x.ofConv (HopfAlgebra.antipode k f) = (x⁻¹).ofConv f := rfl
  have hf' : HopfAlgebra.antipode k f ∈ F := by
    refine ⟨fun z hz => (hinv z).trans (hf _ hz), ?_⟩
    intro y hY z
    rw [hinv, hinv, mul_inv_rev, hfy _ (inv_mem hY)]
  have hf0' : HopfAlgebra.antipode k f ≠ 0 := by
    obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hf0
    intro he
    have eq := hinv (WithConv.toConv φ)⁻¹
    rw [he, map_zero, inv_inv] at eq
    exact hφ eq.symm
  obtain ⟨b, hb, hb0, hbx⟩ := exists_right_invariant X hx F hf' hf0' hF
  let v := (1 : WithConv (A →ₐ[k] k)).ofConv b
  have hval (z : WithConv (A →ₐ[k] k)) (hz : z.ofConv b ≠ 0) : z.ofConv b = v := by
    obtain ⟨x, hX, y, hY, he⟩ := Classical.byContradiction (p := D z⁻¹) fun hn => hz (hb.1 z hn)
    rw [← inv_inv z, he, mul_inv_rev, hb.2 _ (inv_mem hY)]
    simpa only [one_mul] using hbx _ (inv_mem hX) 1
  have he := eq_algebraMap_of_unique_nonzero_value hb0 (b := v)
    (fun φ => hval (WithConv.toConv φ))
  by_contra hn
  have hv := hb.1 g⁻¹ (by rwa [inv_inv])
  rw [he, AlgHom.commutes, Algebra.algebraMap_self_apply] at hv
  exact hb0 (he.trans (by rw [hv, map_zero]))

end AlgebraicGeometry.GroupScheme
