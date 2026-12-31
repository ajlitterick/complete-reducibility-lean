import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Shear

/-! # A splitting adapted to the characteristic-two isotropic diagonal -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {ρ : Representation k Γ W}

/-- Coordinates adapted to the diagonal and a totally isotropic opposite.
The second coordinate is the quotient map \((x,y) \mapsto x-y\). -/
structure Frame (hd : D.B.Nondegenerate) where
  e : (W × W) ≃ₗ[k] (W × W)
  first : ∀ x, e (x,0) = (x,x)
  quotient : ∀ z, (e z).1 - (e z).2 = z.2
  rightB : ∀ x y, (orthSum hd hd (same D)).B (e (0,x)) (e (0,y)) = 0
  rightQ : ∀ x, (orthSum hd hd (same D)).Q (e (0,x)) = 0

lemma Frame.splitPair {hd : D.B.Nondegenerate} (F : Frame hd) (h₂ : (2 : k) = 0) :
    SplitPair (orthSum hd hd (same D)) F.e :=
  ⟨fun x y => by simp [F.first, twice_zero h₂], fun x => by simp [F.first, twice_zero h₂],
    F.rightB, F.rightQ⟩

private lemma exists_section (L : Submodule k (W × W)) (hc : IsCompl L (slope W (1 : k))) :
    ∃ s : W →ₗ[k] (W × W), (∀ x, s x ∈ L) ∧ ∀ x, (s x).1 - (s x).2 = x := by
  let r := (LinearMap.fst k W W - LinearMap.snd k W W).comp L.subtype
  have hr : Function.Bijective r := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      rintro ⟨⟨x,y⟩, h⟩ hz
      change x - y = 0 at hz
      exact Subtype.ext (Submodule.disjoint_def.mp hc.disjoint _ h
        (mem_slope.mpr (by simpa using (sub_eq_zero.mp hz).symm)))
    · intro x
      have hx : (x,0) ∈ L ⊔ slope W (1 : k) := by rw [hc.sup_eq_top]; exact mem_top
      obtain ⟨⟨a,b⟩, hab, ⟨c,d⟩, hcd, h⟩ := Submodule.mem_sup.mp hx
      have hd : d = c := by simpa using mem_slope.mp hcd
      subst d
      have ha : a + c = x := congrArg Prod.fst h
      have hb : b + c = 0 := congrArg Prod.snd h
      exact ⟨⟨(a,b),hab⟩, show a - b = x by rw [eq_neg_of_add_eq_zero_left hb, sub_neg_eq_add, ha]⟩
  let a := LinearEquiv.ofBijective r hr
  exact ⟨L.subtype.comp a.symm.toLinearMap, fun x => (a.symm x).property, a.apply_symm_apply⟩

private lemma section_equiv (s : W →ₗ[k] (W × W)) (hs : ∀ x, (s x).1 - (s x).2 = x) :
    ∃ e : (W × W) ≃ₗ[k] (W × W), ∀ z, e z = (z.1,z.1) + s z.2 := by
  let f := ((LinearMap.id : W →ₗ[k] W).prod LinearMap.id).coprod s
  have hf (z : W × W) : f z = (z.1,z.1) + s z.2 := rfl
  have hq (z : W × W) : (f z).1 - (f z).2 = z.2 := by simp [hf, hs]
  have hb : Function.Bijective f := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      rintro ⟨x,y⟩ hz
      rw [LinearMap.mem_ker] at hz
      have hy : y = 0 := by simpa [hz] using (hq (x,y)).symm
      subst y
      have hx : x = 0 := by simpa [hf] using congrArg Prod.fst hz
      exact Prod.ext hx rfl
    · rintro ⟨x,y⟩
      let z := x - y
      refine ⟨(x - (s z).1,z), Prod.ext ?_ ?_⟩
      · simp [hf]
      · change x - (s z).1 + (s z).2 = y
        rw [show x - (s z).1 + (s z).2 = x - ((s z).1 - (s z).2) by abel, hs, show z = x - y from rfl, sub_sub_cancel]
  exact ⟨LinearEquiv.ofBijective f hb, hf⟩

theorem exists_frame [FiniteDimensional k W] [Nontrivial W] (hd : D.B.Nondegenerate)
    (h₂ : (2 : k) = 0) : Nonempty (Frame hd) := by
  have hu := slope_one_null hd h₂
  obtain ⟨L,hL,hc,_⟩ := hu.partner
  rw [orthogonal_slope hd ((null_slope hd _).mp hu)] at hc
  obtain ⟨s,hs,hr⟩ := exists_section L hc
  obtain ⟨e,he⟩ := section_equiv s hr
  have h (y : W) : e (0,y) ∈ L := by rw [he]; exact L.add_mem L.zero_mem (hs y)
  exact ⟨⟨e, fun x => by simp [he], fun z => by simp [he,hr],
    fun x y => hL.1 (h y) _ (h x), fun x => hL.2 _ (h x)⟩⟩

namespace Frame

variable {hd : D.B.Nondegenerate} (F : Frame hd)

lemma sum (z : W × W) : F.e z = F.e (z.1,0) + F.e (0,z.2) := by simp [← map_add]

lemma inverse_snd (z : W × W) : (F.e.symm z).2 = z.1 - z.2 := by
  simpa using (F.quotient (F.e.symm z)).symm

lemma shear_in_frame (s : k) (z : W × W) :
    shear W s (F.e z) = F.e (z.1 + s • z.2, z.2) := by
  have h : (z.1 + s • z.2, z.2) = z + (s • z.2, 0) := Prod.ext rfl (add_zero _).symm
  change ((F.e z).1 + _, (F.e z).2 + _) = _
  rw [h, map_add, F.first, F.quotient]
  rfl

end Frame

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
