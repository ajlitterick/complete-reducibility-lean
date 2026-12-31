import AlgGroups.Structure.Kempf.LatticeOptimum

/-! # Galois-equivariant optimization

Impose all conjugate weight inequalities and use the sum of conjugate
squared lengths. This avoids any rationality requirement on the
geometric orbit-boundary representation or on the chosen Weyl form.
-/

namespace AlgebraicGeometry.GroupScheme.RationalKempf

universe u

variable {X J Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type u} [AddCommGroup Y]
    {e : J → Y → X} {test : X → ℤ → Prop} {q : X → ℤ}
    {b : LinearMap.BilinForm ℤ Y} {ρ : Γ → X → X} {d : Γ → Y →ₗ[ℤ] Y}
    {τ : Γ → J → J}

theorem FiniteStates.galois (h : FiniteStates e test)
    (he : ∀ σ i y, ρ σ (e i y) = e (τ σ i) (d σ y)) :
    FiniteStates e (fun x m => ∀ σ, test (ρ σ x) m) := by
  classical
  obtain ⟨S₀,C₀,hf⟩ := h
  choose S hS C hC ht using hf
  let a := fun (σ : Γ) (f : Y →+ ℤ) => f.comp (d σ).toAddMonoidHom
  let combine := fun (T : Γ → Finset (Y →+ ℤ)) =>
    Finset.univ.biUnion fun σ => (T σ).image (a σ)
  have mono (T : J → Finset (Y →+ ℤ)) (T₀ : Finset (Y →+ ℤ))
      (hT : ∀ i, T i ⊆ T₀) (i : J) :
      combine (fun σ => T (τ σ i)) ⊆ combine (fun _ => T₀) :=
    fun _ hf => by
      obtain ⟨σ,_,hg⟩ := Finset.mem_biUnion.mp hf
      exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.image_mono _ (hT _) hg⟩
  refine ⟨_,_,fun i => ⟨_,mono S S₀ hS i, _,mono C C₀ hC i, fun x m => ?_⟩⟩
  simp only [he,ht]
  constructor
  · intro H
    refine ⟨(H 1).1,?_,?_⟩
    · intro f hf
      obtain ⟨σ,_,hσ⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hσ
      exact (H σ).2.1 g hg
    · intro f hf
      obtain ⟨σ,_,hσ⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hσ
      exact (H σ).2.2 g hg
  · intro H σ
    refine ⟨H.1, fun f hf => H.2.1 (a σ f) ?_, fun f hf => H.2.2 (a σ f) ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_image_of_mem _ hf⟩
    · exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_image_of_mem _ hf⟩

/-- A finite group acts on the admissible cocharacters. The linear maps
d record the conjugates after returning to the chosen split torus. -/
theorem invariant_parabolic [Module.Finite ℤ Y] [Module.Free ℤ Y]
    (hs : ∀ x y, b x y = b y x) (hb : ∀ x, x ≠ 0 → 0 < b x x)
    (he : ∀ i x, q (e i x) = b x x) (h : FiniteStates e test)
    (hact : ∀ σ δ x, ρ σ (ρ δ x) = ρ (σ * δ) x)
    (hone : ∀ x, ρ 1 x = x)
    (hcompat : ∀ σ i y, ρ σ (e i y) = e (τ σ i) (d σ y))
    (hinj : Function.Injective (d 1))
    {P : Type*} {par : X → P}
    (halign : Aligns e (fun x m => ∀ σ, test (ρ σ x) m) (fun x => ∑ σ, q (ρ σ x)) par)
    (hex : ∃ a m, ∀ σ, test (ρ σ a) m) :
    ∃ a m, test a m ∧ ∀ σ, par (ρ σ a) = par a := by
  let B : LinearMap.BilinForm ℤ Y := LinearMap.mk₂ ℤ (fun x y => ∑ σ, b (d σ x) (d σ y))
    (fun _ _ _ => by simp [map_add,Finset.sum_add_distrib])
    (fun _ _ _ => by simp [map_smul,Finset.mul_sum])
    (fun _ _ _ => by simp [map_add,Finset.sum_add_distrib])
    (fun _ _ _ => by simp [map_smul,Finset.mul_sum])
  have hB : ∀ x y, B x y = ∑ σ, b (d σ x) (d σ y) := fun _ _ => rfl
  have hbs (x y : Y) : B x y = B y x := by
    rw [hB,hB]
    exact Finset.sum_congr rfl fun _ _ => hs _ _
  have hbp (x : Y) (hx : x ≠ 0) : 0 < B x x := by
    rw [hB]
    apply Finset.sum_pos'
    · intro σ _
      by_cases hz : d σ x = 0
      · simp [hz]
      exact (hb _ hz).le
    · exact ⟨1, Finset.mem_univ _, hb _ ((map_ne_zero_iff _ hinj).mpr hx)⟩
  have hbe (i : J) (x : Y) : ∑ σ, q (ρ σ (e i x)) = B x x := by
    simp only [hB,hcompat,he]
  obtain ⟨a,m,ha,hmax⟩ := optimal_parabolic (e := e) (q := fun x => ∑ σ, q (ρ σ x)) hbs hbp hbe (h.galois hcompat) halign hex
  refine ⟨a,m,hone a ▸ ha 1,fun σ => hmax _ (fun δ => by rw [hact]; exact ha _) ?_⟩
  simp only [hact]
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun δ => q (ρ δ a))

end AlgebraicGeometry.GroupScheme.RationalKempf
