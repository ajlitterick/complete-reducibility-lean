import ReductiveReps.LowHeight.TranslationEstimate

/-!
# A translation cannot identify the two linked weights

If the last step identifies them, their difference is `w - v`, where
`v` is a weight of the small module. The Casimir difference divided
by two is then a positive multiple of the characteristic. The bounds
on this step make it strictly smaller than the characteristic.
-/

namespace IntVector.Dat

variable {D : Dat} {r : ℕ} {t : Fin r} {c : Fin r → ℤ} {w : List ℤ}
  {v : Fin r → ℤ} {g : Fin r → ℕ}

theorem Step.upper (h : D.Step c t w v g) (ht : D.qq r t = 1)
    {x y u : Fin r → ℤ} (hu : ∀ i, 0 ≤ u i) {j : ℕ}
    (hy : ∀ i, y i = u i + (j : ℤ) * (if i = t then 1 else 0))
    (hxy : x - y = vec r w - v) :
    ∑ i, (g i : ℤ) * D.qq r i * (x i + y i + 2) ≤
      (∑ i, u i * c i) + 2 * (∑ i, (g i : ℤ)) + 8 * ((g t : ℤ) + j) := by
  have he (i : Fin r) :
      (g i : ℤ) * D.qq r i * (x i + y i + 2) =
      u i * (2 * (g i : ℤ) * D.qq r i) +
      (g i : ℤ) * D.qq r i * (vec r w i - v i + 2) +
      (if i = t then 2 * (g t : ℤ) * j else 0) := by
    have hi := congrFun hxy i
    rw [Pi.sub_apply,Pi.sub_apply] at hi
    rw [← hi]
    by_cases hit : i = t
    · subst i
      rw [hy,ht,ite_eq_left rfl,ite_eq_left rfl]
      ring
    rw [hy,ite_eq_right hit,ite_eq_right hit]
    ring
  rw [Finset.sum_congr rfl fun i _ => he i,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (h.pair i) (hu i))
  have h₂ : 2 * (g t : ℤ) * j ≤ 8 * j :=
    mul_le_mul_of_nonneg_right (by have := h.le; omega) (by omega)
  linarith [h.quad]

theorem Step.no_collision (h : D.Step c t w v g) (hD : D.Valid r) (ht : D.qq r t = 1)
    {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {x y u : Fin r → ℤ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hu : ∀ i, 0 ≤ u i) {j : ℕ}
    (he : ∀ i, y i = u i + (j : ℤ) * (if i = t then 1 else 0))
    (hxy : x - y = vec r w - v) (hne : y ≠ x)
    (hcone : x - y = ∑ i, (g i : ℤ) • D.cart r i)
    (hd : (p : ℤ) ∣ ∑ i, (g i : ℤ) * D.qq r i * (x i + y i + 2))
    (hb : (∑ i, u i * c i) + 2 * (∑ i, (g i : ℤ)) + 8 * ((g t : ℤ) + j) < 2 * p) :
    False := by
  have hh := (h.upper ht hu he hxy).trans_lt hb
  obtain ⟨z,hz,_⟩ := hD.casimir hcone
  have hz' := hD.casimir_pos hx hy hne hcone
  rw [← hz] at hh hz' hd
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
  have hpn : p ∣ 2 * n := by exact_mod_cast hd
  have : p ∣ n := (hp.dvd_mul.mp hpn).resolve_left fun h' =>
    absurd (Nat.le_of_dvd (by omega) h') (by omega)
  exact (Nat.not_le.mpr (show n < p by omega)) (Nat.le_of_dvd (by omega) this)

end IntVector.Dat
