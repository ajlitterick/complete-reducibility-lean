import Mathlib.Algebra.Polynomial.Roots

/-! # Polynomial trajectories on the multiplicative group -/

open Polynomial

universe u v

namespace AffineDynamics

variable {k : Type u} [Field k] {f g : kˣ → k} {a b : k}

/-- Extension of a function on the units to a polynomial with a
prescribed value at the origin. -/
def Extends (f : kˣ → k) (a : k) : Prop :=
  ∃ p : k[X], p.eval 0 = a ∧ ∀ t : kˣ, p.eval t.val = f t

namespace Extends

lemma const (a : k) : Extends (fun _ => a) a :=
  ⟨C a,eval_C,fun _ => eval_C⟩

lemma add (hf : Extends f a) (hg : Extends g b) : Extends (fun t => f t + g t) (a+b) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  exact ⟨p+q,by rw [eval_add,hp,hq],fun t => by rw [eval_add,hp',hq']⟩

lemma mul (hf : Extends f a) (hg : Extends g b) : Extends (fun t => f t * g t) (a*b) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  exact ⟨p*q,by rw [eval_mul,hp,hq],fun t => by rw [eval_mul,hp',hq']⟩

lemma sum {I : Type v} [Fintype I] {f : kˣ → I → k} {a : I → k}
    (h : ∀ i, Extends (fun t => f t i) (a i)) :
    Extends (fun t => ∑ i, f t i) (∑ i, a i) := by
  unfold Extends at h
  choose p hp he using h
  exact ⟨∑ i, p i,by rw [eval_finsetSum]; simp only [hp],
    fun t => by rw [eval_finsetSum]; simp only [he]⟩

lemma pow (n : ℕ) : Extends (fun t : kˣ => t.val ^ n) ((0 : k) ^ n) :=
  ⟨X^n,by rw [eval_pow,eval_X],fun _ => by rw [eval_pow,eval_X]⟩

variable [Infinite k]

lemma poly_eq {p q : k[X]} (he : ∀ t : kˣ, p.eval t.val = q.eval t.val) : p = q := by
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0 : k)).infinite_compl.mono
  intro x hx
  exact he (Units.mk0 x hx)

theorem unique (hf : Extends f a) (hg : Extends f b) : a = b := by
  obtain ⟨p,rfl,hp⟩ := hf
  obtain ⟨q,rfl,hq⟩ := hg
  exact congrArg (eval 0) (poly_eq fun t => (hp t).trans (hq t).symm)

/-- A nonzero coefficient cannot carry a pole. -/
theorem weight {d : ℤ} :
    Extends (fun t : kˣ => (↑(t ^ d) : k) * a) b ↔
      (d < 0 → a = 0) ∧ b = if d = 0 then a else 0 := by
  rcases lt_trichotomy d 0 with hn | rfl | hp
  · rw [ite_eq_right hn.ne]
    constructor
    · intro h
      obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (neg_pos.mpr hn).le
      have h' : 0 < m := by omega
      have he (t : kˣ) : t.val ^ m * ((↑(t ^ d) : k) * a) = a := by
        rw [← Units.val_pow_eq_pow_val,← zpow_natCast,← hm,zpow_neg,← mul_assoc,
          ← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
      have ht := (pow (k := k) m).mul h
      simp only [he,zero_pow h'.ne',zero_mul] at ht
      have ha := (unique (const a) ht)
      subst a
      simp only [mul_zero] at h
      exact ⟨fun _ => rfl,h.unique (const _)⟩
    · rintro ⟨ha,rfl⟩
      simp only [ha hn,mul_zero]
      exact const _
  · simp only [zpow_zero,Units.val_one,one_mul,lt_self_iff_false,false_implies,true_and]
    exact ⟨fun h => h.unique (const _),by rintro rfl; exact const _⟩
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  have hm : 0 < m := by omega
  have h := (pow (k := k) m).mul (const a)
  simp only [zero_pow hm.ne',zero_mul] at h
  simp only [zpow_natCast,Units.val_pow_eq_pow_val,not_lt.mpr hp.le,false_implies,true_and,
    ite_eq_right hp.ne']
  exact ⟨fun h' => h'.unique h,by rintro rfl; exact h⟩

end Extends

end AffineDynamics
