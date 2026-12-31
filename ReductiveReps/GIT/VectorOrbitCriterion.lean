import AlgGroups.Structure.Dynamic.OpenCellFactorization
import ReductiveReps.GIT.VectorLimits

/-!
# Unipotent correction and the closed orbit criterion

The big-cell argument for vectors uses the same neighbourhood of the
identity as the argument for conjugation in OrbitCellTransport.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.VectorOrbit

variable {k V B : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing B] [HopfAlgebra k B]
  {ρ : Representation k (WithConv (B →ₐ[k] k)) V} {v w : V}
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

/-- For each admissible cocharacter, a unipotent conjugate fixes v. -/
def Correctable (ρ : Representation k (Pt B) V) (v : V) : Prop :=
  ∀ c : Cocharacter k (Spec[k] B), WeightGE ρ c 0 v →
    ∃ u ∈ uniSubgroup k k c, ∀ t : kˣ, ρ (cocharEval (k := k) (cocharConj u c) t) v = v

variable [IsAlgClosed k] [Algebra.FiniteType k B] (c : Cocharacter k (Spec[k] B))

private lemma cell_neighbourhood [_root_.IsReduced B] :
    ∃ b : B, (1 : WithConv (B →ₐ[k] k)).ofConv b ≠ 0 ∧
      ∀ g : WithConv (B →ₐ[k] k), g.ofConv b ≠ 0 →
        ∃ u ∈ uniSubgroup k k c, ∃ p ∈ parSubgroup k k c.neg, g = u*p := by
  have h := (mem_range_cellMul_iff c.neg
    (Spec.mapMulEquiv (1 : WithConv (B →ₐ[k] k)))).mpr
    ⟨1,one_mem _,1,one_mem _,by rw [map_one,one_mul]⟩
  obtain ⟨_,⟨_,⟨b,rfl⟩,rfl⟩,hb,hs⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
    h (isOpenImmersion_cellMul c.neg).base_open.isOpen_range
  refine ⟨b,(mapMulEquiv_mem_basicOpen_iff _ _).mp hb,fun g hg => ?_⟩
  obtain ⟨u,hu,p,hp,he⟩ := (mem_range_cellMul_iff c.neg (Spec.mapMulEquiv g)).mp
    (hs ((mapMulEquiv_mem_basicOpen_iff g b).mpr hg))
  obtain ⟨u,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := B) (T := k)).surjective u
  obtain ⟨p,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := B) (T := k)).surjective p
  rw [show c.neg.neg = c from cochar_ext_eval fun t => by
    rw [cocharEval_neg,cocharEval_neg,inv_inv],mem_dynamicUnipotent_mapMulEquiv_iff] at hu
  rw [mem_dynamicParabolic_mapMulEquiv_iff] at hp
  exact ⟨_,hu,_,hp,Spec.mapMulEquiv.injective (he.trans (map_mul _ _ _).symm)⟩

omit [Algebra.FiniteType k B] in
private lemma cell_left (t : kˣ) {u p : WithConv (B →ₐ[k] k)}
    (hu : u ∈ uniSubgroup k k c) (hp : p ∈ parSubgroup k k c.neg) :
    ∃ z ∈ uniSubgroup k k c, ∃ y ∈ parSubgroup k k c.neg,
      (cocharEval (k := k) c t)⁻¹ * (u*p) = z*y := by
  let l := (cocharEval (k := k) c t)⁻¹
  have hl := inv_mem (mem_leviSubgroup_cocharEval c t)
  have hn : l ∈ leviSubgroup k k c.neg := by rw [leviSubgroup_neg]; exact hl
  have hneg : c.neg.neg = c := cochar_ext_eval fun t => by
    rw [cocharEval_neg,cocharEval_neg,inv_inv]
  have hc := mem_uniSubgroup_neg_conj_of_mem_leviSubgroup c.neg hn (hneg.symm ▸ hu)
  rw [hneg] at hc
  exact ⟨_,hc,
    l*p,mul_mem (leviSubgroup_le_parSubgroup c.neg k hn) hp,by dsimp [l]; group⟩

variable [IsDomain B] [FiniteDimensional k V]

/-- A degeneration remaining in its orbit can be corrected in U(c). -/
theorem correction (hρ : IsRational ρ) (hv : WeightGE ρ c 0 v)
    (hl : HasLimit ρ c v w) (hw : w ∈ orbit ρ v) :
    ∃ u ∈ uniSubgroup k k c, ∀ s : kˣ, ρ (cocharEval (k := k) (cocharConj u c) s) v = v := by
  obtain ⟨g,hg⟩ := hw
  change ρ g v = w at hg
  have hg' : ρ g⁻¹ w = v := by
    rw [← hg,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  obtain ⟨b,hb,hcell⟩ := cell_neighbourhood c
  obtain ⟨f,hf,hn,hopen⟩ := open_at_one hρ w b hb
  obtain ⟨t,ht⟩ := hl.punctured hf hn
  let l := cocharEval (k := k) c t
  have hmem : ρ l v ∈ orbit ρ w := ⟨l * g⁻¹,by
    change ρ (l * g⁻¹) w = _
    rw [map_mul,mul_apply_eq_comp,hg']⟩
  obtain ⟨z,hz,he⟩ := hopen _ (fun _ _ h => h _ hmem) ht
  obtain ⟨u,hu,p,hp,rfl⟩ := hcell z hz
  obtain ⟨a,ha,d,hd,had⟩ := cell_left c t hu hp
  have he' : ρ a⁻¹ v = ρ d w := by
    have hi : ρ (a*d) w = v := by
      rw [← had,map_mul,mul_apply_eq_comp,he,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,
        map_one,one_apply_eq_self]
    rw [← hi,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_left]
  have hpa := (mem_parSubgroup_iff k k c a).mpr ((mem_uniSubgroup_iff k k c a).mp ha).1
  have hop : WeightGE ρ c.neg 0 (ρ a⁻¹ v) := by
    rw [he']
    apply WeightGE.map_of_mem hρ _ hd
    intro f
    refine ⟨Polynomial.C (f w), fun s => ?_⟩
    rw [cocharEval_neg,← cocharEval_inv,hl.fixed,zpow_zero,one_mul,Polynomial.eval_C]
  refine ⟨a,ha,fun s => ?_⟩
  have hs := fixed_of_opposite (hv.map_of_mem hρ (inv_mem hpa)) hop s
  rw [cocharEval_cocharConj,mul_assoc,map_mul,mul_apply_eq_comp,map_mul,mul_apply_eq_comp,hs,
    ← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]

/-- Failure of the correction criterion provides a boundary limit. -/
theorem boundary_limit (hρ : IsRational ρ) (h : ¬ Correctable ρ v) :
    ∃ (d : Cocharacter k (Spec[k] B)) (x : V), HasLimit ρ d v x ∧ x ∈ boundary ρ v := by
  by_contra hn
  apply h
  intro d hd
  obtain ⟨x,hx⟩ := exists_limit hd
  exact correction d hρ hd hx (by by_contra h; exact hn ⟨d,x,hx,hx.inClosure,h⟩)

omit [Algebra.FiniteType k B] [IsDomain B] [FiniteDimensional k V] in
private lemma not_fixed_of_positive {v : V} (hn : v ≠ 0) (h : WeightGE ρ c 1 v)
    (hf : ∀ t : kˣ, ρ (cocharEval (k := k) c t) v = v) : False := by
  obtain ⟨f,hf'⟩ : ∃ f : Module.Dual k V, f v ≠ 0 := by
    by_contra! hz
    exact hn ((Module.forall_dual_apply_eq_zero_iff k _).mp hz)
  obtain ⟨q,hq⟩ := h f
  have hi : (1 : ℤ) ≤ 0 := le_of_forall_mul_zpow_eq hf' (q := q) fun t => by
    rw [zpow_zero,mul_one,← hq t,hf]
  omega

/-- Hilbert–Mumford and unipotent correction in a rational representation
of a connected reductive group. -/
theorem closed_iff_correctable (hred : IsReductive k (Spec[k] B)) (hρ : IsRational ρ) (v : V) :
    Closed k (orbit ρ v) ↔ Correctable ρ v := by
  constructor
  · intro h d hd
    obtain ⟨w,hw⟩ := exists_limit hd
    exact correction d hρ hd hw (h _ hw.inClosure)
  intro h x hx
  by_contra hn
  obtain ⟨W,_,_,_,σ,ev,hσ,he,hr,hv,hb,_⟩ := boundary_rep hρ v
  obtain ⟨θ,hθ⟩ := exists_orbit_algHom (A := B) (polynomials k V) (fun g => ρ g v)
    (fun _ hf => regular_orbit hρ v hf)
  obtain ⟨d,hd,hw⟩ := exists_cochar_of_algHom hred hρ hσ v (ev v) θ
    ((Pi.evalAlgHom k (fun _ => k) x).comp (polynomials k V).val)
    (fun f hf => hx f.val f.property (by
      rintro _ ⟨g,rfl⟩
      have hh := hθ f g
      rw [hf,map_zero] at hh
      exact hh.symm))
    (fun l => ⟨⟨_,dual_mem l⟩,fun g => hθ _ g⟩)
    (fun l => ⟨⟨_,hr l⟩,by change l (ev x) = 0; rw [hb x ⟨hx,hn⟩,map_zero],
      fun g => (hθ _ g).trans (congrArg l (he _ _).symm)⟩)
  obtain ⟨u,hu,hf⟩ := h d hd
  have hp := (mem_parSubgroup_iff k k d u).mpr ((mem_uniSubgroup_iff k k d u).mp hu).1
  have hw' := (weightGE_cocharConj_iff u).mpr (hw.map_of_mem hσ (inv_mem hp))
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at hw'
  exact not_fixed_of_positive _ hv hw' fun t => by rw [he,hf]

end AlgebraicGeometry.GroupScheme.VectorOrbit
