import AlgGroups.Structure.Tori.ToriRigidity

/-! # Maps out of diagonal group algebras and character kernels -/

open AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {I J : Ideal (DiagHopf k M)} {Q : Type v} [AddCommGroup Q]

lemma diagHopfQuot_apply_mk (I : Ideal (DiagHopf k M)) [I.IsHopfIdeal k] (a : DiagHopf k M) :
    diagHopfQuotBialgEquiv I (Ideal.Quotient.mk I a) =
      diagMapBialgHom k (QuotientAddGroup.mk' (diagIdealSubgroup I)) a := rfl

theorem diagIdeal_mem_iff [I.IsHopfIdeal k] (a : DiagHopf k M) :
    a ∈ I ↔ diagMapBialgHom k (QuotientAddGroup.mk' (diagIdealSubgroup I)) a = 0 := by
  rw [← diagHopfQuot_apply_mk,map_eq_zero_iff (diagHopfQuotBialgEquiv I) (diagHopfQuotBialgEquiv I).injective,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Maps induced by integer characters are allowed to land in a group
algebra in a different universe, in particular the Laurent algebra. -/
theorem diagIdeal_killed_iff [I.IsHopfIdeal k] (f : M →+ Q) :
    (∀ a ∈ I, AddMonoidAlgebra.mapDomainAlgHom k k f a = 0) ↔
      diagIdealSubgroup I ≤ f.ker := by
  constructor
  · intro h m hm
    have he := h (AddMonoidAlgebra.single m (1 : k) - 1) hm
    rw [map_sub,map_one,sub_eq_zero,AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single,AddMonoidAlgebra.one_def] at he
    exact AddMonoidAlgebra.single_left_injective one_ne_zero he
  intro h a ha
  let g := QuotientAddGroup.lift (diagIdealSubgroup I) f h
  have he (x : DiagHopf k M) :
      AddMonoidAlgebra.mapDomainAlgHom k k f x =
        AddMonoidAlgebra.mapDomainAlgHom k k g
          (diagMapBialgHom k (QuotientAddGroup.mk' (diagIdealSubgroup I)) x) := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero,map_zero,map_zero]
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | single m r =>
      rw [diagMapBialgHom_single,AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single,AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      rfl
  rw [he,(diagIdeal_mem_iff _).mp ha,map_zero]

theorem diagMap_apply {N : Type u} [AddCommGroup N] (f : M →+ N) (x : DiagHopf k M) :
    diagMapBialgHom k f x = AddMonoidAlgebra.mapDomainAlgHom k k f x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single m r =>
    rw [diagMapBialgHom_single,AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single]

theorem diagIdeal_le_iff [I.IsHopfIdeal k] [J.IsHopfIdeal k] :
    I ≤ J ↔ diagIdealSubgroup I ≤ diagIdealSubgroup J := by
  refine ⟨fun h _ hm => h hm,fun h a ha => ?_⟩
  rw [diagIdeal_mem_iff,diagMap_apply]
  exact (diagIdeal_killed_iff (I := I) (QuotientAddGroup.mk' (diagIdealSubgroup J))).mpr
    (fun m hm => (QuotientAddGroup.eq_zero_iff m).mpr (h hm)) a ha

end AlgebraicGeometry.GroupScheme
