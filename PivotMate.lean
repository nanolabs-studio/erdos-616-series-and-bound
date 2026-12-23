module

public import PivotWing
import all PivotWing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset
variable {t : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V W : Finset α} {i j p q x z : α} {E L : α → Finset α}
variable {H J K Z : Finset α} {k : α}

public theorem Near.switched (r : Near t F A B C D i j)
    (s : Start t F) (h : Geometry t F) (u : Arm F A C q H)
    (nq : q ∉ D) (iq : i ≠ q) :
    ∃ k, Near t F A H C D q k ∧ j ≠ k := by
  obtain ⟨de,nj⟩ := r.switch_bound s h u nq iq
  let V := ((A ∩ D) \ C).erase j
  have one : V.card = 1 := by
    unfold V
    rw [card_erase_of_mem r.reverse.in_left,r.reverse.leftover h]
  obtain ⟨k,eqk⟩ := card_eq_one.mp one
  have hk : k ∈ V := by rw [eqk];exact mem_singleton_self k
  obtain ⟨kj,hk⟩ := mem_erase.mp hk
  obtain ⟨kad,kc⟩ := mem_sdiff.mp hk
  have eq : D ∩ H = insert k ((C ∩ D) \ A) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨xd,xh⟩ := mem_inter.mp hx
      by_cases xa : x ∈ A
      · have xc : x ∉ C := fun xc => nq ((u.unique (mem_inter.mpr ⟨xa,xc⟩) xh) ▸ xd)
        have hj : x ≠ j := fun z => nj (z ▸ xh)
        have xv : x ∈ V := mem_erase.mpr ⟨hj,mem_sdiff.mpr ⟨mem_inter.mpr ⟨xa,xd⟩,xc⟩⟩
        rw [eqk] at xv
        exact mem_insert.mpr (.inl (mem_singleton.mp xv))
      exact mem_insert_of_mem (mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨(mem_union.mp (de hx)).resolve_left xa,xd⟩,xa⟩)
    have le := card_insert_le k ((C ∩ D) \ A)
    rw [r.large] at le
    exact le.trans (h.low D r.second.edge H u.edge)
  have ac := r.first.next h r.center
  have cut : A ∩ H ∩ D = {k} := by
    rw [inter_assoc,inter_comm H D,eq]
    ext x
    simp only [mem_inter,mem_insert,mem_sdiff,mem_singleton]
    have ka := (mem_inter.mp kad).1
    constructor
    · tauto
    intro xk
    subst x
    exact ⟨ka,Or.inl rfl⟩
  have qk : q ≠ k := fun e => nq (e.symm ▸ (mem_inter.mp kad).2)
  exact ⟨k,⟨u.next h ac,u.swap ac,⟨r.second.edge,cut⟩,qk,r.small,r.large⟩,kj.symm⟩

public theorem Near.mate (r : Near t F A B C D i j) (s : Start t F) (h : Geometry t F) :
    ∃ H q k, Near t F A H C D q k ∧ i ≠ q ∧ j ≠ k := by
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (((A ∩ C) \ D).erase i).card by
    rw [card_erase_of_mem r.in_left,r.leftover h];decide)
  obtain ⟨qi,hq⟩ := mem_erase.mp hq
  obtain ⟨aq,qd⟩ := mem_sdiff.mp hq
  obtain ⟨H,u⟩ := h.pick (r.first.next h r.center) aq
  obtain ⟨k,nr,jk⟩ := r.switched s h u qd qi.symm
  exact ⟨H,q,k,nr,qi.symm,jk⟩

#print axioms Near.switched
#print axioms Near.mate

end Nano.Pivots
