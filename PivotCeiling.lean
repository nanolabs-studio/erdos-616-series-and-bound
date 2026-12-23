module

public import PivotHinge
import all PivotHinge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V W : Finset α} {i j p q x z : α} {E L : α → Finset α}


variable {L : ℕ}

public structure Ceiling {α : Type} [DecidableEq α] (τ : ℕ)
    (F : Finset (Finset α)) (L : ℕ) : Prop where
  room : L+2 ≤ τ
  arms : ∀ {A B C D i j}, Center τ F A B → Arm F A B i C → Arm F A B j D → i ≠ j →
    (C ∩ D).card ≤ 2*L

public theorem Ceiling.bound (w : Ceiling τ F L) : Bound τ F := by
  intro A B C D i j c a b ne
  have := w.arms c a b ne
  have := w.room
  omega

public theorem Start.ceiling (s : Start τ F) (crit : Critical τ F) (ht : 5 ≤ τ) :
    Ceiling τ F (τ - 2) := by
  refine ⟨by omega,?_⟩
  intro A B C D i j c a b ne
  have := (s.arm_sizes crit ht c a b ne).2.2
  omega

public theorem anchor_gap (h : Geometry τ F) (w : Ceiling τ F L) (c : Center τ F B C) (hg : G ∈ F)
    (lim : (C ∩ G).card ≤ 2*L) : τ+1 ≤ ((B ∩ G) \ C).card + L := by
  have sm := outside_full h w.bound c hg
  have cut := card_region B C G
  have part := card_sdiff_add_card_inter (B ∩ G) C
  rw [inter_comm G B,inter_comm G C,inter_comm G (B ∩ C)] at cut
  rw [inter_assoc,inter_comm G C,← inter_assoc] at part
  have := h.low B c.left G hg
  omega

public theorem Hinge.short (t : Hinge τ F A B C) (s : Start τ F) (h : Geometry τ F)
    (w : Ceiling τ F L) (d : Arm F A C i D) (skip : i ∉ B)
    (less : (A ∩ B ∩ D).card < τ) :
    (A ∩ B).card + (B ∩ D).card ≤ 2*τ+L := by
  have p := d.next h t.ac
  have bd : ((B ∪ C) ∩ (A ∩ D)).card < (A ∩ D).card := by
    have est := card_union_le (B ∩ (A ∩ D)) (C ∩ (A ∩ D))
    rw [← union_inter_distrib_right,← inter_assoc B A,inter_comm B A,
        ← inter_assoc C A,inter_comm C A,d.cut,card_singleton] at est
    rw [p.card]
    omega
  obtain ⟨j,hj,out⟩ := exists_mem_notMem_of_card_lt_card bd
  have no : j ∉ B ∪ C := fun yes => out (mem_inter.mpr ⟨yes,hj⟩)
  obtain ⟨G,g⟩ := h.pick p hj
  have ne : i ≠ j := fun e => no (mem_union_right _ (e ▸ (mem_inter.mp d.point.1).2))
  have gap := anchor_gap h w t.bc g.edge (w.arms p (d.swap t.ac) g ne)
  have := t.second s h d skip g (fun jb => no (mem_union_left _ jb))
  omega

public theorem Hinge.fill (t : Hinge τ F A B C) (s : Start τ F) (h : Geometry τ F)
    (w : Ceiling τ F L) (d : Arm F A C i D) (skip : i ∉ B)
    (big : τ+L ≤ (A ∩ B).card) : (A ∩ B) \ C ⊆ D := by
  have eq : A ∩ B ∩ D = (A ∩ B) \ C := by
    apply eq_of_subset_of_card_le (t.piece d skip)
    rw [t.remaining]
    by_contra fail
    have := t.short s h w d skip (by omega)
    have := s.low t.bc.left d.edge
    omega
  rw [← eq]
  exact inter_subset_right

public theorem Hinge.limits (t : Hinge τ F A B C) (s : Start τ F) (h : Geometry τ F)
    (w : Ceiling τ F L) (d : Arm F A C i D) (skip : i ∉ B)
    (big : τ+L ≤ (A ∩ B).card) (g : Arm F A C j G) (ne : i ≠ j) :
    j ∈ B ∧ (A ∩ B).card + 1 ≤ 2*τ := by
  have sm := half_bound h t.ac d g
  have := w.arms t.ac d g ne
  have := w.room
  have low := t.fill s h w d skip big
  have inc : ((A ∩ B) \ C) ∩ G ⊆ A ∩ (D ∩ G) := by
    intro z hz
    obtain ⟨zn,zg⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp zn).1).1,mem_inter.mpr ⟨low zn,zg⟩⟩
  have small := card_le_card inc
  constructor
  · by_contra jb
    rw [inter_eq_left.mpr (t.fill s h w g jb big),t.remaining] at small
    omega
  have pos := card_pos.mpr (show ((A ∩ C) \ B).Nonempty from
    ⟨i,mem_sdiff.mpr ⟨d.point.1,skip⟩⟩)
  have triple := s.small_trace t.ac.left t.bc.left (by have := t.pivots; omega) g.edge
  have sub : A ∩ B ∩ G ⊆ (((A ∩ B) \ C) ∩ G) ∪ (A ∩ C ∩ G) := by
    intro z hz
    obtain ⟨zab,zg⟩ := mem_inter.mp hz
    by_cases zc : z ∈ C
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp zab).1,zc⟩,zg⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨zab,zc⟩,zg⟩)
  have e := (card_le_card sub).trans (card_union_le _ _)
  rw [g.cut,card_singleton] at e
  omega

public def PairCap {α : Type} [DecidableEq α] (F : Finset (Finset α)) (n : ℕ) : Prop :=
  ∀ {A B}, A ∈ F → B ∈ F → A ≠ B → (A ∩ B).card ≤ n

public theorem lower_cap (s : Start τ F) (crit : Critical τ F) (w : Ceiling τ F L) :
    PairCap F (τ+L-1) := by
  have h := s.geometry crit
  have := s.large
  intro A B a b neq
  by_contra bad
  have big : τ+L ≤ (A ∩ B).card := by omega
  obtain ⟨C,t⟩ := hinge_of_pair s crit a b neq
  have := t.pivots
  have := s.cap crit a b neq
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((A ∩ C) \ B).card by omega)
  obtain ⟨ac,skip⟩ := mem_sdiff.mp hi
  obtain ⟨D,d⟩ := h.pick t.ac ac
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((A ∩ C).erase i).card by
    rw [card_erase_of_mem ac,t.ac.card]; omega)
  obtain ⟨ji,jac⟩ := mem_erase.mp hj
  obtain ⟨G,g⟩ := h.pick t.ac jac
  have := (t.limits s h w d skip big g ji.symm).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (((A ∩ C) \ B).erase i).card by
    rw [card_erase_of_mem hi]; omega)
  obtain ⟨xi,xx⟩ := mem_erase.mp hx
  obtain ⟨R,r⟩ := h.pick t.ac (mem_sdiff.mp xx).1
  exact (mem_sdiff.mp xx).2 (t.limits s h w d skip big r xi.symm).1

public theorem Start.limit_pairs (s : Start τ F) (crit : Critical τ F) (ht : 5 ≤ τ) :
    PairCap F (2*τ-3) := by
  have eq : 2*τ-3 = τ+(τ-2)-1 := by omega
  rw [eq]
  intro A B ha hb ne
  exact lower_cap s crit (s.ceiling crit ht) ha hb ne

#print axioms Ceiling.bound
#print axioms Start.ceiling
#print axioms anchor_gap
#print axioms Hinge.short
#print axioms Hinge.fill
#print axioms Hinge.limits
#print axioms lower_cap
#print axioms Start.limit_pairs

end Nano.Pivots
