module

public import PivotSeriesResult
import all PivotSeriesResult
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

public structure Hinge {α : Type} [DecidableEq α] (τ : ℕ) (F : Finset (Finset α))
    (A B C : Finset α) : Prop where
  ac : Center τ F A C
  bc : Center τ F B C
  cut : (A ∩ B).card = τ + (A ∩ B ∩ C).card

public theorem hinge_of_pair (s : Start τ F) (crit : Critical τ F) (a : A ∈ F) (b : B ∈ F)
    (ne : A ≠ B) : ∃ C, Hinge τ F A B C := by
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq
    (show τ ≤ (A ∩ B).card by have := s.low a b; omega)
  obtain ⟨C,c,d⟩ := s.free U sz.le
  have sm := s.cap crit a b ne
  have low := s.small_trace a b sm c
  have up := card_avoids sub d
  rw [sz] at up
  have eq : (A ∩ B).card = τ + (A ∩ B ∩ C).card := by omega
  exact ⟨C,s.exact_center a b sm c eq, s.exact_center b a (by rwa [inter_comm]) c
    (by rwa [inter_comm B A]),eq⟩

public theorem Hinge.remaining (t : Hinge τ F A B C) :
    ((A ∩ B) \ C).card = τ := by
  have := t.cut
  have := card_sdiff_add_card_inter (A ∩ B) C
  omega

public theorem Hinge.pivots (t : Hinge τ F A B C) :
    ((A ∩ C) \ B).card + (A ∩ B).card = (2*τ+1) := by
  have e := card_sdiff_add_card_inter (A ∩ C) B
  rw [inter_assoc,inter_comm C B,← inter_assoc,t.ac.card] at e
  have := t.cut
  omega

public theorem cross_miss (b : Arm F A C i D) (skip : i ∉ B) :
    Disjoint (A ∩ C ∩ B) D := by
  apply disjoint_left.mpr
  intro z hz zd
  obtain ⟨zac,zb⟩ := mem_inter.mp hz
  exact skip ((b.unique zac zd) ▸ zb)

public theorem Hinge.first (t : Hinge τ F A B C) (s : Start τ F) (h : Geometry τ F)
    (d : Arm F A C i D) (skip : i ∉ B) :
    B ∩ D ⊆ A ∪ C := by
  have u := s.four t.ac.left t.ac.right t.bc.left d.edge (cross_miss d skip)
  rw [t.ac.card,inter_comm C B,t.bc.card,h.tight t.ac d,h.tight t.ac.flip d.flip,
      inter_assoc A C B,inter_comm C B,← inter_assoc,d.cut,card_singleton] at u
  have := t.cut
  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

public theorem Hinge.piece (_t : Hinge τ F A B C) (d : Arm F A C i D) (skip : i ∉ B) :
    A ∩ B ∩ D ⊆ (A ∩ B) \ C := by
  intro z hz
  obtain ⟨zab,zd⟩ := mem_inter.mp hz
  obtain ⟨za,zb⟩ := mem_inter.mp zab
  exact mem_sdiff.mpr ⟨zab,fun zc =>
    skip ((d.unique (mem_inter.mpr ⟨za,zc⟩) zd) ▸ zb)⟩

public theorem Hinge.second (t : Hinge τ F A B C) (s : Start τ F) (h : Geometry τ F)
    (d : Arm F A C i D) (skip : i ∉ B) (g : Arm F A D j G) (bj : j ∉ B) :
    ((B ∩ G) \ C).card + (A ∩ B).card + (B ∩ D).card ≤ (3*τ+1) := by
  have cad := d.next h t.ac
  have u := s.four cad.left cad.right t.bc.left g.edge (cross_miss g bj)
  rw [cad.card,inter_comm D B,h.tight cad g,h.tight cad.flip g.flip,
      inter_assoc A D B,inter_comm D B,← inter_assoc,g.cut,card_singleton] at u
  have inc : (B ∩ G) \ C ⊆ (((A ∩ B) \ C) \ (A ∩ B ∩ D)) ∪ ((B ∩ G) \ (A ∪ D)) := by
    intro z hz
    obtain ⟨zbg,nc⟩ := mem_sdiff.mp hz
    obtain ⟨zb,zg⟩ := mem_inter.mp zbg
    by_cases za : z ∈ A
    · exact mem_union_left _ (mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨za,zb⟩,nc⟩,fun e =>
          bj ((g.unique (mem_inter.mpr ⟨za,(mem_inter.mp e).2⟩) zg) ▸ zb)⟩)
    have nd : z ∉ D := fun zd => (mem_union.mp
      (t.first s h d skip (mem_inter.mpr ⟨zb,zd⟩))).elim za nc
    exact mem_union_right _ (mem_sdiff.mpr ⟨zbg,fun e => (mem_union.mp e).elim za nd⟩)
  have lim := (card_le_card inc).trans (card_union_le _ _)
  have part := card_le_card (t.piece d skip)
  rw [card_sdiff_of_subset (t.piece d skip),t.remaining] at lim
  rw [t.remaining] at part
  omega

#print axioms hinge_of_pair
#print axioms Hinge.remaining
#print axioms Hinge.pivots
#print axioms cross_miss
#print axioms Hinge.first
#print axioms Hinge.piece
#print axioms Hinge.second

end Nano.Pivots
