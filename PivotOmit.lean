module

public import PivotRelabel
import all PivotRelabel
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

public theorem omitted_pair (h : Geometry t F) (cap : Bound t F)
    (c : Center t F A B) (a : Arm F A B i C) (d : Arm F A C q D)
    (qb : q ∉ B) (qw : q ∉ W) (sub : W ⊆ region A B)
    (touch : t ≤ (D ∩ W).card) :
    ∃ j ∈ A ∩ B, ∃ k ∈ A ∩ B, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ j ∉ D ∧ k ∉ D := by
  have iq : i ≠ q := fun e => qb (e ▸ (mem_inter.mp a.point.1).2)
  have size := cap (a.next h c) (a.swap c) d iq
  have sub' : insert q (D ∩ W) ⊆ D ∩ region A B :=
    insert_subset (mem_inter.mpr ⟨d.point.2,mem_union_left _
      (mem_sdiff.mpr ⟨(mem_inter.mp d.point.1).1,qb⟩)⟩)
      (inter_subset_inter (fun _ hz => hz) sub)
  have use := card_le_card sub'
  rw [card_insert_of_notMem (show q ∉ D ∩ W from fun hx => qw (mem_inter.mp hx).2)] at use
  have v := card_region A B D
  rw [inter_comm D (A ∩ B),inter_comm D A,h.tight (a.next h c) d,inter_comm D B] at v
  have x := card_sdiff_add_card_inter (A ∩ B) D
  rw [c.card] at x
  have many : 1 < (((A ∩ B) \ D).erase i).card := by
    by_cases hi : i ∈ (A ∩ B) \ D
    · rw [card_erase_of_mem hi]
      omega
    rw [erase_eq_of_notMem hi]
    omega
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp many
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  exact ⟨j,(mem_sdiff.mp hj).1,k,(mem_sdiff.mp hk).1,ji.symm,ki.symm,jk,
    (mem_sdiff.mp hj).2,(mem_sdiff.mp hk).2⟩

public theorem opposite_gain (d : Arm F A C q D) (qw : q ∉ W)
    (sub : W ⊆ region A B) (size : (A ∩ W).card=t)
    (touch : t ≤ (D ∩ W).card) :
    (C ∩ (A ∩ W)).card ≤ ((D ∩ W) ∩ B).card := by
  have dis : Disjoint (C ∩ (A ∩ W)) ((D ∩ W) ∩ A) := by
    apply disjoint_left.mpr
    intro x h1 h2
    simp only [mem_inter] at h1 h2
    have eq := d.unique (mem_inter.mpr ⟨h1.2.1,h1.1⟩) h2.1.1
    exact qw (eq ▸ h1.2.2)
  have contain : C ∩ (A ∩ W) ∪ ((D ∩ W) ∩ A) ⊆ A ∩ W := by
    intro x hx
    simp only [mem_inter,mem_union] at hx ⊢
    tauto
  have left := card_le_card contain
  rw [card_union_of_disjoint dis] at left
  have both : D ∩ W ⊆ ((D ∩ W) ∩ A) ∪ ((D ∩ W) ∩ B) := by
    intro x hx
    rcases mem_union.mp (sub (mem_inter.mp hx).2) with xa|xb
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,(mem_sdiff.mp xa).1⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hx,(mem_sdiff.mp xb).1⟩)
  have right := (card_le_card both).trans (card_union_le _ _)
  omega

public theorem crossed_missing (h : Geometry t F) (c : Center t F A B)
    (b : Arm F A B i C) (d : Arm F A B j H) (g : Arm F A C q D)
    (ij : i ≠ j) (iq : i ≠ q) (xd : q ∉ H) (jg : j ∉ D) :
    Disjoint (H ∩ D) (region B C) := by
  have left := h.split (b.next h c) (b.swap c) g iq
  have right := h.split c b d ij
  refine disjoint_left.mpr fun z hz hu => ?_
  obtain ⟨zd,zg⟩ := mem_inter.mp hz
  rcases mem_union.mp hu with zb|zc
  · obtain ⟨zb,zn⟩ := mem_sdiff.mp zb
    have side := left (mem_inter.mpr ⟨zb,zg⟩)
    have za := (mem_sdiff.mp ((mem_union.mp side).resolve_right
      (fun a => zn (mem_sdiff.mp a).1))).1
    exact jg (d.unique (mem_inter.mpr ⟨za,zb⟩) zd ▸ zg)
  obtain ⟨zc,zn⟩ := mem_sdiff.mp zc
  have side := right (mem_inter.mpr ⟨zc,zd⟩)
  have za := (mem_sdiff.mp ((mem_union.mp side).resolve_right
    (fun a => zn (mem_sdiff.mp a).1))).1
  exact xd (g.unique (mem_inter.mpr ⟨za,zc⟩) zg ▸ zd)

#print axioms omitted_pair
#print axioms opposite_gain
#print axioms crossed_missing

end Nano.Pivots
