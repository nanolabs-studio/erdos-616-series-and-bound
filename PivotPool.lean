module

public import PivotParity
import all PivotParity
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

public def wing {α : Type} [DecidableEq α] (A B : Finset α)
    (E : α → Finset α) (i : α) : Finset α := (A \ B) ∩ E i

public def pool {α : Type} [DecidableEq α] (A B : Finset α) (E : α → Finset α) :
    Finset α := A ∩ repeated A B E

public def core {α : Type} [DecidableEq α] (A B : Finset α) (E : α → Finset α) :
    Finset α := (A ∩ B) ∪ pool A B E

public theorem Fan.row_size (f : Fan τ F A B E) (h : Geometry τ F) (hi : i ∈ A ∩ B) :
    (wing A B E i).card=τ := by
  have a := f.arm i hi
  have t := card_region_left A B (E i)
  rw [inter_comm (E i) (A ∩ B),a.cut,card_singleton,inter_comm (E i) A,h.tight f.base a] at t
  rw [wing,inter_comm]
  omega

public theorem Fan.row_meet (f : Fan τ F A B E) (h : Geometry τ F) (u : Bound τ F)
    (hi : i ∈ A ∩ B) (hj : j ∈ A ∩ B) (ne : i ≠ j) :
    (wing A B E i ∩ wing A B E j).card + 2 ≤ τ := by
  have e : wing A B E i ∩ wing A B E j = A ∩ (E i ∩ E j) := by
    ext z
    constructor
    · simp only [wing,mem_inter,mem_sdiff]
      tauto
    intro hz
    obtain ⟨za,zm⟩ := mem_inter.mp hz
    have wz := h.split f.base (f.arm i hi) (f.arm j hj) ne zm
    simp only [region,mem_union,mem_sdiff] at wz
    simp only [wing,mem_inter,mem_sdiff]
    rw [mem_inter] at zm
    tauto
  rw [e]
  exact (equal_projections h u f.base (f.arm i hi) (f.arm j hj) ne).2.2

public theorem pool_left (A B : Finset α) (E : α → Finset α) :
    pool A B E ⊆ A \ B := by
  intro z hz
  obtain ⟨za,zw⟩ := mem_inter.mp hz
  have t := repeated_inside A B E zw
  simp only [region,mem_union,mem_sdiff] at t
  exact mem_sdiff.mpr (t.resolve_right (fun k => k.2 za))

public theorem Fan.hit_opposite (f : Fan τ F A B E) (h : Geometry τ F) (u : Bound τ F)
    (b : Arm F A B i C) (d : Arm F A C j D) (ne : i ≠ j) :
    D ∩ region A B ⊆ repeated A B E := by
  have ca := b.next h f.base
  have eq := (equal_projections h u ca (b.swap f.base) d ne).1
  have v := card_region A B D
  rw [inter_comm D (A ∩ B),inter_assoc,inter_comm D A,h.tight ca d,inter_comm D B] at v
  have lo := f.hit_full h u d.edge
  have inc : D ∩ repeated A B E ⊆ D ∩ region A B :=
    inter_subset_inter (fun _ hz => hz) (repeated_inside A B E)
  have he := eq_of_subset_of_card_le inc (by omega)
  rw [← he]
  exact inter_subset_right

public theorem Fan.include_arm (f : Fan τ F A B E) (h : Geometry τ F) (u : Bound τ F)
    (c : Arm F A B i C) : (A \ B) ∩ C ⊆ pool A B E := by
  intro z hz
  obtain ⟨h0,hz⟩ := mem_inter.mp hz
  obtain ⟨za,zb⟩ := mem_sdiff.mp h0
  obtain ⟨D,d⟩ := h.pick (c.next h f.base) (mem_inter.mpr ⟨za,hz⟩)
  have ne : i ≠ z := fun eq => zb (eq ▸ (mem_inter.mp c.point.1).2)
  exact mem_inter.mpr ⟨za,f.hit_opposite h u c d ne
    (mem_inter.mpr ⟨d.point.2,mem_union_left _ (mem_sdiff.mpr ⟨za,zb⟩)⟩)⟩

public theorem Fan.all_used (f : Fan τ F A B E) (h : Geometry τ F) (u : Bound τ F)
    (hi : i ∈ A ∩ B) : wing A B E i ⊆ pool A B E := f.include_arm h u (f.arm i hi)

public theorem core_left (A B : Finset α) (E : α → Finset α) : core A B E ⊆ A :=
  union_subset inter_subset_left inter_subset_left

public theorem core_size (A B : Finset α) (E : α → Finset α) :
    (core A B E).card = (A ∩ B).card + (pool A B E).card := by
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro z hz h'
  exact (mem_sdiff.mp (pool_left A B E h')).2 (mem_inter.mp hz).2

public theorem Fan.core_in (f : Fan τ F A B E) (g : Fan τ F A C L)
    (h : Geometry τ F) (u : Bound τ F) (b : Arm F A B i C) : core A B E ⊆ core A C L := by
  intro z hz
  have za := core_left A B E hz
  by_cases zc : z ∈ C
  · exact mem_union_left _ (mem_inter.mpr ⟨za,zc⟩)
  apply mem_union_right
  have k := b.swap f.base
  rcases mem_union.mp hz with z1|z2
  · exact g.include_arm h u k (mem_inter.mpr ⟨mem_sdiff.mpr ⟨za,zc⟩,(mem_inter.mp z1).2⟩)
  obtain ⟨j,hj,l,hl,ne,zp⟩ := (f.repeat_iff h).mp (mem_inter.mp z2).2
  have ex : ∃ t ∈ A ∩ B, i ≠ t ∧ z ∈ E t := by
    by_cases ij : i = j
    · exact ⟨l,hl,ij.symm ▸ ne,(mem_inter.mp zp).2⟩
    exact ⟨j,hj,ij,(mem_inter.mp zp).1⟩
  obtain ⟨t,ht,it,zt⟩ := ex
  exact mem_inter.mpr ⟨za,g.hit_opposite h u k (f.arm t ht) it
    (mem_inter.mpr ⟨zt,mem_union_left _ (mem_sdiff.mpr ⟨za,zc⟩)⟩)⟩

public theorem Fan.core_eq (f : Fan τ F A B E) (g : Fan τ F A C L)
    (h : Geometry τ F) (u : Bound τ F) (b : Arm F A B i C) : core A B E = core A C L :=
  Subset.antisymm (f.core_in g h u b) (g.core_in f h u (b.swap f.base))

#print axioms Fan.row_size
#print axioms Fan.row_meet
#print axioms pool_left
#print axioms Fan.hit_opposite
#print axioms Fan.include_arm
#print axioms Fan.all_used
#print axioms core_left
#print axioms core_size
#print axioms Fan.core_in
#print axioms Fan.core_eq

end Nano.Pivots
