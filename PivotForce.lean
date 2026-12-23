module

public import PivotOmit
import all PivotOmit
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

public theorem same_complement (h : Geometry t F) (c : Center t F A B)
    (b : Arm F A B i C) (d : Arm F A B j H) (g : Arm F A C q D)
    (ij : i ≠ j) (iq : i ≠ q) (xd : q ∉ H) (jg : j ∉ D)
    (f : Fan t F B C L) (atA : L i=A) (sub : W ⊆ region A B) :
    t ≤ (repeated B C L \ D).card ∧
    repeated B C L \ D ⊆ H ∧ D ∩ W ∩ B ⊆ H := by
  have miss := Disjoint.mono_right (repeated_inside B C L)
    (crossed_missing h c b d g ij iq xd jg)
  have covers := f.transferred_repeat h d.edge g.edge miss
  have eq : repeated B C L \ D = H ∩ repeated B C L := by
    ext x
    constructor
    · intro hx
      obtain ⟨xw,nd⟩ := mem_sdiff.mp hx
      have hh := (mem_union.mp (covers xw)).resolve_right (fun k => nd (mem_sdiff.mp k).1)
      exact mem_inter.mpr ⟨(mem_sdiff.mp hh).1,xw⟩
    intro hx
    obtain ⟨xh,xw⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨xw,fun xD => disjoint_left.mp miss (mem_inter.mpr ⟨xh,xD⟩) xw⟩
  have one := (f.transferred h d.edge g.edge miss).2 i (b.flip.swap c.flip).point.1
  rw [atA,inter_comm _ A,←inter_assoc] at one
  obtain ⟨p,hp⟩ := card_eq_one.mp one
  have alt : Arm F A H p D := ⟨g.edge,hp⟩
  have jp : j ≠ p := fun e => jg (e.symm ▸ alt.point.2)
  have place := h.split (d.next h c) (d.swap c) alt jp
  rw [eq]
  refine ⟨f.hit_base h d.edge,inter_subset_left,?_⟩
  intro x hx
  obtain ⟨hdw,hb⟩ := mem_inter.mp hx
  obtain ⟨xD,xw⟩ := mem_inter.mp hdw
  have nA := (mem_sdiff.mp ((mem_union.mp (sub xw)).resolve_left
    (fun k => (mem_sdiff.mp k).2 hb))).2
  exact (mem_sdiff.mp ((mem_union.mp (place (mem_inter.mpr ⟨hb,xD⟩))).resolve_left
    (fun k => nA (mem_sdiff.mp k).1))).1

public theorem common_too_large (sub : W ⊆ region A B) (inc : U ⊆ region B C)
    (lim : (C ∩ (A ∩ W)).card ≤ ((D ∩ W) ∩ B).card)
    (both : H ∩ J ⊆ W) (large : t ≤ (U \ D).card)
    (yh : U \ D ⊆ H) (yj : U \ D ⊆ J)
    (zh : (D ∩ W) ∩ B ⊆ H) (zj : (D ∩ W) ∩ B ⊆ J) :
    t ≤ (B ∩ (H ∩ J)).card := by
  have outer : (U \ D) \ B ⊆ C ∩ (A ∩ W) := by
    intro x hx
    obtain ⟨hy,nb⟩ := mem_sdiff.mp hx
    have memW := both (mem_inter.mpr ⟨yh hy,yj hy⟩)
    have xc := (mem_union.mp (inc (mem_sdiff.mp hy).1)).resolve_left
      (fun z => nb (mem_sdiff.mp z).1)
    have xa := (mem_union.mp (sub memW)).resolve_right (fun z => nb (mem_sdiff.mp z).1)
    exact mem_inter.mpr ⟨(mem_sdiff.mp xc).1,mem_inter.mpr ⟨(mem_sdiff.mp xa).1,memW⟩⟩
  have inside : (U \ D) ∩ B ∪ ((D ∩ W) ∩ B) ⊆ B ∩ (H ∩ J) := by
    intro x hx
    rcases mem_union.mp hx with hy|hz
    · obtain ⟨hx,xb⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨xb,mem_inter.mpr ⟨yh hx,yj hx⟩⟩
    exact mem_inter.mpr ⟨(mem_inter.mp hz).2,mem_inter.mpr ⟨zh hz,zj hz⟩⟩
  have dis : Disjoint ((U \ D) ∩ B) ((D ∩ W) ∩ B) := by
    apply disjoint_left.mpr
    intro x hy hz
    exact (mem_sdiff.mp (mem_inter.mp hy).1).2 (mem_inter.mp (mem_inter.mp hz).1).1
  have lower := card_le_card inside
  rw [card_union_of_disjoint dis] at lower
  have := card_sdiff_add_card_inter (U \ D) B
  have := card_le_card outer
  omega

#print axioms same_complement
#print axioms common_too_large

end Nano.Pivots
