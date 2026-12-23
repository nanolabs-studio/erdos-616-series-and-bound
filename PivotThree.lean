module

public import PivotCross
import all PivotCross
public import PivotCeiling
import all PivotCeiling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset

open Nano.R46 (freq)
variable {t : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D G H R U V W S : Finset α} {i j k x y z : α} {E : α → Finset α}

public def pins {α : Type} [DecidableEq α] (A B : Finset α) (E : α → Finset α)
    (x : α) : Finset α := (A ∩ B).filter (fun j => x ∈ E j)

public theorem Fan.all_others (f : Fan t F A B E) (h : Geometry t F) (u : Bound t F)
    (hi : i ∈ pins A B E x) (xb : x ∉ B) (g : Arm F A (E i) x G) :
    (A ∩ B) \ pins A B E x ⊆ G := by
  obtain ⟨pi,xi⟩ := mem_filter.mp hi
  intro j hj
  obtain ⟨pj,nj⟩ := mem_sdiff.mp hj
  have ij : i ≠ j := fun eq => nj (eq ▸ hi)
  have ix : i ≠ x := fun eq => xb (eq ▸ (mem_inter.mp pi).2)
  exact (opposite_cover h u f.base (f.arm i pi) (f.arm j pj) g ij ix).resolve_left
    (fun xj => nj (mem_filter.mpr ⟨pj,xj⟩))

public theorem Fan.three_size (f : Fan t F A B E) (sz : (pins A B E x).card = 3) :
    ((A ∩ B) \ pins A B E x).card + 2 = t := by
  have ss : pins A B E x ⊆ A ∩ B := filter_subset _ _
  rw [card_sdiff_of_subset ss,sz,f.base.card]
  have z := card_le_card ss
  rw [sz,f.base.card] at z
  omega

public theorem Fan.same_return (f : Fan t F A B E) (h : Geometry t F) (u : Bound t F)
    (lim : PairCap F (2*t-3)) (sz : (pins A B E x).card = 3) (xb : x ∉ B)
    (hi : i ∈ pins A B E x) (hj : j ∈ pins A B E x)
    (g : Arm F A (E i) x G) (l : Arm F A (E j) x H) : G = H := by
  have cg := g.next h ((f.arm i (mem_filter.mp hi).1).next h f.base)
  have ch := l.next h ((f.arm j (mem_filter.mp hj).1).next h f.base)
  let J := (A ∩ B) \ pins A B E x
  have inc : insert x J ⊆ A ∩ G ∩ H := by
    apply insert_subset
    · exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp g.point.1).1,g.point.2⟩,l.point.2⟩
    intro z hz
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).1,
      f.all_others h u hi xb g hz⟩, f.all_others h u hj xb l hz⟩
  have miss : x ∉ J := fun hx => xb (mem_inter.mp (mem_sdiff.mp hx).1).2
  have big := card_le_card inc
  rw [card_insert_of_notMem miss] at big
  have szJ : J.card + 2 = t := f.three_size sz
  have sym := outside_full h u cg l.edge
  have eq := card_region A G H
  rw [inter_comm H (A ∩ G),inter_comm H A,ch.card,inter_comm H G] at eq
  by_contra ng
  have := lim g.edge l.edge ng
  omega

public theorem Fan.three_return (f : Fan t F A B E) (h : Geometry t F) (u : Bound t F)
    (lim : PairCap F (2*t-3)) (sz : (pins A B E x).card = 3) (hx : x ∈ A \ B) :
    ∃ G, ∀ i ∈ pins A B E x, Arm F A (E i) x G := by
  obtain ⟨xa,xb⟩ := mem_sdiff.mp hx
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (pins A B E x).card by omega)
  obtain ⟨pi,xi⟩ := mem_filter.mp hi
  obtain ⟨G,g⟩ := h.pick ((f.arm i pi).next h f.base) (mem_inter.mpr ⟨xa,xi⟩)
  refine ⟨G,?_⟩
  intro j hj
  obtain ⟨pj,xj⟩ := mem_filter.mp hj
  obtain ⟨H,l⟩ := h.pick ((f.arm j pj).next h f.base) (mem_inter.mpr ⟨xa,xj⟩)
  rwa [f.same_return h u lim sz xb hi hj g l]

public theorem Fan.return_sizes (f : Fan t F A B E) (h : Geometry t F) (u : Bound t F)
    (sz : (pins A B E x).card = 3) (xb : x ∉ B)
    (hi : i ∈ pins A B E x) (g : Arm F A (E i) x G) :
    (A ∩ B ∩ G).card + 2 = t ∧ ((B ∩ G) \ A).card + 2 = t ∧
    (B ∩ G).card + 4 = 2*t ∧ (B ∩ G ∩ E i).card + 2 = t := by
  have sub : (A ∩ B) \ pins A B E x ⊆ A ∩ B ∩ G :=
    fun _ hz => mem_inter.mpr ⟨(mem_sdiff.mp hz).1,f.all_others h u hi xb g hz⟩
  have big := card_le_card sub
  have := f.three_size sz
  have pi := (mem_filter.mp hi).1
  have ix : i ≠ x := fun eq => xb (eq ▸ (mem_inter.mp pi).2)
  have a := f.arm i pi
  obtain ⟨p,q,r⟩ := equal_projections h u (a.next h f.base) (a.swap f.base) g ix
  have z := card_sdiff_add_card_inter (B ∩ G) A
  rw [inter_comm _ A] at z
  rw [inter_assoc] at big ⊢
  rw [inter_comm (B ∩ G) (E i)]
  omega

#print axioms Fan.all_others
#print axioms Fan.three_size
#print axioms Fan.same_return
#print axioms Fan.three_return
#print axioms Fan.return_sizes

end Nano.Pivots
