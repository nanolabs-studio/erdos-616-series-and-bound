module

public import PivotThree
import all PivotThree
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

public theorem avoid_return (h : Geometry t F) (x : α)
    (near : (A ∩ B ∩ G).card + 2 = t) (far : ((B ∩ G) \ A).card + 2 = t) :
    ∃ R ∈ F, x ∉ R ∧ B ∩ G ∩ R ⊆ A ∧ (B ∩ G ∩ R).card + 3 ≤ t := by
  have := h.large
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A ∩ B ∩ G).card by omega)
  let U := (B ∩ G) \ A
  have room : (insert x (insert y U)).card ≤ t := by
    have := card_insert_le x (insert y U)
    have := card_insert_le y U
    change U.card + 2 = t at far
    omega
  obtain ⟨R,hr,away⟩ := h.free _ room
  have sub : B ∩ G ∩ R ⊆ A := by
    intro z hz
    obtain ⟨bg,zr⟩ := mem_inter.mp hz
    by_contra za
    have zu : z ∈ U := mem_sdiff.mpr ⟨bg,za⟩
    exact disjoint_left.mp away (mem_insert_of_mem (mem_insert_of_mem zu)) zr
  refine ⟨R,hr,disjoint_left.mp away (mem_insert_self _ _),sub,?_⟩
  have inc : B ∩ G ∩ R ⊆ (A ∩ B ∩ G).erase y := by
    intro z hz
    obtain ⟨bg,zr⟩ := mem_inter.mp hz
    apply mem_erase.mpr
    refine ⟨?_,?_⟩
    · intro e
      exact disjoint_left.mp away (mem_insert_of_mem (mem_insert_self _ _)) (e ▸ zr)
    rw [inter_assoc]
    exact mem_inter.mpr ⟨sub hz,bg⟩
  have := card_le_card inc
  rw [card_erase_of_mem hy] at this
  omega

public theorem miss_return (g : Arm F A C x G)
    (xb : x ∉ B) (sub : B ∩ G ∩ R ⊆ A) :
    Disjoint (B ∩ G ∩ C) R := by
  refine disjoint_left.mpr fun z hz zr => ?_
  obtain ⟨bg,zc⟩ := mem_inter.mp hz
  obtain ⟨zb,zg⟩ := mem_inter.mp bg
  have eq := g.unique (mem_inter.mpr ⟨sub (mem_inter.mpr ⟨bg,zr⟩),zc⟩) zg
  exact xb (eq ▸ zb)

public theorem Fan.return_parts (f : Fan t F A B E) (h : Geometry t F) (u : Bound t F)
    (xb : x ∉ B) (far : ((B ∩ G) \ A).card + 2 = t)
    (flip : ∀ i ∈ pins A B E x, Arm F A (E i) x G)
    (xr : x ∉ R) (sub : B ∩ G ∩ R ⊆ A) :
    (↑(pins A B E x) : Set α).PairwiseDisjoint (fun i => (E i ∩ R) ∩ (B ∪ G)) := by
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨ir,bg⟩ := mem_inter.mp hz
  obtain ⟨zi,zr⟩ := mem_inter.mp ir
  have zj := (mem_inter.mp (mem_inter.mp hz').1).1
  have side := h.split f.base (f.arm i (mem_filter.mp hi).1) (f.arm j (mem_filter.mp hj).1)
    ne (mem_inter.mpr ⟨zi,zj⟩)
  have inc : ∀ l ∈ pins A B E x, (B ∩ G) \ A ⊆ E l := by
    intro l hl w hw
    obtain ⟨p,wa⟩ := mem_sdiff.mp hw
    have pl := (mem_filter.mp hl).1
    have b := f.arm l pl
    have lx : l ≠ x := fun e => xb (e ▸ (mem_inter.mp pl).2)
    have r := h.split (b.next h f.base) (b.swap f.base) (flip l hl) lx p
    exact (mem_sdiff.mp ((mem_union.mp r).resolve_left (fun q => wa (mem_sdiff.mp q).1))).1
  have eq : (B ∩ G) \ A = B ∩ (E i ∩ E j) := by
    apply eq_of_subset_of_card_le
    · exact fun _ v => mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp v).1).1,
        mem_inter.mpr ⟨inc i hi v,inc j hj v⟩⟩
    have := (equal_projections h u f.base.flip (f.arm i (mem_filter.mp hi).1).flip
      (f.arm j (mem_filter.mp hj).1).flip ne).2.2
    omega
  have nb : z ∉ B := by
    intro zb
    have zbg : z ∈ (B ∩ G) \ A := by
      rw [eq]
      exact mem_inter.mpr ⟨zb,mem_inter.mpr ⟨zi,zj⟩⟩
    exact (mem_sdiff.mp zbg).2 (sub (mem_inter.mpr ⟨(mem_sdiff.mp zbg).1,zr⟩))
  have zg := (mem_union.mp bg).resolve_left nb
  have za := (mem_sdiff.mp ((mem_union.mp side).resolve_right (fun k => nb (mem_sdiff.mp k).1))).1
  exact xr ((flip i hi).unique (mem_inter.mpr ⟨za,zi⟩) zg ▸ zr)

#print axioms avoid_return
#print axioms miss_return
#print axioms Fan.return_parts

end Nano.Pivots
