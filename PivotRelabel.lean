module

public import PivotProjection
import all PivotProjection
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

public theorem Fan.relabel (f : Fan t F A B E) (h : Geometry t F) (hr : R ∈ F) (hg : G ∈ F)
    (miss : Disjoint (R ∩ G) (repeated A B E)) :
    ∃ L, Fan t F R G L ∧ repeated R G L ⊆ repeated A B E := by
  obtain ⟨c,each⟩ := f.transferred h hr hg miss
  let T := fun i => R ∩ G ∩ E i
  have pair : (↑(A ∩ B) : Set α).PairwiseDisjoint T := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨rg,xi⟩ := mem_inter.mp hxi
    exact disjoint_left.mp miss rg
      (f.common h hi hj ne (mem_inter.mpr ⟨xi,(mem_inter.mp hxj).2⟩))
  have allp : (A ∩ B).biUnion T = R ∩ G := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,hit⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hit).1
    rw [card_biUnion pair, sum_const_nat (show ∀ i ∈ A ∩ B, (T i).card = 1 from fun i hi => each i hi),
      mul_one,c.card,f.base.card]
  have chooseRow : ∀ x : α, ∃ D, x ∈ R ∩ G →
      Arm F R G x D ∧ ∃ i ∈ A ∩ B, E i = D := by
    intro x
    by_cases hx : x ∈ R ∩ G
    · have hnew := hx
      rw [← allp] at hnew
      obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hnew
      have singleton : R ∩ G ∩ E i = {x} := by
        symm
        exact eq_of_subset_of_card_le (singleton_subset_iff.mpr xi)
          (by rw [card_singleton]; exact (each i hi).le)
      exact ⟨E i,fun _ => ⟨⟨(f.arm i hi).edge,singleton⟩,i,hi,rfl⟩⟩
    exact ⟨∅,fun z => (hx z).elim⟩
  choose L g using chooseRow
  have newf : Fan t F R G L := ⟨c,fun x hx => (g x hx).1⟩
  refine ⟨L,newf,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,ne,both⟩ := (newf.repeat_iff h).mp hz
  obtain ⟨i,hi,e⟩ := (g x hx).2
  obtain ⟨j,hj,d⟩ := (g y hy).2
  have ij : i ≠ j := by
    intro tie
    have eq : L x = L y := by subst j; exact e.symm.trans d
    exact ne ((g y hy).1.unique hx (eq ▸ (g x hx).1.point.2))
  rw [← e,← d] at both
  exact f.common h hi hj ij both

public theorem bound_left (h : Geometry t F) (p : Bound t F)
    (c : Center t F A B) (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j) :
    (A ∩ (C ∩ D)).card < t := by
  have := p c a b ne
  have := half_bound h c a b
  omega

public theorem Fan.some_gap (f : Fan t F A B E) (h : Geometry t F) (p : Bound t F)
    (size : (A ∩ W).card = t) :
    ∃ i ∈ A ∩ B, ∃ q ∈ (A ∩ E i) \ B, q ∉ W := by
  by_contra fail
  have full : ∀ i ∈ A ∩ B, (A ∩ E i) \ B = A ∩ W := by
    intro i hi
    apply eq_of_subset_of_card_le
    · intro q hq
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hq).1).1,
        Classical.byContradiction fun e => fail ⟨i,hi,q,hq,e⟩⟩
    rw [size,arm_lateral h f.base (f.arm i hi)]
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp
    (show 1 < (A ∩ B).card by rw [f.base.card]; have := h.large; omega)
  have both : A ∩ W ⊆ A ∩ (E i ∩ E j) := by
    intro z hz
    have hz' := hz
    rw [← full i hi] at hz
    rw [← full j hj] at hz'
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).1,
       mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2,(mem_inter.mp (mem_sdiff.mp hz').1).2⟩⟩
  have := card_le_card both
  have := bound_left h p f.base (f.arm i hi) (f.arm j hj) ij
  omega

#print axioms Fan.relabel
#print axioms bound_left
#print axioms Fan.some_gap

end Nano.Pivots
