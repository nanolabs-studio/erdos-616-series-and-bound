module

public import PivotPool
import all PivotPool
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset
open Nano.R46 (freq pairs_sum)
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V W : Finset α} {i j p q x z : α} {E L : α → Finset α}

public theorem opposite_cover (h : Geometry τ F) (u : Bound τ F)
    (c : Center τ F A B) (b : Arm F A B i C) (d : Arm F A B j D)
    (g : Arm F A C x G) (ij : i ≠ j) (ix : i ≠ x) :
    x ∈ D ∨ j ∈ G := by
  by_contra fail
  have xd : x ∉ D := fun hx => fail (.inl hx)
  have jg : j ∉ G := fun hj => fail (.inr hj)
  have ca := b.next h c
  have bc := b.flip.next h c.flip
  have ar := b.swap c
  have left := h.split ca ar g ix
  have right := h.split c b d ij
  have miss : Disjoint (D ∩ G) (region B C) := by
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
  obtain ⟨S,f⟩ := h.choose_fan bc
  have banned := f.transferred_repeat h d.edge g.edge
    (Disjoint.mono_right (repeated_inside B C S) miss)
  have a := b.flip.swap c.flip
  have inc : (B ∩ A) \ C ⊆ (A ∩ B ∩ D) ∪ (A ∩ B ∩ G) := by
    intro z hz
    obtain ⟨ab,zc⟩ := mem_sdiff.mp hz
    obtain ⟨zb,za⟩ := mem_inter.mp ab
    have part := f.include_arm h u a (mem_inter.mpr ⟨mem_sdiff.mpr ⟨zb,zc⟩,za⟩)
    rcases mem_union.mp (banned (mem_inter.mp part).2) with hd|hg
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨za,zb⟩,(mem_sdiff.mp hd).1⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨za,zb⟩,(mem_sdiff.mp hg).1⟩)
  have lower := (card_le_card inc).trans (card_union_le _ _)
  rw [arm_lateral h bc a,d.cut,card_singleton,inter_assoc] at lower
  have upper := (equal_projections h u ca ar g ix).2.2
  omega

public theorem Fan.three_rows (f : Fan τ F A B E) (h : Geometry τ F) (u : Bound τ F)
    (hx : x ∈ pool A B E) : 3 ≤ freq (A ∩ B) E x := by
  obtain ⟨i,hi,_,_,_,hz⟩ := (f.repeat_iff h).mp (mem_inter.mp hx).2
  have xc := (mem_inter.mp hz).1
  obtain ⟨xa,xb⟩ := mem_sdiff.mp (pool_left A B E hx)
  have ix : i ≠ x := fun e => xb (e ▸ (mem_inter.mp hi).2)
  have a := f.arm i hi
  have ca := a.next h f.base
  obtain ⟨G,g⟩ := h.pick ca (mem_inter.mpr ⟨xa,xc⟩)
  have sub : A ∩ B ⊆ (A ∩ B ∩ G) ∪ (A ∩ B).filter (fun j => x ∈ E j) := by
    intro j hj
    by_cases ij : i = j
    · subst j
      exact mem_union_right _ (mem_filter.mpr ⟨hi,xc⟩)
    rcases opposite_cover h u f.base a (f.arm j hj) g ij ix with hit | miss
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,hit⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨hj,miss⟩)
  have lower := (card_le_card sub).trans (card_union_le _ _)
  rw [f.base.card,inter_assoc] at lower
  have upper := (equal_projections h u ca (a.swap f.base) g ix).2.2
  unfold freq
  omega

public theorem pool_moment (f : Fan τ F A B E) (h : Geometry τ F) (u : Bound τ F) :
    (∑ z ∈ core A B E, if z ∈ B then 0 else freq (A ∩ B) E z * freq (A ∩ B) E z)
        + (τ+1)*τ ≤ (τ+1)*τ*τ := by
  let I := A ∩ B
  let P := pool A B E
  let X := wing A B E
  have hi : I.card = τ+1 := f.base.card
  have hs : ∀ i ∈ I, X i ⊆ P := fun _ h' => f.all_used h u h'
  have hc : ∀ i ∈ I, (X i).card = τ := fun _ h' => f.row_size h h'
  have dis : Disjoint I P := disjoint_left.mpr fun _ hz hp =>
    (mem_sdiff.mp (pool_left A B E hp)).2 (mem_inter.mp hz).2
  have eq : (∑ z ∈ core A B E, if z ∈ B then 0 else freq I E z * freq I E z)
      = ∑ z ∈ P, freq I X z * freq I X z := by
    rw [core,sum_union dis]
    have zero : ∑ z ∈ I, (if z ∈ B then 0 else freq I E z * freq I E z) = 0 :=
      sum_eq_zero fun z hz => by simp [(mem_inter.mp hz).2]
    rw [zero,zero_add]
    apply sum_congr rfl
    intro z hz
    obtain ⟨za,zb⟩ := mem_sdiff.mp (pool_left A B E hz)
    simp [freq,X,wing,za,zb]
  rw [eq,← pairs_sum hs X]
  have bound : ∀ i ∈ I, (∑ j ∈ I, (X i ∩ X j).card) + τ ≤ τ*τ := by
    intro i hi'
    rw [←add_sum_erase I _ hi',inter_self,hc i hi']
    have q : ∑ j ∈ I.erase i, ((X i ∩ X j).card + 2) ≤ ∑ _j ∈ I.erase i, τ := by
      apply sum_le_sum
      intro j hj
      exact f.row_meet h u hi' (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    rw [sum_add_distrib,sum_const,sum_const,card_erase_of_mem hi',hi,
        Nat.add_sub_cancel,nsmul_eq_mul,nsmul_eq_mul] at q
    linarith only [q]
  have z := sum_le_sum bound
  rw [sum_add_distrib,sum_const,sum_const,hi,nsmul_eq_mul,nsmul_eq_mul] at z
  linarith only [z]

#print axioms opposite_cover
#print axioms Fan.three_rows
#print axioms pool_moment

end Nano.Pivots
