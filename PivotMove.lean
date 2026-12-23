module

public import PivotCap
import all PivotCap
public import PivotBlock
import all PivotBlock
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! Moving either endpoint while retaining the same core. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}
variable {K S T : Finset α}

public theorem Block.retain (t : Block τ F K A B) (s : Start τ F) (h : Geometry τ F) (w : SmallOrMax τ F)
    (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j)
    (ck : (C ∩ K).card=(2*τ+1)) (dk : (D ∩ K).card=(2*τ+1))
    (g : Arm F A C q G) (diff : i ≠ q) :
    (B ∩ G).card=(2*τ) := by
  have cd : (C ∩ D).card = (2*τ) := by
    rw [t.pair_of_rows w a b ne ck dk,card_sdiff_of_subset t.measures.1,t.count,t.center.card]
    omega
  exact max_step s h w t.center a b ne cd g diff

public theorem Block.follow (t : Block τ F K A B) (s : Start τ F) (h : Geometry τ F) (w : SmallOrMax τ F)
    (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j)
    (ck : (C ∩ K).card=(2*τ+1)) (dk : (D ∩ K).card=(2*τ+1)) : Live τ F K A C := by
  have t' := t.next h a ck
  have t'' := t.flip.next h a.flip ck
  have back := a.swap t.center
  refine ⟨t',?_⟩
  intro q hq
  by_cases diff : i=q
  · subst q
    exact ⟨B,back,t.right⟩
  obtain ⟨G,g⟩ := h.pick t'.center hq
  have bg := t.retain s h w a b ne ck dk g diff
  have bgs : B ∩ G ⊆ K := by
    intro z hz
    have zb := (mem_inter.mp hz).1
    have support := h.split t'.center back g diff hz
    rcases mem_union.mp support with za | zc
    · exact t.measures.1 (mem_inter.mpr ⟨(mem_sdiff.mp za).1,zb⟩)
    exact t''.measures.1 (mem_inter.mpr ⟨zb,(mem_sdiff.mp zc).1⟩)
  have out : q ∉ B := fun qb => diff (back.unique hq qb).symm
  have inc : insert q (B ∩ G) ⊆ G ∩ K := insert_subset
    (mem_inter.mpr ⟨g.point.2,t'.measures.1 hq⟩) (subset_inter inter_subset_right bgs)
  have large := card_le_card inc
  rw [card_insert_of_notMem (fun hz => out (mem_inter.mp hz).1),bg] at large
  have up : G ∩ K ⊆ A ∩ G ∪ (K \ A) := by
    intro x hx
    by_cases win : x ∈ A
    · exact mem_union_left _ (mem_inter.mpr ⟨win,(mem_inter.mp hx).1⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,win⟩)
  have u := (card_le_card up).trans (card_union_le _ _)
  have d := card_sdiff_add_card_inter K A
  rw [inter_comm K A,t.left,t.count] at d
  rw [h.tight t'.center g] at u
  exact ⟨G,g,by omega⟩

public theorem Live.replace (t : Live τ F K A B) (s : Start τ F) (h : Geometry τ F) (w : SmallOrMax τ F)
    (a : Arm F A B i C) (ck : (C ∩ K).card=(2*τ+1)) : Live τ F K A C := by
  have pos : 0 < ((A ∩ B).erase i).card := by
    rw [card_erase_of_mem a.point.1,t.block.center.card]
    have := h.large
    omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨ne,jab⟩ := mem_erase.mp hj
  obtain ⟨D,b,dk⟩ := t.reach j jab
  exact t.block.follow s h w a b ne.symm ck dk

public theorem Live.step (t : Live τ F K A B) (s : Start τ F) (h : Geometry τ F) (w : SmallOrMax τ F)
    (hi : i ∈ A ∩ B) :
    ∃ C, Live τ F K A C ∧ K \ C = (A ∩ B).erase i := by
  obtain ⟨C,a,ck⟩ := t.reach i hi
  exact ⟨C,t.replace s h w a ck,t.block.omit a ck⟩

public theorem live_of_top (s : Start τ F) (h : Geometry τ F) (w : SmallOrMax τ F)
    (c : Center τ F A B) (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j)
    (size : (C ∩ D).card=(2*τ)) : ∃ K : Finset α, Live τ F K A C := by
  obtain ⟨K,t,ck,dk⟩ := block_of_top h c a b ne size
  exact ⟨K,t.follow s h w a b ne ck dk⟩

public theorem Live.realize (t : Live τ F K A B) (s : Start τ F) (h : Geometry τ F) (w : SmallOrMax τ F)
    (sub : S ⊆ A ∩ K) (size : S.card=τ) : ∃ D, Live τ F K A D ∧ K \ D = S := by
  classical
  let L := F.filter fun D => Live τ F K A D
  have b : L.Nonempty := ⟨B,mem_filter.mpr ⟨t.block.center.right,t⟩⟩
  obtain ⟨D,hd,m⟩ := exists_min_image L (fun D => (A ∩ D ∩ S).card) b
  have d := (mem_filter.mp hd).2
  have dis : Disjoint (A ∩ D) S := by
    by_contra fail
    obtain ⟨z,hz,zs⟩ := not_disjoint_iff.mp fail
    have common := mem_inter.mpr ⟨hz,zs⟩
    have lt : (A ∩ D ∪ S).card < (A ∩ K).card := by
      have e := card_union_add_card_inter (A ∩ D) S
      rw [d.block.center.card,size] at e
      have := card_pos.mpr ⟨z,common⟩
      rw [d.block.left]
      omega
    obtain ⟨x,hx,xout⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨xa,xk⟩ := mem_inter.mp hx
    have xn : x ∉ A ∩ D := fun hu => xout (mem_union_left _ hu)
    have xs : x ∉ S := fun hu => xout (mem_union_right _ hu)
    obtain ⟨C,c,removed⟩ := d.step s h w hz
    have xc : x ∈ C := by
      by_contra bad
      have e := mem_sdiff.mpr ⟨xk,bad⟩
      rw [removed] at e
      exact xn (mem_erase.mp e).2
    obtain ⟨G,g,omit'⟩ := c.step s h w (mem_inter.mpr ⟨xa,xc⟩)
    have less : A ∩ G ∩ S ⊆ (A ∩ D ∩ S).erase z := by
      intro y hy
      obtain ⟨yag,ys⟩ := mem_inter.mp hy
      obtain ⟨ya,yg⟩ := mem_inter.mp yag
      have yk := (mem_inter.mp (sub ys)).2
      have yc : y ∉ C := by
        intro cy
        have e : y ∈ (A ∩ C).erase x :=
          mem_erase.mpr ⟨fun eq => xs (eq ▸ ys),mem_inter.mpr ⟨ya,cy⟩⟩
        rw [← omit'] at e
        exact (mem_sdiff.mp e).2 yg
      have e := mem_sdiff.mpr ⟨yk,yc⟩
      rw [removed] at e
      obtain ⟨ne,yad⟩ := mem_erase.mp e
      exact mem_erase.mpr ⟨ne,mem_inter.mpr ⟨yad,ys⟩⟩
    exact (not_le_of_gt (card_erase_lt_of_mem common))
      ((m G (mem_filter.mpr ⟨g.block.center.right,g⟩)).trans (card_le_card less))
  refine ⟨D,d,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨ya,yk⟩ := mem_inter.mp (sub hy)
    exact mem_sdiff.mpr ⟨yk,fun yd => disjoint_left.mp dis (mem_inter.mpr ⟨ya,yd⟩) hy⟩
  have e := card_sdiff_add_card_inter K D
  rw [inter_comm K D,d.block.right,d.block.count] at e
  omega

#print axioms Block.retain
#print axioms Block.follow
#print axioms Live.replace
#print axioms Live.step
#print axioms live_of_top
#print axioms Live.realize

end Nano.Pivots
