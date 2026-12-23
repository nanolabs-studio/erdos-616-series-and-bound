module

public import PivotSaturation
import all PivotSaturation
public import PivotReduction
import all PivotReduction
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

public theorem DoubleNear.conflict (r : DoubleNear t F A B C D U i j q k)
    (s : Start t F) (h : Geometry t F) (g : Drop t F A C D G z)
    (l : Drop t F A C D H x) (zx : z ≠ x) : False := by
  let V := (C ∩ D) \ A
  let W := V ∩ (G ∩ H)
  have size : W.card + 2 = t := r.rest_size g l zx
  have within : (G ∩ H) \ A ⊆ W := by
    intro y hy
    obtain ⟨ygh,ya⟩ := mem_sdiff.mp hy
    refine mem_inter.mpr ⟨?_,ygh⟩
    by_cases yc : y ∈ C
    · exact (mem_union.mp (r.cross s h g (mem_inter.mpr
        ⟨yc,(mem_inter.mp ygh).1⟩))).resolve_left ya
    by_contra out
    have yb : y ∈ B := by
      by_contra nb
      have off : y ∉ region B C := by simp only [region,mem_union,mem_sdiff];tauto
      exact out ((mem_union.mp (r.saturated s h g l zx (mem_sdiff.mpr ⟨ygh,off⟩))).resolve_left ya)
    have yu : y ∈ U := by
      by_contra nu
      have off : y ∉ region U C := by simp only [region,mem_union,mem_sdiff];tauto
      exact out ((mem_union.mp (r.exchange.saturated s h g l zx (mem_sdiff.mpr ⟨ygh,off⟩))).resolve_left ya)
    have bad := h.split (r.left.first.next h r.left.center)
      (r.left.first.swap r.left.center) (r.right.first.swap r.right.center) r.one
      (mem_inter.mpr ⟨yb,yu⟩)
    simp only [region,mem_union,mem_sdiff] at bad
    tauto
  have top := card_le_card within
  have part := card_sdiff_add_card_inter (G ∩ H) A
  let P := (A ∩ C) \ D
  have sub : P ∪ W ⊆ (G ∩ H) ∩ C := by
    apply union_subset
    · intro y yp
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨r.full s h g yp,r.full s h l yp⟩,
        (mem_inter.mp (mem_sdiff.mp yp).1).2⟩
    intro y yw
    obtain ⟨yv,ygh⟩ := mem_inter.mp yw
    exact mem_inter.mpr ⟨ygh,(mem_inter.mp (mem_sdiff.mp yv).1).1⟩
  have dis : Disjoint P W := disjoint_left.mpr fun _ yp yw =>
    (mem_sdiff.mp yp).2 (mem_inter.mp (mem_sdiff.mp (mem_inter.mp yw).1).1).2
  have bottom := card_le_card sub
  rw [card_union_of_disjoint dis] at bottom
  have ps : P.card=2 := r.left.leftover h
  have ag := r.anchor s h g
  have ah := r.anchor s h l
  have b1 := outside_anchors h ag.flip l.first.right
  have b2 := outside_anchors h g.first.flip l.first.right
  have u1 := card_region G A H
  have u2 := card_region G C H
  rw [← inter_assoc,inter_comm H G,inter_comm H A,ah.card] at u1
  rw [← inter_assoc,inter_comm H G,inter_comm H C,l.first.card] at u2
  omega

public theorem Near.impossible (r : Near t F A B C D i j) (s : Start t F)
    (h : Geometry t F) : False := by
  obtain ⟨U,q,k,d,iq,jk⟩ := r.mate s h
  have both : DoubleNear t F A B C D U i j q k := ⟨r,d,iq,jk⟩
  have := h.large
  obtain ⟨z,hz,x,hx,zx⟩ := one_lt_card.mp (show 1 < ((C ∩ D) \ A).card by rw [r.large];omega)
  obtain ⟨G,g⟩ := r.drop_at s hz
  obtain ⟨H,l⟩ := r.drop_at s hx
  exact both.conflict s h g l zx

public theorem no_penultimate (s : Start t F) (h : Geometry t F) (c : Center t F A B)
    (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j) :
    (C ∩ D).card + 1 ≠ 2*t := by
  intro size
  have left := half_bound h c a b
  have right := half_bound h c.flip a.flip b.flip
  have eq := span_arms h c a b ne
  have m := card_sdiff_add_card_inter (C ∩ D) A
  have n := card_sdiff_add_card_inter (C ∩ D) B
  rw [inter_comm _ A] at m
  rw [inter_comm _ B] at n
  by_cases z : (A ∩ (C ∩ D)).card + 1 = t
  · have r : Near t F A B C D i j := ⟨c,a,b,ne,by rw [inter_assoc];exact z,by omega⟩
    exact r.impossible s h
  have r : Near t F B A C D i j := ⟨c.flip,a.flip,b.flip,ne,by rw [inter_assoc];omega,by omega⟩
  exact r.impossible s h

public def OneGap {α : Type} [DecidableEq α] (t : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ {A B C D i j}, Center t F A B → Arm F A B i C → Arm F A B j D → i ≠ j →
    (C ∩ D).card + 2 ≠ 2*t

public theorem Start.one_gap (s : Start t F) (crit : Critical t F) (m : OneGap t F) :
    Missing t F := fun c a b ne => ⟨no_penultimate s (s.geometry crit) c a b ne,m c a b ne⟩

#print axioms DoubleNear.conflict
#print axioms Near.impossible
#print axioms no_penultimate
#print axioms Start.one_gap

end Nano.Pivots
