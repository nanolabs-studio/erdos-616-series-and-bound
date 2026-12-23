module

public import PivotFrame
import all PivotFrame
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! Transferring distinct companions to a different pair of anchors. -/
namespace Nano.Pivots
open Finset
open Nano.R46 (freq count_points exact_each)
variable {t : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}

public def repeated {α : Type} [DecidableEq α] (A B : Finset α) (E : α → Finset α) :
    Finset α := (region A B).filter fun z => 1 < freq (A ∩ B) E z

public theorem repeated_inside (A B : Finset α) (E : α → Finset α) :
    repeated A B E ⊆ region A B := filter_subset _ _

public theorem repeated_flip (A B : Finset α) (E : α → Finset α) :
    repeated A B E = repeated B A E := by
  simp only [repeated,region,union_comm (A \ B),inter_comm A B]

public theorem Fan.repeat_iff (f : Fan t F A B E) (h : Geometry t F) :
    z ∈ repeated A B E ↔ ∃ i ∈ A ∩ B, ∃ j ∈ A ∩ B, i ≠ j ∧ z ∈ E i ∩ E j := by
  constructor
  · intro r
    obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp (mem_filter.mp r).2
    exact ⟨i,(mem_filter.mp hi).1,j,(mem_filter.mp hj).1,d,
      mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩⟩
  · rintro ⟨i,hi,j,hj,d,m⟩
    exact mem_filter.mpr ⟨h.split f.base (f.arm i hi) (f.arm j hj) d m,one_lt_card.mpr
      ⟨i,mem_filter.mpr ⟨hi,(mem_inter.mp m).1⟩,j,mem_filter.mpr ⟨hj,(mem_inter.mp m).2⟩,d⟩⟩

public theorem Fan.disjoint_budget (f : Fan t F A B E) (h : Geometry t F)
    (miss : Disjoint U (repeated A B E)) :
    ∑ i ∈ A ∩ B, (U ∩ E i).card ≤ U.card := by
  rw [count_points]
  have hi : ∀ z ∈ U, freq (A ∩ B) E z ≤ 1 := by
    intro z hz
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    obtain ⟨hi,zi⟩ := mem_filter.mp hi
    obtain ⟨hj,zj⟩ := mem_filter.mp hj
    exact disjoint_left.mp miss hz ((f.repeat_iff h).mpr
      ⟨i,hi,j,hj,ne,mem_inter.mpr ⟨zi,zj⟩⟩)
  have := sum_le_sum hi
  rwa [sum_const_nat (fun _ _ => rfl),mul_one] at this

public theorem Fan.transferred (f : Fan t F A B E) (h : Geometry t F)
    (hr : R ∈ F) (hg : G ∈ F) (miss : Disjoint (R ∩ G) (repeated A B E)) :
    Center t F R G ∧ ∀ i ∈ A ∩ B, ((R ∩ G) ∩ E i).card=1 := by
  have maxsum := f.disjoint_budget h miss
  have big : 5*t+1 < (t+1)*(t+1) := by nlinarith [h.large]
  have ne : R ≠ G := by
    intro eq
    subst G
    rw [inter_self,h.size R hr] at maxsum
    have low := sum_le_sum (s := A ∩ B) (fun i hi => h.low R hr (E i) (f.arm i hi).edge)
    rw [sum_const_nat (fun _ _ => rfl),f.base.card] at low
    omega
  have mn := h.low R hr G hg
  have lo : ∀ i ∈ A ∩ B, (R ∩ G).card-t ≤ ((R ∩ G) ∩ E i).card :=
    fun i hi => by
      have := h.trace R hr G hg ne (E i) (f.arm i hi).edge
      omega
  have low := sum_le_sum lo
  rw [sum_const_nat (fun _ _ => rfl),f.base.card] at low
  have ht : (R ∩ G).card=(t+1) := by
    have mul := low.trans maxsum
    have il : (R ∩ G).card = t + ((R ∩ G).card-t) := by omega
    by_contra ng
    have lb : 2 ≤ (R ∩ G).card-t := by omega
    have pos := h.large
    nlinarith [Nat.mul_le_mul_left t lb]
  refine ⟨⟨hr,hg,ht⟩,?_⟩
  have eq : (∑ _i ∈ A ∩ B, ((R ∩ G).card-t)) =
      ∑ i ∈ A ∩ B, ((R ∩ G) ∩ E i).card := by
    rw [sum_const_nat (fun _ _ => rfl),f.base.card]
    exact le_antisymm low (maxsum.trans (by rw [ht];simp))
  intro i hi
  have := exact_each lo eq i hi
  omega

public theorem Fan.moved_pair (f : Fan t F A B E) (h : Geometry t F)
    (hr : R ∈ F) (hg : G ∈ F) (miss : Disjoint (R ∩ G) (repeated A B E))
    (hi : i ∈ A ∩ B) (hj : j ∈ A ∩ B) (ne : i ≠ j) :
    ∃ p q, Arm F R G p (E i) ∧ Arm F R G q (E j) ∧ p ≠ q := by
  have c := (f.transferred h hr hg miss).2
  obtain ⟨p,hp⟩ := card_eq_one.mp (c i hi)
  obtain ⟨q,hq⟩ := card_eq_one.mp (c j hj)
  have a : Arm F R G p (E i) := ⟨(f.arm i hi).edge,hp⟩
  have b : Arm F R G q (E j) := ⟨(f.arm j hj).edge,hq⟩
  refine ⟨p,q,a,b,?_⟩
  intro eq
  subst q
  exact disjoint_left.mp miss a.point.1 ((f.repeat_iff h).mpr
    ⟨i,hi,j,hj,ne,mem_inter.mpr ⟨a.point.2,b.point.2⟩⟩)

public theorem Fan.transferred_repeat (f : Fan t F A B E) (h : Geometry t F)
    (hr : R ∈ F) (hg : G ∈ F) (miss : Disjoint (R ∩ G) (repeated A B E)) :
    repeated A B E ⊆ region R G := by
  intro z hz
  obtain ⟨i,hi,j,hj,ne,both⟩ := (f.repeat_iff h).mp hz
  obtain ⟨p,q,a,b,d⟩ := f.moved_pair h hr hg miss hi hj ne
  exact h.split (f.transferred h hr hg miss).1 a b d both

public theorem Fan.hit_base (f : Fan t F A B E) (h : Geometry t F) (hr : R ∈ F) :
    t ≤ (R ∩ repeated A B E).card := by
  by_contra fail
  let W := repeated A B E
  obtain ⟨D,hd,dis⟩ := h.free (R ∩ W) (by change (R ∩ repeated A B E).card ≤ t; omega)
  have big : 5*t+1 < (t+1)*(t+1) := by nlinarith [h.large]
  have ex : ¬ Disjoint D W := by
    intro bad
    have big := sum_le_sum (s := A ∩ B) (fun i hi => h.low D hd (E i) (f.arm i hi).edge)
    have small := f.disjoint_budget h bad
    rw [sum_const_nat (fun _ _ => rfl),f.base.card] at big
    rw [h.size D hd] at small
    omega
  obtain ⟨x,xd,xw⟩ := not_disjoint_iff.mp ex
  have xn : x ∉ R := fun xr => disjoint_left.mp dis (mem_inter.mpr ⟨xr,xw⟩) xd
  have xout : x ∉ R ∩ W := fun hx => xn (mem_inter.mp hx).1
  obtain ⟨G,hg,hout⟩ := h.free (insert x (R ∩ W)) (by
    rw [card_insert_of_notMem xout]
    change (R ∩ repeated A B E).card+1 ≤ t
    omega)
  have miss : Disjoint (R ∩ G) W := by
    apply disjoint_left.mpr
    intro z hz hzw
    obtain ⟨zr,zg⟩ := mem_inter.mp hz
    exact disjoint_left.mp hout (mem_insert_of_mem (mem_inter.mpr ⟨zr,hzw⟩)) zg
  have e := f.transferred_repeat h hr hg miss xw
  rcases mem_union.mp e with xr | xg
  · exact xn (mem_sdiff.mp xr).1
  · exact disjoint_left.mp hout (mem_insert_self _ _) (mem_sdiff.mp xg).1

#print axioms repeated_inside
#print axioms repeated_flip
#print axioms Fan.repeat_iff
#print axioms Fan.disjoint_budget
#print axioms Fan.transferred
#print axioms Fan.moved_pair
#print axioms Fan.transferred_repeat
#print axioms Fan.hit_base

end Nano.Pivots
