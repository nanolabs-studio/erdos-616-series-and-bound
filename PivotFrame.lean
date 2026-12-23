module

public import Count46
import all Count46
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

/-! Critical families in rank 5t+1. Hypotheses needed for the two omitted pivots. -/
namespace Nano.Pivots
open Finset

public structure Center {α : Type} [DecidableEq α]
    (t : ℕ) (F : Finset (Finset α)) (A B : Finset α) : Prop where
  left : A ∈ F
  right : B ∈ F
  card : (A ∩ B).card = (t+1)

public structure Arm {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (A B : Finset α) (i : α) (C : Finset α) : Prop where
  edge : C ∈ F
  cut : (A ∩ B) ∩ C = {i}

public structure Fan {α : Type} [DecidableEq α]
    (t : ℕ) (F : Finset (Finset α)) (A B : Finset α) (E : α → Finset α) : Prop where
  base : Center t F A B
  arm : ∀ i ∈ A ∩ B, Arm F A B i (E i)

public def region {α : Type} [DecidableEq α] (A B : Finset α) : Finset α :=
  (A \ B) ∪ (B \ A)

public structure Geometry {α : Type} [DecidableEq α] (t : ℕ) (F : Finset (Finset α)) : Prop where
  large : 4 ≤ t
  size : ∀ A ∈ F, A.card=5*t+1
  low : ∀ A ∈ F, ∀ B ∈ F, (t+1) ≤ (A ∩ B).card
  free : ∀ U : Finset α, U.card ≤ t → ∃ A ∈ F, Disjoint U A
  trace : ∀ R ∈ F, ∀ G ∈ F, R ≠ G → ∀ A ∈ F,
    (R ∩ G).card ≤ t + ((R ∩ G) ∩ A).card
  tight : ∀ {A B C i}, Center t F A B → Arm F A B i C → (A ∩ C).card = (t+1)
  split : ∀ {A B C D i j}, Center t F A B → Arm F A B i C → Arm F A B j D →
    i ≠ j → C ∩ D ⊆ region A B

public def Bound {α : Type} [DecidableEq α] (t : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ {A B C D i j}, Center t F A B → Arm F A B i C → Arm F A B j D →
    i ≠ j → (C ∩ D).card + 3 ≤ 2*t

variable {t : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}

public theorem Center.flip (c : Center t F A B) : Center t F B A :=
  ⟨c.right,c.left,by rw [inter_comm,c.card]⟩

public theorem Center.ne (c : Center t F A B) (h : Geometry t F) : A ≠ B := by
  intro e
  have hc := c.card
  rw [← e,inter_self,h.size A c.left] at hc
  have := h.large
  omega

public theorem Arm.flip (b : Arm F A B i C) : Arm F B A i C :=
  ⟨b.edge,by rw [inter_comm B A,b.cut]⟩

public theorem Arm.point (b : Arm F A B i C) : i ∈ A ∩ B ∧ i ∈ C := by
  apply mem_inter.mp
  rw [b.cut]
  exact mem_singleton_self _

public theorem Arm.unique (b : Arm F A B i C) (h : x ∈ A ∩ B) (k : x ∈ C) : x=i :=
  mem_singleton.mp (b.cut ▸ (mem_inter.mpr ⟨h,k⟩) : x ∈ ({i}:Finset α))

public theorem Arm.next (b : Arm F A B i C) (h : Geometry t F)
    (c : Center t F A B) : Center t F A C := ⟨c.left,b.edge,h.tight c b⟩

public theorem Arm.swap (b : Arm F A B i C) (c : Center t F A B) :
    Arm F A C i B := by
  refine ⟨c.right,?_⟩
  rw [inter_assoc,inter_comm C B,← inter_assoc,b.cut]

public theorem Fan.flip (f : Fan t F A B E) : Fan t F B A E := by
  refine ⟨f.base.flip,fun i hi => (f.arm i ?_).flip⟩
  rwa [inter_comm A B]

public theorem Geometry.pick (h : Geometry t F) (c : Center t F A B) (hi : i ∈ A ∩ B) :
    ∃ C, Arm F A B i C := by
  obtain ⟨C,hC,hd⟩ := h.free ((A ∩ B).erase i) (by rw [card_erase_of_mem hi,c.card];omega)
  refine ⟨C,hC,?_⟩
  have pos := h.trace A c.left B c.right (c.ne h) C hC
  rw [c.card] at pos
  have sb : (A ∩ B) ∩ C ⊆ ({i}:Finset α) := by
    intro x hx
    obtain ⟨ab,hx⟩ := mem_inter.mp hx
    apply mem_singleton.mpr
    by_contra ne
    exact disjoint_left.mp hd (mem_erase.mpr ⟨ne,ab⟩) hx
  exact eq_of_subset_of_card_le sb (by rw [card_singleton]; omega)

public theorem Geometry.choose_fan (h : Geometry t F) (c : Center t F A B) :
    ∃ E, Fan t F A B E := by
  have hx : ∀ i : α, ∃ C, i ∈ A ∩ B → Arm F A B i C := by
    intro i
    by_cases hi : i ∈ A ∩ B
    · obtain ⟨C,b⟩ := h.pick c hi
      exact ⟨C,fun _ => b⟩
    exact ⟨∅,fun he => (hi he).elim⟩
  choose E e using hx
  exact ⟨E,c,e⟩

public theorem Fan.replace (f : Fan t F A B E) (b : Arm F A B i C) :
    Fan t F A B (fun j => if j=i then C else E j) := by
  refine ⟨f.base,?_⟩
  intro j hj
  by_cases e : j=i
  · subst j
    simp [b]
  simpa [e] using f.arm j hj

public theorem Geometry.fan_at (h : Geometry t F) (c : Center t F A B)
    (b : Arm F A B i C) : ∃ E, Fan t F A B E ∧ E i=C := by
  obtain ⟨E,f⟩ := h.choose_fan c
  exact ⟨_,f.replace b,by simp⟩

#print axioms Center.flip
#print axioms Center.ne
#print axioms Arm.flip
#print axioms Arm.point
#print axioms Arm.unique
#print axioms Arm.next
#print axioms Arm.swap
#print axioms Fan.flip
#print axioms Geometry.pick
#print axioms Geometry.choose_fan
#print axioms Fan.replace
#print axioms Geometry.fan_at

end Nano.Pivots
