module

public import PivotJoint
import all PivotJoint
public import PivotOrbitEnd
import all PivotOrbitEnd
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod

namespace Nano.Pivots
open Finset
open Nano.R46 (freq freq_sum)
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V W : Finset α} {i j p q x z : α} {E L : α → Finset α}

public def jump {α : Type} [DecidableEq α] (I : Finset α)
    (E : α → Finset α) (C : Finset α) : ℕ :=
  ∑ i ∈ I, if E i = C then 1 else 0

public theorem jump_eval {I : Finset α} {S : Finset (Finset α)}
    (closed : ∀ i ∈ I, E i ∈ S) (f : Finset α → ℕ) :
    mass S (jump I E) f = ∑ i ∈ I, f (E i) := by
  simp only [mass,jump,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp [ite_mul,closed i hi]

public theorem jump_sum {I : Finset α} {S : Finset (Finset α)}
    (closed : ∀ i ∈ I, E i ∈ S) :
    ∑ C ∈ S, jump I E C = I.card := by
  have b := jump_eval closed (fun _ => 1)
  simpa only [mass_const,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using b

public theorem jump_freq {I : Finset α} {S : Finset (Finset α)}
    (closed : ∀ i ∈ I, E i ∈ S) (x : α) :
    mass S (jump I E) (pin x) = freq I E x := by
  rw [jump_eval closed,freq_sum]
  rfl

public theorem jump_some {I : Finset α} (pos : 0 < jump I E C) :
    ∃ i ∈ I, E i = C := by
  by_contra fail
  have z : jump I E C = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [show E i ≠ C from fun eq => fail ⟨i,hi,eq⟩]
  omega

public theorem Fan.one_row (f : Fan τ F A B E) (hx : x ∈ A ∩ B) :
    freq (A ∩ B) E x = 1 := by
  apply card_eq_one.mpr
  refine ⟨x,?_⟩
  ext i
  simp only [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hi,h⟩
    exact ((f.arm i hi).unique hx h).symm
  rintro rfl
  exact ⟨hx,(f.arm _ hx).point.2⟩

public theorem Fan.sparse_row (f : Fan τ F A B E) (h : Geometry τ F) (xa : x ∉ A) (xb : x ∉ B) :
    freq (A ∩ B) E x ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hxi⟩ := mem_filter.mp hi
  obtain ⟨hj,hxj⟩ := mem_filter.mp hj
  by_contra ne
  rcases mem_union.mp (h.split f.base (f.arm i hi) (f.arm j hj) ne
    (mem_inter.mpr ⟨hxi,hxj⟩)) with a|b
  · exact xa (mem_sdiff.mp a).1
  exact xb (mem_sdiff.mp b).1

public def Selection (τ : ℕ) {α : Type} [DecidableEq α] (F : Finset (Finset α))
    (e : Finset α → Finset α → α → Finset α) : Prop :=
  ∀ A B, Center τ F A B → Fan τ F A B (e A B)

public theorem Geometry.selection (h : Geometry τ F) :
    ∃ e, Selection τ F e := by
  classical
  have pick : ∀ A B, ∃ E, Center τ F A B → Fan τ F A B E := by
    intro A B
    by_cases c : Center τ F A B
    · obtain ⟨E,s⟩ := h.choose_fan c
      exact ⟨E,fun _ => s⟩
    exact ⟨fun _ => ∅,fun z => (c z).elim⟩
  choose e ok using pick
  exact ⟨e,ok⟩

public theorem max_pool
    {e : Finset α → Finset α → α → Finset α}
    (ex : ∃ A B, Center τ F A B) :
    ∃ A B, Center τ F A B ∧
      ∀ R G, Center τ F R G → (pool R G (e R G)).card ≤ (pool A B (e A B)).card := by
  classical
  let pairs := (F ×ˢ F).filter fun z => Center τ F z.1 z.2
  have mem : ∀ A B, Center τ F A B → (A,B) ∈ pairs := fun _ _ c =>
    mem_filter.mpr ⟨mem_product.mpr ⟨c.left,c.right⟩,c⟩
  obtain ⟨A,B,c⟩ := ex
  have ne : pairs.Nonempty := ⟨(A,B),mem A B c⟩
  obtain ⟨⟨D,G⟩,hd,hg⟩ := exists_max_image pairs
    (fun z => (pool z.1 z.2 (e z.1 z.2)).card) ne
  have dc : Center τ F D G := (mem_filter.mp hd).2
  exact ⟨D,G,dc,fun R S rs => hg (R,S) (mem R S rs)⟩

#print axioms jump_eval
#print axioms jump_sum
#print axioms jump_freq
#print axioms jump_some
#print axioms Fan.one_row
#print axioms Fan.sparse_row
#print axioms Geometry.selection
#print axioms max_pool

end Nano.Pivots
