module

public import PivotMomentFourEnd
import all PivotMomentFourEnd
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset

variable {α : Type} [DecidableEq α]
    {V : Finset (Finset α)} {K U A B C D : Finset α}
    {L : Finset α → Finset α} {M : Finset α → Finset α → ℕ}
    {w : Finset α → ℕ} {m t : ℕ} {x : α}

public theorem OrbitS.in_four (a : OrbitS t V K U L M m)
    (strong_entry : ∀ z ∈ K, ∀ B ∈ V, z ∉ B → 4 ≤ mass V (M B) (pin z))
    (bal : balance t V w M) (hx : x ∈ K) :
    4 * (∑ B ∈ V, w B) ≤ (t+4) * cover V w x ∧
    (2*t+1) * cover V w x ≤ (t+1) * (∑ B ∈ V, w B) := by
  have last : mass V w (fun B => mass V (M B) (pin x)) = (t+1) * cover V w x :=
    step_last bal (pin x)
  have dn : mass V w (fun _ => 4) ≤ mass V w
      (fun B => mass V (M B) (pin x) + 3 * pin x B) := by
    apply mass_le
    intro B b
    by_cases h : x ∈ B
    · rw [a.stick x hx B b h,show pin x B = 1 by simp [pin,h],mul_one]
    · exact le_trans (strong_entry x hx B b h) (Nat.le_add_right _ _)
  have up : mass V w (fun B => mass V (M B) (pin x) + t * pin x B) ≤
      mass V w (fun _ => (t+1)) := by
    apply mass_le
    intro B b
    by_cases h : x ∈ B
    · rw [a.stick x hx B b h,show pin x B = 1 by simp [pin,h],mul_one]
      omega
    · rw [show pin x B = 0 by simp [pin,h],mul_zero,add_zero]
      exact a.every x b
  rw [mass_const,mass_add,mass_scale,last] at dn
  rw [mass_const,mass_add,mass_scale,last] at up
  change _ ≤ (t+1) * cover V w x + 3 * cover V w x at dn
  change (t+1) * cover V w x + t * cover V w x ≤ _ at up
  constructor <;> linarith

public theorem no_orbit_four (ht : 7 ≤ t) (a : OrbitS t V K U L M m)
    (strong_entry : ∀ z ∈ K, ∀ B ∈ V, z ∉ B → 4 ≤ mass V (M B) (pin z)) : False := by
  obtain ⟨w,pos,bal⟩ := Nano.R46.weights V a.live (t+1) M a.rows
  apply finish_four ht pos
    (bound_inside_four a.size (a.part_fixed w) (fun _ hx => (a.in_four strong_entry bal hx).1)
                                         (fun _ hx => (a.in_four strong_entry bal hx).2))
    (bound_moment_four (by omega) pos a.size (a.part_fixed w)
       (fun _ hx => (a.in_four strong_entry bal hx).1) (fun _ hx => (a.in_four strong_entry bal hx).2)
       (fun _ hx => a.variance bal hx) (a.total_energy w))
    (bound_outside_series (a.part_low w) (fun x _ => a.count_low w x) (fun _ hx => a.out_entry bal hx))
    (a.hit_sum w)
    (a.hit_step bal)

#print axioms OrbitS.in_four
#print axioms no_orbit_four

end Nano.Pivots
