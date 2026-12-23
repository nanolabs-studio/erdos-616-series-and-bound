module

public import PivotVariance
import all PivotVariance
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

public theorem counted_sum (V : Finset (Finset α)) (w : Finset α → ℕ)
    (L : Finset α → Finset α) (U : Finset α) :
    ∑ x ∈ U, counted V w L x = mass V w (fun B => (U ∩ L B).card) := by
  simp only [counted,mass,pin]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [←mul_sum,←sum_filter,show U.filter (· ∈ L B) = U ∩ L B by ext; simp]
  simp

public theorem OrbitS.part_low (a : OrbitS t V K U L M m) (w : Finset α → ℕ) :
    ∑ x ∈ U, counted V w L x ≤ m * ∑ B ∈ V, w B := by
  rw [counted_sum,mul_comm m,←mass_const]
  exact mass_le a.small

public theorem OrbitS.part_fixed (a : OrbitS t V K U L M m) (w : Finset α → ℕ) :
    ∑ x ∈ K, cover V w x = (t+1) * ∑ B ∈ V, w B := by
  rw [show ∑ x ∈ K, cover V w x = mass V w (fun B => (K ∩ B).card) from
    value_count V w K,mul_comm (t+1),←mass_const]
  exact mass_congr a.num

public theorem value_part (V : Finset (Finset α)) (w : Finset α → ℕ)
    (K : Finset α) :
    mass V w (fun B => value (cover V w) (K ∩ B)) =
      ∑ x ∈ K, cover V w x * cover V w x := by
  rw [value_mass (L:=fun B => K ∩ B) (U:=K) _ (fun _ _ => inter_subset_left)]
  apply sum_congr rfl
  intro x hx
  congr 1
  apply mass_congr
  intro B _
  simp [pin,hx]

public theorem OrbitS.value_all (a : OrbitS t V K U L M m) (w : Finset α → ℕ) :
    mass V w (fun B => value (cover V w) (L B)) =
      (∑ x ∈ K, cover V w x * cover V w x) +
      (∑ x ∈ U, counted V w L x * cover V w x) := by
  have sub : ∀ B ∈ V, L B ⊆ K ∪ U := fun B hb => Subset.trans (a.sub B hb) (a.part B hb)
  rw [value_mass _ sub,sum_union a.apart]
  exact congrArg (· + _) (sum_congr rfl fun x hx => by rw [a.count_eq w hx])

public theorem OrbitS.joint_all (a : OrbitS t V K U L M m) (w : Finset α → ℕ) :
    step V w M (fun B C => value (cover V w) (B ∩ C)) =
      (∑ x ∈ K, cover V w x * cover V w x) +
      (∑ x ∈ U, shared V w M x * cover V w x) := by
  rw [value_step _ a.part,sum_union a.apart]
  exact congrArg (· + _) (sum_congr rfl fun x hx => by rw [a.in_joint w hx])

public theorem OrbitS.hit_sum (a : OrbitS t V K U L M m) (w : Finset α → ℕ) :
    ∑ x ∈ K, cover V w x * cover V w x ≤ ∑ x ∈ U, counted V w L x * cover V w x := by
  have z : mass V w (fun B => 2 * value (cover V w) (K ∩ B)) ≤
      mass V w (fun B => value (cover V w) (L B)) := by
    refine mass_le fun B b => ?_
    rw [value_count,value_count,←mass_scale]
    exact mass_le (a.first B b)
  rw [mass_scale,value_part,a.value_all] at z
  omega

public theorem OrbitS.hit_step (a : OrbitS t V K U L M m) (bal : balance t V w M) :
    ((t+1)*(t+1)) * ((∑ B ∈ V, w B)*(∑ B ∈ V, w B)) +
      2 * ((∑ x ∈ K, cover V w x * cover V w x) +
           (∑ x ∈ U, shared V w M x * cover V w x)) ≤
      ((t+1)+(t+1)) * ((∑ x ∈ K, cover V w x * cover V w x) +
           (∑ x ∈ U, counted V w L x * cover V w x)) := by
  let N := ∑ B ∈ V, w B
  have z : step V w M (fun B C => N * (t+1) + 2 * value (cover V w) (B ∩ C)) ≤
      step V w M (fun B C => value (cover V w) (L B) + value (cover V w) (L C)) := by
    refine step_le fun B b C c h => ?_
    rw [value_count,value_count,value_count]
    change (∑ B ∈ V, w B) * (t+1) + _ ≤ _
    rw [← mass_const,← mass_scale,← mass_add,← mass_add]
    exact mass_le (a.second B b C c h)
  have unif : step V w M (fun _ _ => N * (t+1)) = ((t+1)*(t+1)) * (N*N) := by
    rw [step_first a.rows (fun _ => N * (t+1)),mass_const]
    dsimp [N]
    ring
  rw [step_add,unif,step_scale (c:=2),step_add,step_first a.rows,step_last bal,
       a.joint_all,a.value_all] at z
  rw [add_mul (t+1) (t+1) (_+_)]
  exact z

public theorem no_orbit (ht : 25 ≤ t) (a : OrbitS t V K U L M m) : False := by
  obtain ⟨w,pos,bal⟩ := Nano.R46.weights V a.live (t+1) M a.rows
  apply finish_series ht pos
    (bound_inside_series a.size (a.part_fixed w) (fun _ hx => (a.in_bounds bal hx).1)
                                         (fun _ hx => (a.in_bounds bal hx).2))
    (bound_moment_series (by omega) pos a.size (a.part_fixed w)
       (fun _ hx => (a.in_bounds bal hx).1) (fun _ hx => (a.in_bounds bal hx).2)
       (fun _ hx => a.variance bal hx) (a.total_energy w))
    (bound_outside_series (a.part_low w) (fun x _ => a.count_low w x) (fun _ hx => a.out_entry bal hx))
    (a.hit_sum w)
    (a.hit_step bal)

#print axioms counted_sum
#print axioms OrbitS.part_low
#print axioms OrbitS.part_fixed
#print axioms value_part
#print axioms OrbitS.value_all
#print axioms OrbitS.joint_all
#print axioms OrbitS.hit_sum
#print axioms OrbitS.hit_step
#print axioms no_orbit

end Nano.Pivots
