module

public import PivotOrbitSeries
import all PivotOrbitSeries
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
    {V : Finset (Finset α)} {K U B : Finset α}
    {L : Finset α → Finset α} {M : Finset α → Finset α → ℕ}
    {w : Finset α → ℕ} {m t : ℕ} {x : α}

public def secondMoment (V : Finset (Finset α)) (w : Finset α → ℕ)
    (M : Finset α → Finset α → ℕ) (x : α) : ℕ :=
  mass V w (fun B => if x ∈ B then 0 else mass V (M B) (pin x) * mass V (M B) (pin x))

public theorem OrbitS.variance (a : OrbitS t V K U L M m) (bal : balance t V w M)
    (hx : x ∈ K) :
    ∃ D : ℕ, D + cover V w x = (∑ B ∈ V, w B) ∧
        (t * cover V w x) * (t * cover V w x) ≤ D * secondMoment V w M x := by
  let u := fun B : Finset α => if x ∈ B then 0 else w B
  let f := fun B => mass V (M B) (pin x)
  refine ⟨∑ B ∈ V, u B,?_,?_⟩
  · unfold cover mass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro B _
    by_cases h : x ∈ B <;> simp [u,pin,h]
  have first : mass V u f + cover V w x = (t+1) * cover V w x := by
    have eq : mass V u f + cover V w x = mass V w f := by
      unfold cover mass
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro B b
      by_cases h : x ∈ B
      · have val : f B = 1 := a.stick x hx B b h
        simp [val,u,pin,h]
      · simp [u,pin,h]
    rw [eq]
    exact step_last bal (pin x)
  have reduce : t * cover V w x = mass V u f := by linarith only [first]
  have second : secondMoment V w M x = mass V u (fun B => f B * f B) := by
    apply sum_congr rfl
    intro B _
    by_cases h : x ∈ B <;> simp [u,f,h]
  rw [reduce,second]
  exact mass_cauchy

public theorem OrbitS.total_energy (a : OrbitS t V K U L M m) (w : Finset α → ℕ) :
    (∑ x ∈ K, secondMoment V w M x) + (t+1)*t*(∑ B ∈ V, w B) ≤
        (t+1)*t*t*(∑ B ∈ V, w B) := by
  have eq : (∑ x ∈ K, secondMoment V w M x) = mass V w (fun B =>
        ∑ x ∈ K, if x ∈ B then 0 else mass V (M B) (pin x) * mass V (M B) (pin x)) := by
    simp only [secondMoment,mass,mul_sum]
    exact sum_comm
  rw [eq,mul_comm ((t+1)*t) (∑ B ∈ V, w B),mul_comm ((t+1)*t*t),
      ←mass_const,←mass_const,←mass_add]
  exact mass_le a.energy

#print axioms OrbitS.variance
#print axioms OrbitS.total_energy

end Nano.Pivots
