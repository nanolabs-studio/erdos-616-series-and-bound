module

public import PivotMoment
import all PivotMoment
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset

variable {α : Type} {U : Finset α} {p q r : α → ℕ} {N m t : ℕ}

public theorem bound_outside_series
    (total : ∑ x ∈ U, p x ≤ m*N)
    (active : ∀ x ∈ U, p x ≤ q x)
    (entry : ∀ x ∈ U, (t+2) * q x ≤ N + r x) :
    (t+2) * (∑ x ∈ U, p x*q x) ≤ m*(N*N) + ∑ x ∈ U, r x*q x := by
  have point : ∀ x ∈ U, (t+2)*(p x*q x) ≤ N*p x + r x*q x := by
    intro x hx
    nlinarith only [Nat.mul_le_mul_left (p x) (entry x hx),
                    Nat.mul_le_mul_left (r x) (active x hx)]
  have b := sum_le_sum point
  rw [sum_add_distrib,←mul_sum,←mul_sum] at b
  nlinarith only [b,Nat.mul_le_mul_left N total]

public theorem combine_series {T Z : ℕ} (ht : 25 ≤ t) (pos : 0 < Z)
    (inside : (t+3)*(2*t+1)*T + 3*(t+1)*m*Z ≤ (t+1)*(t*t+7*t+3)*Z)
    (moment : 4*(t+3)*T + 3*m*Z ≤ (2*t+8)*(t+1)*Z)
    (lower : (t+1)*(t+1)*Z + 2*T ≤ 2*t*T + 2*m*Z) :
    False := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
  have up : 2*(a*a+43*a+444)*m*Z ≤ 3*(26+a)*(a*a+44*a+472)*Z := by
    linarith only [Nat.mul_le_mul_left ((25+a+3)*(2*(25+a)+1)) lower,
      Nat.mul_le_mul_left (2*(24+a)) inside]
  have low : 2*(32+a)*(26+a)*Z ≤ (40+a)*m*Z := by
    linarith only [Nat.mul_le_mul_left (2*(25+a+3)) lower,
      Nat.mul_le_mul_left (24+a) moment]
  have nz : 0 < (26+a)*(24+a)*(a*a+24*a+8)*Z :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) pos
  linarith only [nz, Nat.mul_le_mul_left (40+a) up,
    Nat.mul_le_mul_left (2*(a*a+43*a+444)) low]

public theorem finish_series {T S R : ℕ} (ht : 25 ≤ t) (pos : 0 < N)
    (inside : (t+3)*(2*t+1)*T + 3*(t+1)*m*(N*N) ≤ (t+1)*(t*t+7*t+3)*(N*N))
    (moment : 4*(t+3)*T + 3*m*(N*N) ≤ (2*t+8)*(t+1)*(N*N))
    (outside : (t+2)*S ≤ m*(N*N) + R)
    (hit : T ≤ S)
    (next : (t+1)*(t+1)*(N*N) + 2*(T+R) ≤ ((t+1)+(t+1))*(T+S)) :
    False := by
  apply combine_series ht (Nat.mul_pos pos pos) inside moment
  linarith only [outside,hit,next]

#print axioms bound_outside_series
#print axioms combine_series
#print axioms finish_series

end Nano.Pivots
