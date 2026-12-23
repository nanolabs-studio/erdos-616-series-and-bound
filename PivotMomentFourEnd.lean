module

public import PivotMomentFour
import all PivotMomentFour
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset

variable {t m N T S R Z : ℕ}

public theorem combine_four (ht : 7 ≤ t) (pos : 0 < Z)
    (inside : (t+4)*(2*t+1)*T + 4*(t+1)*m*Z ≤ (t+1)*(t*t+9*t+4)*Z)
    (moment : 4*(t+4)*T + 4*m*Z ≤ (2*t+11)*(t+1)*Z)
    (lower : (t+1)*(t+1)*Z + 2*T ≤ 2*t*T + 2*m*Z) :
    False := by
  by_cases eq : t = 7
  · subst t
    by_cases h : m ≤ 10
    · linarith only [pos,lower,moment,Nat.mul_le_mul_right Z h]
    · have h' : 11 ≤ m := by omega
      linarith only [pos,lower,inside,Nat.mul_le_mul_right Z h']
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ t by omega)
  have up : (4*a*a+46*a+96)*m*Z ≤ (9+a)*(5*a*a+57*a+124)*Z := by
    linarith only [Nat.mul_le_mul_left ((8+a+4)*(2*(8+a)+1)) lower,
      Nat.mul_le_mul_left (2*(7+a)) inside]
  have low : (27+a)*(9+a)*Z ≤ 20*m*Z := by
    linarith only [Nat.mul_le_mul_left (2*(8+a+4)) lower,
      Nat.mul_le_mul_left (7+a) moment]
  have nz : 0 < (9+a)*(7+a)*(4*a*a+26*a+16)*Z :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) pos
  linarith only [nz,up,Nat.mul_le_mul_left (4*a*a+46*a+96) low]

public theorem finish_four (ht : 7 ≤ t) (pos : 0 < N)
    (inside : (t+4)*(2*t+1)*T + 4*(t+1)*m*(N*N) ≤ (t+1)*(t*t+9*t+4)*(N*N))
    (moment : 4*(t+4)*T + 4*m*(N*N) ≤ (2*t+11)*(t+1)*(N*N))
    (outside : (t+2)*S ≤ m*(N*N) + R)
    (hit : T ≤ S)
    (next : (t+1)*(t+1)*(N*N) + 2*(T+R) ≤ ((t+1)+(t+1))*(T+S)) :
    False := by
  apply combine_four ht (Nat.mul_pos pos pos) inside moment
  linarith only [outside,hit,next]

#print axioms combine_four
#print axioms finish_four

end Nano.Pivots
