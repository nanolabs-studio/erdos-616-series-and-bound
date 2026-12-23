module

public import PivotOrbitEnd
import all PivotOrbitEnd
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset

variable {α : Type} {K U : Finset α} {i p q r y : α → ℕ} {N m t : ℕ}

public theorem bound_inside_four
    (hk : K.card = (t+1)+m) (total : ∑ x ∈ K, i x = (t+1)*N)
    (low : ∀ x ∈ K, 4*N ≤ (t+4)*i x)
    (high : ∀ x ∈ K, (2*t+1)*i x ≤ (t+1)*N) :
    (t+4)*(2*t+1) * (∑ x ∈ K, i x * i x) + 4*(t+1)*m*(N*N) ≤
      (t+1)*(t*t+9*t+4)*(N*N) := by
  have point : ∀ x ∈ K, (t+4)*(2*t+1)*(i x*i x)+4*(t+1)*(N*N)
      ≤ (t*t+13*t+8)*N*i x := by
    intro x hx
    have e := low x hx
    have f := high x hx
    have prod : (((t:ℤ)+4)*i x-4*N)*(((t:ℤ)+1)*N-(2*t+1)*i x) ≥ 0 := by
      apply mul_nonneg
      · apply sub_nonneg.mpr
        exact_mod_cast e
      · apply sub_nonneg.mpr
        exact_mod_cast f
    have target : ((t:ℤ)+4)*(2*t+1)*(i x*(i x:ℤ))+4*(t+1)*(N*N)
        ≤ (t*t+13*t+8)*N*i x := by nlinarith only [prod]
    exact_mod_cast target
  have b := sum_le_sum point
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,hk,←mul_sum,total] at b
  nlinarith only [b]

public theorem moment_point_four {I Y D : ℕ} (ht : 0 < t) (hn : 0 < N)
    (hd : D + I = N)
    (lo : 4*N ≤ (t+4)*I) (hi : (2*t+1)*I ≤ (t+1)*N)
    (variance : (t*I)*(t*I) ≤ D*Y) :
    4*t*(t+4)*(I*I)+4*t*(N*N) ≤ t*(t+16)*N*I+N*Y := by
  have dp : 0 < D := by
    by_contra ng
    have d : D=0 := by omega
    rw [d,zero_add] at hd
    rw [hd] at hi
    nlinarith only [hi,Nat.mul_pos ht hn]
  have a : (((t:ℤ)+4)*I - 4*N) ≥ 0 := by
    apply sub_nonneg.mpr
    exact_mod_cast lo
  have b : (N:ℤ) * ((t:ℤ)*I*(t*I)) ≤ (N:ℤ)*(D*Y) := by
    exact_mod_cast Nat.mul_le_mul_left N variance
  have d : (D:ℤ) = N - (I:ℤ) := eq_sub_of_add_eq (by exact_mod_cast hd)
  have f : (D:ℤ) * (4*t*(t+4)*(I*I)+4*t*(N*N)) ≤
           (D:ℤ) * (t*(t+16)*N*I+N*Y) := by
    rw [d] at b ⊢
    nlinarith only [b,mul_nonneg (mul_nonneg (Int.natCast_nonneg t) a)
      (sq_nonneg ((N:ℤ)-2*I))]
  exact le_of_mul_le_mul_left (by exact_mod_cast f : D * _ ≤ D * _) dp

public theorem bound_moment_four (ht : 0 < t) (hn : 0 < N)
    (hk : K.card = (t+1)+m) (total : ∑ x ∈ K, i x = (t+1)*N)
    (low : ∀ x ∈ K, 4*N ≤ (t+4)*i x)
    (high : ∀ x ∈ K, (2*t+1)*i x ≤ (t+1)*N)
    (variance : ∀ x ∈ K, ∃ D : ℕ, D + i x = N ∧ (t*i x)*(t*i x) ≤ D*y x)
    (sumY : (∑ x ∈ K, y x) + (t+1)*t*N ≤ (t+1)*t*t*N) :
    4*(t+4) * (∑ x ∈ K, i x * i x) + 4*m*(N*N) ≤
      (2*t+11)*(t+1)*(N*N) := by
  have point : ∀ x ∈ K, 4*t*(t+4)*(i x*i x)+4*t*(N*N) ≤
      t*(t+16)*N*i x+N*y x := by
    intro x hx
    obtain ⟨D,hd,v⟩ := variance x hx
    exact moment_point_four ht hn hd (low x hx) (high x hx) v
  have b := sum_le_sum point
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,hk,sum_add_distrib,
      ←mul_sum,total,←mul_sum] at b
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [b,Nat.mul_le_mul_left N sumY]


#print axioms bound_inside_four
#print axioms moment_point_four
#print axioms bound_moment_four

end Nano.Pivots
