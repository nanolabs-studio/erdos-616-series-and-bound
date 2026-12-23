module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nano.R46
open Finset

/- Existence of a nonzero invariant weight without irreducibility,
   analysis, choice of a stationary distribution or division. -/
variable {ι : Type} [DecidableEq ι] {V : Finset ι}

public theorem weights (V : Finset ι) (hne : V.Nonempty)
    (k : ℕ) (M : ι → ι → ℕ)
    (rows : ∀ i ∈ V, ∑ j ∈ V, M i j = k) :
    ∃ w : ι → ℕ, 0 < ∑ i ∈ V, w i ∧
       ∀ j ∈ V, ∑ i ∈ V, w i * M i j = k * w j := by
  induction V using Finset.induction_on generalizing k M with
  | empty => simp at hne
  | @insert a V ha ih =>
    have er := rows a (mem_insert_self _ _)
    rw [sum_insert ha] at er
    let l := ∑ j ∈ V, M a j
    have split : M a a + l = k := er
    by_cases zero : l = 0
    · let w : ι → ℕ := fun i => if i = a then 1 else 0
      refine ⟨w,?_,?_⟩
      · rw [sum_insert ha]
        simp [w]
      intro j hj
      have drop : ∑ i ∈ V, w i * M i j = 0 := by
        apply sum_eq_zero
        intro i hi
        have hia : i ≠ a := fun e => ha (e ▸ hi)
        simp [w,hia]
      rw [sum_insert ha,drop,add_zero]
      rcases mem_insert.mp hj with eq | hj
      · subst j
        simp [w,← split,zero]
      have hja : j ≠ a := fun e => ha (e ▸ hj)
      have val : M a j ≤ l := single_le_sum (f:=M a) (fun _ _ => Nat.zero_le _) hj
      simp [w,hja,show M a j = 0 by omega]
    have ne : V.Nonempty := by
      by_contra nf
      have eq := not_nonempty_iff_eq_empty.mp nf
      simp [l,eq] at zero
    let P (i j : ι) := l * M i j + M i a * M a j
    have step : ∀ i ∈ V, ∑ j ∈ V, P i j = l*k := by
      intro i hi
      have total := rows i (mem_insert_of_mem hi)
      rw [sum_insert ha] at total
      simp only [P,sum_add_distrib,← mul_sum]
      change l * _ + _ * l = l * k
      rw [← total]
      ring
    obtain ⟨v,hv,bal⟩ := ih ne (l*k) P step
    let s := ∑ i ∈ V, v i * M i a
    let w : ι → ℕ := fun i => if i = a then s else l * v i
    have old : ∀ i ∈ V, w i = l * v i := by
      intro i hi
      simp [w, show i ≠ a from fun h => ha (h ▸ hi)]
    have wa : w a = s := by simp [w]
    refine ⟨w,?_,?_⟩
    · rw [sum_insert ha,sum_congr rfl old,← mul_sum]
      have := Nat.mul_pos (Nat.pos_of_ne_zero zero) hv
      omega
    intro j hj
    have back : ∑ i ∈ V, w i * M i j = l * ∑ i ∈ V, v i * M i j := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [old i hi,mul_assoc]
    rw [sum_insert ha,back,wa]
    rcases mem_insert.mp hj with eq | hj
    · subst j
      rw [wa,←split]
      change s * M a a + l * s = _
      ring
    rw [old j hj]
    calc
      _ = ∑ i ∈ V, v i * P i j := by
        dsimp only [s,P]
        rw [sum_mul,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [bal j hj]; ring

#print axioms weights

end Nano.R46
