module

public import PivotParamCell
import all PivotParamCell
public import PivotParamDeriv
import all PivotParamDeriv

/-! Restricting a sum to the cells with space left after the chosen omissions. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k : ℕ} {w y b labels : List ℕ}
    {L : List (Finset α)}
variable {room ban : List ℕ} {i : ℕ}

public def activeP : List ℕ → ℕ
  | [] => 0
  | x::s => 2 * activeP s + (if x=0 then 0 else 1)

public theorem weight_empty (y : List ℕ) : weight y 0=0 := by
  induction y with
  | nil => rfl
  | cons x q ih => rw [weight,Nat.zero_shiftRight,ih];rfl

public theorem active_shift (s : List ℕ) (x : ℕ) :
    activeP (x::s) >>> 1 = activeP s := by
  rw [activeP,Nat.shiftRight_eq_div_pow]
  split <;> omega

public theorem active_low (s : List ℕ) (x : ℕ) :
    (activeP (x::s)).testBit 0 = decide (x≠0) := by
  rw [activeP,Nat.testBit_zero]
  by_cases h : x=0 <;> simp [h]

public def openCells (room : List Ray) : ℕ := activeP (values 1 room)

public theorem weight_open {space : List Ray} {ι : ℕ} (p : fits (values ι space) y=true) (m : ℕ) :
    weight y (m &&& openCells space) = weight y m := by
  induction space generalizing y m with
  | nil => cases y with
    | nil => rfl
    | cons => contradiction
  | cons x s ih =>
    cases y with
    | nil => contradiction
    | cons v t =>
      change fits (x.val ι :: values ι s) (v::t)=true at p
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at p
      change weight (v::t) (m &&& activeP (x.val 1 :: values 1 s))=_
      rw [weight,weight,Nat.shiftRight_and_distrib,active_shift,
        show activeP (values 1 s)=openCells s from rfl,ih p.2,
        Nat.testBit_and,active_low]
      by_cases h : x.val 1=0
      · have : v=0 := by
          have hz : x.start=0 ∧ x.rate=0 := by simpa [Ray.val] using h
          simpa [Ray.val,hz.1,hz.2] using p.1
        simp [this]
      simp [h]

public theorem weight_active (p : fits room y=true) (m : ℕ) :
    weight y (m &&& activeP room) = weight y m := by
  induction room generalizing y m with
  | nil => cases y with
    | nil => rfl
    | cons => contradiction
  | cons x s ih =>
    cases y with
    | nil => contradiction
    | cons v t =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at p
      rw [weight,weight,Nat.shiftRight_and_distrib,active_shift,ih p.2,
        Nat.testBit_and,active_low]
      by_cases h : x=0
      · have : v=0 := by omega
        simp [this]
      simp [h]

public theorem weight_head (x : ℕ) (s : List ℕ) : weight (x::s) 1=x := by
  rw [weight,show (1:ℕ) >>> 1 = 0 from rfl,weight_empty]
  rfl

public theorem weight_tail (x : ℕ) (s : List ℕ) (i : ℕ) :
    weight (x::s) (2^(i+1))=weight s (2^i) := by
  have t : (2^(i+1) : ℕ) >>> 1 = 2^i := by
    rw [Nat.shiftRight_eq_div_pow,Nat.pow_succ,pow_one,Nat.mul_div_cancel _ (by decide : 0<2)]
  rw [weight,t,Nat.testBit_two_pow]
  simp

public theorem weight_nonneg_sum (y : List ℕ) (m : ℕ) : weight y m ≤ y.sum := by
  induction y generalizing m with
  | nil => exact le_rfl
  | cons x s ih =>
    rw [weight,List.sum_cons]
    apply Nat.add_le_add _ (ih _)
    split <;> simp

public theorem weight_sides (y : List ℕ) (e : m &&& n=0) :
    weight y (m ||| n)=weight y m+weight y n := by
  induction y generalizing m n with
  | nil => rfl
  | cons x q ih =>
    have h : (m >>> 1) &&& (n >>> 1)=0 := by
      rw [← Nat.shiftRight_and_distrib,e,Nat.zero_shiftRight]
    have g : (m.testBit 0 && n.testBit 0)=false := by
      rw [← Nat.testBit_and,e];rfl
    rw [weight,weight,weight,Nat.shiftRight_or_distrib,ih h,Nat.testBit_or]
    cases a : m.testBit 0 <;> cases b : n.testBit 0 <;>
      simp [a,b] at g ⊢ <;> omega

#print axioms weight_empty
#print axioms active_shift
#print axioms active_low
#print axioms weight_open
#print axioms weight_active
#print axioms weight_head
#print axioms weight_tail
#print axioms weight_nonneg_sum
#print axioms weight_sides

end Nano.Pivots
