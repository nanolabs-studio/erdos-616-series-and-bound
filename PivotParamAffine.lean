module

public import PivotParamRoots
import all PivotParamRoots

namespace Nano.Pivots
open Finset

/-- The nonnegative affine function which sends u to start + rate * u. -/
public structure Ray where
  start : ℕ
  rate : ℕ
deriving DecidableEq

public instance (n : ℕ) : OfNat Ray n := ⟨⟨n,0⟩⟩
public instance : Add Ray := ⟨fun p q => ⟨p.start+q.start,p.rate+q.rate⟩⟩
public instance : Sub Ray := ⟨fun p q => ⟨p.start-q.start,p.rate-q.rate⟩⟩

public def Ray.val (p : Ray) (u : ℕ) := p.start + p.rate*u
public def Ray.times (p : Ray) (n : ℕ) : Ray := ⟨n*p.start,n*p.rate⟩
public def Ray.within (p q : Ray) : Bool := Nat.ble p.start q.start && Nat.ble p.rate q.rate
public def Ray.below (p q : Ray) : Bool := Nat.blt p.start q.start && Nat.ble p.rate q.rate

variable {p q : Ray} {u : ℕ}

public theorem Ray.val_const (n u : ℕ) : (OfNat.ofNat n : Ray).val u = n := by
  change n+0*u=n
  simp

public theorem Ray.val0 (x : ℕ) : (0 : Ray).val x = 0 := Ray.val_const 0 x
public theorem Ray.val1 (x : ℕ) : (1 : Ray).val x = 1 := Ray.val_const 1 x
public theorem Ray.val2 (x : ℕ) : (2 : Ray).val x = 2 := Ray.val_const 2 x
public theorem Ray.val3 (x : ℕ) : (3 : Ray).val x = 3 := Ray.val_const 3 x

public theorem Ray.val_add (p q : Ray) (u : ℕ) : (p+q).val u = p.val u + q.val u := by
  change (p.start+q.start)+(p.rate+q.rate)*u=_
  rw [Nat.add_mul]
  unfold val
  omega

public theorem Ray.val_times (p : Ray) (n u : ℕ) : (p.times n).val u = n*p.val u := by
  simp only [times,val,Nat.mul_add,Nat.mul_assoc]

public theorem Ray.le (h : p.within q=true) (u : ℕ) : p.val u ≤ q.val u := by
  simp only [within,Bool.and_eq_true,Nat.ble_eq] at h
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_right u h.2)

public theorem Ray.lt (h : p.below q=true) (u : ℕ) : p.val u < q.val u := by
  simp only [below,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
  exact Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right u h.2)

public theorem Ray.val_sub (h : q.within p=true) (u : ℕ) : (p-q).val u = p.val u - q.val u := by
  simp only [within,Bool.and_eq_true,Nat.ble_eq] at h
  change (p.start-q.start)+(p.rate-q.rate)*u=_
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right u h.2
  unfold val
  omega

public def values (u : ℕ) (s : List Ray) : List ℕ := s.map (fun p => p.val u)
public def weigh : List Ray → ℕ → Ray
  | [], _ => 0
  | x::q, a => (if a.testBit 0 then x else 0) + weigh q (a >>> 1)
public def aggregate : List Ray → Ray
  | [] => 0
  | x::q => x + aggregate q
public def under : List Ray → List Ray → Bool
  | [], [] => true
  | a::w, b::y => b.within a && under w y
  | _, _ => false
public def leftover (w y : List Ray) := List.zipWith (· - ·) w y

variable {w y : List Ray}
public theorem weigh_val (w : List Ray) (a u : ℕ) : (weigh w a).val u = weight (values u w) a := by
  induction w generalizing a with
  | nil => exact Ray.val_const 0 u
  | cons x q ih =>
    rw [weigh,Ray.val_add,ih]
    change _ = weight (x.val u :: values u q) a
    rw [weight]
    split
    · rfl
    · rw [Ray.val_const]

public theorem aggregate_val (w : List Ray) (u : ℕ) :
    (aggregate w).val u = (values u w).sum := by
  induction w with
  | nil => exact Ray.val_const 0 u
  | cons x q ih =>
    rw [aggregate,Ray.val_add,ih]
    rfl

public theorem under_sound (h : under w y=true) (u : ℕ) :
    fits (values u w) (values u y)=true ∧
    values u (leftover w y)=lessCells (values u w) (values u y) := by
  induction w generalizing y with
  | nil => cases y with
    | nil => exact ⟨rfl,rfl⟩
    | cons => contradiction
  | cons a t ih =>
    cases y with
    | nil => contradiction
    | cons b s =>
      rw [under,Bool.and_eq_true] at h
      obtain ⟨ok,eq⟩ := ih h.2
      constructor
      · change fits (a.val u::values u t) (b.val u::values u s)=true
        rw [fits,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨Ray.le h.1 u,ok⟩
      change (a-b).val u::values u (leftover t s) =
        (a.val u-b.val u)::lessCells (values u t) (values u s)
      rw [Ray.val_sub h.1,eq]

public structure Spec where
  t : Ray
  cap : Ray
  skip : List Ray

public def Spec.rank (P : Spec) : Ray := P.t.times 5 + 1
public theorem Spec.rank_val (P : Spec) (u : ℕ) : P.rank.val u = 5 * P.t.val u + 1 := by
  rw [rank,Ray.val_add,Ray.val_times,Ray.val_const]

public structure Spec.Valid {α : Type} [DecidableEq α] (P : Spec) (u : ℕ)
    (F : Finset (Finset α)) : Prop where
  start : Start (P.t.val u) F
  critical : Critical (P.t.val u) F
  limit : ∀ {A B}, A ∈ F → B ∈ F → A ≠ B → (A ∩ B).card ≤ P.cap.val u
  absent : ∀ k ∈ P.skip, ¬ Occurs (P.t.val u) F (k.val u)
#print axioms Ray.val_const
#print axioms Ray.val0
#print axioms Ray.val1
#print axioms Ray.val2
#print axioms Ray.val3
#print axioms Ray.val_add
#print axioms Ray.val_times
#print axioms Ray.le
#print axioms Ray.lt
#print axioms Ray.val_sub
#print axioms weigh_val
#print axioms aggregate_val
#print axioms under_sound
#print axioms Spec.rank_val

end Nano.Pivots
