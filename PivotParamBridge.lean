module

public import PivotParamReject
import all PivotParamReject

namespace Nano.Pivots
open Finset
variable {P : Spec} {ι : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k i : ℕ} {w room ban : List Ray} {y labels : List ℕ}
    {L : List (Finset α)}

/-- A cell is either always empty or always present, including at the first parameter. -/
public def Ray.stable (x : Ray) : Bool := Nat.blt 0 x.start || Nat.beq x.rate 0
public def Ray.push (x : Ray) (t : List Ray) := if x.start=0 then t else x::t

public theorem Ray.zeros {x : Ray} (h : x.stable=true) (u : ℕ) :
    x.val u=0 ↔ x.start=0 := by
  simp only [stable,Bool.or_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  rcases h with hp|hz
  · unfold val
    omega
  simp [val,hz]

public theorem Ray.val_push {x : Ray} (h : x.stable=true) (t : List Ray) (u : ℕ) :
    consCount (x.val u) (values u t) = values u (x.push t) := by
  rw [consCount,Ray.push,if_congr (zeros h u) rfl rfl]
  split <;> rfl

public theorem Ray.val_mask {x : Ray} (h : x.stable=true) (u : ℕ) (b : Bool) (m : ℕ) :
    consMask (x.val u) b m = consMask x.start b m := by
  rw [consMask,consMask,if_congr (zeros h u) rfl rfl]

public def regularP : List Ray → List Ray → Bool
  | [], [] => true
  | x::q, v::r => v.within x && (x-v).stable && v.stable && regularP q r
  | _, _ => false

public def partsP : List Ray → List Ray → List Ray
  | x::q, v::r => (x-v).push (v.push (partsP q r))
  | _, _ => []

public def maskP (fresh : Bool) : List Ray → List Ray → ℕ → ℕ
  | x::q, v::r, a => consMask (x-v).start (!fresh && a.testBit 0)
      (consMask v.start (fresh || a.testBit 0) (maskP fresh q r (a >>> 1)))
  | _, _, _ => 0

variable {r : List Ray}

public theorem partsP_eq (h : regularP w r=true) (u : ℕ) :
    partLoads (values u w) (values u r) = values u (partsP w r) := by
  induction w generalizing r with
  | nil => cases r <;> rfl
  | cons x q ih =>
    cases r with
    | nil => contradiction
    | cons v t =>
      simp only [regularP,Bool.and_eq_true] at h
      change partLoads (x.val u::values u q) (v.val u::values u t)=_
      rw [partLoads,← Ray.val_sub h.1.1.1,ih h.2,Ray.val_push h.1.2,Ray.val_push h.1.1.2]
      rfl

public theorem maskP_eq (h : regularP w r=true) (u : ℕ) (b : Bool) (a : ℕ) :
    partMask b (values u w) (values u r) a = maskP b w r a := by
  induction w generalizing r a with
  | nil => cases r <;> rfl
  | cons x q ih =>
    cases r with
    | nil => contradiction
    | cons v t =>
      simp only [regularP,Bool.and_eq_true] at h
      change partMask b (x.val u::values u q) (v.val u::values u t) a=_
      rw [partMask,← Ray.val_sub h.1.1.1,ih h.2,Ray.val_mask h.1.2,Ray.val_mask h.1.1.2]
      rfl

public def bridgeP (P : Spec) (w r : List Ray) : Bool :=
  regularP w r && (aggregate r).within P.rank && (P.rank-aggregate r).stable

public def jumpP (P : Spec) (w r : List Ray) :=
  (P.rank-aggregate r).push (partsP w r)

public def keysP (P : Spec) (w : List Ray) (labels : List ℕ) (r : List Ray) :=
  let v := (P.rank-aggregate r).start
  consMask v true (maskP true w r 0) ::
    labels.map (fun m => consMask v false (maskP false w r m))

public theorem bridgeP_eq (ok : bridgeP P w r=true) (u : ℕ) (ls : List ℕ) :
    nextLoads (P.t.val u) (values u w) (values u r)=values u (jumpP P w r) ∧
    nextLabels (P.t.val u) (values u w) ls (values u r)=keysP P w ls r := by
  simp only [bridgeP,Bool.and_eq_true] at ok
  have f := Ray.val_sub ok.1.2 u
  rw [Spec.rank_val,aggregate_val] at f
  constructor
  · rw [nextLoads,← f,partsP_eq ok.1.1,Ray.val_push ok.2]
    rfl
  simp only [nextLabels,← f,maskP_eq ok.1.1,Ray.val_mask ok.2,keysP]

public theorem ContinuesP.of_child (ok : bridgeP P w r=true)
    (child : ¬ NodeP F (values ι (jumpP P w r)) (keysP P w labels r)) :
    ContinuesP P ι F w labels r := by
  obtain ⟨hl,hm⟩ := bridgeP_eq ok ι labels
  rw [ContinuesP,hl,hm]
  exact child

#print axioms Ray.zeros
#print axioms Ray.val_push
#print axioms Ray.val_mask
#print axioms partsP_eq
#print axioms maskP_eq
#print axioms bridgeP_eq
#print axioms ContinuesP.of_child

end Nano.Pivots
