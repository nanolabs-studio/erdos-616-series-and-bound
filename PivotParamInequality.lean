module

public import PivotParamByte
import all PivotParamByte

namespace Nano.Pivots
open Finset
variable {i u : ℕ} {f : ℕ → ℕ} {x : Ray}

public def valuedP (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i::s => f i + valuedP f s

public def Pack.total (a : Pack) : List ℕ → Ray
  | [] => 0
  | i::s => a.get i + a.total s

public structure LinearP where
  left : Ray
  sub : List ℕ
  right : Ray
  add : List ℕ

public def LinearP.holds (u : ℕ) (f : ℕ → ℕ) (c : LinearP) : Prop :=
  c.left.val u + valuedP f c.sub ≤ c.right.val u + valuedP f c.add

public def LinearP.rejects (a : RangeP) (c : LinearP) : Bool :=
  (c.right + a.hi.total c.add).below (c.left + a.lo.total c.sub)

public def SomeP (u : ℕ) (f : ℕ → ℕ) : List LinearP → Prop
  | [] => False
  | c::s => c.holds u f ∨ SomeP u f s

public def rejectsP (a : RangeP) : List LinearP → Bool
  | [] => true
  | c::s => c.rejects a && rejectsP a s

variable {a : RangeP} {c : LinearP} {s : List LinearP}

public theorem RangeP.has.sum (p : a.has u f) (z : List ℕ) :
    (a.lo.total z).val u ≤ valuedP f z ∧ valuedP f z ≤ (a.hi.total z).val u := by
  induction z with
  | nil => simp [Pack.total,valuedP,Ray.val0]
  | cons i l ih =>
    rw [Pack.total,Pack.total,Ray.val_add,Ray.val_add,valuedP]
    exact ⟨Nat.add_le_add (p i).1 ih.1, Nat.add_le_add (p i).2 ih.2⟩

public theorem LinearP.sound (p : a.has u f) (h : c.holds u f) (k : c.rejects a=true) : False := by
  unfold LinearP.rejects at k
  have cmp := Ray.lt k u
  rw [Ray.val_add,Ray.val_add] at cmp
  unfold holds at h
  have := (p.sum c.sub).1
  have := (p.sum c.add).2
  omega

public theorem rejectsP_sound (p : a.has u f) (h : SomeP u f s) (k : rejectsP a s=true) : False := by
  induction s with
  | nil => exact h
  | cons c t ih =>
    simp only [rejectsP,Bool.and_eq_true] at k
    rcases h with q|q
    · exact LinearP.sound p q k.1
    exact ih q k.2

public def Ray.upOK (x : Ray) : Bool := x.small && (x+1).small
public def Ray.downOK (x : Ray) : Bool := x.small && (x-1).small && (1:Ray).within x

public theorem SomeP.lower (p : a.has u f) (h : SomeP u f s) (t : x.downOK=true)
    (ok : rejectsP (a.upper i (x-1)) s=true) : (a.lower i x).has u f := by
  simp only [Ray.downOK,Bool.and_eq_true] at t
  apply p.lower _ t.1.1
  by_contra ng
  have v : f i ≤ (x-1).val u := by
    rw [Ray.val_sub t.2,Ray.val1]
    omega
  exact rejectsP_sound (p.upper v t.1.2) h ok

public theorem SomeP.upper (p : a.has u f) (h : SomeP u f s) (t : x.upOK=true)
    (ok : rejectsP (a.lower i (x+1)) s=true) : (a.upper i x).has u f := by
  rw [Ray.upOK,Bool.and_eq_true] at t
  apply p.upper _ t.1
  by_contra ng
  have v : (x+1).val u ≤ f i := by
    rw [Ray.val_add,Ray.val1]
    omega
  exact rejectsP_sound (p.lower v t.2) h ok

public theorem SomeP.either (p : a.has u f) (i : ℕ) (t : x.upOK=true) :
    (a.upper i x).has u f ∨ (a.lower i (x+1)).has u f := by
  rw [Ray.upOK,Bool.and_eq_true] at t
  rcases le_or_gt (f i) (x.val u) with h|h
  · exact Or.inl (p.upper h t.1)
  exact Or.inr (p.lower (show (x+1).val u ≤ f i by rw [Ray.val_add,Ray.val1];omega) t.2)

#print axioms RangeP.has.sum
#print axioms LinearP.sound
#print axioms rejectsP_sound
#print axioms SomeP.lower
#print axioms SomeP.upper
#print axioms SomeP.either

end Nano.Pivots
