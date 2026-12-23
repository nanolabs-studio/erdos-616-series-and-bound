module

public import PivotParamBook
import all PivotParamBook

namespace Nano.Pivots
open Finset
variable {P : Spec} {ι : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k i : ℕ} {w room ban : List Ray} {y labels : List ℕ}
    {L : List (Finset α)}

public def BookP.exactCells (c : BookP) (a : RangeP) : ℕ → List Ray → List Ray → Bool
  | _, [], [] => true
  | i, _::s, x::t =>
      Nat.beq (c.key i) (1 <<< i) && decide (a.lo.get i = x) &&
      decide (a.hi.get i = x) && c.exactCells a (i+1) s t
  | _, _, _ => false

variable {c : BookP} {a : RangeP} {f : ℕ → ℕ} {t : List Ray} {ys : List (List Ray)}

public theorem BookP.exact_eq (p : fits (values ι room) y=true)
    (bounds : a.has ι f) (assign : ∀ j, c.key (i+j)=2^(i+j) → f (i+j)=weight y (2^j))
    (ok : c.exactCells a i room t=true) : y=values ι t := by
  induction room generalizing t y i with
  | nil =>
    cases t <;> cases y <;> first | rfl | contradiction
  | cons u s ih =>
    cases t with
    | nil => contradiction
    | cons x q =>
      cases y with
      | nil => contradiction
      | cons v r =>
        change fits (u.val ι :: values ι s) (v::r)=true at p
        simp only [fits,Bool.and_eq_true] at p
        simp only [exactCells,Bool.and_eq_true,Nat.beq_eq,Nat.one_shiftLeft,decide_eq_true_eq] at ok
        have h : f i=v := by simpa [weight_head] using assign 0 ok.1.1.1
        have z := bounds i
        rw [ok.1.1.2,ok.1.2,h] at z
        have eq : v=x.val ι := le_antisymm z.2 z.1
        have sub : ∀ j, c.key (i+1+j)=2^(i+1+j) → f (i+1+j)=weight r (2^j) := by
          intro j he
          rw [show i+1+j=i+(j+1) by omega] at he ⊢
          rw [assign _ he,weight_tail]
        exact congrArg₂ List.cons eq (ih p.2 sub ok.2)

public def BookP.finish (c : BookP) (room : List Ray) (ys : List (List Ray))
    (a : RangeP) (t : List Ray) : Bool :=
  c.exactCells a 0 room t && ys.contains t

public theorem BookP.finish_mem (p : fits (values ι room) y=true)
    (bounds : a.has ι (c.value y)) (ok : c.finish room ys a t=true) :
    ∃ r ∈ ys, y=values ι r := by
  rw [finish,Bool.and_eq_true,List.contains_iff_mem] at ok
  have asn : ∀ j, c.key (0+j)=2^(0+j) → c.value y (0+j)=weight y (2^j) := by
    intro j h
    rw [value,h,zero_add]
  exact ⟨t,ok.2,exact_eq p bounds asn ok.1⟩

public theorem DerivP.covers {Z : Type} {inspect : Z → List LinearP}
    (p : fits (values ι room) y=true) (r : RealP P ι F w labels y L R)
    (init : c.initial P a room labels=true)
    (valid : ∀ q, SomeP ι (c.value y) (inspect q))
    (d : DerivP Z) (ok : d.check inspect (c.finish room ys) a=true) :
    ∃ t ∈ ys, y=values ι t :=
  d.sound valid (fun _ bounds _ h => BookP.finish_mem p bounds h) (BookP.start p r init) ok

#print axioms BookP.exact_eq
#print axioms BookP.finish_mem
#print axioms DerivP.covers

end Nano.Pivots
