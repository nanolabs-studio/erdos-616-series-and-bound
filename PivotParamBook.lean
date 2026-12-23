module

public import PivotParamFree
import all PivotParamFree
public import PivotParamTests
import all PivotParamTests

namespace Nano.Pivots
open Finset
variable {P : Spec} {ι : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k i : ℕ} {w room ban : List Ray} {y labels : List ℕ}
    {L : List (Finset α)}


public structure BookP where
  keys : ℕ
  size : ℕ
  modulus : ℕ
  address : ℕ

public def BookP.key (c : BookP) (i : ℕ) : ℕ := (c.keys >>> (64*i)) % 18446744073709551616

public def BookP.pick (c : BookP) (m : ℕ) : ℕ := slotP c.address (m % c.modulus)

public def BookP.value (c : BookP) (y : List ℕ) (i : ℕ) : ℕ :=
  weight y (c.key i)

public def firstP (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && firstP p n

public theorem firstP_get {p : ℕ → Bool} (h : firstP p n=true) (e : i<n) : p i=true := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [firstP,Bool.and_eq_true] at h
    rcases eq_or_ne i k with rfl|u
    · exact h.1
    exact ih h.2 (by omega)

public theorem shift_beyond (d : ℕ) (h : n≤i) (p : m >>> (d*n)=0) : m >>> (d*i)=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.mul_add,Nat.shiftRight_add,p,Nat.zero_shiftRight]

variable {c : BookP} {a : RangeP}

public def BookP.within (c : BookP) (P : Spec) (a : RangeP) (room : List Ray)
    (labels : List ℕ) (i : ℕ) : Bool :=
  let v := c.key i
  let lo := a.lo.get i
  let hi := a.hi.get i
  let cap := (weigh room v).within hi
  (lo.within 0 && cap) ||
    (lo.within (P.t+1) && (cap || P.cap.within hi) &&
       labels.any (fun m => Nat.beq (m &&& openCells room) v))

public def BookP.initial (c : BookP) (P : Spec) (a : RangeP) (room : List Ray)
    (labels : List ℕ) : Bool :=
  Nat.beq (c.keys >>> (64*c.size)) 0 && Nat.beq (a.lo.start >>> (8*c.size)) 0 &&
    Nat.beq (a.lo.rate >>> (8*c.size)) 0 && firstP (c.within P a room labels) c.size

public theorem BookP.init_has (p : fits (values ι room) y=true)
    (pair : ∀ m ∈ labels, (P.t.val ι+1) ≤ weight y m ∧ weight y m ≤ P.cap.val ι)
    (ok : c.initial P a room labels=true) : a.has ι (c.value y) := by
  intro i
  simp only [initial,Bool.and_eq_true,Nat.beq_eq] at ok
  by_cases lt : i<c.size
  · have hh := firstP_get ok.2 lt
    have q := mark_compare p (c.key i)
    unfold value
    simp only [within,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,
      List.any_eq_true] at hh
    rcases hh with ⟨hl,hu⟩|⟨⟨hl,hu⟩,m,hm,eq⟩
    · have low := Ray.le hl ι
      have top := Ray.le hu ι
      rw [Ray.val0] at low
      rw [weigh_val] at top
      exact ⟨low.trans (Nat.zero_le _),q.trans top⟩
    have e : weight y (c.key i)=weight y m := by rw [← eq,weight_open p]
    have b := pair m hm
    have low := Ray.le hl ι
    rw [Ray.val_add,Ray.val1] at low
    refine ⟨by omega,?_⟩
    rcases hu with hs|hp
    · have top := Ray.le hs ι
      rw [weigh_val] at top
      exact q.trans top
    rw [e]
    exact b.2.trans (Ray.le hp ι)
  have r := Nat.le_of_not_gt lt
  have v : c.key i=0 := by rw [key,shift_beyond 64 r ok.1.1.1]
  have t : a.lo.get i=0 := by
    rw [Pack.get,slotP,slotP,shift_beyond 8 r ok.1.1.2,shift_beyond 8 r ok.1.2]
    rfl
  rw [value,t,v,weight_empty,Ray.val0]
  exact ⟨le_rfl,Nat.zero_le _⟩

public theorem BookP.start (p : fits (values ι room) y=true)
    (r : RealP P ι F w labels y L R)
    (ok : c.initial P a room labels=true) : a.has ι (c.value y) := by
  apply init_has p _ ok
  intro m hm
  refine ⟨(r.t.new_size r.h r.s r.out.critical hm).1,?_⟩
  rw [← r.t.meet,← mark_trace r.t.sep]
  exact r.out.limit (r.t.old m hm) r.t.fresh (r.t.different m hm)

#print axioms firstP_get
#print axioms shift_beyond
#print axioms BookP.init_has
#print axioms BookP.start

end Nano.Pivots
