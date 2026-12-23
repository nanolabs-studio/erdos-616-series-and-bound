module

public import PivotParamConvert
import all PivotParamConvert

/-! Justifying the auxiliary equalities and the bound on the number of old points. -/
namespace Nano.Pivots
open Finset
variable {P : Spec} {ι : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k i : ℕ} {w room ban : List Ray} {y labels : List ℕ}
    {L : List (Finset α)}
public def BookP.merge (c : BookP) : List ℕ → ℕ
  | [] => 0
  | i::s => c.key i ||| c.merge s

public def BookP.parts (c : BookP) : List ℕ → Bool
  | [] => true
  | i::s => Nat.beq (c.key i &&& c.merge s) 0 && c.parts s

variable {c : BookP} {s : List ℕ}

public theorem BookP.sum (ok : c.parts s=true) (y : List ℕ) :
    valuedP (c.value y) s = weight y (c.merge s) := by
  induction s with
  | nil => exact (weight_empty y).symm
  | cons i s ih =>
    rw [parts,Bool.and_eq_true,Nat.beq_eq] at ok
    rw [valuedP,merge,weight_sides y ok.1,ih ok.2]
    rfl

public def BookP.link (c : BookP) (i : ℕ) (s : List ℕ) (left : Bool) : LinearP :=
  if c.parts s && Nat.beq (c.merge s) (c.key i) then
    if left then ⟨0,[i],0,s⟩ else ⟨0,s,0,[i]⟩
  else harmlessP

public theorem BookP.link_holds (i : ℕ) (s : List ℕ) (left : Bool) (c : BookP)
    (y : List ℕ) : (c.link i s left).holds ι (c.value y) := by
  rw [link]
  split
  · rename_i ok
    rw [Bool.and_eq_true,Nat.beq_eq] at ok
    cases left <;> simp only [Bool.false_eq_true,ite_true,ite_false,LinearP.holds,
      valuedP, Nat.add_zero, BookP.sum ok.1 y,ok.2,value,le_refl]
  exact harmlessP_holds _ _

public def BookP.total (c : BookP) (P : Spec) (s : List ℕ) : LinearP :=
  if c.parts s then ⟨0,s,P.rank,[]⟩ else harmlessP

public theorem BookP.total_holds (p : y.sum ≤ (5*P.t.val ι+1)) (s : List ℕ) (c : BookP) :
    (c.total P s).holds ι (c.value y) := by
  rw [total]
  split
  · rename_i ok
    simp only [LinearP.holds,valuedP,Ray.val0,Spec.rank_val,Nat.add_zero,Nat.zero_add,BookP.sum ok y]
    exact (weight_nonneg_sum y _).trans p
  exact harmlessP_holds _ _

public inductive SourceP where
  | rule (q : ProbeP)
  | link (i : ℕ) (s : List ℕ) (left : Bool)
  | total (s : List ℕ)

public def BookP.inspect (c : BookP) (P : Spec) (w : List Ray) (labels : List ℕ) (room : List Ray) : SourceP → List LinearP
  | .rule q =>
    if q.ready P w labels then (q.clause P).map (c.convert P w room) else [harmlessP]
  | .link i s left => [c.link i s left]
  | .total s => [c.total P s]

public theorem BookP.valid_source (real : RealP P ι F w labels y L R)
    (p : fits (values ι room) y=true) (t : y.sum ≤ (5*P.t.val ι+1)) (c : BookP) (q : SourceP) :
    SomeP ι (c.value y) (c.inspect P w labels room q) := by
  cases q with
  | rule v =>
    rw [inspect]
    split
    · rename_i ok
      exact translate p (real.probe _ ok)
    exact Or.inl (harmlessP_holds _ _)
  | link i s left => exact Or.inl (c.link_holds i s left y)
  | total s => exact Or.inl (c.total_holds t s)

#print axioms BookP.sum
#print axioms BookP.link_holds
#print axioms BookP.total_holds
#print axioms BookP.valid_source

end Nano.Pivots
