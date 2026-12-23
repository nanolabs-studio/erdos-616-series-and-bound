module

public import PivotParamCancel
import all PivotParamCancel
public import PivotParamClauses
import all PivotParamClauses
public import PivotParamResponse
import all PivotParamResponse

/-! From intersection counts to indexed sums, with a checked inverse for every address. -/
namespace Nano.Pivots
open Finset
variable {P : Spec} {ι : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k i : ℕ} {w room ban : List Ray} {y labels : List ℕ}
    {L : List (Finset α)}
public structure TermsP where
  fixed : Ray
  ids : List ℕ
  rightKey : Bool

public def BookP.collect (c : BookP) (P : Spec) (w free : List Ray) : List ViewP → TermsP
  | [] => ⟨0,[],true⟩
  | .latest::q =>
    let t := c.collect P w free q
    ⟨P.rank+t.fixed,t.ids,t.rightKey⟩
  | (.old m)::q =>
    let t := c.collect P w free q
    ⟨weigh w m+t.fixed,t.ids,t.rightKey⟩
  | (.trace m)::q =>
    let t := c.collect P w free q
    let u := m &&& openCells free
    let i := c.pick u
    if u=0 then t else ⟨t.fixed,i::t.ids,Nat.beq (c.key i) u && t.rightKey⟩

variable {c : BookP}

public theorem BookP.counts (p : fits (values ι room) y=true) {q : List ViewP}
    (ok : (c.collect P w room q).rightKey=true) :
    (c.collect P w room q).fixed.val ι + valuedP (c.value y) (c.collect P w room q).ids =
       scores P ι w y q := by
  induction q with
  | nil => simp [collect,Ray.val0,valuedP,scores]
  | cons a q ih =>
    cases a with
    | latest =>
      simp only [collect,scores,ViewP.count] at ok ⊢
      rw [Ray.val_add,Spec.rank_val,Nat.add_assoc,ih ok]
    | old m =>
      simp only [collect,scores,ViewP.count] at ok ⊢
      rw [Ray.val_add,weigh_val,Nat.add_assoc,ih ok]
    | trace m =>
      by_cases e : m &&& openCells room=0
      · simp only [collect,e,ite_true,scores,ViewP.count] at ok ⊢
        have h := weight_open p m
        rw [e,weight_empty] at h
        rw [ih ok,← h,zero_add]
      simp only [collect,e,ite_false,Bool.and_eq_true,Nat.beq_eq,scores,
          ViewP.count,valuedP] at ok ⊢
      have h : c.value y (c.pick (m &&& openCells room))=weight y m := by
        rw [value,ok.1,weight_open p]
      rw [h, Nat.add_left_comm, ih ok.2]

public def BookP.convert (c : BookP) (P : Spec) (w room : List Ray) (u : TestP) : LinearP :=
  let v := c.collect P w room u.sub
  let z := c.collect P w room u.add
  if v.rightKey && z.rightKey then
    (LinearP.mk (u.left+v.fixed) v.ids (u.right+z.fixed) z.ids).reduce
  else harmlessP

public theorem BookP.convert_holds (p : fits (values ι room) y=true) {u : TestP} (h : u.Holds P ι w y) :
    (c.convert P w room u).holds ι (c.value y) := by
  simp only [convert]
  split
  · rename_i ok
    rw [Bool.and_eq_true] at ok
    rw [LinearP.reduce_iff]
    simp only [LinearP.holds,Ray.val_add,Nat.add_assoc,counts p ok.1,counts p ok.2]
    exact h
  exact harmlessP_holds _ _

public theorem BookP.translate (p : fits (values ι room) y=true) {z : List TestP} (h : AnyP P ι w y z) :
    SomeP ι (c.value y) (z.map (c.convert P w room)) := by
  induction z with
  | nil => exact h.elim
  | cons u t ih =>
    rcases h with one|more
    · exact Or.inl (convert_holds p one)
    exact Or.inr (ih more)

#print axioms BookP.counts
#print axioms BookP.convert_holds
#print axioms BookP.translate

end Nano.Pivots
