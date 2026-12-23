module

public import PivotParamAlias
import all PivotParamAlias

namespace Nano.Pivots
open Finset
variable {P : Spec} {ι : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k i : ℕ} {w room ban : List Ray} {y labels : List ℕ}
    {L : List (Finset α)}

public structure StepP where
  avoid : List Ray
  book : BookP
  bounds : RangeP
  tree : DerivP SourceP
  rows : List (List Ray)

public def StepP.check (z : StepP) (P : Spec) (w : List Ray) (labels : List ℕ) : Bool :=
  let room := leftover w z.avoid
  under w z.avoid && (aggregate z.avoid).within P.t &&
  labels.all (fun a => (0:Ray).below (weigh z.avoid a)) &&
  z.book.initial P z.bounds room labels &&
  z.tree.check (z.book.inspect P w labels room) (z.book.finish room z.rows) z.bounds

public def ContinuesP {α : Type} [DecidableEq α] (P : Spec) (ι : ℕ) (F : Finset (Finset α))
    (w : List Ray) (labels : List ℕ) (r : List Ray) : Prop :=
  ¬ NodeP F (nextLoads (P.t.val ι) (values ι w) (values ι r))
    (nextLabels (P.t.val ι) (values ι w) labels (values ι r))

public def ChildrenP {α : Type} [DecidableEq α] (P : Spec) (ι : ℕ) (F : Finset (Finset α))
    (w : List Ray) (labels : List ℕ) : List (List Ray) → Prop
  | [] => True
  | r::ys => ContinuesP P ι F w labels r ∧ ChildrenP P ι F w labels ys

public theorem ChildrenP.has {ys : List (List Ray)} {r : List Ray}
    (pr : ChildrenP P ι F w labels ys) (hy : r ∈ ys) : ContinuesP P ι F w labels r := by
  induction ys with
  | nil => contradiction
  | cons u t ih =>
    rcases List.mem_cons.mp hy with h|h
    · subst r
      exact pr.1
    exact ih pr.2 h

public theorem StepP.reject (o : P.Valid ι F) (h : Geometry (P.t.val ι) F)
    {z : StepP} (ok : z.check P w labels=true) (children : ChildrenP P ι F w labels z.rows) :
    ¬ NodeP F (values ι w) labels := by
  intro node
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨enough,amt⟩,hits⟩,start⟩,paths⟩ := ok
  obtain ⟨room,rem⟩ := under_sound enough ι
  have sm := Ray.le amt ι
  rw [aggregate_val] at sm
  have all : ∀ a ∈ labels, 0 < weight (values ι z.avoid) a := by
    intro a ha
    simpa only [Ray.val0,weigh_val] using Ray.lt (hits a ha) ι
  obtain ⟨y,L,R,p,t,e⟩ := node.respond h _ room sm all
  rw [← rem] at p
  have real : RealP P ι F w labels y L R := ⟨e,h,o.start,o⟩
  obtain ⟨r,hr,rfl⟩ := z.tree.covers p real start (z.book.valid_source real p t) paths
  exact children.has hr (e.advance h)

#print axioms ChildrenP.has
#print axioms StepP.reject

end Nano.Pivots
