module

public import PivotParamBridge
import all PivotParamBridge

namespace Nano.Pivots
open Finset

public def series5 : Spec := ⟨⟨5,1⟩,⟨10,2⟩,[⟨9,2⟩]⟩
public def support5 : List Ray :=
  [⟨15,3⟩,⟨15,3⟩,⟨5,1⟩,⟨15,3⟩,⟨5,1⟩,⟨5,1⟩,⟨1,0⟩]
public def divide5 : List Ray :=
  [⟨0,0⟩,⟨1,0⟩,⟨4,1⟩,⟨1,0⟩,⟨4,1⟩,⟨1,0⟩,⟨0,0⟩]

variable {α : Type} [DecidableEq α] {F : Finset (Finset α)} {ι : ℕ}

public theorem series5_t (u : ℕ) : series5.t.val u = 5+u := by
  simp [series5,Ray.val]

public theorem series5_valid (s : Start (series5.t.val ι) F) (crit : Critical (series5.t.val ι) F) :
    series5.Valid ι F := by
  refine ⟨s,crit,?_,?_⟩
  · intro A B ha hb ne
    have := s.cap crit ha hb ne
    simp only [series5,Ray.val] at this ⊢
    omega
  intro k hk occ
  simp only [series5,List.mem_singleton] at hk
  subst k
  obtain ⟨A,B,C,D,i,j,c,a,b,ne,eq⟩ := occ
  have n := no_penultimate s (s.geometry crit) c a b ne
  simp only [series5,Ray.val] at n eq
  omega

public theorem series5_root (h : Geometry (series5.t.val ι) F)
    (occ : Occurs (series5.t.val ι) F (2*series5.t.val ι-2)) :
    NodeP F (values ι (jumpP series5 support5 divide5))
      (keysP series5 support5 [85,102,120] divide5) := by
  have n := root_table h (start_sorted h occ)
  have w : [3*series5.t.val ι,3*series5.t.val ι,series5.t.val ι,3*series5.t.val ι,
              series5.t.val ι,series5.t.val ι,1]=values ι support5 := by
    simp [series5,values,support5,Ray.val]
    omega
  have r : rootCuts (series5.t.val ι) (2*series5.t.val ι-2)=values ι divide5 := by
    simp [series5,values,divide5,Ray.val,rootCuts]
    omega
  obtain ⟨a,b⟩ := bridgeP_eq (P:=series5) (w:=support5) (r:=divide5)
    (by decide +kernel) ι [85,102,120]
  rw [rootLoads,rootLabels,r,w,a,b] at n
  exact n

#print axioms series5_t
#print axioms series5_valid
#print axioms series5_root

end Nano.Pivots
