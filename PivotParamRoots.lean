module

public import PivotParamPartition
import all PivotParamPartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! The exact capacities at any of the initial roots at variable rank. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k : ℕ} {w y b labels : List ℕ}
    {L : List (Finset α)}

public theorem cuts2 (sep : separate L) (sz : loads L=[(4*τ),(4*τ),(τ+1)])
    (m0 : mark L 6=A) (m1 : mark L 5=B)
    (h1 : (A ∩ C).card=(τ+1))
    (h2 : (B ∩ C).card=(τ+1))
    (h3 : (A ∩ B ∩ C).card=1) :
    cuts L C=[τ,τ,1] := by
  have t1 : (mark L 6 ∩ C).card=weight (cuts L C) 6 := by
    exact mark_trace sep C _
  have t2 : (mark L 5 ∩ C).card=weight (cuts L C) 5 := by
    exact mark_trace sep C _
  have t3 : (mark L 6 ∩ mark L 5 ∩ C).card=weight (cuts L C) 4 := by
    rw [mark_and sep]
    exact mark_trace sep C _
  have len : (cuts L C).length=3 := by
    have hp := congrArg List.length sz
    simp [loads] at hp
    simp [cuts,hp]
  rw [m0,h1] at t1
  rw [m1,h2] at t2
  rw [m0,m1,h3] at t3
  generalize cuts L C = q at len t1 t2 t3 ⊢
  obtain ⟨n1,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro bad;rw [bad] at len;simp at len)
  obtain ⟨n2,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro bad;rw [bad] at len;simp at len)
  obtain ⟨n3,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro bad;rw [bad] at len;simp at len)
  have hq : q=[] := by simpa using len
  subst q
  simp [weight,Nat.testBit_zero,Nat.shiftRight_eq_div_pow] at t1 t2 t3
  simp only [List.cons.injEq,and_true]
  omega

public theorem cuts3 (sep : separate L) (sz : loads L=[(3*τ),(3*τ),τ,(3*τ),τ,τ,1])
    {a b r : ℕ} (e : r=a+b) (m0 : mark L 120=A) (m1 : mark L 102=B) (m2 : mark L 85=C)
    (h1 : (A ∩ D).card=(τ+1))
    (h2 : (B ∩ D).card=(τ+1))
    (h3 : (A ∩ B ∩ D).card=1)
    (h4 : (C ∩ D).card=r)
    (h5 : (A ∩ C ∩ D).card=a)
    (h6 : (B ∩ C ∩ D).card=b)
    (h7 : (A ∩ B ∩ C ∩ D).card=0) :
    cuts L D=[0,τ-b,b,τ-a,a,1,0] := by
  have t1 : (mark L 120 ∩ D).card=weight (cuts L D) 120 := by
    exact mark_trace sep D _
  have t2 : (mark L 102 ∩ D).card=weight (cuts L D) 102 := by
    exact mark_trace sep D _
  have t3 : (mark L 120 ∩ mark L 102 ∩ D).card=weight (cuts L D) 96 := by
    rw [mark_and sep]
    exact mark_trace sep D _
  have t4 : (mark L 85 ∩ D).card=weight (cuts L D) 85 := by
    exact mark_trace sep D _
  have t5 : (mark L 120 ∩ mark L 85 ∩ D).card=weight (cuts L D) 80 := by
    rw [mark_and sep]
    exact mark_trace sep D _
  have t6 : (mark L 102 ∩ mark L 85 ∩ D).card=weight (cuts L D) 68 := by
    rw [mark_and sep]
    exact mark_trace sep D _
  have t7 : (mark L 120 ∩ mark L 102 ∩ mark L 85 ∩ D).card=weight (cuts L D) 64 := by
    rw [mark_and sep,mark_and sep]
    exact mark_trace sep D _
  have len : (cuts L D).length=7 := by
    have hp := congrArg List.length sz
    simp [loads] at hp
    simp [cuts,hp]
  rw [m0,h1] at t1
  rw [m1,h2] at t2
  rw [m0,m1,h3] at t3
  rw [m2,h4] at t4
  rw [m0,m2,h5] at t5
  rw [m1,m2,h6] at t6
  rw [m0,m1,m2,h7] at t7
  generalize cuts L D = q at len t1 t2 t3 t4 t5 t6 t7 ⊢
  obtain ⟨n1,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro bad;rw [bad] at len;simp at len)
  obtain ⟨n2,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro bad;rw [bad] at len;simp at len)
  obtain ⟨n3,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro bad;rw [bad] at len;simp at len)
  obtain ⟨n4,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro bad;rw [bad] at len;simp at len)
  obtain ⟨n5,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro bad;rw [bad] at len;simp at len)
  obtain ⟨n6,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro bad;rw [bad] at len;simp at len)
  obtain ⟨n7,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro bad;rw [bad] at len;simp at len)
  have hq : q=[] := by simpa using len
  subst q
  simp [weight,Nat.testBit_zero,Nat.shiftRight_eq_div_pow] at t1 t2 t3 t4 t5 t6 t7
  simp only [List.cons.injEq,and_true]
  omega

public def rootCuts (τ r : ℕ) : List ℕ :=
  [0,τ-(r-r/2),r-r/2,τ-r/2,r/2,1,0]

public def rootLoads (τ r : ℕ) : List ℕ := nextLoads τ [(3*τ),(3*τ),τ,(3*τ),τ,τ,1] (rootCuts τ r)

public def rootLabels (τ r : ℕ) : List ℕ := nextLabels τ [(3*τ),(3*τ),τ,(3*τ),τ,τ,1] [85,102,120] (rootCuts τ r)

public theorem root_table (h : Geometry τ F) (z : RootCase τ F n) :
    NodeP F (rootLoads τ n) (rootLabels τ n) := by
  obtain ⟨A,B,C,D,i,j,base,c,d,ne,cd,ac,bc⟩ := z
  obtain ⟨ha,hb,hc,hd,ab,ca,da,cb,db,abc,abd,no⟩ := root_intersections h base c d ne
  let L₁ := [A]
  have s₁ : separate L₁ := ⟨by simp [totalSet],trivial⟩
  have w₁ : loads L₁=[(5*τ+1)] := by simp [L₁,loads,ha]
  have t₁ : cuts L₁ B=[(τ+1)] := by simp [L₁,cuts,ab]
  let L₂ := newPieces L₁ B
  obtain ⟨s₂,w₂,b₂,g₂⟩ := newPieces_law s₁ w₁ t₁ hb
  have o₂ := g₂ 1
  have ht := h.large
  have u₂ : 5*τ+1-(τ+1) = 4*τ := by omega
  have u₃ : 5*τ+1-(τ+(τ+1)) = 3*τ := by omega
  have r₀ : τ≠0 := by omega
  have a₀ : 4*τ≠0 := by omega
  have b₀ : 3*τ≠0 := by omega
  have r₂ : 4*τ-τ=3*τ := by omega
  simp [nextLoads,oldMask,freshMask,partLoads,partMask,consCount,consMask,
    u₂,r₀,a₀,Nat.testBit_zero] at o₂ b₂ w₂
  have a₂ : mark L₂ 6=A := by
    rw [o₂]
    simp [L₁,mark]
  have t₂ := cuts2 s₂ w₂ a₂ b₂ ca cb abc
  let L₃ := newPieces L₂ C
  obtain ⟨s₃,w₃,c₃,g₃⟩ := newPieces_law s₂ w₂ t₂ hc
  have o₃ := g₃ 6
  have p₃ := g₃ 5
  simp [nextLoads,oldMask,freshMask,partLoads,partMask,consCount,consMask,
    u₃,r₀,b₀,r₂,Nat.testBit_zero,Nat.shiftRight_eq_div_pow] at o₃ p₃ w₃ c₃
  have a₃ : mark L₃ 120=A := o₃.trans a₂
  have b₃ : mark L₃ 102=B := p₃.trans b₂
  rw [← inter_assoc] at ac bc
  rw [← inter_assoc (A ∩ B)] at no
  have t₃ : cuts L₃ D=rootCuts τ n :=
    cuts3 s₃ w₃ (by omega) a₃ b₃ c₃ da db abd cd ac bc no
  have v : ExtensionP F [(3*τ),(3*τ),τ,(3*τ),τ,τ,1] [85,102,120] (rootCuts τ n) L₃ D := by
    change mark L₃ 85=C at c₃
    refine ⟨s₃,w₃,t₃,?_,d.edge,?_⟩
    · intro a ha'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'
      rcases ha' with rfl|rfl|rfl
      · rw [c₃];exact c.edge
      · rw [b₃];exact base.right
      rw [a₃];exact base.left
    intro a ha'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'
    rcases ha' with rfl|rfl|rfl
    · rw [c₃]
      exact fun he => ne (d.unique c.point.1 (he ▸ c.point.2))
    · rw [b₃]
      exact (d.flip.next h base.flip).ne h
    rw [a₃]
    exact (d.next h base).ne h
  exact v.advance h

#print axioms cuts2
#print axioms cuts3
#print axioms root_table

end Nano.Pivots
