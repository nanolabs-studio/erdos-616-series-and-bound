module

public import PivotParamInequality
import all PivotParamInequality

/-! Cancellation of a common term on the two sides of an inequality. -/
namespace Nano.Pivots
variable {i j k v n : ℕ} {f : ℕ → ℕ}

public theorem removeP {s : List ℕ} (h : i ∈ s) (f : ℕ → ℕ) :
    valuedP f s=f i+valuedP f (s.erase i) := by
  induction s with
  | nil => contradiction
  | cons x q ih =>
    by_cases e : x=i
    · subst x
      simp [valuedP]
    rw [List.erase_cons_tail (by simpa using e : ¬ (x == i) = true),valuedP,valuedP]
    rw [ih (by simpa [Ne.symm e] using h)]
    omega

public def cancelP : List ℕ → List ℕ → List ℕ × List ℕ
  | [], t => ([],t)
  | i::s, t =>
    if t.contains i then cancelP s (t.erase i) else
    let r := cancelP s t
    (i::r.1,r.2)

public theorem cancelP_sum (s t : List ℕ) (f : ℕ → ℕ) :
    valuedP f s+valuedP f (cancelP s t).2 =
    valuedP f t+valuedP f (cancelP s t).1 := by
  induction s generalizing t with
  | nil => simp [cancelP,valuedP]
  | cons x s ih =>
    rw [cancelP,valuedP]
    split
    · rename_i h
      rw [removeP (List.contains_iff_mem.mp h) f]
      have := ih (t.erase x)
      omega
    simp only [valuedP]
    have := ih t
    omega

public def LinearP.reduce (l : LinearP) : LinearP :=
  let v := cancelP l.sub l.add
  ⟨l.left,v.1,l.right,v.2⟩

public theorem LinearP.reduce_iff (l : LinearP) (f : ℕ → ℕ) :
    l.reduce.holds n f ↔ l.holds n f := by
  simp only [holds,reduce]
  have := cancelP_sum l.sub l.add f
  omega

public def harmlessP : LinearP := ⟨0,[],0,[]⟩

public theorem harmlessP_holds (n : ℕ) (f : ℕ → ℕ) : harmlessP.holds n f :=
  Nat.le_refl _

#print axioms removeP
#print axioms cancelP_sum
#print axioms LinearP.reduce_iff
#print axioms harmlessP_holds

end Nano.Pivots
