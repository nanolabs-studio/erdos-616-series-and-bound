module

public import PivotParamAffine
import all PivotParamAffine

/-! Small integer slots, isolated even for invalid input. -/
namespace Nano.Pivots
variable {i j k v n : ℕ} {f : ℕ → ℕ}

public def slotP (n i : ℕ) : ℕ := (n >>> (8*i)) % 256

public def changeP (n i v : ℕ) : ℕ :=
  n ^^^ ((slotP n i ^^^ (v % 256)) <<< (8*i))

public theorem slotP_bit (n i k : ℕ) :
    (slotP n i).testBit k = (decide (k<8) && n.testBit (8*i+k)) := by
  unfold slotP
  rw [show (256 : ℕ)=2^8 from rfl, Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

public theorem slotP_equal (n i v : ℕ) (h : v<256) : slotP (changeP n i v) i=v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [slotP_bit,changeP,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_xor,
      Nat.add_sub_cancel_left,slotP_bit,Nat.mod_eq_of_lt h]
  by_cases t : k<8
  · have u : 8*i+k ≥ 8*i := by omega
    simp [t,u]
  have z : v<2^k := lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8≤k))
  simp [t,Nat.testBit_lt_two_pow z]

public theorem slotP_other (n i j v : ℕ) (h : i≠j) :
    slotP (changeP n i v) j=slotP n j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [slotP_bit,slotP_bit,changeP,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_xor,
      slotP_bit]
  by_cases t : k<8
  · by_cases u : 8*j+k ≥ 8*i
    · have a : ¬ 8*j+k-8*i < 8 := by omega
      have b : v%256 < 2^(8*j+k-8*i) :=
        lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<256))
          (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8≤8*j+k-8*i))
      simp [a,Nat.testBit_lt_two_pow b]
    simp [u]
  simp [t]

public structure Pack where
  start : ℕ
  rate : ℕ

public def Pack.get (a : Pack) (i : ℕ) : Ray :=
  ⟨slotP a.start i, slotP a.rate i⟩

public def Pack.place (a : Pack) (i : ℕ) (p : Ray) : Pack :=
  ⟨changeP a.start i p.start, changeP a.rate i p.rate⟩

public def Ray.small (x : Ray) : Bool := Nat.blt x.start 256 && Nat.blt x.rate 256

public theorem Pack.read_place (a : Pack) (i : ℕ) (p : Ray) (t : p.small=true) :
    (a.place i p).get i = p := by
  simp only [Ray.small,Bool.and_eq_true,Nat.blt_eq] at t
  unfold place get
  rw [slotP_equal _ _ _ t.1,slotP_equal _ _ _ t.2]

public theorem Pack.read_other (a : Pack) (i j : ℕ) (p : Ray) (t : i≠j) :
    (a.place i p).get j = a.get j := by
  unfold place get
  rw [slotP_other _ _ _ _ t,slotP_other _ _ _ _ t]

public structure RangeP where
  lo : Pack
  hi : Pack

public def RangeP.has (a : RangeP) (u : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, (a.lo.get i).val u ≤ f i ∧ f i ≤ (a.hi.get i).val u

public def RangeP.lower (a : RangeP) (i : ℕ) (x : Ray) :=
  RangeP.mk (a.lo.place i x) a.hi

public def RangeP.upper (a : RangeP) (i : ℕ) (x : Ray) :=
  RangeP.mk a.lo (a.hi.place i x)

variable {a : RangeP} {u : ℕ} {x : Ray}

public theorem RangeP.has.lower (p : a.has u f) (h : x.val u ≤ f i) (t : x.small=true) :
    (a.lower i x).has u f := by
  intro j
  simp only [RangeP.lower]
  by_cases eq : i=j
  · subst j
    rw [Pack.read_place _ _ _ t]
    exact ⟨h,(p i).2⟩
  rw [Pack.read_other _ _ _ _ eq]
  exact p j

public theorem RangeP.has.upper (p : a.has u f) (h : f i ≤ x.val u) (t : x.small=true) :
    (a.upper i x).has u f := by
  intro j
  simp only [RangeP.upper]
  by_cases eq : i=j
  · subst j
    rw [Pack.read_place _ _ _ t]
    exact ⟨(p i).1,h⟩
  rw [Pack.read_other _ _ _ _ eq]
  exact p j

#print axioms slotP_bit
#print axioms slotP_equal
#print axioms slotP_other
#print axioms Pack.read_place
#print axioms Pack.read_other
#print axioms RangeP.has.lower
#print axioms RangeP.has.upper

end Nano.Pivots
