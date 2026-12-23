module

public import PivotParamInequality
import all PivotParamInequality
/-! A branch certificate independent of the source of each valid disjunction. -/
namespace Nano.Pivots
variable {i j k v n : ℕ} {f : ℕ → ℕ}

public inductive DerivP (Z : Type) where
  | clash (source : Z)
  | showLower (i : ℕ) (v : Ray) (source : Z) (rest : DerivP Z)
  | showUpper (i : ℕ) (v : Ray) (source : Z) (rest : DerivP Z)
  | split (i : ℕ) (v : Ray) (small big : DerivP Z)
  | matchRow (y : List Ray)

variable {Z : Type} {inspect : Z → List LinearP} {finish : RangeP → List Ray → Bool}
    {a : RangeP} {result : Prop}

public def DerivP.check (inspect : Z → List LinearP) (finish : RangeP → List Ray → Bool) :
    DerivP Z → RangeP → Bool
  | .clash q, b => rejectsP b (inspect q)
  | .showLower j x q d, b =>
      x.downOK && rejectsP (b.upper j (x-1)) (inspect q) &&
        d.check inspect finish (b.lower j x)
  | .showUpper j x q d, b =>
      x.upOK && rejectsP (b.lower j (x+1)) (inspect q) &&
        d.check inspect finish (b.upper j x)
  | .split j x l r, b =>
      x.upOK && l.check inspect finish (b.upper j x) && r.check inspect finish (b.lower j (x+1))
  | .matchRow y, b => finish b y

public theorem DerivP.sound (valid : ∀ q, SomeP n f (inspect q))
    (endValid : ∀ b : RangeP, b.has n f → ∀ y, finish b y=true → result)
    (d : DerivP Z) (p : a.has n f) (ok : d.check inspect finish a=true) : result := by
  induction d generalizing a with
  | clash q => exact (rejectsP_sound p (valid q) ok).elim
  | showLower j x q d ih =>
    simp only [check,Bool.and_eq_true] at ok
    exact ih ((valid q).lower p ok.1.1 ok.1.2) ok.2
  | showUpper j x q d ih =>
    simp only [check,Bool.and_eq_true] at ok
    exact ih ((valid q).upper p ok.1.1 ok.1.2) ok.2
  | split j x l r il ir =>
    simp only [check,Bool.and_eq_true] at ok
    rcases SomeP.either p j ok.1.1 with h|h
    · exact il h ok.1.2
    exact ir h ok.2
  | matchRow y => exact endValid a p y ok

#print axioms DerivP.sound

end Nano.Pivots
