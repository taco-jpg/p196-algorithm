import Std

/-! Arithmetic and indexed-cut induction for the universal growth reset.
Physical decimal tape embedding and exact hit equivalence are in README.md.
Original source repaired: explicitly require genuine raw digit sums 0..18. -/
namespace UniversalGrowthReset
set_option autoImplicit false

theorem carryDigit (q F f : Int)
    (hq : 0 ≤ q ∧ q ≤ 18)
    (hF : 0 ≤ F ∧ F ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    (hy : 0 ≤ q+F-10*f ∧ q+F-10*f ≤ 9) :
    0 ≤ q-9*f ∧ q-9*f ≤ 9 := by
  omega

/-- The two reflected original column equations imply exact signed
normalization and the next reflected-cut invariant. -/
theorem column (p h x z c d C D e f E F b q : Int)
    (hq : 0 ≤ q ∧ q ≤ 18)
    (hF : 0 ≤ F ∧ F ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    (hy : 0 ≤ q+F-10*f ∧ q+F-10*f ≤ 9)
    (hl : q = x+p+c-10*C-e+10*E)
    (hh : q = h+z+D-10*d-F+10*f)
    (hr : p-h+c-d-e+f=11*b) :
    let B := (x+h-9*d+b)/10
    x-z+C-D-E+F=11*B ∧
    x+h-9*d+b-10*B=q-9*f := by
  have hd := carryDigit q F f hq hF hf hy
  dsimp
  omega

/-- Initial identity uses the genuine leading 1 and not a guessed cap. -/
theorem start (h d : Int) (hd : h+d=1) :
    0-h+0-d-0+1=0 := by
  omega

/-- Full cut-index induction, with r the explicitly antisymmetric
integer cut expression and w the per-column carry increment. -/
theorem reset (M : Nat) (r b w : Nat → Int)
    (hr0 : r 0=0) (hb0 : b 0=0)
    (hr : ∀ i, i < M → r (i+1)=11*w i-r i)
    (hb : ∀ i, i < M → b (i+1)=w i-b i)
    (hs : ∀ i, i ≤ M → r (M-i) = -r i) :
    ∀ i, i ≤ M → r i=11*b i ∧ b i+b (M-i)=0 := by
  have inv : ∀ i, i ≤ M → r i=11*b i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hr0, hb0]
      omega
    | succ i ih =>
      intro hi
      have hlt : i < M := by omega
      have hprev := ih (by omega)
      have h1 := hr i hlt
      have h2 := hb i hlt
      omega
  intro i hi
  have h1 := inv i hi
  have h2 := inv (M-i) (by omega)
  have h3 := hs i hi
  exact ⟨h1, by omega⟩

theorem reflectedDigitDifference (q e f x y : Int)
    (_he : 0 ≤ e ∧ e ≤ 1) (_hf : 0 ≤ f ∧ f ≤ 1)
    (hx : x=q-9*e) (hy : y=q-9*f)
    (hsmall : -1 ≤ x-y ∧ x-y ≤ 1) : x=y := by
  omega

#print axioms carryDigit
#print axioms column
#print axioms start
#print axioms reset
#print axioms reflectedDigitDifference
end UniversalGrowthReset
