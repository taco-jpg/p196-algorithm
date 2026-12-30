import Std

/-!
Exact arithmetic custody for a finite reverse-add history.
The initial integer is 9000000019088329; no membership in the orbit of 196
is asserted. The certificate records canonical decimal digits, all twelve
successive additions, all complete sum-column words, widths, and growth
bits. Its only purpose is to preserve a concrete history satisfying the
displayed E=8 maps. It has zero actual196 exclusion or theorem credit.
Kernel verification of this new source has not started.
-/
namespace SourceNineE8NumericHistoryWitness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def digitsValue : List Nat → Nat
  | [] => 0
  | a :: s => a + 10 * digitsValue s

private def sumColumns (d : List Nat) : List Nat :=
  List.zipWith (fun a b => a+b) d d.reverse

private def outputDigits : Nat → List Nat → List Nat
  | c, [] => if c = 0 then [] else [c]
  | c, a :: s => (a+c)%10 :: outputDigits ((a+c)/10) s

private def canonicalDigits (d : List Nat) : Bool :=
  (!d.isEmpty) && d.all (fun a => decide (a < 10)) &&
    decide (0 < d.reverse.headD 0)

private def checkedSteps : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | d :: e :: rest =>
      (digitsValue e == digitsValue d + digitsValue d.reverse) &&
      (outputDigits 0 (sumColumns d) == e) &&
      checkedSteps (e :: rest)

private def growthBits : List (List Nat) → List Nat
  | [] => []
  | [_] => []
  | d :: e :: rest => (e.length-d.length) :: growthBits (e :: rest)

/-- Rows are ordered B,A,P,K,J,I,Q,W,V,U,T,R,S. -/
def historyDigits : List (List Nat) :=
  [[9,2,3,8,8,0,9,1,0,0,0,0,0,0,0,9],
   [8,3,3,8,8,0,9,1,1,9,0,8,8,3,2,8,1],
   [9,1,6,1,7,9,9,0,3,0,0,9,6,2,6,1,0,1],
   [0,2,7,7,9,5,9,1,3,3,0,8,6,0,8,7,1,0,1],
   [1,2,8,4,8,6,5,0,4,6,3,9,5,6,7,5,9,2,1],
   [2,4,7,0,6,3,1,0,8,2,8,9,0,3,6,0,8,5,2],
   [4,9,5,1,2,7,1,9,6,5,6,0,2,6,2,1,5,0,5],
   [9,9,0,3,4,3,4,9,2,1,3,0,4,3,5,2,0,0,0,1],
   [0,0,1,3,6,8,7,3,3,4,4,2,3,8,8,6,3,0,9,0,1],
   [1,0,0,4,9,4,6,2,7,6,8,6,6,1,6,5,0,4,0,1,1],
   [2,1,0,8,9,9,2,4,3,3,7,3,4,4,2,0,0,9,0,1,2],
   [4,2,0,7,0,0,5,8,7,6,4,7,7,8,4,9,9,7,1,2,4],
   [8,4,1,4,0,0,0,7,5,4,9,3,5,7,0,0,0,5,2,4,8]]

/-- This finite certificate concerns the literal integers below only. -/
theorem exact_numeric_history :
    historyDigits.all canonicalDigits = true ∧
    checkedSteps historyDigits = true ∧
    historyDigits.map digitsValue = [9000000019088329,18238809119088338,101626900309971619,1017806803319597720,1295765936405684821,2580630982801360742,5051262065691721594,10002534031294343099,109036883244337863100,110405616686726494001,210900244373342998012,421799487746785007024,842500075394570004148] ∧
    historyDigits.map List.length = [16,17,18,19,19,19,19,20,21,21,21,21,21] ∧
    growthBits historyDigits = [1,1,1,0,0,0,1,1,0,0,0,0] ∧
    historyDigits.map sumColumns =
      [[18,2,3,8,8,0,9,1,1,9,0,8,8,3,2,18],
       [9,11,5,11,16,8,9,10,2,10,9,8,16,11,5,11,9],
       [10,1,7,7,9,15,18,0,3,3,0,18,15,9,7,7,1,10],
       [1,2,8,14,17,5,15,9,3,6,3,9,15,5,17,14,8,2,1],
       [2,4,17,9,15,12,10,9,7,12,7,9,10,12,15,9,17,4,2],
       [4,9,15,0,12,6,1,9,16,4,16,9,1,6,12,0,15,9,4],
       [9,9,10,2,4,13,3,9,12,10,12,9,3,13,4,2,10,9,9],
       [10,9,0,3,6,8,7,13,2,4,4,2,13,7,8,6,3,0,9,10],
       [1,0,10,3,9,14,15,11,6,6,8,6,6,11,15,14,9,3,10,0,1],
       [2,1,0,8,9,9,12,3,13,12,16,12,13,3,12,9,9,8,0,1,2],
       [4,2,0,17,9,9,4,8,7,6,14,6,7,8,4,9,9,17,0,2,4],
       [8,4,1,14,9,9,9,16,14,13,8,13,14,16,9,9,9,14,1,4,8],
       [16,8,3,9,0,0,0,14,10,7,18,7,10,14,0,0,0,9,3,8,16]] := by
  decide +kernel

#print axioms exact_numeric_history

end SourceNineE8NumericHistoryWitness
