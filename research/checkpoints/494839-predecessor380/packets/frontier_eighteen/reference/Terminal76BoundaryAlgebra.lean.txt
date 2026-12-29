import P196.W20ScalarT240.ExceptionalPrefix
import P196.W20ScalarT240.HeadDomains

/-! Symbolic boundary identities. Every omitted carry remains separate.
No finite search or saved transition graph is a premise. -/
namespace W20ScalarT240.Terminal76Boundary
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def step (t : Nat) (q : List Nat) (c : Nat) : List Nat :=
  (partialRaw t q c).drop (advance t)

theorem step76 (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    step 76 [1,2,x] c = [3, x % 10 + 2 + (x+c)/10] := by
  change [2 + (1 + (2 + (x+c)/10)/10) % 10,
    x % 10 + (2 + (x+c)/10) % 10] =
      [3, x % 10 + 2 + (x+c)/10]
  have hh : (x+c)/10 ≤ 1 := by omega
  have ha : 2 + (1 + (2 + (x+c)/10)/10) % 10 = 3 := by omega
  have hb : x % 10 + (2 + (x+c)/10) % 10 =
      x % 10 + 2 + (x+c)/10 := by omega
  rw [ha, hb]

theorem step77 (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    step 77 [3,x] c =
      [7 + (x+c)/10, x % 10 + (x+c) % 10] := by
  change [4 + (3 + (x+c)/10) % 10, x % 10 + (x+c) % 10] =
    [7 + (x+c)/10, x % 10 + (x+c) % 10]
  have hh : (x+c)/10 ≤ 1 := by omega
  have ha : 4 + (3 + (x+c)/10) % 10 = 7 + (x+c)/10 := by omega
  rw [ha]

theorem step78 (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    step 78 [7,x] c = [8, x % 10 + 7 + (x+c)/10] := by
  change [8, x % 10 + (7 + (x+c)/10) % 10] =
    [8, x % 10 + 7 + (x+c)/10]
  have hh : (x+c)/10 ≤ 1 := by omega
  have ha : x % 10 + (7 + (x+c)/10) % 10 =
      x % 10 + 7 + (x+c)/10 := by omega
  rw [ha]

theorem step79 (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    step 79 [8,x] c =
      [16 + (x+c)/10, x % 10 + (x+c) % 10] := by
  change [8 + (8 + (x+c)/10) % 10, x % 10 + (x+c) % 10] =
    [16 + (x+c)/10, x % 10 + (x+c) % 10]
  have hh : (x+c)/10 ≤ 1 := by omega
  have ha : 8 + (8 + (x+c)/10) % 10 = 16 + (x+c)/10 := by omega
  rw [ha]

theorem step0 (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    step 0 [17,x] c = [(x+1) % 10 + 7 + (x+c)/10] := by
  change [(x+1) % 10 + (17 + (x+c)/10) % 10] =
    [(x+1) % 10 + 7 + (x+c)/10]
  have hh : (x+c)/10 ≤ 1 := by omega
  have ha : (x+1) % 10 + (17 + (x+c)/10) % 10 =
      (x+1) % 10 + 7 + (x+c)/10 := by omega
  rw [ha]

/-- The actual next head11 permits only second coefficient3 or12. -/
theorem step0_head_eleven (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1)
    (hh : headDigit (step 0 [17,x] c) = 11) :
    x = 3 ∨ x = 12 := by
  rw [step0 x c hx hc] at hh
  change (x+1) % 10 + 7 + (x+c)/10 = 11 at hh
  have qx : (x+1)/10=0 ∨ (x+1)/10=1 := by omega
  have qc : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases qx with qx | qx <;> rcases qc with qc | qc <;> omega

#print axioms step76
#print axioms step77
#print axioms step78
#print axioms step79
#print axioms step0
#print axioms step0_head_eleven
end W20ScalarT240.Terminal76Boundary
