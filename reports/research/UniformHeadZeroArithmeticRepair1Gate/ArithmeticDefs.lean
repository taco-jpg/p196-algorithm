import Lean.Elab.Tactic.Omega

/-! A local eight-edge obstruction with all source second coefficients
free.  These are symbolic predecessor lemmas, not an exhaustive finite
graph certificate.  The separate window adapter supplies the carries
from the existing literal four-cell relation. -/
namespace N76UniformHeadZeroCut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def value : Nat → Nat
  | 0 => 14 | 1 => 10 | 2 => 2 | 3 => 4
  | 4 => 8 | 5 => 16 | 6 => 14 | 7 => 10 | _ => 0

def nextHead : Nat → Nat
  | 0 => 10 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 14 | 6 => 10 | _ => 0

def high (i : Nat) : Bool := i%2 == 0
def moving (i : Nat) : Bool := i == 0 || i == 7

structure Carries where
  lowB : Nat
  lowC : Nat
  lowD : Nat
  lowE : Nat
  highB : Nat
  highC : Nat
  highD : Nat
  highE : Nat

/-- The quotient is specified by linear inequalities. -/
def Quotient10 (q x : Nat) : Prop := 10*q≤x ∧ x≤10*q+9

def Normal (bulk : Nat) (move : Bool) (b c d e k : Nat) (w : Carries) : Prop :=
  w.lowB≤1 ∧ w.lowC≤1 ∧ w.lowD≤1 ∧ w.lowE≤1 ∧
  w.highB≤1 ∧ w.highC≤1 ∧ w.highD≤1 ∧ w.highE≤1 ∧
  Quotient10 w.lowB (b+bulk) ∧
  Quotient10 w.lowC (c+w.lowB) ∧
  Quotient10 w.lowD (d+w.lowC) ∧
  Quotient10 w.lowE (e+w.lowD) ∧
  Quotient10 w.highB (b+w.highC) ∧
  Quotient10 w.highC (c+w.highD) ∧
  Quotient10 w.highD (d+w.highE) ∧
  (if move then Quotient10 w.highE (e+k) else w.highE=k)

/-- Each equation is an exact digit-sum equation after restoring its two
decimal carry terms. The moving case retains the actual fifth source
coefficient. The flat alignment also retains its uniform-collar guard. -/
def LinearRow (i b c d e k b' c' d' : Nat) : Prop :=
  ∃ w : Carries, Normal ((value i)/10) (moving i) b c d e k w ∧
  (high i=false → w.highB=(value i)/10) ∧
  if high i then
    if moving i then
      nextHead i+10*(w.lowB+(value i)/10)=b+(value i)/10+value i+w.highB ∧
      b'+10*(w.lowC+w.highB)=c+w.lowB+b+w.highC ∧
      c'+10*(w.lowD+w.highC)=d+w.lowC+c+w.highD ∧
      d'+10*(w.lowE+w.highD)=e+w.lowD+d+w.highE
    else
      b'+10*(w.lowB+(value i)/10)=b+(value i)/10+value i+w.highB ∧
      c'+10*(w.lowC+w.highB)=c+w.lowB+b+w.highC ∧
      d'+10*(w.lowD+w.highC)=d+w.lowC+c+w.highD
  else
    if moving i then
      nextHead i+10*(w.lowB+w.highB)=2*b+(value i)/10+w.highC ∧
      b'+10*(w.lowC+w.highC)=2*c+w.lowB+w.highD ∧
      c'+10*(w.lowD+w.highD)=2*d+w.lowC+w.highE ∧
      d'+10*(w.lowE+w.highE)=2*e+w.lowD+k
    else
      b'+10*(w.lowB+w.highB)=2*b+(value i)/10+w.highC ∧
      c'+10*(w.lowC+w.highC)=2*c+w.lowB+w.highD ∧
      d'+10*(w.lowD+w.highD)=2*d+w.lowC+w.highE

/-- Small exact backward domains. Every unmentioned second coefficient
is unrestricted; there is no prescribed intermediate pair trace. -/
def Domain : Nat → Nat → Nat → Nat → Prop
  | 0, _, _, _ => False
  | 1, b, c, d =>
      (b=16 ∧ c=6 ∧ (d=9 ∨ d=14)) ∨ (b=11 ∧ c=16 ∧ d=14)
  | 2, b, c, d => (b=4 ∨ b=13) ∧ c=14 ∧ d=9
  | 3, b, c, d =>
      (b=6 ∧ c=9 ∧ (d=0 ∨ d=4)) ∨
      (b=1 ∧ c=14 ∧ d=9) ∨ (b=1 ∧ c=9 ∧ d=10)
  | 4, b, c, d =>
      (b=3 ∧ c=9 ∧ d=0) ∨ ((b=3 ∨ b=12) ∧ c=18 ∧ (d=0 ∨ d=9))
  | 5, b, c, d =>
      (b=16 ∧ c=2 ∧ 2≤d ∧ d≤9 ∧ d≠5) ∨
      (b=11 ∧ c=12 ∧ 1≤d ∧ d≤9 ∧ d≠5) ∨
      (b=16 ∧ c=6 ∧ 12≤d ∧ d≠15) ∨
      (b=11 ∧ c=16 ∧ 11≤d ∧ d≠14 ∧ d≠15)
  | 6, b, c, d =>
      (b=4 ∨ b=13) ∧ (c=5 ∨ c=14) ∧
      ((4≤d ∧ d≤9) ∨ 13≤d) ∧ (c=14 → d≠9)
  | 7, b, c, d => b=9 ∧ c=9 ∧ 9≤d
  | 8, b, _, _ => b=0
  | _, _, _, _ => False

def BoundedTriple (b c d : Nat) : Prop := b≤18 ∧ c≤18 ∧ d≤18

end N76UniformHeadZeroCut
