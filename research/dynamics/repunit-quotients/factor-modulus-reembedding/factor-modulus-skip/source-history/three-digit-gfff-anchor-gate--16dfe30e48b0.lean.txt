import MixedWidthSignedOracle

namespace Fusion196.ThreeDigitGFFFAnchorGate
open Lychrel196 X07GuardBridge PaperX07Rigidity
open Fusion196.SignedBlockOracle (H out)
open Fusion196.NonuniformSignedOracle (R K)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A three-digit positive top anchor and signed low anchor,
with arbitrary middle incoming borrow into the top. -/
structure Cap where
  A : Nat
  D : Int
  deriving DecidableEq, Repr

def bit (b : Bool) : Nat := if b then 1 else 0

def head (s : Cap) (b : Bool) : Nat :=
  (s.A-bit b)/100+(s.D%10).toNat

def high (s : Cap) : Int :=
  (s.A : Int) +
    (if s.D<0 then -(R 2 s.D.natAbs : Int)+(K 2 s.D.natAbs : Int)
      else (R 2 s.D.natAbs : Int))
def low (s : Cap) (b : Bool) : Int :=
  s.D+(R 2 s.A : Int)-(K 2 s.A : Int)*(bit b : Int)

/-- Necessary fixed-cap transition. Any actual middle sign can be used,
but no center closure is assumed. The leading width is checked after
incoming borrow; growth requires an exact high-anchor decimal shift. -/
def mov (s : Cap) (b : Bool) (q : Nat) (g : Bool) : Option Cap :=
  if 100≤s.A-bit b ∧ s.A-bit b<1000 ∧ s.D.natAbs<1000 ∧ head s b=q then
    let X:=high s
    let Y:=low s b
    if Y.natAbs<1000 then
      if g then
        if 1000≤X ∧ X<10000 ∧ X%10=0 then some ⟨(X/10).toNat,Y⟩ else none
      else
        if 100≤X ∧ X<1000 then some ⟨X.toNat,Y⟩ else none
    else none
  else none

/-- The 19 forms d=-9,...,9 are the algebraically normalized
post-G head-1 forms A=110+d, D=10d. -/
def start (d : Fin 19) : Cap := ⟨101+d.val, (10 : Int)*(d.val : Int)-90⟩

def tapeBit (b : Fin 16) (i : Nat) : Bool := decide ((b.val/2^i)%2=1)

def gate (d : Fin 19) (b : Fin 16) : Option Cap := do
  let s ← mov (start d) (tapeBit b 0) 1 false
  let s ← mov s (tapeBit b 1) 2 false
  let s ← mov s (tapeBit b 2) 5 false
  mov s (tapeBit b 3) 10 true

instance gateDecidable (d : Fin 19) (b : Fin 16) :
    Decidable (match gate d b with
      | none => True
      | some s => d.val=14 ∧ s.A=110 ∧ (s.D=0∨s.D=110∨s.D= -110)) := by
  cases gate d b <;> infer_instance

theorem finite_gate :
    ∀ d : Fin 19, ∀ b : Fin 16,
      match gate d b with
      | none => True
      | some s => d.val=14 ∧ s.A=110 ∧ (s.D=0∨s.D=110∨s.D= -110) := by
  decide +kernel

theorem same_family_gate (d e : Fin 19) (b : Fin 16)
    (h:gate d b=some (start e)) :
    d.val=14 ∧ e.val=9 := by
  have he:=finite_gate d b
  rw [h] at he
  change d.val=14 ∧ (start e).A=110 ∧
    ((start e).D=0∨(start e).D=110∨(start e).D= -110) at he
  refine ⟨he.1,?_⟩
  have hh:=he.2.1
  change 101+e.val=110 at hh
  omega

/-- No two consecutive returns inside this exact 19-state normalized
family, even allowing arbitrary incoming top-borrow bits. This does
not rule out growing cap precision, other clocks, or other head types. -/
theorem no_two_renewals (d e f : Fin 19) (b c : Fin 16)
    (h1:gate d b=some (start e)) (h2:gate e c=some (start f)) : False := by
  have a:=same_family_gate d e b h1
  have z:=same_family_gate e f c h2
  omega

#print axioms finite_gate
#print axioms no_two_renewals
end Fusion196.ThreeDigitGFFFAnchorGate
