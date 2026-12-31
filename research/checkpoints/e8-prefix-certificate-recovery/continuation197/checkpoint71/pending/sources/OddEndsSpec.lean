import Cycle
import W20Spatial.Inverse

/-! A free odd terminal for the moving T240 frame.  Time 0 mod 4
has one central coefficient, then none, none, and one.  At the first
singleton the delayed low digit is consumed.  At the second the previous
reflected digit is doubled.  No scalar value is preassigned. -/
namespace OddReturn
open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation W20Spatial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

def pull (t d : Nat) : List Nat := if t % 4 = 0 then [d] else []
def push (t d : Nat) : List Nat := if t % 4 = 2 then [d] else []

def prev (i : Time) : Time := ⟨(i.val+239)%240, Nat.mod_lt _ (by decide)⟩

def center (p : Profile) (i : Time) : List Nat :=
  if i.val%4 = 0 then [(p i).delay + 10*(p i).hi - (p i).lo]
  else if i.val%4 = 3 then [2*(p (prev i)).delay]
  else []

def payload (t : Nat) (a : Port) (X : List Nat) : List Nat :=
  ((norm 10 X a.lo).1 ++ push t a.delay).drop (pull t a.delay).length

/-- A complete local physical check, with a possible singleton X. -/
def EndAt (t : Nat) (a : Port) (X Y : List Nat) : Prop :=
  Valid t a ∧
  X.length = (if t%4 = 0 ∨ t%4 = 3 then 1 else 0) ∧
  (∀ x ∈ X, x ≤ 18 ∧ x%2 = 0) ∧
  (norm 10 X a.lo).2 = a.hi ∧
  (norm 10 X a.lo).1 ++ push t a.delay = pull t a.delay ++ payload t a X ∧
  pairs (payload t a X) = Y

def Closes (p : Profile) (C : Time → List Nat) : Prop :=
  ∀ i, EndAt i.val (p i) (C i) (C (tick i))

def Ends (p : Profile) : Prop := Closes p (center p)


end OddReturn
