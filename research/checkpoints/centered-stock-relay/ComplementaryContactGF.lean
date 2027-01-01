import NeutralSwitchPhysicalBridge

/-! Paper-derived source candidate; Lean 4.19 kernel replay is still required.
No original definitions are changed. -/
namespace Fusion196.ComplementaryContactGF
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

def tiles (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => xs ++ tiles xs n

theorem tileWalk (s : State) (xs ys : List Nat) (h : Walk s s xs ys) (n : Nat) :
    Walk s s (tiles xs n) (tiles ys n) := by
  induction n with
  | zero => exact Walk.nil s
  | succ n ih => simpa only [tiles] using appendWalk h ih

def g1 : State := ⟨1,1,1,1,true⟩
def gA : State := ⟨1,1,0,4,true⟩
def g2 : State := ⟨1,0,1,5,true⟩
def g3 : State := ⟨1,0,1,3,true⟩
def g4 : State := ⟨1,1,0,7,true⟩
def g5 : State := ⟨1,1,0,6,true⟩

theorem gp : Walk (initial 1) gA [10,14] [1,6] := by
  exact Walk.cons (by decide +kernel : Transition (initial 1) 10 g1)
    (Walk.cons (by decide +kernel : Transition g1 14 gA) (Walk.nil gA))

theorem gx : Walk gA gA [4,14] [9,9] := by
  exact Walk.cons (by decide +kernel : Transition gA 4 g2)
    (Walk.cons (by decide +kernel : Transition g2 14 gA) (Walk.nil gA))

theorem gb : Walk gA g3 [2,17,2] [7,10,10] := by
  exact Walk.cons (by decide +kernel : Transition gA 2 g3)
    (Walk.cons (by decide +kernel : Transition g3 17 g4)
      (Walk.cons (by decide +kernel : Transition g4 2 g3) (Walk.nil g3)))

theorem gy : Walk g3 g3 [16,2] [9,9] := by
  exact Walk.cons (by decide +kernel : Transition g3 16 g5)
    (Walk.cons (by decide +kernel : Transition g5 2 g3) (Walk.nil g3))

def source (n m : Nat) : Word :=
  ⟨[10,14] ++ tiles [4,14] n ++ [2,17,2] ++ tiles [16,2] m, some 16⟩
def gOut (n m : Nat) : List Nat :=
  [1,6] ++ tiles [9,9] n ++ [7,10,10] ++ tiles [9,9] m
def mid (n m : Nat) : Word := ⟨gOut n m ++ [9], none⟩

theorem stepG (n m : Nat) : CompleteStep (source (n+1) (m+1)) (mid (n+1) (m+1)) := by
  refine ⟨1,g3,gOut (n+1) (m+1),by decide +kernel,?_,?_,?_,?_⟩
  · simpa only [source,gOut,List.append_assoc] using
      appendWalk (appendWalk (appendWalk gp (tileWalk _ _ _ gx (n+1))) gb)
        (tileWalk _ _ _ gy (m+1))
  · exact (by decide +kernel : Terminal g3 (some 16))
  · rfl
  · rfl

def fA : State := ⟨0,0,0,-1,true⟩
def f1 : State := ⟨0,0,1,-1,true⟩
def fB : State := ⟨0,1,1,-1,true⟩
theorem fp : Walk (initial 0) fA [1,6] [2,12] := by
  exact Walk.cons (by decide +kernel : Transition (initial 0) 1 fA)
    (Walk.cons (by decide +kernel : Transition fA 6 fA) (Walk.nil fA))
theorem fx : Walk fA fA [9,9] [18,18] := by
  exact Walk.cons (by decide +kernel : Transition fA 9 fA)
    (Walk.cons (by decide +kernel : Transition fA 9 fA) (Walk.nil fA))
theorem fb : Walk fA fB [7,10,10] [15,1,2] := by
  exact Walk.cons (by decide +kernel : Transition fA 7 f1)
    (Walk.cons (by decide +kernel : Transition f1 10 fB)
      (Walk.cons (by decide +kernel : Transition fB 10 fB) (Walk.nil fB)))
theorem fy : Walk fB fB [9,9] [0,0] := by
  exact Walk.cons (by decide +kernel : Transition fB 9 fB)
    (Walk.cons (by decide +kernel : Transition fB 9 fB) (Walk.nil fB))
theorem fz : Walk fB fB [9] [0] := by
  exact Walk.cons (by decide +kernel : Transition fB 9 fB) (Walk.nil fB)

def fOut (n m : Nat) : List Nat :=
  [2,12] ++ tiles [18,18] n ++ [15,1,2] ++ tiles [0,0] m ++ [0]
def target (n m : Nat) : Word := ⟨fOut n m, none⟩

theorem stepF (n m : Nat) : CompleteStep (mid (n+1) (m+1)) (target (n+1) (m+1)) := by
  refine ⟨0,fB,fOut (n+1) (m+1),by decide +kernel,?_,?_,?_,?_⟩
  · simpa only [mid,gOut,fOut,List.append_assoc] using
      appendWalk (appendWalk (appendWalk (appendWalk fp (tileWalk _ _ _ fx (n+1))) fb)
        (tileWalk _ _ _ fy (m+1))) fz
  · exact (by decide +kernel : Terminal fB none)
  · simp [target,terminalExtra,fB]
  · rfl

theorem twoClockBirth (n m : Nat) :
    CompleteStep (source (n+1) (m+1)) (mid (n+1) (m+1)) ∧
    CompleteStep (mid (n+1) (m+1)) (target (n+1) (m+1)) :=
  ⟨stepG n m,stepF n m⟩

#print axioms stepG
#print axioms stepF
#print axioms twoClockBirth
end Fusion196.ComplementaryContactGF
