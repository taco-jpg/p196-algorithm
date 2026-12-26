import P196.Boundaries.Seam152.CarrySeparation.SevenFrameConstruct

/-! Width-independent bridge to the literal first nine public frames.
   Source: WidthFourFrames.lean blob f846c0786ad091e9ccf95b5d0454a0ee880b93fb.
   Full original-checker import/normalization identity is a separate adapter.
   No independently selected carry is used. -/
namespace N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
set_option Elab.async false

structure Frame where
  lowIn : Nat
  highIn : Nat
  move : Nat
  lowHead0 : List Nat
  highLeft0 : List Nat
  highRight0 : List Nat
  prefix0 : Bool
  suffix0 : Bool
  lowHead1 : List Nat
  highLeft1 : List Nat
  highRight1 : List Nat
  prefix1 : Bool
  suffix1 : Bool
  targetLeft : List Nat
  targetRight : List Nat
  deriving DecidableEq, Repr

def f0 : Frame := ⟨1,1,0,[0],[3],[],true,true,[1],[4],[],true,true,[],[5]⟩
def f1 : Frame := ⟨1,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩
def f2 : Frame := ⟨0,1,0,[0],[4],[],true,true,[1],[5],[],true,true,[],[2]⟩
def f3 : Frame := ⟨1,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩
def f4 : Frame := ⟨0,0,0,[4],[1],[],true,true,[5],[2],[],true,true,[],[5]⟩
def f5 : Frame := ⟨1,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩
def f6 : Frame := ⟨0,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[5]⟩
def f7 : Frame := ⟨0,0,1,[5],[],[5],true,true,[6],[],[5],false,true,[17],[]⟩
def f8 : Frame := ⟨1,0,0,[4],[7],[],true,true,[5],[8],[],true,true,[],[5]⟩

def bounded (Q : List Nat) : Prop := ∀ x∈Q,x≤18

def frameWindow (f : Frame) (Q : List Nat) : List Nat :=
  let lo := exitCarry Q f.lowIn
  let hi := exitCarry Q.reverse f.highIn
  window Q f.lowIn f.highIn
    (if lo=0 then f.lowHead0 else f.lowHead1)
    (if hi=0 then f.highLeft0 else f.highLeft1)
    (if lo=0 then f.highRight0 else f.highRight1)

def Accept (f : Frame) (Q Z : List Nat) : Prop :=
  bounded Q ∧
  (if exitCarry Q.reverse f.highIn=0 then f.prefix0 else f.prefix1)=true ∧
  frameWindow f Q=f.targetLeft++Z++f.targetRight ∧
  (if exitCarry Q f.lowIn=0 then f.suffix0 else f.suffix1)=true

-- Full literal frame equalities. The one extra column is not discarded
-- until the exact target-side border is checked.
theorem accept0 (Q Z : List Nat) : Accept f0 Q Z ↔ bounded Q ∧
    window Q 1 1 [exitCarry Q 1] [3+exitCarry Q.reverse 1] []=Z++[5] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 1 (by decide) b
    have h := exit_bound Q.reverse 1 (by decide) (by simpa [bounded] using b)
    have ll : exitCarry Q 1=0 ∨ exitCarry Q 1=1 := by omega
    have hh : exitCarry Q.reverse 1=0 ∨ exitCarry Q.reverse 1=1 := by omega
    rcases ll with l|l <;> rcases hh with h|h <;>
      simp [Accept,frameWindow,f0,b,l,h]
  · simp [Accept,b]

theorem accept1 (Q Z : List Nat) : Accept f1 Q Z ↔ bounded Q ∧
    exitCarry Q.reverse 0=1 ∧ window Q 1 0 [5+exitCarry Q 1] [] [5]=Z++[10] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 1 (by decide) b
    have h := exit_bound Q.reverse 0 (by decide) (by simpa [bounded] using b)
    have ll : exitCarry Q 1=0 ∨ exitCarry Q 1=1 := by omega
    have hh : exitCarry Q.reverse 0=0 ∨ exitCarry Q.reverse 0=1 := by omega
    rcases ll with l|l <;> rcases hh with h|h <;>
      simp [Accept,frameWindow,f1,b,l,h]
  · simp [Accept,b]

theorem accept2 (Q Z : List Nat) : Accept f2 Q Z ↔ bounded Q ∧
    window Q 0 1 [exitCarry Q 0] [4+exitCarry Q.reverse 1] []=Z++[2] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 0 (by decide) b
    have h := exit_bound Q.reverse 1 (by decide) (by simpa [bounded] using b)
    have ll : exitCarry Q 0=0 ∨ exitCarry Q 0=1 := by omega
    have hh : exitCarry Q.reverse 1=0 ∨ exitCarry Q.reverse 1=1 := by omega
    rcases ll with l|l <;> rcases hh with h|h <;>
      simp [Accept,frameWindow,f2,b,l,h]
  · simp [Accept,b]

theorem accept3 (Q Z : List Nat) : Accept f3 Q Z ↔ bounded Q ∧
    exitCarry Q.reverse 0=1 ∧ window Q 1 0 [2+exitCarry Q 1] [] [2]=Z++[4] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 1 (by decide) b
    have h := exit_bound Q.reverse 0 (by decide) (by simpa [bounded] using b)
    have ll : exitCarry Q 1=0 ∨ exitCarry Q 1=1 := by omega
    have hh : exitCarry Q.reverse 0=0 ∨ exitCarry Q.reverse 0=1 := by omega
    rcases ll with l|l <;> rcases hh with h|h <;>
      simp [Accept,frameWindow,f3,b,l,h]
  · simp [Accept,b]

theorem accept4 (Q Z : List Nat) : Accept f4 Q Z ↔ bounded Q ∧
    window Q 0 0 [4+exitCarry Q 0] [1+exitCarry Q.reverse 0] []=Z++[5] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 0 (by decide) b
    have h := exit_bound Q.reverse 0 (by decide) (by simpa [bounded] using b)
    have ll : exitCarry Q 0=0 ∨ exitCarry Q 0=1 := by omega
    have hh : exitCarry Q.reverse 0=0 ∨ exitCarry Q.reverse 0=1 := by omega
    rcases ll with l|l <;> rcases hh with h|h <;>
      simp [Accept,frameWindow,f4,b,l,h]
  · simp [Accept,b]

theorem accept5 (Q Z : List Nat) : Accept f5 Q Z ↔ bounded Q ∧
    exitCarry Q.reverse 0=0 ∧ window Q 1 0 [5+exitCarry Q 1] [] [5]=Z++[10] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 1 (by decide) b
    have ll : exitCarry Q 1=0 ∨ exitCarry Q 1=1 := by omega
    by_cases h : exitCarry Q.reverse 0=0 <;> rcases ll with l|l <;>
      simp [Accept,frameWindow,f5,b,l,h]
  · simp [Accept,b]

theorem accept6 (Q Z : List Nat) : Accept f6 Q Z ↔ bounded Q ∧
    window Q 0 1 [exitCarry Q 0] [1+exitCarry Q.reverse 1] []=Z++[5] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 0 (by decide) b
    have h := exit_bound Q.reverse 1 (by decide) (by simpa [bounded] using b)
    have ll : exitCarry Q 0=0 ∨ exitCarry Q 0=1 := by omega
    have hh : exitCarry Q.reverse 1=0 ∨ exitCarry Q.reverse 1=1 := by omega
    rcases ll with l|l <;> rcases hh with h|h <;>
      simp [Accept,frameWindow,f6,b,l,h]
  · simp [Accept,b]

theorem accept7 (Q Z : List Nat) : Accept f7 Q Z ↔ bounded Q ∧
    exitCarry Q.reverse 0=0 ∧ window Q 0 0 [5+exitCarry Q 0] [] [5]=17::Z := by
  by_cases b : bounded Q
  · have l := exit_bound Q 0 (by decide) b
    have ll : exitCarry Q 0=0 ∨ exitCarry Q 0=1 := by omega
    by_cases h : exitCarry Q.reverse 0=0 <;> rcases ll with l|l <;>
      simp [Accept,frameWindow,f7,b,l,h]
  · simp [Accept,b]

theorem accept8 (Q Z : List Nat) : Accept f8 Q Z ↔ bounded Q ∧
    window Q 1 0 [4+exitCarry Q 1] [7+exitCarry Q.reverse 0] []=Z++[5] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 1 (by decide) b
    have h := exit_bound Q.reverse 0 (by decide) (by simpa [bounded] using b)
    have ll : exitCarry Q 1=0 ∨ exitCarry Q 1=1 := by omega
    have hh : exitCarry Q.reverse 0=0 ∨ exitCarry Q.reverse 0=1 := by omega
    rcases ll with l|l <;> rcases hh with h|h <;>
      simp [Accept,frameWindow,f8,b,l,h]
  · simp [Accept,b]

/-- Every literal phase0--6 check is equivalent to a complete synchronized
path, not merely to a prefix condition or a width-four execution. -/
theorem seven_literal_iff (A B C D E F G H : List Nat) :
    (Accept f0 A B ∧ Accept f1 B C ∧ Accept f2 C D ∧ Accept f3 D E ∧
     Accept f4 E F ∧ Accept f5 F G ∧ Accept f6 G H) ↔
     ∃ a c e j : Nat, a≤1 ∧ c≤1 ∧ e≤1 ∧ j≤1 ∧
       Complete7 (initial7 a c e j) A B C D E F G H := by
  rw [← raw_seven_iff_complete A B C D E F G H]
  rw [accept0,accept1,accept2,accept3,accept4,accept5,accept6]
  constructor
  · rintro ⟨⟨b0,w0⟩,⟨b1,h1,w1⟩,⟨b2,w2⟩,⟨b3,h3,w3⟩,⟨b4,w4⟩,⟨b5,h5,w5⟩,⟨b6,w6⟩⟩
    exact ⟨⟨b0,b1,b2,b3,b4,h1,h3,w0,w1,w2,w3,w4⟩,b5,b6,h5,w5,w6⟩
  · rintro ⟨f,b5,b6,h5,w5,w6⟩
    exact ⟨⟨f.b0,f.w0⟩,⟨f.b1,f.h1,f.w1⟩,⟨f.b2,f.w2⟩,⟨f.b3,f.h3,f.w3⟩,⟨f.b4,f.w4⟩,⟨b5,h5,w5⟩,⟨b6,w6⟩⟩

#print axioms accept0
#print axioms accept1
#print axioms accept2
#print axioms accept3
#print axioms accept4
#print axioms accept5
#print axioms accept6
#print axioms accept7
#print axioms accept8
#print axioms seven_literal_iff
end N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
