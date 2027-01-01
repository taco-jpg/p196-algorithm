import SingletonRelay
import ControlledCapRadix
namespace Fusion196.MovingAdjacentRotationBirth
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (check_sound)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
def row0 (n:Nat):Word:=⟨[14,15]++copies [11,9,14,15] n++[],some 10⟩
def row1 (n:Nat):Word:=⟨[5,11]++copies [8,2,5,11] n++[7],none⟩
def row2 (n:Nat):Word:=⟨[11,2]++copies [17,4,11,2] n++[15],none⟩
def row3 (n:Nat):Word:=⟨[2,4]++copies [10,12,6,4] n++[8],some 12⟩
theorem pre0:Walk (initial 1) (⟨1,1,1,6,true⟩ : State) [14,15] [5,11]:=
  check_sound _ _ _ _ [(⟨1,1,1,5,true⟩ : State),(⟨1,1,1,6,true⟩ : State)] (by decide +kernel)
theorem loop0:Walk (⟨1,1,1,6,true⟩ : State) (⟨1,1,1,6,true⟩ : State) [11,9,14,15] [8,2,5,11]:=
  check_sound _ _ _ _ [(⟨1,1,1,2,true⟩ : State),(⟨1,1,1,0,true⟩ : State),(⟨1,1,1,5,true⟩ : State),(⟨1,1,1,6,true⟩ : State)] (by decide +kernel)
theorem step0 (n:Nat):CompleteStep (row0 n) (row1 n):=by
  have h:=appendWalk pre0 (repeatWalk loop0 n)
  refine ⟨1,(⟨1,1,1,6,true⟩ : State),[5,11]++copies [8,2,5,11] n++[],by decide,?_,?_,?_,?_⟩
  · simpa only [row0,List.append_nil,List.append_assoc] using h
  · change Terminal (⟨1,1,1,6,true⟩ : State) (some 10)
    decide +kernel
  · have ht:[]++(terminalExtra (⟨1,1,1,6,true⟩ : State) (some 10)).toList=[7]:=by decide +kernel
    simp only [row0,row1,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,1,1,6,true⟩ : State) (some 10)=none
    decide +kernel
theorem pre1:Walk (initial 0) (⟨0,1,0,-1,true⟩ : State) [5,11] [11,2]:=
  check_sound _ _ _ _ [(⟨0,0,1,-1,true⟩ : State),(⟨0,1,0,-1,true⟩ : State)] (by decide +kernel)
theorem loop1:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) [8,2,5,11] [17,4,11,2]:=
  check_sound _ _ _ _ [(⟨0,0,0,-1,true⟩ : State),(⟨0,0,0,-1,true⟩ : State),(⟨0,0,1,-1,true⟩ : State),(⟨0,1,0,-1,true⟩ : State)] (by decide +kernel)
theorem post1:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) [7] [15]:=
  check_sound _ _ _ _ [(⟨0,0,0,-1,true⟩ : State)] (by decide +kernel)
theorem step1 (n:Nat):CompleteStep (row1 n) (row2 n):=by
  have h:=appendWalk (appendWalk pre1 (repeatWalk loop1 n)) post1
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),[11,2]++copies [17,4,11,2] n++[15],by decide,?_,?_,?_,?_⟩
  · simpa only [row1,List.append_nil,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (none)
    decide +kernel
  · have ht:[15]++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (none)).toList=[15]:=by decide +kernel
    simp only [row1,row2,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (none)=none
    decide +kernel
theorem pre2:Walk (initial 1) (⟨1,0,1,3,true⟩ : State) [11,2] [2,4]:=
  check_sound _ _ _ _ [(⟨1,1,0,1,true⟩ : State),(⟨1,0,1,3,true⟩ : State)] (by decide +kernel)
theorem loop2:Walk (⟨1,0,1,3,true⟩ : State) (⟨1,0,1,3,true⟩ : State) [17,4,11,2] [10,12,6,4]:=
  check_sound _ _ _ _ [(⟨1,1,0,7,true⟩ : State),(⟨1,0,1,5,true⟩ : State),(⟨1,1,0,1,true⟩ : State),(⟨1,0,1,3,true⟩ : State)] (by decide +kernel)
theorem post2:Walk (⟨1,0,1,3,true⟩ : State) (⟨1,1,1,6,true⟩ : State) [15] [8]:=
  check_sound _ _ _ _ [(⟨1,1,1,6,true⟩ : State)] (by decide +kernel)
theorem step2 (n:Nat):CompleteStep (row2 n) (row3 n):=by
  have h:=appendWalk (appendWalk pre2 (repeatWalk loop2 n)) post2
  refine ⟨1,(⟨1,1,1,6,true⟩ : State),[2,4]++copies [10,12,6,4] n++[8],by decide,?_,?_,?_,?_⟩
  · simpa only [row2,List.append_nil,List.append_assoc] using h
  · change Terminal (⟨1,1,1,6,true⟩ : State) (none)
    decide +kernel
  · have ht:[8]++(terminalExtra (⟨1,1,1,6,true⟩ : State) (none)).toList=[8]:=by decide +kernel
    simp only [row2,row3,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,1,1,6,true⟩ : State) (none)=some 12
    decide +kernel
theorem source_high (n:Nat):14 ∈ (row0 n).pairs:=by simp [row0]
theorem flat_high (n:Nat):11 ∈ (row1 n).pairs:=by simp [row1]
theorem growth_high (n:Nat):15 ∈ (row2 n).pairs:=by simp [row2]
theorem next_high (n:Nat):12 ∈ (row3 (n+1)).pairs:=by simp [row3,copies]
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms source_high
#print axioms flat_high
#print axioms growth_high
#print axioms next_high

open Fusion196.ControlledCapRadix (Trace)
theorem appendDigits {s t u:State} {x a b y X A B Y:List Nat}
    (h:Trace s t x a b y) (k:Trace t u X A B Y):
    Trace s u (x++X) (a++A) (b++B) (y++Y):=by
  induction h with
  |nil =>simpa using k
  |cons ht hw ih=>exact Trace.cons ht (ih k)

theorem repeatDigits {s:State}{x a b y:List Nat} (h:Trace s s x a b y) (n:Nat):
    Trace s s (copies x n) (copies a n) (copies b n) (copies y n):=by
  induction n with
  |zero=>exact Trace.nil s
  |succ n ih=>simpa only [copies] using appendDigits h ih
theorem digits0p:Trace (⟨1,0,1,1,false⟩ : State) (⟨1,1,1,6,true⟩ : State) [14,15] [4,6] [5,6] [5,11]:=
  (Trace.cons (s:=(⟨1,0,1,1,false⟩ : State)) (t:=(⟨1,1,1,5,true⟩ : State)) (x:=14) (by decide +kernel) (Trace.cons (s:=(⟨1,1,1,5,true⟩ : State)) (t:=(⟨1,1,1,6,true⟩ : State)) (x:=15) (by decide +kernel) (Trace.nil (⟨1,1,1,6,true⟩ : State))))
theorem digits0l:Trace (⟨1,1,1,6,true⟩ : State) (⟨1,1,1,6,true⟩ : State) [11,9,14,15] [2,0,5,6] [2,0,5,6] [8,2,5,11]:=
  (Trace.cons (s:=(⟨1,1,1,6,true⟩ : State)) (t:=(⟨1,1,1,2,true⟩ : State)) (x:=11) (by decide +kernel) (Trace.cons (s:=(⟨1,1,1,2,true⟩ : State)) (t:=(⟨1,1,1,0,true⟩ : State)) (x:=9) (by decide +kernel) (Trace.cons (s:=(⟨1,1,1,0,true⟩ : State)) (t:=(⟨1,1,1,5,true⟩ : State)) (x:=14) (by decide +kernel) (Trace.cons (s:=(⟨1,1,1,5,true⟩ : State)) (t:=(⟨1,1,1,6,true⟩ : State)) (x:=15) (by decide +kernel) (Trace.nil (⟨1,1,1,6,true⟩ : State))))))
theorem digits2p:Trace (⟨1,0,1,1,false⟩ : State) (⟨1,0,1,3,true⟩ : State) [11,2] [1,3] [1,3] [2,4]:=
  (Trace.cons (s:=(⟨1,0,1,1,false⟩ : State)) (t:=(⟨1,1,0,1,true⟩ : State)) (x:=11) (by decide +kernel) (Trace.cons (s:=(⟨1,1,0,1,true⟩ : State)) (t:=(⟨1,0,1,3,true⟩ : State)) (x:=2) (by decide +kernel) (Trace.nil (⟨1,0,1,3,true⟩ : State))))
theorem digits2l:Trace (⟨1,0,1,3,true⟩ : State) (⟨1,0,1,3,true⟩ : State) [17,4,11,2] [7,5,1,3] [7,5,1,3] [10,12,6,4]:=
  (Trace.cons (s:=(⟨1,0,1,3,true⟩ : State)) (t:=(⟨1,1,0,7,true⟩ : State)) (x:=17) (by decide +kernel) (Trace.cons (s:=(⟨1,1,0,7,true⟩ : State)) (t:=(⟨1,0,1,5,true⟩ : State)) (x:=4) (by decide +kernel) (Trace.cons (s:=(⟨1,0,1,5,true⟩ : State)) (t:=(⟨1,1,0,1,true⟩ : State)) (x:=11) (by decide +kernel) (Trace.cons (s:=(⟨1,1,0,1,true⟩ : State)) (t:=(⟨1,0,1,3,true⟩ : State)) (x:=2) (by decide +kernel) (Trace.nil (⟨1,0,1,3,true⟩ : State))))))
theorem digits2s:Trace (⟨1,0,1,3,true⟩ : State) (⟨1,1,1,6,true⟩ : State) [15] [5] [6] [8]:=
  (Trace.cons (s:=(⟨1,0,1,3,true⟩ : State)) (t:=(⟨1,1,1,6,true⟩ : State)) (x:=15) (by decide +kernel) (Trace.nil (⟨1,1,1,6,true⟩ : State)))
theorem first_digits (n:Nat):
    Trace (initial 1) (⟨1,1,1,6,true⟩ : State) (row0 n).pairs
      ([4,6]++copies [2,0,5,6] n) ([5,6]++copies [2,0,5,6] n)
      ([5,11]++copies [8,2,5,11] n):=by
  simpa only [row0,List.append_nil] using appendDigits digits0p (repeatDigits digits0l n)

theorem last_digits (n:Nat):
    Trace (initial 1) (⟨1,1,1,6,true⟩ : State) (row2 n).pairs
      ([1,3]++copies [7,5,1,3] n++[5]) ([1,3]++copies [7,5,1,3] n++[6])
      (row3 n).pairs:=by
  simpa only [row2,row3,List.append_assoc] using
    appendDigits (appendDigits digits2p (repeatDigits digits2l n)) digits2s

#print axioms first_digits
#print axioms last_digits

/-- Right cyclic shift of an ordinary digit lane. -/
def rightShift (xs:List Nat):List Nat:=
  match xs.reverse with
  |[]=>[]
  |d::ds=>d::ds.reverse

def OneMismatch (a b:List Nat):Prop:=
  ∃p s x y:List Nat, x.length=1 ∧ y.length=1 ∧ x≠y ∧ a=p++x++s ∧ b=p++y++s

def firstLow (n:Nat):List Nat:=[4,6]++copies [2,0,5,6] n++[1]
def firstHigh (n:Nat):List Nat:=[1,5,6]++copies [2,0,5,6] n
def lastLow (n:Nat):List Nat:=[1,3]++copies [7,5,1,3] n++[5]
def lastHigh (n:Nat):List Nat:=[1,1,3]++copies [7,5,1,3] n

theorem first_right (n:Nat):rightShift (firstLow n)=[1,4,6]++copies [2,0,5,6] n:=by
  simp [rightShift,firstLow,List.reverse_append]

theorem last_right (n:Nat):rightShift (lastLow n)=[5,1,3]++copies [7,5,1,3] n:=by
  simp [rightShift,lastLow,List.reverse_append]

/-- The sole lane-rotation mismatch is at ordinary high position 1. -/
theorem first_one (n:Nat):OneMismatch (rightShift (firstLow n)) (firstHigh n):=by
  refine ⟨[1],[6]++copies [2,0,5,6] n,[4],[5],by decide,by decide,by decide,?_,?_⟩
  · rw [first_right]
    rfl
  · rfl

/-- The moved mismatch is at the outer wrap of the ordinary lane. -/
theorem last_one (n:Nat):OneMismatch (rightShift (lastLow n)) (lastHigh n):=by
  refine ⟨[],[1,3]++copies [7,5,1,3] n,[5],[1],by decide,by decide,by decide,?_,?_⟩
  · rw [last_right]
    rfl
  · rfl

#print axioms first_one
#print axioms last_one
end Fusion196.MovingAdjacentRotationBirth
