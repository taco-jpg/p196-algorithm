import AlternatingMarkerAliasTile
import NeutralSwitchNumeric
namespace Fusion196.AlternatingMarkerAliasPrior
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repeat_column)
open Fusion196.AlternatingMarkerAliasTile
set_option autoImplicit false
set_option warningAsError true

def pairs (x y:Nat):Nat→List Nat
  |0=>[]
  |n+1=>[x,y]++pairs x y n

theorem pairs_nine (n:Nat):pairs 9 9 n=List.replicate (2*n) 9:=by
  induction n with
  |zero=>rfl
  |succ n ih=>
    rw [show 2*(n+1)=2*n+2 by omega]
    simp [pairs,ih,List.replicate_succ]

theorem pair_loop (s:State)(x y u v n:Nat)(h:Walk s s [x,y] [u,v]):
    Walk s s (pairs x y n) (pairs u v n):=by
  induction n with
  |zero=>exact Walk.nil _
  |succ n ih=>exact appendWalk h ih

def ancestor (u v:Nat):List Nat:=[8,1]++pairs 8 1 u++[3,6]++pairs 3 6 v

theorem ancestor_tile (u v:Nat):Walk (decode 1 6) (decode 1 6) (ancestor u v) (source (2*u) (2*v)):=by
  have A:Walk (decode 1 6) (decode 1 1) [8,1] [14,9]:=
    check_sound _ _ _ _ [decode 1 8,decode 1 1] (by decide)
  have B:Walk (decode 1 1) (decode 1 1) (pairs 8 1 u) (List.replicate (2*u) 9):=by
    rw [←pairs_nine]
    exact pair_loop _ _ _ _ _ _ (check_sound _ _ _ _ [decode 1 8,decode 1 1] (by decide))
  have C:Walk (decode 1 1) (decode 1 6) [3,6] [4,9]:=
    check_sound _ _ _ _ [decode 1 3,decode 1 6] (by decide)
  have D:Walk (decode 1 6) (decode 1 6) (pairs 3 6 v) (List.replicate (2*v) 9):=by
    rw [←pairs_nine]
    exact pair_loop _ _ _ _ _ _ (check_sound _ _ _ _ [decode 1 3,decode 1 6] (by decide))
  simpa only [ancestor,source,List.append_assoc] using appendWalk (appendWalk (appendWalk A B) C) D

def doubled (xs:List (Nat×Nat)):List (Nat×Nat):=xs.map fun x=>(2*x.1,2*x.2)

theorem ancestor_tape (xs:List (Nat×Nat)):
    Walk (decode 1 6) (decode 1 6) (tape ancestor xs) (tape source (doubled xs)):=by
  induction xs with
  |nil=>exact Walk.nil _
  |cons a xs ih=>rcases a with ⟨u,v⟩;exact appendWalk (ancestor_tile u v) ih

def w0 (xs:List (Nat×Nat)):Word:=⟨[9,11,3,6]++tape ancestor xs,none⟩
def w1 (xs:List (Nat×Nat)):Word:=⟨[10,1,5,9]++tape source (doubled xs),some 12⟩
def w2 (xs:List (Nat×Nat)):Word:=⟨[1,2,6,15]++tape middle (doubled xs)++[2],none⟩
def w3 (xs:List (Nat×Nat)):Word:=⟨[2,4,13,10]++tape target (doubled xs)++[5],none⟩

theorem step0 (xs:List (Nat×Nat)):CompleteStep (w0 xs) (w1 xs):=by
  have P:Walk (initial 1) (decode 1 6) [9,11,3,6] [10,1,5,9]:=
    check_sound _ _ _ _ [decode 1 10,decode 1 21,decode 1 3,decode 1 6] (by decide)
  refine ⟨1,decode 1 6,[10,1,5,9]++tape source (doubled xs),by decide,
    appendWalk P (ancestor_tape xs),?_,?_,?_⟩
  · change Terminal (decode 1 6) none;decide
  · have h:terminalExtra (decode 1 6) none=none:=by decide
    simp [w0,w1,h]
  · change terminalCenter (decode 1 6) none=some 12;decide

theorem step1 (xs:List (Nat×Nat)):CompleteStep (w1 xs) (w2 xs):=by
  have P:Walk (initial 1) (decode 1 10) [10,1,5,9] [1,2,6,15]:=
    check_sound _ _ _ _ [decode 1 20,decode 1 1,decode 1 16,decode 1 10] (by decide)
  refine ⟨1,decode 1 10,[1,2,6,15]++tape middle (doubled xs),by decide,
    appendWalk P (grow_tape (doubled xs)),?_,?_,?_⟩
  · change Terminal (decode 1 10) (some 12);decide
  · have h:terminalExtra (decode 1 10) (some 12)=some 2:=by decide
    simp [w1,w2,h]
  · change terminalCenter (decode 1 10) (some 12)=none;decide

theorem step2 (xs:List (Nat×Nat)):CompleteStep (w2 xs) (w3 xs):=by
  have P:Walk (initial 0) (decode 0 20) [1,2,6,15] [2,4,13,10]:=
    check_sound _ _ _ _ [decode 0 0,decode 0 0,decode 0 10,decode 0 20] (by decide)
  have S:Walk (decode 0 20) (decode 0 0) [2] [5]:=
    check_sound _ _ _ _ [decode 0 0] (by decide)
  refine ⟨0,decode 0 0,[2,4,13,10]++tape target (doubled xs)++[5],by decide,
    appendWalk (appendWalk P (flat_tape (doubled xs))) S,?_,?_,?_⟩
  · change Terminal (decode 0 0) none;decide
  · have h:terminalExtra (decode 0 0) none=none:=by decide
    simp [w2,w3,h]
  · change terminalCenter (decode 0 0) none=none;decide

theorem actual_safe (xs:List (Nat×Nat)):
    ∃ n,0<n∧Realizes n (w0 xs)∧Realizes (Lychrel196.step n) (w1 xs)∧
      Realizes (Lychrel196.step (Lychrel196.step n)) (w2 xs)∧
      Realizes (Lychrel196.step (Lychrel196.step (Lychrel196.step n))) (w3 xs)∧
      ¬Lychrel196.Palindrome (Lychrel196.step n)∧
      ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step n))∧
      ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step (Lychrel196.step n)))∧
      ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step (Lychrel196.step (Lychrel196.step n)))):=by
  obtain ⟨n,hn,h0⟩:=complete_numeric_realization (step0 xs)
  have h1:=complete_numeric_step (step0 xs) n h0
  have h2:=complete_numeric_step (step1 xs) _ h1
  have h3:=complete_numeric_step (step2 xs) _ h2
  refine ⟨n,hn,h0,h1,h2,h3,?_,?_,?_,?_⟩
  · exact real_high_head_safe _ _ h0 ⟨11,by simp [w0],by decide⟩ (by simp [w0])
  · exact real_high_head_safe _ _ h1 ⟨10,by simp [w1],by decide⟩ (by simp [w1])
  · exact real_high_head_safe _ _ h2 ⟨15,by simp [w2],by decide⟩ (by simp [w2])
  · exact real_high_head_safe _ _ h3 ⟨13,by simp [w3],by decide⟩ (by simp [w3])

#print axioms ancestor_tape
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms actual_safe
end Fusion196.AlternatingMarkerAliasPrior
