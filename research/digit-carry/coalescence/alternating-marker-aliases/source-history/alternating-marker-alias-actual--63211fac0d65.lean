import AlternatingMarkerAliasTile
import NeutralSwitchNumeric
namespace Fusion196.AlternatingMarkerAliasActual
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repeat_column)
open Fusion196.AlternatingMarkerAliasTile
set_option autoImplicit false
set_option warningAsError true

def w0 (xs:List (Nat×Nat)):Word:=⟨[10,4,9]++tape source xs,some 10⟩
def w1 (xs:List (Nat×Nat)):Word:=⟨[1,5,14]++tape middle xs++[0],none⟩
def w2 (xs:List (Nat×Nat)):Word:=⟨[2,11,8]++tape target xs++[1],none⟩

theorem step0 (xs:List (Nat×Nat)):CompleteStep (w0 xs) (w1 xs):=by
  have P:Walk (initial 1) (decode 1 10) [10,4,9] [1,5,14]:=
    check_sound _ _ _ _ [decode 1 20,decode 1 15,decode 1 10] (by decide)
  refine ⟨1,decode 1 10,[1,5,14]++tape middle xs,by decide,appendWalk P (grow_tape xs),?_,?_,?_⟩
  · change Terminal (decode 1 10) (some 10);decide
  · have h:terminalExtra (decode 1 10) (some 10)=some 0:=by decide
    simp [w0,w1,h]
  · change terminalCenter (decode 1 10) (some 10)=none;decide

theorem step1 (xs:List (Nat×Nat)):CompleteStep (w1 xs) (w2 xs):=by
  have P:Walk (initial 0) (decode 0 20) [1,5,14] [2,11,8]:=
    check_sound _ _ _ _ [decode 0 0,decode 0 10,decode 0 20] (by decide)
  have S:Walk (decode 0 20) (decode 0 0) [0] [1]:=
    check_sound _ _ _ _ [decode 0 0] (by decide)
  refine ⟨0,decode 0 0,[2,11,8]++tape target xs++[1],by decide,
    appendWalk (appendWalk P (flat_tape xs)) S,?_,?_,?_⟩
  · change Terminal (decode 0 0) none;decide
  · have h:terminalExtra (decode 0 0) none=none:=by decide
    simp [w1,w2,h]
  · change terminalCenter (decode 0 0) none=none;decide

theorem actual_safe (xs:List (Nat×Nat)):
    ∃ n,0<n∧Realizes n (w0 xs)∧Realizes (Lychrel196.step n) (w1 xs)∧
      Realizes (Lychrel196.step (Lychrel196.step n)) (w2 xs)∧
      ¬Lychrel196.Palindrome (Lychrel196.step n)∧
      ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step n))∧
      ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step (Lychrel196.step n))):=by
  obtain ⟨n,hn,h0⟩:=complete_numeric_realization (step0 xs)
  have h1:=complete_numeric_step (step0 xs) n h0
  have h2:=complete_numeric_step (step1 xs) _ h1
  refine ⟨n,hn,h0,h1,h2,?_,?_,?_⟩
  · exact real_high_head_safe n _ h0 ⟨10,by simp [w0],by decide⟩ (by simp [w0])
  · exact real_high_head_safe _ _ h1 ⟨14,by simp [w1],by decide⟩ (by simp [w1])
  · exact real_high_head_safe _ _ h2 ⟨11,by simp [w2],by decide⟩ (by simp [w2])

#print axioms step0
#print axioms step1
#print axioms actual_safe
end Fusion196.AlternatingMarkerAliasActual
