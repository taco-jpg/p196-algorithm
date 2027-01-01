import NeutralSwitchOriginal31

namespace Fusion196.AntiResetDualNine
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option Elab.async false

def SafeWord (w:Word):Prop:=∃q,q∈w.pairs∧9<q∧q≠11

def row0 (m n:Nat):Word:=⟨[16,18]++copies [3,12,9,6,6,0,2,9,16,18] m++[3,12,9,6,15]++copies [0,2,9,16,18,12,12,9,6,15] n++[0,2],none⟩
def row1 (m n:Nat):Word:=⟨[7,16]++copies [12,6,2,16,12,6,2,12,6,16] m++[12,6,2,16,12]++copies [6,2,12,6,16,12,6,2,16,12] n++[6,2],some 4⟩
def row2 (m n:Nat):Word:=⟨[15,13]++copies [5,13,5,13,5,13,5,4,14,13] m++[5,13,5,13,5]++copies [13,5,4,14,13,5,13,5,13,5] n++[13,4],some 8⟩
def row3 (m n:Nat):Word:=⟨[6,10]++copies [9,9,9,9,9,9,9,9,9,9] m++[9,9,9,9,9]++copies [9,9,9,9,9,9,9,9,9,9] n++[9,8,12],none⟩

theorem step0 (m n:Nat):CompleteStep (row0 m n) (row1 m n):=by
  have hp:Walk (⟨1,0,1,1,false⟩:State) (⟨1,1,0,8,true⟩:State) [16,18] [7,16]:=(Walk.cons (s:=(⟨1,0,1,1,false⟩:State)) (t:=(⟨1,1,1,7,true⟩:State)) (x:=16) (by decide +kernel) (Walk.cons (s:=(⟨1,1,1,7,true⟩:State)) (t:=(⟨1,1,0,8,true⟩:State)) (x:=18) (by decide +kernel) (Walk.nil (⟨1,1,0,8,true⟩:State))))
  have hl:Walk (⟨1,1,0,8,true⟩:State) (⟨1,1,0,8,true⟩:State) [3,12,9,6,6,0,2,9,16,18] [12,6,2,16,12,6,2,12,6,16]:=(Walk.cons (s:=(⟨1,1,0,8,true⟩:State)) (t:=(⟨1,0,1,4,true⟩:State)) (x:=3) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,4,true⟩:State)) (t:=(⟨1,1,0,2,true⟩:State)) (x:=12) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,2,true⟩:State)) (t:=(⟨1,1,0,9,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,9,true⟩:State)) (t:=(⟨1,0,0,6,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,6,true⟩:State)) (t:=(⟨1,0,0,6,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,6,true⟩:State)) (t:=(⟨1,0,0,0,true⟩:State)) (x:=0) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,0,true⟩:State)) (t:=(⟨1,0,1,3,true⟩:State)) (x:=2) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,3,true⟩:State)) (t:=(⟨1,0,1,0,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,0,true⟩:State)) (t:=(⟨1,1,1,7,true⟩:State)) (x:=16) (by decide +kernel) (Walk.cons (s:=(⟨1,1,1,7,true⟩:State)) (t:=(⟨1,1,0,8,true⟩:State)) (x:=18) (by decide +kernel) (Walk.nil (⟨1,1,0,8,true⟩:State))))))))))))
  have hm:Walk (⟨1,1,0,8,true⟩:State) (⟨1,1,0,5,true⟩:State) [3,12,9,6,15] [12,6,2,16,12]:=(Walk.cons (s:=(⟨1,1,0,8,true⟩:State)) (t:=(⟨1,0,1,4,true⟩:State)) (x:=3) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,4,true⟩:State)) (t:=(⟨1,1,0,2,true⟩:State)) (x:=12) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,2,true⟩:State)) (t:=(⟨1,1,0,9,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,9,true⟩:State)) (t:=(⟨1,0,1,7,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,7,true⟩:State)) (t:=(⟨1,1,0,5,true⟩:State)) (x:=15) (by decide +kernel) (Walk.nil (⟨1,1,0,5,true⟩:State)))))))
  have hr:Walk (⟨1,1,0,5,true⟩:State) (⟨1,1,0,5,true⟩:State) [0,2,9,16,18,12,12,9,6,15] [6,2,12,6,16,12,6,2,16,12]:=(Walk.cons (s:=(⟨1,1,0,5,true⟩:State)) (t:=(⟨1,0,0,0,true⟩:State)) (x:=0) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,0,true⟩:State)) (t:=(⟨1,0,1,3,true⟩:State)) (x:=2) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,3,true⟩:State)) (t:=(⟨1,0,1,0,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,0,true⟩:State)) (t:=(⟨1,1,1,7,true⟩:State)) (x:=16) (by decide +kernel) (Walk.cons (s:=(⟨1,1,1,7,true⟩:State)) (t:=(⟨1,1,1,9,true⟩:State)) (x:=18) (by decide +kernel) (Walk.cons (s:=(⟨1,1,1,9,true⟩:State)) (t:=(⟨1,1,1,3,true⟩:State)) (x:=12) (by decide +kernel) (Walk.cons (s:=(⟨1,1,1,3,true⟩:State)) (t:=(⟨1,1,0,2,true⟩:State)) (x:=12) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,2,true⟩:State)) (t:=(⟨1,1,0,9,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,9,true⟩:State)) (t:=(⟨1,0,1,7,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,7,true⟩:State)) (t:=(⟨1,1,0,5,true⟩:State)) (x:=15) (by decide +kernel) (Walk.nil (⟨1,1,0,5,true⟩:State))))))))))))
  have hs:Walk (⟨1,1,0,5,true⟩:State) (⟨1,0,0,2,true⟩:State) [0,2] [6,2]:=(Walk.cons (s:=(⟨1,1,0,5,true⟩:State)) (t:=(⟨1,0,0,0,true⟩:State)) (x:=0) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,0,true⟩:State)) (t:=(⟨1,0,0,2,true⟩:State)) (x:=2) (by decide +kernel) (Walk.nil (⟨1,0,0,2,true⟩:State))))
  refine ⟨1,(⟨1,0,0,2,true⟩:State),[7,16]++copies [12,6,2,16,12,6,2,12,6,16] m++[12,6,2,16,12]++copies [6,2,12,6,16,12,6,2,16,12] n++[6,2],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk (appendWalk (appendWalk hp (repeatWalk hl m)) hm) (repeatWalk hr n)) hs
  · change Terminal (⟨1,0,0,2,true⟩:State) (none)
    decide
  · simp only [row0,row1,terminalExtra,List.append_assoc]
    rfl
  · change terminalCenter (⟨1,0,0,2,true⟩:State) (none)=(some 4)
    decide

theorem step1 (m n:Nat):CompleteStep (row1 m n) (row2 m n):=by
  have hp:Walk (⟨0,0,0,-1,false⟩:State) (⟨0,1,1,-1,true⟩:State) [7,16] [15,13]:=(Walk.cons (s:=(⟨0,0,0,-1,false⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=7) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,1,-1,true⟩:State)) (x:=16) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State))))
  have hl:Walk (⟨0,1,1,-1,true⟩:State) (⟨0,1,1,-1,true⟩:State) [12,6,2,16,12,6,2,12,6,16] [5,13,5,13,5,13,5,4,14,13]:=(Walk.cons (s:=(⟨0,1,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=12) (by decide +kernel) (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=2) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,1,-1,true⟩:State)) (x:=16) (by decide +kernel) (Walk.cons (s:=(⟨0,1,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=12) (by decide +kernel) (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=2) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=12) (by decide +kernel) (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,1,-1,true⟩:State)) (x:=16) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State))))))))))))
  have hm:Walk (⟨0,1,1,-1,true⟩:State) (⟨0,1,0,-1,true⟩:State) [12,6,2,16,12] [5,13,5,13,5]:=(Walk.cons (s:=(⟨0,1,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=12) (by decide +kernel) (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=2) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,1,-1,true⟩:State)) (x:=16) (by decide +kernel) (Walk.cons (s:=(⟨0,1,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=12) (by decide +kernel) (Walk.nil (⟨0,1,0,-1,true⟩:State)))))))
  have hr:Walk (⟨0,1,0,-1,true⟩:State) (⟨0,1,0,-1,true⟩:State) [6,2,12,6,16,12,6,2,16,12] [13,5,4,14,13,5,13,5,13,5]:=(Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=2) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=12) (by decide +kernel) (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,1,-1,true⟩:State)) (x:=16) (by decide +kernel) (Walk.cons (s:=(⟨0,1,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=12) (by decide +kernel) (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=2) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,1,-1,true⟩:State)) (x:=16) (by decide +kernel) (Walk.cons (s:=(⟨0,1,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=12) (by decide +kernel) (Walk.nil (⟨0,1,0,-1,true⟩:State))))))))))))
  have hs:Walk (⟨0,1,0,-1,true⟩:State) (⟨0,0,0,-1,true⟩:State) [6,2] [13,4]:=(Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=2) (by decide +kernel) (Walk.nil (⟨0,0,0,-1,true⟩:State))))
  refine ⟨0,(⟨0,0,0,-1,true⟩:State),[15,13]++copies [5,13,5,13,5,13,5,4,14,13] m++[5,13,5,13,5]++copies [13,5,4,14,13,5,13,5,13,5] n++[13,4],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk (appendWalk (appendWalk hp (repeatWalk hl m)) hm) (repeatWalk hr n)) hs
  · change Terminal (⟨0,0,0,-1,true⟩:State) (some 4)
    decide
  · simp only [row1,row2,terminalExtra,List.append_assoc]
    rfl
  · change terminalCenter (⟨0,0,0,-1,true⟩:State) (some 4)=(some 8)
    decide

theorem step2 (m n:Nat):CompleteStep (row2 m n) (row3 m n):=by
  have hp:Walk (⟨1,0,1,1,false⟩:State) (⟨1,1,0,3,true⟩:State) [15,13] [6,10]:=(Walk.cons (s:=(⟨1,0,1,1,false⟩:State)) (t:=(⟨1,1,1,6,true⟩:State)) (x:=15) (by decide +kernel) (Walk.cons (s:=(⟨1,1,1,6,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.nil (⟨1,1,0,3,true⟩:State))))
  have hl:Walk (⟨1,1,0,3,true⟩:State) (⟨1,1,0,3,true⟩:State) [5,13,5,13,5,13,5,4,14,13] [9,9,9,9,9,9,9,9,9,9]:=(Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,1,6,true⟩:State)) (x:=5) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,6,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,1,6,true⟩:State)) (x:=5) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,6,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,1,6,true⟩:State)) (x:=5) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,6,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,0,5,true⟩:State)) (x:=5) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,5,true⟩:State)) (t:=(⟨1,0,1,5,true⟩:State)) (x:=4) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,5,true⟩:State)) (t:=(⟨1,1,1,5,true⟩:State)) (x:=14) (by decide +kernel) (Walk.cons (s:=(⟨1,1,1,5,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.nil (⟨1,1,0,3,true⟩:State))))))))))))
  have hm:Walk (⟨1,1,0,3,true⟩:State) (⟨1,0,1,6,true⟩:State) [5,13,5,13,5] [9,9,9,9,9]:=(Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,1,6,true⟩:State)) (x:=5) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,6,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,1,6,true⟩:State)) (x:=5) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,6,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,1,6,true⟩:State)) (x:=5) (by decide +kernel) (Walk.nil (⟨1,0,1,6,true⟩:State)))))))
  have hr:Walk (⟨1,0,1,6,true⟩:State) (⟨1,0,1,6,true⟩:State) [13,5,4,14,13,5,13,5,13,5] [9,9,9,9,9,9,9,9,9,9]:=(Walk.cons (s:=(⟨1,0,1,6,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,0,5,true⟩:State)) (x:=5) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,5,true⟩:State)) (t:=(⟨1,0,1,5,true⟩:State)) (x:=4) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,5,true⟩:State)) (t:=(⟨1,1,1,5,true⟩:State)) (x:=14) (by decide +kernel) (Walk.cons (s:=(⟨1,1,1,5,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,1,6,true⟩:State)) (x:=5) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,6,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,1,6,true⟩:State)) (x:=5) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,6,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,1,6,true⟩:State)) (x:=5) (by decide +kernel) (Walk.nil (⟨1,0,1,6,true⟩:State))))))))))))
  have hs:Walk (⟨1,0,1,6,true⟩:State) (⟨1,0,0,4,true⟩:State) [13,4] [9,8]:=(Walk.cons (s:=(⟨1,0,1,6,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,0,4,true⟩:State)) (x:=4) (by decide +kernel) (Walk.nil (⟨1,0,0,4,true⟩:State))))
  refine ⟨1,(⟨1,0,0,4,true⟩:State),[6,10]++copies [9,9,9,9,9,9,9,9,9,9] m++[9,9,9,9,9]++copies [9,9,9,9,9,9,9,9,9,9] n++[9,8],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk (appendWalk (appendWalk hp (repeatWalk hl m)) hm) (repeatWalk hr n)) hs
  · change Terminal (⟨1,0,0,4,true⟩:State) (some 8)
    decide
  · simp only [row2,row3,terminalExtra,List.append_assoc]
    rfl
  · change terminalCenter (⟨1,0,0,4,true⟩:State) (some 8)=(none)
    decide

theorem safe0 (m n:Nat):SafeWord (row0 m n):=by
  exact ⟨16,by simp [row0],by decide,by decide⟩

theorem safe1 (m n:Nat):SafeWord (row1 m n):=by
  exact ⟨16,by simp [row1],by decide,by decide⟩

theorem safe2 (m n:Nat):SafeWord (row2 m n):=by
  exact ⟨15,by simp [row2],by decide,by decide⟩

theorem safe3 (m n:Nat):SafeWord (row3 m n):=by
  exact ⟨10,by simp [row3],by decide,by decide⟩

theorem dual_nine (m n:Nat):
    CompleteStep (row0 m n) (row1 m n) ∧ CompleteStep (row1 m n) (row2 m n) ∧
    CompleteStep (row2 m n) (row3 m n) ∧ SafeWord (row0 m n) ∧
    SafeWord (row1 m n) ∧ SafeWord (row2 m n) ∧ SafeWord (row3 m n):=
  ⟨step0 m n,step1 m n,step2 m n,safe0 m n,safe1 m n,safe2 m n,safe3 m n⟩

theorem copies_ten (n:Nat):copies [9,9,9,9,9,9,9,9,9,9] n=List.replicate (10*n) 9:=by
  induction n with
  |zero=>rfl
  |succ n ih=>
    rw [copies,ih]
    change List.replicate 10 9++List.replicate (10*n) 9=List.replicate (10*(n+1)) 9
    rw [List.replicate_append_replicate]
    congr 1
    omega

theorem target_shape (m n:Nat):row3 m n=⟨[6,10]++List.replicate (10*m+10*n+6) 9++[8,12],none⟩:=by
  unfold row3
  rw [copies_ten,copies_ten]
  congr 1
  rw [show ([9,9,9,9,9]:List Nat)=List.replicate 5 9 by rfl,show ([9,8,12]:List Nat)=List.replicate 1 9++[8,12] by rfl]
  have h:(List.replicate (10*m) 9++List.replicate 5 9++List.replicate (10*n) 9++List.replicate 1 9)=List.replicate (10*m+10*n+6) 9:=by
    simp only [List.replicate_append_replicate]
    congr 1
    omega
  have hh:=congrArg (fun x:List Nat=>[6,10]++x++[8,12]) h
  dsimp only at hh
  simp only [List.append_assoc] at hh ⊢
  exact hh

#print axioms dual_nine
#print axioms target_shape
end Fusion196.AntiResetDualNine
