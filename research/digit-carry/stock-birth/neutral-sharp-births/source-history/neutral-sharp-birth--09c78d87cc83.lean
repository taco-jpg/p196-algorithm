import NestedZeroGluing
namespace Fusion196.NeutralSharpBirth
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily Fusion196.BlockCutMacro Fusion196.NestedZeroGluing
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.MultiwallCutMacro (segment)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def phases:List Phase:=[⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>99999400000",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDD000000",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999999900000",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D000000000000000",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<8BBBBBBB00000",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFCWWWWWWL00000",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547;ABBBBBB90000",some 0,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND000:NNNNNNNDD0000",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<8BBBBBBB99999",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFCWWWWWWWNNNNN",1⟩]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def cuts:List (Nat×Nat):=[(55,1),(61,1)]
def param (u v i:Nat):Nat:=if i=55 then u else if i=61 then v else 0
def row (t u v:Nat):Word:=word (phase t) (param u v) cuts
theorem valid0:Valid (phase 0) (phase 1) cuts:=by decide +kernel
theorem clock0 (u v:Nat):ClockStep 0 (row 0 u v) (row 1 u v):=block_clock_of_valid _ _ _ _ valid0
theorem valid1:Valid (phase 1) (phase 2) cuts:=by decide +kernel
theorem clock1 (u v:Nat):ClockStep 0 (row 1 u v) (row 2 u v):=block_clock_of_valid _ _ _ _ valid1
theorem valid2:Valid (phase 2) (phase 3) cuts:=by decide +kernel
theorem clock2 (u v:Nat):ClockStep 1 (row 2 u v) (row 3 u v):=block_clock_of_valid _ _ _ _ valid2
theorem valid4:Valid (phase 4) (phase 3) cuts:=by decide +kernel
theorem clock4 (u v:Nat):ClockStep 1 (row 4 u v) (row 3 u v):=block_clock_of_valid _ _ _ _ valid4
theorem high0 (u v:Nat):SafeWord (row 0 u v):=by
  exact ⟨17,List.mem_append_left _ (List.mem_append_left _ (by decide +kernel : 17∈segment (phase 0) 0 55)),by decide,by decide⟩
theorem high1 (u v:Nat):SafeWord (row 1 u v):=by
  exact ⟨16,List.mem_append_left _ (List.mem_append_left _ (by decide +kernel : 16∈segment (phase 1) 0 55)),by decide,by decide⟩
theorem high2 (u v:Nat):SafeWord (row 2 u v):=by
  exact ⟨10,List.mem_append_left _ (List.mem_append_left _ (by decide +kernel : 10∈segment (phase 2) 0 55)),by decide,by decide⟩
theorem high3 (u v:Nat):SafeWord (row 3 u v):=by
  exact ⟨10,List.mem_append_left _ (List.mem_append_left _ (by decide +kernel : 10∈segment (phase 3) 0 55)),by decide,by decide⟩
theorem high4 (u v:Nat):SafeWord (row 4 u v):=by
  exact ⟨10,List.mem_append_left _ (List.mem_append_left _ (by decide +kernel : 10∈segment (phase 4) 0 55)),by decide,by decide⟩
theorem birth (u v:Nat):SafeClockPath [0,0,1] (row 0 u v) (row 3 u v):=by
  exact SafeClockPath.cons (by decide) (high0 u v) (clock0 u v)
    (SafeClockPath.cons (by decide) (high1 u v) (clock1 u v)
      (SafeClockPath.cons (by decide) (high2 u v) (clock2 u v)
        (SafeClockPath.nil _ (high3 u v))))
theorem folded_coalescence (u v:Nat):ClockStep 1 (row 2 u v) (row 3 u v)∧
    ClockStep 1 (row 4 u v) (row 3 u v):=⟨clock2 u v,clock4 u v⟩
theorem copies_rep (n k x:Nat):copies (List.replicate n x) k=List.replicate (n*k) x:=by
  induction k with
  |zero=>rfl
  |succ k ih=>simp only [copies,ih,List.replicate_append_replicate,Nat.mul_succ,Nat.add_comm]
theorem repJoin (a b x:Nat)(s:List Nat):List.replicate a x++(List.replicate b x++s)=List.replicate (a+b) x++s:=by rw [←List.append_assoc,List.replicate_append_replicate]
def C0:List Nat:=[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14]
def D0:List Nat:=[4]
theorem shape0 (u v:Nat):row 0 u v=⟨C0++List.replicate (u+5) 9++D0++List.replicate (v+5) 0,none⟩:=by
  change (⟨(C0++List.replicate 2 9)++copies (List.replicate 1 9) u++((List.replicate 3 9++D0++List.replicate 2 0)++copies (List.replicate 1 0) v++List.replicate 3 0),none⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 2+u+3=u+5 by omega,show 2+v+3=v+5 by omega]
def C1:List Nat:=[5,2,3,3,3,16,9,7,18,6,0,1,5,8,13,9,18,12,12,8,12,8,17,9,6,18,9,2,5,3,2,13,10,5,15,8,4,0,1,4,8,3,3,7,12,13,9,6,10,6,6,4]
def D1:List Nat:=[]
theorem shape1 (u v:Nat):row 1 u v=⟨C1++List.replicate (u+7) 9++D1++List.replicate (v+5) 0,none⟩:=by
  change (⟨(C1++List.replicate 3 9)++copies (List.replicate 1 9) u++((List.replicate 4 9++D1++List.replicate 2 0)++copies (List.replicate 1 0) v++List.replicate 3 0),none⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 3+u+4=u+7 by omega,show 2+v+3=v+5 by omega]
def C2:List Nat:=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,8]
def D2:List Nat:=[]
theorem shape2 (u v:Nat):row 2 u v=⟨C2++List.replicate (u+7) 18++D2++List.replicate (v+5) 0,none⟩:=by
  change (⟨(C2++List.replicate 3 18)++copies (List.replicate 1 18) u++((List.replicate 4 18++D2++List.replicate 2 0)++copies (List.replicate 1 0) v++List.replicate 3 0),none⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 3+u+4=u+7 by omega,show 2+v+3=v+5 by omega]
def C4:List Nat:=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,8]
def D4:List Nat:=[]
theorem shape4 (u v:Nat):row 4 u v=⟨C4++List.replicate (u+7) 18++D4++List.replicate (v+5) 9,none⟩:=by
  change (⟨(C4++List.replicate 3 18)++copies (List.replicate 1 18) u++((List.replicate 4 18++D4++List.replicate 2 9)++copies (List.replicate 1 9) v++List.replicate 3 9),none⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 3+u+4=u+7 by omega,show 2+v+3=v+5 by omega]
theorem neutral_cap:(C0.sum%9=5)∧(C1.sum%9=0)∧(C2.sum%9=0)∧(C4=C2):=by decide +kernel
#print axioms birth
#print axioms folded_coalescence
#print axioms shape0
#print axioms shape2
#print axioms shape4
#print axioms neutral_cap
end Fusion196.NeutralSharpBirth
