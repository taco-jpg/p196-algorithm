import SingletonRelay
namespace Fusion196.P29NeutralOddRelay
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase repSum)
open Fusion196.MultiwallCutMacro
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases:List Phase:=[
⟨"13775579<;3263?727;<;546>994499999>>994<>=767;@;3?<@?769;==;;?ABBBBBA?;;==;967?@<?3;@;767=><499>>9999944>",some 16,"0000000::ND000:D00:NND00:DDD0::::::NDDD:NND00:NND:NNND0::NNNNNNNNNNNNNNNNNNDD0:NNND:NND00:NND:::NDDDDDD0:N",0⟩,
⟨"26>>::?95374<7:?4?363;8=89999999999999:5:7?<?3>38;6>;?=938844<@BBBBB@<448839=?;>6;83>3?<?7:5:999999999999",some 14,"00:NNNNDD000:D:ND:D00:D:D::::::::::::::D:D:NND:D0:D:NNNDD0000:NNNNNNNND0000::NNND:D0:D:NND:D:NNNNNNNNNNNNN",0⟩,
⟨"4=9:22;9;6>94@1;::7<72B6B99999999999990<0@;6;887A2>94<797@@895>BBBBB>598@@797<49>2A788;6;@0<1000000000000",some 10,"0:NND0:NND:DD:D:NND:D0:D:DDDDDDDDDDDDDD:D:ND:D00:D:DD:D00:ND00:NNNNNND00:ND00:D::D:D00:D:ND:D000000000000:",0⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def cuts:List Nat:=[30,64,98]
def param (u v w i:Nat):Nat:=if i=30 then u else if i=64 then v else if i=98 then w else 0
def row (t u v w:Nat):Word:=word (phase t) (param u v w) cuts
theorem valid0:Valid (phase 0) (phase 1) cuts:=by decide +kernel
theorem valid1:Valid (phase 1) (phase 2) cuts:=by decide +kernel
theorem step0 (u v w:Nat):CompleteStep (row 0 u v w) (row 1 u v w):=step_of_valid _ _ _ _ valid0
theorem step1 (u v w:Nat):CompleteStep (row 1 u v w) (row 2 u v w):=step_of_valid _ _ _ _ valid1
def A0:List Nat:=[1,3,7,7,5,5,7,9,12,11,3,2,6,3,15,7,2,7,11,12,11,5,4,6,14,9,9,4,4]
def B0:List Nat:=[14,14,9,9,4,12,14,13,7,6,7,11,16,11,3,15,12,16,15,7,6,9,11,13,13,11,11,15,17]
def C0:List Nat:=[17,15,11,11,13,13,11,9,6,7,15,16,12,15,3,11,16,11,7,6,7,13,14,12,4,9,9,14,14]
def D0:List Nat:=[4,4,14]
theorem shape0 (u v w:Nat):
    row 0 u v w=⟨A0++List.replicate (u+5) 9++B0++List.replicate (v+5) 18++C0++List.replicate (w+5) 9++D0,some 16⟩:=by
  change (⟨(A0++List.replicate 1 9)++List.replicate u 9++
    ((List.replicate 4 9++B0++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C0++List.replicate 1 9)++List.replicate w 9++
    (List.replicate 4 9++D0))),some 16⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 1+u+4=u+5 by omega,show 1+v+4=v+5 by omega,show 1+w+4=w+5 by omega]

def A1:List Nat:=[2,6,14,14,10,10,15,9,5,3,7,4,12,7,10,15,4,15,3,6,3,11,8,13,8]
def B1:List Nat:=[10,5,10,7,15,12,15,3,14,3,8,11,6,14,11,15,13,9,3,8,8,4,4,12,16]
def C1:List Nat:=[16,12,4,4,8,8,3,9,13,15,11,14,6,11,8,3,14,3,15,12,15,7,10,5,10]
def D1:List Nat:=[]
theorem shape1 (u v w:Nat):
    row 1 u v w=⟨A1++List.replicate (u+13) 9++B1++List.replicate (v+5) 18++C1++List.replicate (w+12) 9,some 14⟩:=by
  change (⟨(A1++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B1++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C1++List.replicate 5 9)++List.replicate w 9++
    (List.replicate 7 9))),some 14⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 5+w+7=w+12 by omega]

def A2:List Nat:=[4,13,9,10,2,2,11,9,11,6,14,9,4,16,1,11,10,10,7,12,7,2,18,6,18]
def B2:List Nat:=[0,12,0,16,11,6,11,8,8,7,17,2,14,9,4,12,7,9,7,16,16,8,9,5,14]
def C2:List Nat:=[14,5,9,8,16,16,7,9,7,12,4,9,14,2,17,7,8,8,11,6,11,16,0,12,1]
def D2:List Nat:=[]
theorem shape2 (u v w:Nat):
    row 2 u v w=⟨A2++List.replicate (u+13) 9++B2++List.replicate (v+5) 18++C2++List.replicate (w+12) 0,some 10⟩:=by
  change (⟨(A2++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B2++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C2++List.replicate 5 0)++List.replicate w 0++
    (List.replicate 7 0))),some 10⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 5+w+7=w+12 by omega]

theorem neutral : (C0.sum+D0.sum+8)%9=0 ∧ (C1.sum+D1.sum+7)%9=0 ∧ (C2.sum+D2.sum+5)%9=0:=by decide +kernel
#print axioms step0
#print axioms step1
#print axioms shape0
#print axioms shape1
#print axioms shape2
#print axioms neutral
end Fusion196.P29NeutralOddRelay
