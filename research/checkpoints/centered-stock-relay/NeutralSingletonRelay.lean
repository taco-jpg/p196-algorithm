import SingletonRelay

namespace Fusion196.NeutralSingletonRelay
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase repSum)
open Fusion196.MultiwallCutMacro
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases : List Phase := [
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<464667499999>",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND000000::::::N",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>9999999",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNNNNNNNNN",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B56:0000000",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5AD0000000",1⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def cuts:List Nat:=[54,112,170]
def param (u v w i:Nat):Nat:=if i=54 then u else if i=112 then v else if i=170 then w else 0
def row (t u v w:Nat):Word:=word (phase t) (param u v w) cuts
theorem valid0 : Valid (phase 0) (phase 1) cuts:=by decide +kernel
theorem valid1 : Valid (phase 1) (phase 2) cuts:=by decide +kernel
theorem step0 (u v w:Nat):CompleteStep (row 0 u v w) (row 1 u v w):=step_of_valid _ _ _ _ valid0
theorem step1 (u v w:Nat):CompleteStep (row 1 u v w) (row 2 u v w):=step_of_valid _ _ _ _ valid1
def A0:List Nat:=[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14]
def B0:List Nat:=[4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,17,7,16]
def C0:List Nat:=[16,7,17,17,7,1,4,15,9,15,18,18,6,5,2,14,9,12,12,14,12,14,10,4,6,0,4,18,6,7,18,2,4,6,11,14,16,18,18,6,15,7,7,15,12,12,4,6,4,6,6,7,4]
def D0:List Nat:=[14]
theorem shape0 (u v w:Nat):
    row 0 u v w=⟨A0++List.replicate (u+5) 9++B0++List.replicate (v+5) 18++C0++List.replicate (w+5) 9++D0,none⟩:=by
  change (⟨(A0++List.replicate 1 9)++List.replicate u 9++
    ((List.replicate 4 9++B0++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C0++List.replicate 1 9)++List.replicate w 9++
    (List.replicate 4 9++D0))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 1+u+4=u+5 by omega,show 1+v+4=v+5 by omega,show 1+w+4=w+5 by omega]

def A1:List Nat:=[5,2,3,3,3,16,9,7,18,6,0,1,5,8,13,9,18,12,12,8,12,8,17,9,6,18,9,2,5,3,2,13,10,5,15,8,4,0,1,4,8,3,3,7,12,13,9,6,10,6,6,4]
def B1:List Nat:=[14,12,12,8,12,9,5,6,11,15,15,10,14,17,18,14,10,3,13,8,5,16,15,13,16,9,0,12,9,1,10,6,10,6,6,0,9,5,10,13,17,18,12,0,11,9,2,15,15,15,16,13]
def C1:List Nat:=[13,16,15,15,15,2,9,11,0,12,18,17,13,10,5,9,0,6,6,10,6,10,1,9,12,0,9,16,13,15,16,5,8,13,3,10,14,18,17,14,10,15,15,11,6,5,9,12,8,12,12,14]
def D1:List Nat:=[]
theorem shape1 (u v w:Nat):
    row 1 u v w=⟨A1++List.replicate (u+7) 9++B1++List.replicate (v+5) 18++C1++List.replicate (w+7) 9,none⟩:=by
  change (⟨(A1++List.replicate 2 9)++List.replicate u 9++
    ((List.replicate 5 9++B1++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C1++List.replicate 2 9)++List.replicate w 9++
    (List.replicate 5 9))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 2+u+5=u+7 by omega,show 1+v+4=v+5 by omega,show 2+w+5=w+7 by omega]

def A2:List Nat:=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
def B2:List Nat:=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
def C2:List Nat:=[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6,10]
def D2:List Nat:=[]
theorem shape2 (u v w:Nat):
    row 2 u v w=⟨A2++List.replicate (u+9) 9++B2++List.replicate (v+5) 18++C2++List.replicate (w+7) 0,none⟩:=by
  change (⟨(A2++List.replicate 3 9)++List.replicate u 9++
    ((List.replicate 6 9++B2++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C2++List.replicate 2 0)++List.replicate w 0++
    (List.replicate 5 0))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 3+u+6=u+9 by omega,show 1+v+4=v+5 by omega,show 2+w+5=w+7 by omega]

theorem neutral : (C0.sum+D0.sum)%9=0 ∧ C1.sum%9=0 ∧ C2.sum%9=0:=by decide +kernel
theorem relay_complement : C2=(A2.map (fun x=>18-x))++[10]:=by decide +kernel
#print axioms step0
#print axioms step1
#print axioms shape0
#print axioms shape1
#print axioms shape2
#print axioms neutral
#print axioms relay_complement
end Fusion196.NeutralSingletonRelay
