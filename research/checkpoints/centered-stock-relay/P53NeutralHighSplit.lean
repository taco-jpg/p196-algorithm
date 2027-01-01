import SingletonRelay
namespace Fusion196.P53NeutralHighSplit
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase repSum)
open Fusion196.MultiwallCutMacro
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases:List Phase:=[
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBA=7698:?7<428B469:;@:6=14;945898>9:B?==81=67428>>82549999983A?BB05B19<884@>0270A2;>09>>ABB4019643B;2@@=;B948<499999>6:>907522@70?><9AB>001449B47@1B;@B429;074A0=B0031?:99999",none,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNND000:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D0000:ND0000000000:NNND0:D::D00:ND000:D:ND::NNNND000000:ND:NNNNDD0:D::::::D:NDD0000:D0:NNNNNND0000::D0:D:NNND0::D00:D:ND000:NNNNNNN",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>89999999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBBB@7?<BA1;@494A@9=914>1>639299:@BA902B<87A36=>84A99A4:8BBBBB@7?<BA1;@494A@9=914>1>639299:@BA902B<87A36=>84A99A4:999998>1991>:45<?1;:60@B9102899@9?<4A4>A95921>9>27A1063;200000",none,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D::::::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNNND:NNND:ND00:NNNDD0:D:D000:::NNNDD0:ND0:D0:ND0:NNND:D:NNNNND:NNND:ND00:NNNDD0:D:D000:::NNNDD0:ND0:D0:ND0:NNND:DDDDDD:D000:ND0:ND:ND0:NDD000:::NNND:D:NDD000:NND0:D000:D000000",0⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def cuts:List Nat:=[54,112,170,227,284]
def param (u v w z k i:Nat):Nat:=if i=54 then u else if i=112 then v else if i=170 then w else if i=227 then z else if i=284 then k else 0
def row (t u v w z k:Nat):Word:=word (phase t) (param u v w z k) cuts
theorem valid0:Valid (phase 0) (phase 1) cuts:=by decide +kernel
theorem step0 (u v w z k:Nat):CompleteStep (row 0 u v w z k) (row 1 u v w z k):=step_of_valid _ _ _ _ valid0
def A0:List Nat:=[1,5,11,12,9,10,8,3,11,6,14,16,10,0,14,12,9,8,7,2,8,12,5,17,14,7,9,14,13,10,9,10,4,9,8,0,3,5,5,10,17,5,12,11,14,16,10,4,4,10,16,13,14]
def B0:List Nat:=[4,5,2,8,14,14,8,2,4,7,6,13,1,8,13,13,15,18,10,9,14,8,9,8,5,4,9,11,4,1,13,6,10,16,11,10,9,6,4,18,8,2,4,12,7,15,10,8,9,6,7,13,17]
def C0:List Nat:=[17,13,7,6,9,8,10,15,7,12,4,2,8,18,4,6,9,10,11,16,10,6,13,1,4,11,9,4,5,8,9,8,14,9,10,18,15,13,13,8,1,13,6,7,4,2,8,14,14,8,2,5,4]
def D0:List Nat:=[8,3,17,15,18,18,0,5,18,1,9,12,8,8,4,16,14,0,2,7,0,17,2,11,14,0,9,14,14,17,18,18,4,0,1,9,6,4,3,18,11,2,16,16,13,11,18,9,4,8,12,4]
def E0:List Nat:=[14,6,10,14,9,0,7,5,2,2,16,7,0,15,14,12,9,17,18,14,0,0,1,4,4,9,18,4,7,16,1,18,11,16,18,4,2,9,11,0,7,4,17,0,13,18,0,0,3,1,15,10]
def F0:List Nat:=[]
theorem shape0 (u v w z k:Nat):
    row 0 u v w z k=⟨A0++List.replicate (u+5) 9++B0++List.replicate (v+5) 18++C0++List.replicate (w+5) 9++D0++List.replicate (z+5) 9++E0++List.replicate (k+5) 9,none⟩:=by
  change (⟨(A0++List.replicate 1 9)++List.replicate u 9++((List.replicate 4 9++B0++List.replicate 1 18)++List.replicate v 18++((List.replicate 4 18++C0++List.replicate 1 9)++List.replicate w 9++((List.replicate 4 9++D0++List.replicate 1 9)++List.replicate z 9++((List.replicate 4 9++E0++List.replicate 1 9)++List.replicate k 9++(List.replicate 4 9))))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 1+u+4=u+5 by omega,show 1+v+4=v+5 by omega,show 1+w+4=w+5 by omega,show 1+z+4=z+5 by omega,show 1+k+4=k+5 by omega]

def A1:List Nat:=[2,11,3,6,0,1,17,7,2,14,9,14,1,2,9,5,9,17,14,4,17,4,12,15,9,16,9,9,8,2,0,1,9,18,16,0,6,10,11,1,15,12,5,4,10,14,1,9,9,1,14,8]
def B1:List Nat:=[10,4,17,9,9,17,4,8,14,13,6,3,17,7,8,12,18,2,0,9,17,18,16,10,9,9,2,9,3,6,14,1,14,4,1,9,13,9,16,17,4,9,4,16,11,1,17,18,12,15,7,16]
def C1:List Nat:=[16,7,15,12,18,17,1,11,16,4,9,4,17,16,9,13,9,1,4,14,1,14,6,3,9,2,9,9,10,16,18,17,9,0,2,18,12,8,7,17,3,6,13,14,8,4,17,9,9,17,4,10,8]
def D1:List Nat:=[16,7,15,12,18,17,1,11,16,4,9,4,17,16,9,13,9,1,4,14,1,14,6,3,9,2,9,9,10,16,18,17,9,0,2,18,12,8,7,17,3,6,13,14,8,4,17,9,9,17,4,10]
def E1:List Nat:=[8,14,1,9,9,1,14,10,4,5,12,15,1,11,10,6,0,16,18,9,1,0,2,8,9,9,16,9,15,12,4,17,4,14,17,9,5,9,2,1,14,9,14,2,7,17,1,0,6,3,11,2]
def F1:List Nat:=[]
theorem shape1 (u v w z k:Nat):
    row 1 u v w z k=⟨A1++List.replicate (u+7) 9++B1++List.replicate (v+5) 18++C1++List.replicate (w+5) 18++D1++List.replicate (z+5) 9++E1++List.replicate (k+5) 0,none⟩:=by
  change (⟨(A1++List.replicate 2 9)++List.replicate u 9++((List.replicate 5 9++B1++List.replicate 1 18)++List.replicate v 18++((List.replicate 4 18++C1++List.replicate 1 18)++List.replicate w 18++((List.replicate 4 18++D1++List.replicate 1 9)++List.replicate z 9++((List.replicate 4 9++E1++List.replicate 1 0)++List.replicate k 0++(List.replicate 4 0))))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 2+u+5=u+7 by omega,show 1+v+4=v+5 by omega,show 1+w+4=w+5 by omega,show 1+z+4=z+5 by omega,show 1+k+4=k+5 by omega]

theorem neutralC : C0.sum%9=0 ∧ C1.sum%9=0:=by decide +kernel
theorem split_walls : D1=(A1.map (fun q=>18-q)) ∧ E1=A1.reverse ∧ B1=D1.reverse:=by decide +kernel
#print axioms step0
#print axioms shape0
#print axioms shape1
#print axioms neutralC
#print axioms split_walls
end Fusion196.P53NeutralHighSplit
