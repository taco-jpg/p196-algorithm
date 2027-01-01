import P29NeutralOddRelay

/-! SOURCE CANDIDATE, not compiled here. Exact physical rows and repeated cuts
have been independently checked arithmetically. Uses the original CompleteStep
and MultiwallCutMacro.Valid, with doubled odd-center coefficients. -/
namespace Fusion196.P29OddHighSelector
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase repSum)
open Fusion196.MultiwallCutMacro
open Fusion196.SingletonRelay (repJoin)
open Fusion196.P29NeutralOddRelay (A0 B0 C0 D0 A1 B1 C1 A2 B2 C2)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Selector11
def phases : List Phase := [
⟨"13775579<;3263?727;<;546>994499999>>994<>=767;@;3?<@?769;==;;?ABBBBBA?;;==;967?@<?3;@;767=><499>>;9999944>",some 12,"0000000::ND000:D00:NND00:DDD0::::::NDDD:NND00:NND:NNND0::NNNNNNNNNNNNNNNNNNDD0:NNND:NND00:NND:::NNDDDDDD0:N",0⟩,
⟨"26>>::?95374<7:?4?363;8=89999999999999:5:7?<?3>38;6>;?=938844<@BBBBB@<448839=?;>6;83>3?<?7:5:999:399999999",some 6,"00:NNNNDD000:D:ND:D00:D:D::::::::::::::D:D:NND:D0:D:NNNDD0000:NNNNNNNND0000::NNND:D0:D:NND:D:NNNND000000000",0⟩,
⟨"4=9:22;9;6>94@1;::7<72B6B99999999999990<0@;6;887A2>94<797@@895>BBBBB>598@@797<49>2A788;6;@0<100017BBBBBBBB",some 12,"0:NND0:NND:DD:D:NND:D0:D:DDDDDDDDDDDDDD:D:ND:D00:D:DD:D00:ND00:NNNNNND00:ND00:D::D:D00:D:ND:D00000:NNNNNNNN",0⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List Nat := [30,64,99]
def param (u v w i : Nat) : Nat := if i=30 then u else if i=64 then v else if i=99 then w else 0
def row (t u v w : Nat) : Word := word (phase t) (param u v w) cuts
theorem valid0 : Valid (phase 0) (phase 1) cuts := by decide +kernel
theorem valid1 : Valid (phase 1) (phase 2) cuts := by decide +kernel
theorem step0 (u v w : Nat) : CompleteStep (row 0 u v w) (row 1 u v w) := step_of_valid _ _ _ _ valid0
theorem step1 (u v w : Nat) : CompleteStep (row 1 u v w) (row 2 u v w) := step_of_valid _ _ _ _ valid1

theorem shape0 (u v w : Nat) :
    row 0 u v w = ⟨A0++List.replicate (u+5) 9++B0++List.replicate (v+5) 18++C0++[11]++List.replicate (w+5) 9++D0,some 12⟩ := by
  change (⟨(A0++List.replicate 1 9)++List.replicate u 9++
    ((List.replicate 4 9++B0++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C0++[11]++List.replicate 1 9)++List.replicate w 9++
    (List.replicate 4 9++D0))),some 12⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 1+u+4=u+5 by omega,show 1+v+4=v+5 by omega,show 1+w+4=w+5 by omega]

theorem shape1 (u v w : Nat) :
    row 1 u v w = ⟨A1++List.replicate (u+13) 9++B1++List.replicate (v+5) 18++C1++[9,9,9,10,3]++List.replicate (w+8) 9,some 6⟩ := by
  change (⟨(A1++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B1++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C1++[9,9,9,10,3]++List.replicate 1 9)++List.replicate w 9++
    List.replicate 7 9)),some 6⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 1+w+7=w+8 by omega]

theorem shape2 (u v w : Nat) :
    row 2 u v w = ⟨A2++List.replicate (u+13) 9++B2++List.replicate (v+5) 18++C2++[0,0,0,1,7]++List.replicate (w+8) 18,some 12⟩ := by
  change (⟨(A2++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B2++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C2++[0,0,0,1,7]++List.replicate 1 18)++List.replicate w 18++
    List.replicate 7 18)),some 12⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 1+w+7=w+8 by omega]

theorem neutral : (C0.sum+11+D0.sum+6)%9=0 ∧ (C1.sum+37+3+3)%9=0 ∧ (C2.sum+1+7+6)%9=0 := by decide +kernel
#print axioms step0
#print axioms step1
#print axioms shape0
#print axioms shape1
#print axioms shape2
#print axioms neutral
end Selector11

namespace Selector12
def phases : List Phase := [
⟨"13775579<;3263?727;<;546>994499999>>994<>=767;@;3?<@?769;==;;?ABBBBBA?;;==;967?@<?3;@;767=><499>><9999944>",some 10,"0000000::ND000:D00:NND00:DDD0::::::NDDD:NND00:NND:NNND0::NNNNNNNNNNNNNNNNNNDD0:NNND:NND00:NND:::NNDDDDDD0:N",0⟩,
⟨"26>>::?95374<7:?4?363;8=89999999999999:5:7?<?3>38;6>;?=938844<@BBBBB@<448839=?;>6;83>3?<?7:5:999:599999999",some 2,"00:NNNNDD000:D:ND:D00:D:D::::::::::::::D:D:NND:D0:D:NNNDD0000:NNNNNNNND0000::NNND:D0:D:NND:D:NNNND000000000",0⟩,
⟨"4=9:22;9;6>94@1;::7<72B6B99999999999990<0@;6;887A2>94<797@@895>BBBBB>598@@797<49>2A788;6;@0<10001;BBBBBBBB",some 4,"0:NND0:NND:DD:D:NND:D0:D:DDDDDDDDDDDDDD:D:ND:D00:D:DD:D00:ND00:NNNNNND00:ND00:D::D:D00:D:ND:D0000:NNNNNNNND",0⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List Nat := [30,64,99]
def param (u v w i : Nat) : Nat := if i=30 then u else if i=64 then v else if i=99 then w else 0
def row (t u v w : Nat) : Word := word (phase t) (param u v w) cuts
theorem valid0 : Valid (phase 0) (phase 1) cuts := by decide +kernel
theorem valid1 : Valid (phase 1) (phase 2) cuts := by decide +kernel
theorem step0 (u v w : Nat) : CompleteStep (row 0 u v w) (row 1 u v w) := step_of_valid _ _ _ _ valid0
theorem step1 (u v w : Nat) : CompleteStep (row 1 u v w) (row 2 u v w) := step_of_valid _ _ _ _ valid1

theorem shape0 (u v w : Nat) :
    row 0 u v w = ⟨A0++List.replicate (u+5) 9++B0++List.replicate (v+5) 18++C0++[12]++List.replicate (w+5) 9++D0,some 10⟩ := by
  change (⟨(A0++List.replicate 1 9)++List.replicate u 9++
    ((List.replicate 4 9++B0++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C0++[12]++List.replicate 1 9)++List.replicate w 9++
    (List.replicate 4 9++D0))),some 10⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 1+u+4=u+5 by omega,show 1+v+4=v+5 by omega,show 1+w+4=w+5 by omega]

theorem shape1 (u v w : Nat) :
    row 1 u v w = ⟨A1++List.replicate (u+13) 9++B1++List.replicate (v+5) 18++C1++[9,9,9,10,5]++List.replicate (w+8) 9,some 2⟩ := by
  change (⟨(A1++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B1++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C1++[9,9,9,10,5]++List.replicate 1 9)++List.replicate w 9++
    List.replicate 7 9)),some 2⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 1+w+7=w+8 by omega]

theorem shape2 (u v w : Nat) :
    row 2 u v w = ⟨A2++List.replicate (u+13) 9++B2++List.replicate (v+5) 18++C2++[0,0,0,1,11]++List.replicate (w+8) 18,some 4⟩ := by
  change (⟨(A2++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B2++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C2++[0,0,0,1,11]++List.replicate 1 18)++List.replicate w 18++
    List.replicate 7 18)),some 4⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 1+w+7=w+8 by omega]

theorem neutral : (C0.sum+12+D0.sum+5)%9=0 ∧ (C1.sum+37+5+1)%9=0 ∧ (C2.sum+1+11+2)%9=0 := by decide +kernel
#print axioms step0
#print axioms step1
#print axioms shape0
#print axioms shape1
#print axioms shape2
#print axioms neutral
end Selector12
end Fusion196.P29OddHighSelector
