import P29NeutralOddRelay

/-! SOURCE CANDIDATE, NOT COMPILED. Four independent repeat cuts and four actual
flat clocks, including true odd centers. No all-time recurrence is claimed. -/
namespace Fusion196.P29FourStockOddSelector
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase repSum)
open Fusion196.MultiwallCutMacro
open Fusion196.SingletonRelay (repJoin)
open Fusion196.P29NeutralOddRelay (A0 B0 C0 D0 A1 B1 C1 A2 B2 C2)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def C2zero : List Nat := C2.take 24 ++ [0]

namespace Gate1_10_6
def phases : List Phase := [
⟨"13775579<;3263?727;<;546>994499999>>994<>=767;@;3?<@?769;==;;?ABBBBBA?;;==;967?@<?3;@;767=><499>>999991:9999944>",some 12,"0000000::ND000:D00:NND00:DDD0::::::NDDD:NND00:NND:NNND0::NNNNNNNNNNNNNNNNNNDD0:NNND:NND00:NND:::NDDDDDD:DDDDDD0:N",0⟩,
⟨"26>>::?95374<7:?4?363;8=89999999999999:5:7?<?3>38;6>;?=938844<@BBBBB@<448839=?;>6;83>3?<?7:5:9999999994099999999",some 6,"00:NNNNDD000:D:ND:D00:D:D::::::::::::::D:D:NND:D0:D:NNNDD0000:NNNNNNNND0000::NNND:D0:D:NND:D:DDDDDDDDDD0000000000",0⟩,
⟨"4=9:22;9;6>94@1;::7<72B6B99999999999990<0@;6;887A2>94<797@@895>BBBBB>598@@797<49>2A788;6;@0<099999999990BBBBBBBB",some 12,"0:NND0:NND:DD:D:NND:D0:D:DDDDDDDDDDDDDD:D:ND:D00:D:DD:D00:ND00:NNNNNND00:ND00:D::D:D00:D:ND:D00000000000:NNNNNNNN",0⟩,
⟨"970155303>89:<4321@4?5@>@9999999999999242=3>2A@?>689:4?B?==AB;9BBBBB9;BA==?B?4:986>?@A2>3=241BBBBBBBBBB1ABBBBBBB",some 6,"000000000:D::ND000:D:D:NNDDDDDDDDDDDDDD00:D:D:NNND0::D:NNNNNNNNNNNNNNNNNNNNNND:DD0:NNND:D:D00:NNNNNNNNND:NNNNNNND",0⟩,
⟨"B>02::6078B9159643<::<=:=99999999999995856886?><9=A90:;B<88@B40BBBBB04B@88<B;:09A=9<>?6886583ABBBBBBBBA4?BBBBBBA",some 14,";WH0=OD607CLM15964>QOOQROGMMMMMMMMMMMMM585688ATSQNRKM;OPWF8CUL4;WWWWL0?WJ8CQWPD;:VRNQSI688658>VWWWWWWWWK?TWWWWWWV",1⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List Nat := [30,64,98,105]
def param (u v x w i : Nat) : Nat := if i=30 then u else if i=64 then v else if i=98 then x else if i=105 then w else 0
def row (t u v x w : Nat) : Word := word (phase t) (param u v x w) cuts
theorem valid0 : Valid (phase 0) (phase 1) cuts := by decide +kernel
theorem step0 (u v x w : Nat) : CompleteStep (row 0 u v x w) (row 1 u v x w) := step_of_valid _ _ _ _ valid0
theorem valid1 : Valid (phase 1) (phase 2) cuts := by decide +kernel
theorem step1 (u v x w : Nat) : CompleteStep (row 1 u v x w) (row 2 u v x w) := step_of_valid _ _ _ _ valid1
theorem valid2 : Valid (phase 2) (phase 3) cuts := by decide +kernel
theorem step2 (u v x w : Nat) : CompleteStep (row 2 u v x w) (row 3 u v x w) := step_of_valid _ _ _ _ valid2
theorem valid3 : Valid (phase 3) (phase 4) cuts := by decide +kernel
theorem step3 (u v x w : Nat) : CompleteStep (row 3 u v x w) (row 4 u v x w) := step_of_valid _ _ _ _ valid3

theorem shape0 (u v x w : Nat) :
    row 0 u v x w = ⟨A0++List.replicate (u+5) 9++B0++List.replicate (v+5) 18++C0++List.replicate (x+5) 9++[1,10]++List.replicate (w+5) 9++D0,some 12⟩ := by
  change (⟨(A0++List.replicate 1 9)++List.replicate u 9++
    ((List.replicate 4 9++B0++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C0++List.replicate 1 9)++List.replicate x 9++
    ((List.replicate 4 9++[1,10]++List.replicate 1 9)++List.replicate w 9++
    (List.replicate 4 9++D0)))),some 12⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 1+u+4=u+5 by omega,show 1+v+4=v+5 by omega,show 1+x+4=x+5 by omega,show 1+w+4=w+5 by omega]

theorem shape1 (u v x w : Nat) :
    row 1 u v x w = ⟨A1++List.replicate (u+13) 9++B1++List.replicate (v+5) 18++C1++List.replicate (x+9) 9++[4,0]++List.replicate (w+8) 9,some 6⟩ := by
  change (⟨(A1++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B1++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C1++List.replicate 5 9)++List.replicate x 9++
    ((List.replicate 4 9++[4,0]++List.replicate 1 9)++List.replicate w 9++
    List.replicate 7 9))),some 6⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 5+x+4=x+9 by omega,show 1+w+7=w+8 by omega]

theorem shape2 (u v x w : Nat) :
    row 2 u v x w = ⟨A2++List.replicate (u+13) 9++B2++List.replicate (v+5) 18++C2zero++List.replicate (x+9) 9++[9,0]++List.replicate (w+8) 18,some 12⟩ := by
  change (⟨(A2++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B2++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C2zero++List.replicate 5 9)++List.replicate x 9++
    ((List.replicate 4 9++[9,0]++List.replicate 1 18)++List.replicate w 18++
    List.replicate 7 18))),some 12⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 5+x+4=x+9 by omega,show 1+w+7=w+8 by omega]

theorem neutral : (C0.sum+1+10+D0.sum+6)%9=0 ∧ (C1.sum+4+0+3)%9=0 ∧ (C2zero.sum+9+0+6)%9=0 := by decide +kernel
theorem stocks0 : qAt (phase 0) 30 = 9 ∧ qAt (phase 0) 64 = 18 ∧ qAt (phase 0) 98 = 9 ∧ qAt (phase 0) 105 = 9 := by decide +kernel
theorem stocks1 : qAt (phase 1) 30 = 9 ∧ qAt (phase 1) 64 = 18 ∧ qAt (phase 1) 98 = 9 ∧ qAt (phase 1) 105 = 9 := by decide +kernel
theorem stocks2 : qAt (phase 2) 30 = 9 ∧ qAt (phase 2) 64 = 18 ∧ qAt (phase 2) 98 = 9 ∧ qAt (phase 2) 105 = 18 := by decide +kernel
theorem stocks3 : qAt (phase 3) 30 = 9 ∧ qAt (phase 3) 64 = 18 ∧ qAt (phase 3) 98 = 18 ∧ qAt (phase 3) 105 = 18 := by decide +kernel
theorem stocks4 : qAt (phase 4) 30 = 9 ∧ qAt (phase 4) 64 = 18 ∧ qAt (phase 4) 98 = 18 ∧ qAt (phase 4) 105 = 18 := by decide +kernel
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms shape0
#print axioms shape1
#print axioms shape2
#print axioms neutral
#print axioms stocks4
end Gate1_10_6

namespace Gate1_11_5
def phases : List Phase := [
⟨"13775579<;3263?727;<;546>994499999>>994<>=767;@;3?<@?769;==;;?ABBBBBA?;;==;967?@<?3;@;767=><499>>999991;9999944>",some 10,"0000000::ND000:D00:NND00:DDD0::::::NDDD:NND00:NND:NNND0::NNNNNNNNNNNNNNNNNNDD0:NNND:NND00:NND:::NDDDDDD:DDDDDD0:N",0⟩,
⟨"26>>::?95374<7:?4?363;8=89999999999999:5:7?<?3>38;6>;?=938844<@BBBBB@<448839=?;>6;83>3?<?7:5:9999999994299999999",some 2,"00:NNNNDD000:D:ND:D00:D:D::::::::::::::D:D:NND:D0:D:NNNDD0000:NNNNNNNND0000::NNND:D0:D:NND:D:DDDDDDDDDD0000000000",0⟩,
⟨"4=9:22;9;6>94@1;::7<72B6B99999999999990<0@;6;887A2>94<797@@895>BBBBB>598@@797<49>2A788;6;@0<099999999994BBBBBBBB",some 4,"0:NND0:NND:DD:D:NND:D0:D:DDDDDDDDDDDDDD:D:ND:D00:D:DD:D00:ND00:NNNNNND00:ND00:D::D:D00:D:ND:D00000000000:NNNNNNND",0⟩,
⟨"970155303>89:<4321@4?5@>@9999999999999242=3>2A@?>689:4?B?==AB;9BBBBB9;BA==?B?4:986>?@A2>3=241BBBBBBBBBB9ABBBBBBA",some 10,"000000000:D::ND000:D:D:NNDDDDDDDDDDDDDD00:D:D:NNND0::D:NNNNNNNNNNNNNNNNNNNNNND:DD0:NNND:D:D00:NNNNNNNNNNNNNNNNNNN",0⟩,
⟨"B>02::6078B9159643<::<=:=99999999999995856886?><9=A90:;B<88@B40BBBBB04B@88<B;:09A=9<>?6886583ABBBBBBBBB0@BBBBBB@",some 2,";WH0=OD607CLM15964>QOOQROGMMMMMMMMMMMMM585688ATSQNRKM;OPWF8CUL4;WWWWL0?WJ8CQWPD;:VRNQSI688658>VWWWWWWWWL;UWWWWWWJ",1⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List Nat := [30,64,98,105]
def param (u v x w i : Nat) : Nat := if i=30 then u else if i=64 then v else if i=98 then x else if i=105 then w else 0
def row (t u v x w : Nat) : Word := word (phase t) (param u v x w) cuts
theorem valid0 : Valid (phase 0) (phase 1) cuts := by decide +kernel
theorem step0 (u v x w : Nat) : CompleteStep (row 0 u v x w) (row 1 u v x w) := step_of_valid _ _ _ _ valid0
theorem valid1 : Valid (phase 1) (phase 2) cuts := by decide +kernel
theorem step1 (u v x w : Nat) : CompleteStep (row 1 u v x w) (row 2 u v x w) := step_of_valid _ _ _ _ valid1
theorem valid2 : Valid (phase 2) (phase 3) cuts := by decide +kernel
theorem step2 (u v x w : Nat) : CompleteStep (row 2 u v x w) (row 3 u v x w) := step_of_valid _ _ _ _ valid2
theorem valid3 : Valid (phase 3) (phase 4) cuts := by decide +kernel
theorem step3 (u v x w : Nat) : CompleteStep (row 3 u v x w) (row 4 u v x w) := step_of_valid _ _ _ _ valid3

theorem shape0 (u v x w : Nat) :
    row 0 u v x w = ⟨A0++List.replicate (u+5) 9++B0++List.replicate (v+5) 18++C0++List.replicate (x+5) 9++[1,11]++List.replicate (w+5) 9++D0,some 10⟩ := by
  change (⟨(A0++List.replicate 1 9)++List.replicate u 9++
    ((List.replicate 4 9++B0++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C0++List.replicate 1 9)++List.replicate x 9++
    ((List.replicate 4 9++[1,11]++List.replicate 1 9)++List.replicate w 9++
    (List.replicate 4 9++D0)))),some 10⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 1+u+4=u+5 by omega,show 1+v+4=v+5 by omega,show 1+x+4=x+5 by omega,show 1+w+4=w+5 by omega]

theorem shape1 (u v x w : Nat) :
    row 1 u v x w = ⟨A1++List.replicate (u+13) 9++B1++List.replicate (v+5) 18++C1++List.replicate (x+9) 9++[4,2]++List.replicate (w+8) 9,some 2⟩ := by
  change (⟨(A1++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B1++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C1++List.replicate 5 9)++List.replicate x 9++
    ((List.replicate 4 9++[4,2]++List.replicate 1 9)++List.replicate w 9++
    List.replicate 7 9))),some 2⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 5+x+4=x+9 by omega,show 1+w+7=w+8 by omega]

theorem shape2 (u v x w : Nat) :
    row 2 u v x w = ⟨A2++List.replicate (u+13) 9++B2++List.replicate (v+5) 18++C2zero++List.replicate (x+9) 9++[9,4]++List.replicate (w+8) 18,some 4⟩ := by
  change (⟨(A2++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B2++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C2zero++List.replicate 5 9)++List.replicate x 9++
    ((List.replicate 4 9++[9,4]++List.replicate 1 18)++List.replicate w 18++
    List.replicate 7 18))),some 4⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 5+x+4=x+9 by omega,show 1+w+7=w+8 by omega]

theorem neutral : (C0.sum+1+11+D0.sum+5)%9=0 ∧ (C1.sum+4+2+1)%9=0 ∧ (C2zero.sum+9+4+2)%9=0 := by decide +kernel
theorem stocks0 : qAt (phase 0) 30 = 9 ∧ qAt (phase 0) 64 = 18 ∧ qAt (phase 0) 98 = 9 ∧ qAt (phase 0) 105 = 9 := by decide +kernel
theorem stocks1 : qAt (phase 1) 30 = 9 ∧ qAt (phase 1) 64 = 18 ∧ qAt (phase 1) 98 = 9 ∧ qAt (phase 1) 105 = 9 := by decide +kernel
theorem stocks2 : qAt (phase 2) 30 = 9 ∧ qAt (phase 2) 64 = 18 ∧ qAt (phase 2) 98 = 9 ∧ qAt (phase 2) 105 = 18 := by decide +kernel
theorem stocks3 : qAt (phase 3) 30 = 9 ∧ qAt (phase 3) 64 = 18 ∧ qAt (phase 3) 98 = 18 ∧ qAt (phase 3) 105 = 18 := by decide +kernel
theorem stocks4 : qAt (phase 4) 30 = 9 ∧ qAt (phase 4) 64 = 18 ∧ qAt (phase 4) 98 = 18 ∧ qAt (phase 4) 105 = 18 := by decide +kernel
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms shape0
#print axioms shape1
#print axioms shape2
#print axioms neutral
#print axioms stocks4
end Gate1_11_5

namespace Gate2_10_5
def phases : List Phase := [
⟨"13775579<;3263?727;<;546>994499999>>994<>=767;@;3?<@?769;==;;?ABBBBBA?;;==;967?@<?3;@;767=><499>>999992:9999944>",some 10,"0000000::ND000:D00:NND00:DDD0::::::NDDD:NND00:NND:NNND0::NNNNNNNNNNNNNNNNNNDD0:NNND:NND00:NND:::NDDDDDD:DDDDDD0:N",0⟩,
⟨"26>>::?95374<7:?4?363;8=89999999999999:5:7?<?3>38;6>;?=938844<@BBBBB@<448839=?;>6;83>3?<?7:5:9999999996099999999",some 2,"00:NNNNDD000:D:ND:D00:D:D::::::::::::::D:D:NND:D0:D:NNNDD0000:NNNNNNNND0000::NNND:D0:D:NND:D:DDDDDDDDDD0000000000",0⟩,
⟨"4=9:22;9;6>94@1;::7<72B6B99999999999990<0@;6;887A2>94<797@@895>BBBBB>598@@797<49>2A788;6;@0<0999999999=0BBBBBBBB",some 4,"0:NND0:NND:DD:D:NND:D0:D:DDDDDDDDDDDDDD:D:ND:D00:D:DD:D00:ND00:NNNNNND00:ND00:D::D:D00:D:ND:D::::::::::D:NNNNNNND",0⟩,
⟨"970155303>89:<4321@4?5@>@9999999999999242=3>2A@?>689:4?B?==AB;9BBBBB9;BA==?B?4:986>?@A2>3=24299999999962ABBBBBBA",some 10,"000000000:D::ND000:D:D:NNDDDDDDDDDDDDDD00:D:D:NNND0::D:NNNNNNNNNNNNNNNNNNNNNND:DD0:NNND:D:D0000000000000:NNNNNNNN",0⟩,
⟨"B>02::6078B9159643<::<=:=99999999999995856886?><9=A90:;B<88@B40BBBBB04B@88<B;:09A=9<>?6886584BBBBBBBBB<5?BBBBBB@",some 2,";WH0=OD607CLM15964>QOOQROGMMMMMMMMMMMMM585688ATSQNRKM;OPWF8CUL4;WWWWL0?WJ8CQWPD;:VRNQSI688658?WWWWWWWWWF@TWWWWWWJ",1⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List Nat := [30,64,98,105]
def param (u v x w i : Nat) : Nat := if i=30 then u else if i=64 then v else if i=98 then x else if i=105 then w else 0
def row (t u v x w : Nat) : Word := word (phase t) (param u v x w) cuts
theorem valid0 : Valid (phase 0) (phase 1) cuts := by decide +kernel
theorem step0 (u v x w : Nat) : CompleteStep (row 0 u v x w) (row 1 u v x w) := step_of_valid _ _ _ _ valid0
theorem valid1 : Valid (phase 1) (phase 2) cuts := by decide +kernel
theorem step1 (u v x w : Nat) : CompleteStep (row 1 u v x w) (row 2 u v x w) := step_of_valid _ _ _ _ valid1
theorem valid2 : Valid (phase 2) (phase 3) cuts := by decide +kernel
theorem step2 (u v x w : Nat) : CompleteStep (row 2 u v x w) (row 3 u v x w) := step_of_valid _ _ _ _ valid2
theorem valid3 : Valid (phase 3) (phase 4) cuts := by decide +kernel
theorem step3 (u v x w : Nat) : CompleteStep (row 3 u v x w) (row 4 u v x w) := step_of_valid _ _ _ _ valid3

theorem shape0 (u v x w : Nat) :
    row 0 u v x w = ⟨A0++List.replicate (u+5) 9++B0++List.replicate (v+5) 18++C0++List.replicate (x+5) 9++[2,10]++List.replicate (w+5) 9++D0,some 10⟩ := by
  change (⟨(A0++List.replicate 1 9)++List.replicate u 9++
    ((List.replicate 4 9++B0++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C0++List.replicate 1 9)++List.replicate x 9++
    ((List.replicate 4 9++[2,10]++List.replicate 1 9)++List.replicate w 9++
    (List.replicate 4 9++D0)))),some 10⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 1+u+4=u+5 by omega,show 1+v+4=v+5 by omega,show 1+x+4=x+5 by omega,show 1+w+4=w+5 by omega]

theorem shape1 (u v x w : Nat) :
    row 1 u v x w = ⟨A1++List.replicate (u+13) 9++B1++List.replicate (v+5) 18++C1++List.replicate (x+9) 9++[6,0]++List.replicate (w+8) 9,some 2⟩ := by
  change (⟨(A1++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B1++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C1++List.replicate 5 9)++List.replicate x 9++
    ((List.replicate 4 9++[6,0]++List.replicate 1 9)++List.replicate w 9++
    List.replicate 7 9))),some 2⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 5+x+4=x+9 by omega,show 1+w+7=w+8 by omega]

theorem shape2 (u v x w : Nat) :
    row 2 u v x w = ⟨A2++List.replicate (u+13) 9++B2++List.replicate (v+5) 18++C2zero++List.replicate (x+9) 9++[13,0]++List.replicate (w+8) 18,some 4⟩ := by
  change (⟨(A2++List.replicate 5 9)++List.replicate u 9++
    ((List.replicate 8 9++B2++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C2zero++List.replicate 5 9)++List.replicate x 9++
    ((List.replicate 4 9++[13,0]++List.replicate 1 18)++List.replicate w 18++
    List.replicate 7 18))),some 4⟩ : Word) = _
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 5+u+8=u+13 by omega,show 1+v+4=v+5 by omega,show 5+x+4=x+9 by omega,show 1+w+7=w+8 by omega]

theorem neutral : (C0.sum+2+10+D0.sum+5)%9=0 ∧ (C1.sum+6+0+1)%9=0 ∧ (C2zero.sum+13+0+2)%9=0 := by decide +kernel
theorem stocks0 : qAt (phase 0) 30 = 9 ∧ qAt (phase 0) 64 = 18 ∧ qAt (phase 0) 98 = 9 ∧ qAt (phase 0) 105 = 9 := by decide +kernel
theorem stocks1 : qAt (phase 1) 30 = 9 ∧ qAt (phase 1) 64 = 18 ∧ qAt (phase 1) 98 = 9 ∧ qAt (phase 1) 105 = 9 := by decide +kernel
theorem stocks2 : qAt (phase 2) 30 = 9 ∧ qAt (phase 2) 64 = 18 ∧ qAt (phase 2) 98 = 9 ∧ qAt (phase 2) 105 = 18 := by decide +kernel
theorem stocks3 : qAt (phase 3) 30 = 9 ∧ qAt (phase 3) 64 = 18 ∧ qAt (phase 3) 98 = 9 ∧ qAt (phase 3) 105 = 18 := by decide +kernel
theorem stocks4 : qAt (phase 4) 30 = 9 ∧ qAt (phase 4) 64 = 18 ∧ qAt (phase 4) 98 = 18 ∧ qAt (phase 4) 105 = 18 := by decide +kernel
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms shape0
#print axioms shape1
#print axioms shape2
#print axioms neutral
#print axioms stocks4
end Gate2_10_5
end Fusion196.P29FourStockOddSelector
