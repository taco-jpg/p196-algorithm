import BlockCutMacro
namespace Fusion196.P29AsymmetricFlush
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.BlockCutMacro
open Fusion196.MultiwallRecharge (Phase)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cuts : List (Nat×Nat) := [(32,1),(69,1),(108,1),(119,4)]
def param (u v w r i : Nat) : Nat := if i=32 then u else if i=69 then v else if i=108 then w else r
def p0 : Phase := ⟨":25;3;5=8<02=952074832;4999>99999999994999>7@?:>;B@=95@B6:5=7?7=@8BBBBBBBBBB8@=7?7=5:6B@59=@B;>:?@7>99949999999999?111611161116",some 2,";D2@E>E@GCF0=GM5207483=E?:::HMMMMMMMMMM?:::HBUTOSPWUGM@ULAD@GBIBRJCWWWWWWWWWLCUGBIBG@DAWJ@:RUWPSOTJBHMMM?::::::::::I111611161116",1⟩
def p1 : Phase := ⟨"13775579<;3263?727;<;546>9944999999999>>994<>=767;@;3?<@?769;==;;?ABBBBBBBBBA?;;==;967?@<?3;@;767=><499>>99999999957227722772278",none,"0000000::ND000:D00:NND00:DDD0::::::::::NDDD:NND00:NND:NNND0::NNNNNNNNNNNNNNNNNNNNNNDD0:NNND:NND00:NND:::NDDDDDDDDDD00000000000000",0⟩
def p2 : Phase := ⟨"26>>::?95374<7:?4?363;8=899999999999999999:5:7?<?3>38;6>;?=938844<@BBBBBBBBB@<448839=?;>6;83>3?<?7:5:9999999999999;>44>>44>>44>@",none,"00:NNNNDD000:D:ND:D00:D:D::::::::::::::::::D:D:NND:D0:D:NNNDD0000:NNNNNNNNNNNND0000::NNND:D0:D:NND:D:NNNNNNNNNNNNNNND0:ND0:ND0:NN",0⟩
def p3 : Phase := ⟨"4=9:22;9;6>94@1;::7<72B6B999999999999999990<0@;6;887A2>94<797@@895>BBBBBBBBB>598@@797<49>2A788;6;@0<100000000000004999999999999>",none,"0:NND0:NND:DD:D:NND:D0:D:DDDDDDDDDDDDDDDDDD:D:ND:D00:D:DD:D00:ND00:NNNNNNNNNND00:ND00:D::D:D00:D:ND:D00000000000000:::::::::::::N",0⟩
def p4 : Phase := ⟨"970155303>89:<4321@4?5@>@99999999999999999242=3>2A@?>689:4?B?==AB;9BBBBBBBBB9;BA==?B?4:986>?@A2>3=243000000000000099999999999999",none,"000000000:D::ND000:D:D:NNDDDDDDDDDDDDDDDDDD00:D:D:NNND0::D:NNNNNNNNNNNNNNNNNNNNNNNNNND:DD0:NNND:D:D000000000000000000000000000000",0⟩
def p5 : Phase := ⟨"B>02::6078B9159643<::<=:=999999999999999995856886?><9=A90:;B<88@B40BBBBBBBBB04B@88<B;:09A=9<>?68865860000000000000BBBBBBBBBBBBBB",none,";WH0=OD607CLM15964>QOOQROGMMMMMMMMMMMMMMMMM585688ATSQNRKM;OPWF8CUL4;WWWWWWWWL0?WJ8CQWPD;:VRNQSI6886586000000000000;WWWWWWWWWWWWWW",1⟩
theorem valid0 : Valid p0 p1 cuts := by decide +kernel
theorem clock0 (u v w r : Nat) : CompleteStep (word p0 (param u v w r) cuts) (word p1 (param u v w r) cuts) := step_of_valid _ _ _ _ valid0
theorem valid1 : Valid p1 p2 cuts := by decide +kernel
theorem clock1 (u v w r : Nat) : CompleteStep (word p1 (param u v w r) cuts) (word p2 (param u v w r) cuts) := step_of_valid _ _ _ _ valid1
theorem valid2 : Valid p2 p3 cuts := by decide +kernel
theorem clock2 (u v w r : Nat) : CompleteStep (word p2 (param u v w r) cuts) (word p3 (param u v w r) cuts) := step_of_valid _ _ _ _ valid2
theorem valid3 : Valid p3 p4 cuts := by decide +kernel
theorem clock3 (u v w r : Nat) : CompleteStep (word p3 (param u v w r) cuts) (word p4 (param u v w r) cuts) := step_of_valid _ _ _ _ valid3
theorem valid4 : Valid p4 p5 cuts := by decide +kernel
theorem clock4 (u v w r : Nat) : CompleteStep (word p4 (param u v w r) cuts) (word p5 (param u v w r) cuts) := step_of_valid _ _ _ _ valid4
#print axioms clock0
#print axioms clock1
#print axioms clock2
#print axioms clock3
#print axioms clock4
end Fusion196.P29AsymmetricFlush
