import BlockCutMacro
namespace Fusion196.P29EarlierAsymmetricFlush
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.BlockCutMacro
open Fusion196.MultiwallRecharge (Phase)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cuts : List (Nat×Nat) := [(32,1),(69,1),(108,1),(120,4)]
def param (u v w r i : Nat) : Nat := if i=32 then u else if i=69 then v else if i=108 then w else r
def p0 : Phase := ⟨"2::A52;7@A94B90:9;5;?4A:99489999999999:>9981>37=798B90>912;7@=188@BBBBBBBBBB@881=@7;219>09B897=73>1899>:999999999985256525652565258",some 10,"0:NND0:D:NDD:DD:NND:ND:NDDD0:::::::::::NDDD0:D0:D00:DD:DD0:D:ND00:NNNNNNNNNNND00:ND:D0::D::D00:D0:D0:::NDDDDDDDDDDD0000000000000000:",0⟩
def p1 : Phase := ⟨"512?;52@=?9:@92103<3;:?1999A99999999991999A387?6?BA@9289352@=73@A=BBBBBBBBBB=A@37=@2539829@AB?6?783A99919999999999A:4:<:4:<:4:<:4:A",some 0,"000:ND0:NNNNNDD000:D:NND::::DDDDDDDDDDD::::D00:D:NNNDD00000:ND0:NNNNNNNNNNNNNNND0:ND00000::NNND:D00:DDDD:::::::::::ND:NND:NND:NND:ND",0⟩
def p2 : Phase := ⟨":25;3;5=8<02=952074832;4999>99999999994999>7@?:>;B@=95@B6:5=7?7=@8BBBBBBBBBB8@=7?7=5:6B@59=@B;>:?@7>99949999999999?1:161:161:161:1?",some 2,";D2@E>E@GCF0=GM5207483=E?:::HMMMMMMMMMM?:::HBUTOSPWUGM@ULAD@GBIBRJCWWWWWWWWWLCUGBIBG@DAWJ@:RUWPSOTJBHMMM?::::::::::I<D16<D16<D16<D<I",1⟩
def p3 : Phase := ⟨"13775579<;3263?727;<;546>9944999999999>>994<>=767;@;3?<@?769;==;;?ABBBBBBBBBA?;;==;967?@<?3;@;767=><499>>999999999572277227722772278",none,"0000000::ND000:D00:NND00:DDD0::::::::::NDDD:NND00:NND:NNND0::NNNNNNNNNNNNNNNNNNNNNNDD0:NNND:NND00:NND:::NDDDDDDDDDD000000000000000000",0⟩
def p4 : Phase := ⟨"26>>::?95374<7:?4?363;8=899999999999999999:5:7?<?3>38;6>;?=938844<@BBBBBBBBB@<448839=?;>6;83>3?<?7:5:9999999999999;>44>>44>>44>>44>@",none,"00:NNNNDD000:D:ND:D00:D:D::::::::::::::::::D:D:NND:D0:D:NNNDD0000:NNNNNNNNNNNND0000::NNND:D0:D:NND:D:NNNNNNNNNNNNNNND0:ND0:ND0:ND0:NN",0⟩
def p5 : Phase := ⟨"4=9:22;9;6>94@1;::7<72B6B999999999999999990<0@;6;887A2>94<797@@895>BBBBBBBBB>598@@797<49>2A788;6;@0<1000000000000049999999999999999>",none,"0:NND0:NND:DD:D:NND:D0:D:DDDDDDDDDDDDDDDDDD:D:ND:D00:D:DD:D00:ND00:NNNNNNNNNND00:ND00:D::D:D00:D:ND:D00000000000000:::::::::::::::::N",0⟩
def p6 : Phase := ⟨"970155303>89:<4321@4?5@>@99999999999999999242=3>2A@?>689:4?B?==AB;9BBBBBBBBB9;BA==?B?4:986>?@A2>3=2430000000000000999999999999999999",none,"000000000:D::ND000:D:D:NNDDDDDDDDDDDDDDDDDD00:D:D:NNND0::D:NNNNNNNNNNNNNNNNNNNNNNNNNND:DD0:NNND:D:D0000000000000000000000000000000000",0⟩
def p7 : Phase := ⟨"B>02::6078B9159643<::<=:=999999999999999995856886?><9=A90:;B<88@B40BBBBBBBBB04B@88<B;:09A=9<>?68865860000000000000BBBBBBBBBBBBBBBBBB",none,";WH0=OD607CLM15964>QOOQROGMMMMMMMMMMMMMMMMM585688ATSQNRKM;OPWF8CUL4;WWWWWWWWL0?WJ8CQWPD;:VRNQSI6886586000000000000;WWWWWWWWWWWWWWWWWW",1⟩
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
theorem valid5 : Valid p5 p6 cuts := by decide +kernel
theorem clock5 (u v w r : Nat) : CompleteStep (word p5 (param u v w r) cuts) (word p6 (param u v w r) cuts) := step_of_valid _ _ _ _ valid5
theorem valid6 : Valid p6 p7 cuts := by decide +kernel
theorem clock6 (u v w r : Nat) : CompleteStep (word p6 (param u v w r) cuts) (word p7 (param u v w r) cuts) := step_of_valid _ _ _ _ valid6
#print axioms clock0
#print axioms clock1
#print axioms clock2
#print axioms clock3
#print axioms clock4
#print axioms clock5
#print axioms clock6
end Fusion196.P29EarlierAsymmetricFlush
