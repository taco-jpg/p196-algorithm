import BlockCutMacro

namespace Fusion196.NestedMultiwallBirth
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.BlockCutMacro
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.MultiwallCutMacro (segment state)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases : List Phase := [
⟨":464179;290969A4030211342700?9079?7463692329395115?99999999999999999999993488406076703635239;B93992756887969519<090779;85358999999999999999999999985358;977090<91596978865729939B;93253630767060488439>2>999999999999999999999993564179;290969A4030211342700?9079?7463692329395115?9999999999999999999999948;964;9083086303649=28129>794539B15603536828038227639=B7204596749999999999999999999999@81311=92283082863530651B935497>92182=9463036803809;46884399999999999999999999999?5115939232963647?9709?0072431120304A969092;9714641000000000000000000000000",none,";D4641B:E2909A:K403021134270;IM0B:I746369232939511@IMMMMMMMMMMMMMMMMMMMMMM34884060767036352>:PLM39927568879695<:F0907B:E8535899999999999999999999998535CEM7709;FM15969788657299>:WEM32536307670604884>:H=HMMMMMMMMMMMMMMMMMMMMMMM35641B:E2909A:K403021134270;IM0B:I746369232939511@IMMMMMMMMMMMMMMMMMMMMMMM4CEM6?EM0830863036?:G281=:H7945>:L156035368280382276>:RL72045967?::::::::::::::::::::::J8131<GM228308286353065<LM3549BHM218=GM4630368038;:E46884>:::::::::::::::::::::::I511593923296364BIM7;:I007243112030?KM6909=EM714641000000000000000000000000",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<>626;5999999999999999999999=7<@<4667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBBBBBBBBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==7664<@<7=47749999999999999999999999=8;:58A14;99?@7<43323247697065:7A5=;:99?;55;<<>626;59999999999999999999999><:1@:61:8;38>9339:>36:93<4<@=98=8:6;63889>::83;:49=9=3=@9249>?=;>9999999999999999999996?944253<4:;38::>98836;6:8=89=@<4<39:63>:9339>83;8:16:>@<7=99999999999999999999995;626><<;55;?99:;=5A7:56079674232334<7@?99;41A85::5100000000000000000000000",some 0,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNND00:D::::::::::::::::::::::D:NND000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNNNNNNNNNNNNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND000:NND:D000:::::::::::::::::::::::D:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNND00:D:::::::::::::::::::::::NND:ND0:D:D0:DD0::ND0:DD:D:NNDD:D:D:D000::NND0:ND::NND:NDD0::NNNNDDDDDDDDDDDDDDDDDDDDDD:DD0000:D:ND0:NNDD000:D:D:D::NND:D::D0:NDD0::D0:D:D0:NNND:DDDDDDDDDDDDDDDDDDDDDDD:D00:NNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND0000000000000000000000000",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;3669=4=2<9999999999999999999996@5>59<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBBBBBBBBBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<95>5@69>>999999999999999999999996B31;A>39300<=@49664648><B>0<;0@><74200<3;;3669=4=2<99999999999999999999999614=1=30B27A89779197=0984:5>79B6B0>2=6@A9921A731:970787=95999<849999999999999999999999>:9984:74:137A1299A@6=2>0B6B97>5:4890=79197798A72B03=1:>5@69999999999999999999999<2=4=9663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;200000000000000000000000",some 0,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00::D:D:DDDDDDDDDDDDDDDDDDDDDD:D:D::NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNNNNNNNNNNNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NNDD:D:D::NDDDDDDDDDDDDDDDDDDDDDDDD:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00::D:D:DDDDDDDDDDDDDDDDDDDDDDDD00:D:D0:D0:D0000000:D000:D:D::D:D:D:D:NDDD0:D00:DD0000:DD::::D0:::::::::::::::::::::::NDDD0:D0:D00:D0:::ND:D:D:D:DD:D:D000:D0000000:D0:D0:D:ND:D:::::::::::::::::::::::D:D:DD00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D000000000000000000000000",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999999999999999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBBBBBBBBBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>99999999999999999999999999>@733@97B60158=9B<<8<8A96B92532=:5?840148337<=96:66499999999999999999999999=2964671@5?>AB>>B2B?61B@90<8@9@>@2866>=?9953>?6309?0>@?69<9994A999999999999999999999999199A90?9036?>3599?=>6682@>@9@8<09@B16?B2B>>BA>?5@176419<<>9999999999999999999999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@3332500000000000000000000000",some 0,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::::::::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNND00:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::::::::::::::::::D000000:D:NNNNNND:ND0:NDD:D:NNNND000:NNDDD0:ND00::D:NND::DDDD:DDDDDDDDDDDDDDDDDDDDDDDDD:::DD:DD00:ND0:::NND000:NNNND:D::ND0:ND:NNNNNND:D0000::NNDDDDDDDDDDDDDDDDDDDDDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D0000000000000000000000000000",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999999999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBBBBBBBBBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B56:00000000000000000000000000:=?67<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999999999999999999999965B<8<>3<<;:@B::A6A;=3A=924B=0>:=5@<=98;99;79;=619:29>;>94999:>999999999999999999999999499>92:916=;97;99;89=<@5=:>0=B429=A3=;A6A::B@:;<<3><83956999999999999999999999999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:00000000000000000000000",some 0,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWWWWWWWWWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5AD0000000000000000000000000;ORI6BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMMMMMMMMM6@WFCQH>QQPOUWOOKAVPG>VGM2?WG;SOG@UQGMCPNNEB:PG6<:D=:SPHM?:::OHMMMMMMMMMMMMMMMMMMMMMMMM?::HM=DM1AREMBPNNEC:RQJ@ROH;RL4=:RK>RPKAVOOWUOPQF>SF8395A::::::::::::::::::::::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D00000000000000000000000",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A454729999999999999999999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBBBBBBBBBBBBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;71000000000000000000000000015:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999999999999999999999@;><;;8866538@:29>>:67;<3<6==45659<:73B:2029A16:7;03<4774>>9906499999999999999999999999>>944<30;7:61A9202:B37:<95654==6<3<;76:>>92:@8356688;;<>;@9999999999999999999999927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:5100000000000000000000000",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::::::::::::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNNNNNNNNNNNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNND0000000000000000000000000000:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::::::::::::::::::::NNNNND000000:ND::NND0:ND:D:ND000::ND0:ND00::D0:D:D0:D000:NDDD00::::::::::::::::::::::::NDD0:D0:D:D0:DD00:ND0:NDD000:ND:D:ND0:NNDD:ND000000:NNNNNDDDDDDDDDDDDDDDDDDDDDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND0000000000000000000000000",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>59999999999999999999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBBBBBBBBBBBBBBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:3?200000000000000000000000002;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>599999999999999999999999=4:643A@<<:6A=1699:1=?3584>779:<;951?7A15059>3=0@21749>>999991<999999999999999999999999999994712@0=3>95051A7?159;<:977>4853?=1:9961=A6:<<@A346:4=999999999999999999999995>8:9?64668<15A<998A53?=:>4;;988:4;9@:974939?71861;200000000000000000000000",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::::::::::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNNNNNNNNNNNNNNNNND:NNNND::NNNDD000:D:NDD0:D000:ND:DDD0:ND:NNNND00:D:D00000000000000000000000000:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D::::::::::::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::NNDD0:D:D000::D:D:D000::NDDDDDD:DDDDDDDDDDDDDDDDDDDDDDDDDDDDDD000:D:D:DD000:D:D0::NNDD0:D000:ND:DDD0:ND:NNNND00:D:DDDDDDDDDDDDDDDDDDDDDDDD:D:NND0000:D0:NDDD:D0:NNND:NDD0:D:NNNDD000::D0000:D000000000000000000000000",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<99999999999999999999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBBBBBBBBBBBBBBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA08:50000000000000000000000000523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<999999999999999999999996:0=87?>661>?73=99047;7:@98??91639;3:@>3:0;98862<52>99999999944999999999999999999999999999999>25<26889;0:3>@:3;93619??89@:7;74099=37?>166>?78=0:699999999999999999999999<8B10;=8<<A43;?599B>;7;829:339AA0:30>19?8B79:?2@<32500000000000000000000000",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDDDDDDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNNNNNNNNNNNNNNNNND0:D0::D:D::D:ND:D0::ND::ND:D00:::D0:ND00:D0:ND0:D0000000000000000000000000000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDDDDDDDDDDDD:D:D0:ND00:ND0:DDD00:D:NDD:NDD00::D:NND:D:DD000:D0:DDDDDDDDDD0:::::::::::::::::::::::::::::::D0:D000::D:D:NND:DD00::ND::ND:D00:::D0:ND00:ND0:D:D::::::::::::::::::::::::D:D0:ND:NND0:ND:::NND:D0::D0::ND:D0:D::D:D::ND:ND00000000000000000000000000",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B49999999999999999999999>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBBBBBBBBBBBBBBBBB8>;=5<7A922089>:A;B@339;;B9=1@2?819967?;93<=0;?A?1A0;0000000000000000000000000:475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B499999999999999999999999>026A?;9=<39;?769918?2@1=9B;;93<79281>980229A@<54;589999999999999999999999999999999999999999985;45<@A922089>18297<39;;B9=1@2?819967?;93<=9;?A620>999999999999999999999994B@3137B56?973;<99A:3@2A590779??2071849:B@@91;6=574:00000000000000000000000",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?::::::::::::::::::::::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWWWWWWWWWWWWWWWWLCSPG@FBKM220C:SOVPWJ3>:PPWNG<J=I81996BTEM>QG;PTVI<K;E000000000000000000000000;D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?:::::::::::::::::::::::H02AVTPNRF>:PI76991CI=J<RNWPEM>F7928<HM802=:VUF5?E58999999999999999999999999999999999999999998@E4@QUKM220C:H1829BF>:PPWNG<J=I81996BTEM>QRNPTK62;HMMMMMMMMMMMMMMMMMMMMMMM?WJ313BL5AIM7>PQNNVD>J=K5907B:TI20718?:OWUJM<EAG57?D00000000000000000000000",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>9999999999999999999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBBBBBBBBBBBBBBBA=7698:?7<428B469:;@:6=14;945898>9:B?==81=67428>>7982200000000000000000000000015;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>99999999999999999999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBA=7698:?7<428B469:;@:6=14;945898>9:B?==81=67428>>82549999999999999999999999>=@:44:@>;<5A:5530894:9:=>97>A5<82789<>0:@>6;38:9<;510000000000000000000000",some 0,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDDDDDDDDDDDDDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNNNNNNNNNNNNNNNND000:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D0000:ND000000000000000000000000000000:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDDDDDDDDDDDDDDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNND000:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D0000:ND000:::::::::::::::::::::::NNND0:NNNND:ND000000:NNNNDD:ND:D000::ND:NND:D0:NNND000000000000000000000000",0⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def cuts : List (Nat×Nat):=[(57,1),(130,1),(207,1),(282,1),(369,1),(450,1),(525,1)]
def param (u v w a b d e i:Nat):Nat:=if i=57 then u else if i=130 then v else if i=207 then w else if i=282 then a else if i=369 then b else if i=450 then d else if i=525 then e else 0
def row (t u v w a b d e:Nat):Word:=word (phase t) (param u v w a b d e) cuts
theorem valid0 : Valid (phase 0) (phase 1) cuts:=by decide +kernel
theorem clock0 (u v w a b d e:Nat):CompleteStep (row 0 u v w a b d e) (row 1 u v w a b d e):=step_of_valid _ _ _ _ valid0
theorem valid1 : Valid (phase 1) (phase 2) cuts:=by decide +kernel
theorem clock1 (u v w a b d e:Nat):CompleteStep (row 1 u v w a b d e) (row 2 u v w a b d e):=step_of_valid _ _ _ _ valid1
theorem valid2 : Valid (phase 2) (phase 3) cuts:=by decide +kernel
theorem clock2 (u v w a b d e:Nat):CompleteStep (row 2 u v w a b d e) (row 3 u v w a b d e):=step_of_valid _ _ _ _ valid2
theorem valid3 : Valid (phase 3) (phase 4) cuts:=by decide +kernel
theorem clock3 (u v w a b d e:Nat):CompleteStep (row 3 u v w a b d e) (row 4 u v w a b d e):=step_of_valid _ _ _ _ valid3
theorem valid4 : Valid (phase 4) (phase 5) cuts:=by decide +kernel
theorem clock4 (u v w a b d e:Nat):CompleteStep (row 4 u v w a b d e) (row 5 u v w a b d e):=step_of_valid _ _ _ _ valid4
theorem valid5 : Valid (phase 5) (phase 6) cuts:=by decide +kernel
theorem clock5 (u v w a b d e:Nat):CompleteStep (row 5 u v w a b d e) (row 6 u v w a b d e):=step_of_valid _ _ _ _ valid5
theorem valid6 : Valid (phase 6) (phase 7) cuts:=by decide +kernel
theorem clock6 (u v w a b d e:Nat):CompleteStep (row 6 u v w a b d e) (row 7 u v w a b d e):=step_of_valid _ _ _ _ valid6
theorem valid7 : Valid (phase 7) (phase 8) cuts:=by decide +kernel
theorem clock7 (u v w a b d e:Nat):CompleteStep (row 7 u v w a b d e) (row 8 u v w a b d e):=step_of_valid _ _ _ _ valid7
theorem valid8 : Valid (phase 8) (phase 9) cuts:=by decide +kernel
theorem clock8 (u v w a b d e:Nat):CompleteStep (row 8 u v w a b d e) (row 9 u v w a b d e):=step_of_valid _ _ _ _ valid8
theorem tile_births :
    segment (phase 0) 57 58=[9] ∧
    segment (phase 0) 130 131=[9] ∧
    segment (phase 0) 207 208=[9] ∧
    segment (phase 0) 282 283=[9] ∧
    segment (phase 0) 369 370=[9] ∧
    segment (phase 0) 450 451=[9] ∧
    segment (phase 0) 525 526=[0] ∧
    segment (phase 1) 130 131=[18] ∧ segment (phase 4) 207 208=[0] ∧
    segment (phase 8) 369 370=[9] ∧
    (state (phase 8) 369).low=0 ∧ (state (phase 8) 369).high=0 ∧
    segment (phase 9) 57 58=[9] ∧
    segment (phase 9) 130 131=[18] ∧
    segment (phase 9) 207 208=[0] ∧
    segment (phase 9) 282 283=[9] ∧
    segment (phase 9) 369 370=[18] ∧
    segment (phase 9) 450 451=[9] ∧
    segment (phase 9) 525 526=[0] :=by decide +kernel
theorem true_centers :
    (phase 0).center=none ∧
    (phase 1).center=some 0 ∧
    (phase 2).center=some 0 ∧
    (phase 3).center=some 0 ∧
    (phase 4).center=some 0 ∧
    (phase 5).center=none ∧
    (phase 6).center=none ∧
    (phase 7).center=none ∧
    (phase 8).center=none ∧
    (phase 9).center=some 0 :=by decide +kernel
theorem mem_prefix (p:Phase) (u v w a b d e x:Nat) (hx:x∈segment p 0 57):
    x∈(word p (param u v w a b d e) cuts).pairs :=by
  unfold word cuts
  simp only [stretch]
  exact List.mem_append_left _ (List.mem_append_left _ hx)
theorem high0 (u v w a b d e:Nat):∃x∈(row 0 u v w a b d e).pairs,9<x ∧ x≠11:=by
  exact ⟨10,mem_prefix _ _ _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high1 (u v w a b d e:Nat):∃x∈(row 1 u v w a b d e).pairs,9<x ∧ x≠11:=by
  exact ⟨10,mem_prefix _ _ _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high2 (u v w a b d e:Nat):∃x∈(row 2 u v w a b d e).pairs,9<x ∧ x≠11:=by
  exact ⟨17,mem_prefix _ _ _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high3 (u v w a b d e:Nat):∃x∈(row 3 u v w a b d e).pairs,9<x ∧ x≠11:=by
  exact ⟨16,mem_prefix _ _ _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high4 (u v w a b d e:Nat):∃x∈(row 4 u v w a b d e).pairs,9<x ∧ x≠11:=by
  exact ⟨10,mem_prefix _ _ _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high5 (u v w a b d e:Nat):∃x∈(row 5 u v w a b d e).pairs,9<x ∧ x≠11:=by
  exact ⟨10,mem_prefix _ _ _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high6 (u v w a b d e:Nat):∃x∈(row 6 u v w a b d e).pairs,9<x ∧ x≠11:=by
  exact ⟨15,mem_prefix _ _ _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high7 (u v w a b d e:Nat):∃x∈(row 7 u v w a b d e).pairs,9<x ∧ x≠11:=by
  exact ⟨12,mem_prefix _ _ _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high8 (u v w a b d e:Nat):∃x∈(row 8 u v w a b d e).pairs,9<x ∧ x≠11:=by
  exact ⟨10,mem_prefix _ _ _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high9 (u v w a b d e:Nat):∃x∈(row 9 u v w a b d e).pairs,9<x ∧ x≠11:=by
  exact ⟨12,mem_prefix _ _ _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
#print axioms clock0
#print axioms clock1
#print axioms clock2
#print axioms clock3
#print axioms clock4
#print axioms clock5
#print axioms clock6
#print axioms clock7
#print axioms clock8
#print axioms tile_births
#print axioms true_centers
#print axioms high0
#print axioms high1
#print axioms high2
#print axioms high3
#print axioms high4
#print axioms high5
#print axioms high6
#print axioms high7
#print axioms high8
#print axioms high9

theorem copies_rep (n k x:Nat):copies (List.replicate n x) k=List.replicate (n*k) x:=by
  induction k with
  |zero=>rfl
  |succ k ih=>simp only [copies,ih,List.replicate_append_replicate,Nat.mul_succ,Nat.add_comm]
theorem repJoin (a b x:Nat) (s:List Nat):List.replicate a x++(List.replicate b x++s)=List.replicate (a+b) x++s:=by
  rw [←List.append_assoc,List.replicate_append_replicate]
def C0_0:List Nat:=[10,4,6,4,1,7,9,11,2,9,0,9,6,9,17,4,0,3,0,2,1,1,3,4,2,7,0,0,15,9,0,7,9,15,7,4,6,3,6,9,2,3,2,9,3,9,5,1,1,5,15]
def C0_1:List Nat:=[3,4,8,8,4,0,6,0,7,6,7,0,3,6,3,5,2,3,9,11,18,9,3,9,9,2,7,5,6,8,8,7,9,6,9,5,1,9,12,0,9,0,7,7,9,11,8,5,3,5,8]
def C0_2:List Nat:=[8,5,3,5,8,11,9,7,7,0,9,0,12,9,1,5,9,6,9,7,8,8,6,5,7,2,9,9,3,9,18,11,9,3,2,5,3,6,3,0,7,6,7,0,6,0,4,8,8,4,3,9,14,2,14]
def C0_3:List Nat:=[3,5,6,4,1,7,9,11,2,9,0,9,6,9,17,4,0,3,0,2,1,1,3,4,2,7,0,0,15,9,0,7,9,15,7,4,6,3,6,9,2,3,2,9,3,9,5,1,1,5,15]
def C0_4:List Nat:=[4,8,11,9,6,4,11,9,0,8,3,0,8,6,3,0,3,6,4,9,13,2,8,1,2,9,14,7,9,4,5,3,9,18,1,5,6,0,3,5,3,6,8,2,8,0,3,8,2,2,7,6,3,9,13,18,7,2,0,4,5,9,6,7,4]
def C0_5:List Nat:=[16,8,1,3,1,1,13,9,2,2,8,3,0,8,2,8,6,3,5,3,0,6,5,1,18,9,3,5,4,9,7,14,9,2,1,8,2,13,9,4,6,3,0,3,6,8,0,3,8,0,9,11,4,6,8,8,4,3]
def C0_6:List Nat:=[15,5,1,1,5,9,3,9,2,3,2,9,6,3,6,4,7,15,9,7,0,9,15,0,0,7,2,4,3,1,1,2,0,3,0,4,17,9,6,9,0,9,2,11,9,7,1,4,6,4,1]
def C0_7:List Nat:=[]
theorem shape0 (u v w a b d e:Nat):row 0 u v w a b d e=⟨C0_0++List.replicate (u+22) 9++C0_1++List.replicate (v+22) 9++C0_2++List.replicate (w+23) 9++C0_3++List.replicate (a+23) 9++C0_4++List.replicate (b+22) 9++C0_5++List.replicate (d+23) 9++C0_6++List.replicate (e+24) 0++C0_7,none⟩:=by
  change (⟨((C0_0++List.replicate 6 9)++copies (List.replicate 1 9) u++((List.replicate 16 9++C0_1++List.replicate 6 9)++copies (List.replicate 1 9) v++((List.replicate 16 9++C0_2++List.replicate 6 9)++copies (List.replicate 1 9) w++((List.replicate 17 9++C0_3++List.replicate 7 9)++copies (List.replicate 1 9) a++((List.replicate 16 9++C0_4++List.replicate 6 9)++copies (List.replicate 1 9) b++((List.replicate 16 9++C0_5++List.replicate 7 9)++copies (List.replicate 1 9) d++((List.replicate 16 9++C0_6++List.replicate 8 0)++copies (List.replicate 1 0) e++(List.replicate 16 0++C0_7)))))))),none⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 6+u+16=u+22 by omega,
      show 6+v+16=v+22 by omega,
      show 6+w+17=w+23 by omega,
      show 7+a+16=a+23 by omega,
      show 6+b+16=b+22 by omega,
      show 7+d+16=d+23 by omega,
      show 8+e+16=e+24 by omega]
def C4_0:List Nat:=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
def C4_1:List Nat:=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
def C4_2:List Nat:=[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6,10]
def C4_3:List Nat:=[10,13,15,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
def C4_4:List Nat:=[6,5,18,12,8,12,14,3,12,12,11,10,16,18,10,10,17,6,17,11,13,3,17,13,9,2,4,18,13,0,14,10,13,5,16,12,13,9,8,11,9,9,11,7,9,11,13,6,1,9,10,2,9,14,11,14,9,4,9,9,9,10,14]
def C4_5:List Nat:=[4,9,9,14,9,2,10,9,1,6,13,11,9,7,11,9,9,11,8,9,13,12,16,5,13,10,14,0,13,18,4,2,9,13,17,3,13,11,17,6,17,10,10,18,16,10,11,12,12,3,14,12,8,3,9,5,6]
def C4_6:List Nat:=[12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10]
def C4_7:List Nat:=[]
theorem shape4 (u v w a b d e:Nat):row 4 u v w a b d e=⟨C4_0++List.replicate (u+23) 9++C4_1++List.replicate (v+21) 18++C4_2++List.replicate (w+26) 0++C4_3++List.replicate (a+24) 9++C4_4++List.replicate (b+24) 9++C4_5++List.replicate (d+24) 9++C4_6++List.replicate (e+23) 0++C4_7,some 0⟩:=by
  change (⟨((C4_0++List.replicate 6 9)++copies (List.replicate 1 9) u++((List.replicate 17 9++C4_1++List.replicate 5 18)++copies (List.replicate 1 18) v++((List.replicate 16 18++C4_2++List.replicate 9 0)++copies (List.replicate 1 0) w++((List.replicate 17 0++C4_3++List.replicate 7 9)++copies (List.replicate 1 9) a++((List.replicate 17 9++C4_4++List.replicate 7 9)++copies (List.replicate 1 9) b++((List.replicate 17 9++C4_5++List.replicate 7 9)++copies (List.replicate 1 9) d++((List.replicate 17 9++C4_6++List.replicate 7 0)++copies (List.replicate 1 0) e++(List.replicate 16 0++C4_7)))))))),some 0⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 6+u+17=u+23 by omega,
      show 5+v+16=v+21 by omega,
      show 9+w+17=w+26 by omega,
      show 7+a+17=a+24 by omega,
      show 7+b+17=b+24 by omega,
      show 7+d+17=d+24 by omega,
      show 7+e+16=e+23 by omega]
def C8_0:List Nat:=[10,4,7,5,13,6,11,1,9,16,16,18,10,9,4,8,1,7,0,2,15,15,9,7,7,0,9,5,17,2,16,3,10,17,9,9,12,11,3,7,9,15,6,5,18,7,3,1,3,16,18,4]
def C8_1:List Nat:=[14,0,2,15,17,15,11,0,13,12,3,9,11,15,7,6,9,9,1,8,15,2,16,1,13,9,18,11,11,9,3,3,16,18,11,17,10,14,9,8,0,2,2,9,17,7,12,5,13,11,14,8]
def C8_2:List Nat:=[8,14,11,13,5,12,7,17,9,2,2,0,8,9,14,10,17,11,18,16,3,3,9,11,11,18,9,13,1,16,2,15,8,1,9,9,6,7,15,11,9,3,12,13,0,11,15,17,15,1,17,0,11]
def C8_3:List Nat:=[10,4,7,5,13,6,11,1,9,16,16,18,10,9,4,8,1,7,0,2,15,15,9,7,7,0,9,5,17,2,16,3,10,17,9,9,12,11,3,7,9,15,6,5,18,7,3,1,3,16,18,4]
def C8_4:List Nat:=[14,0,2,6,17,15,11,9,13,12,3,9,11,15,7,6,9,9,1,8,15,2,16,1,13,9,18,11,11,9,3,12,7,9,2,8,1,14,9,8,0,2,2,9,17,16,12,5,4,11,5,8]
def C8_5:List Nat:=[8,5,11,4,5,12,16,17,9,2,2,0,8,9,14,1,8,2,9,7,12,3,9,11,11,18,9,13,1,16,2,15,8,1,9,9,6,7,15,11,9,3,12,13,9,11,15,17,6,2,0,14]
def C8_6:List Nat:=[4,18,16,3,1,3,7,18,5,6,15,9,7,3,11,12,9,9,17,10,3,16,2,17,5,9,0,7,7,9,15,15,2,0,7,1,8,4,9,10,18,16,16,9,1,11,6,13,5,7,4,10]
def C8_7:List Nat:=[]
theorem shape8 (u v w a b d e:Nat):row 8 u v w a b d e=⟨C8_0++List.replicate (u+22) 9++C8_1++List.replicate (v+20) 18++C8_2++List.replicate (w+25) 0++C8_3++List.replicate (a+23) 9++C8_4++List.replicate (b+41) 9++C8_5++List.replicate (d+23) 9++C8_6++List.replicate (e+23) 0++C8_7,none⟩:=by
  change (⟨((C8_0++List.replicate 5 9)++copies (List.replicate 1 9) u++((List.replicate 17 9++C8_1++List.replicate 4 18)++copies (List.replicate 1 18) v++((List.replicate 16 18++C8_2++List.replicate 8 0)++copies (List.replicate 1 0) w++((List.replicate 17 0++C8_3++List.replicate 6 9)++copies (List.replicate 1 9) a++((List.replicate 17 9++C8_4++List.replicate 18 9)++copies (List.replicate 1 9) b++((List.replicate 23 9++C8_5++List.replicate 6 9)++copies (List.replicate 1 9) d++((List.replicate 17 9++C8_6++List.replicate 6 0)++copies (List.replicate 1 0) e++(List.replicate 17 0++C8_7)))))))),none⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 5+u+17=u+22 by omega,
      show 4+v+16=v+20 by omega,
      show 8+w+17=w+25 by omega,
      show 6+a+17=a+23 by omega,
      show 18+b+23=b+41 by omega,
      show 6+d+17=d+23 by omega,
      show 6+e+17=e+23 by omega]
def C9_0:List Nat:=[1,5,11,12,9,10,8,3,11,6,14,16,10,0,14,12,9,8,7,2,8,12,5,17,14,7,9,14,13,10,9,10,4,9,8,0,3,5,5,10,17,5,12,11,14,16,10,4,4,10,16,13,14]
def C9_1:List Nat:=[4,5,2,8,14,14,8,2,4,7,6,13,1,8,13,13,15,18,10,9,14,8,9,8,5,4,9,11,4,1,13,6,10,16,11,10,9,6,4,18,8,2,4,12,7,15,10,8,9,6,7,13,17]
def C9_2:List Nat:=[17,13,7,6,9,8,10,15,7,12,4,2,8,18,4,6,9,10,11,16,10,6,13,1,4,11,9,4,5,8,9,8,14,9,10,18,15,13,13,8,1,13,6,7,4,2,8,14,14,7,9,8,2,2]
def C9_3:List Nat:=[1,5,11,12,9,10,8,3,11,6,14,16,10,0,14,12,9,8,7,2,8,12,5,17,14,7,9,14,13,10,9,10,4,9,8,0,3,5,5,10,17,5,12,11,14,16,10,4,4,10,16,13,14]
def C9_4:List Nat:=[4,5,2,8,14,14,8,2,4,7,6,13,1,8,13,13,15,18,10,9,14,8,9,8,5,4,9,11,4,1,13,6,10,16,11,10,9,6,4,18,8,2,4,12,7,15,10,8,9,6,7,13,17]
def C9_5:List Nat:=[17,13,7,6,9,8,10,15,7,12,4,2,8,18,4,6,9,10,11,16,10,6,13,1,4,11,9,4,5,8,9,8,14,9,10,18,15,13,13,8,1,13,6,7,4,2,8,14,14,8,2,5,4]
def C9_6:List Nat:=[14,13,16,10,4,4,10,16,14,11,12,5,17,10,5,5,3,0,8,9,4,10,9,10,13,14,9,7,14,17,5,12,8,2,7,8,9,12,14,0,10,16,14,6,11,3,8,10,9,12,11,5,1]
def C9_7:List Nat:=[]
theorem shape9 (u v w a b d e:Nat):row 9 u v w a b d e=⟨C9_0++List.replicate (u+21) 9++C9_1++List.replicate (v+19) 18++C9_2++List.replicate (w+24) 0++C9_3++List.replicate (a+22) 9++C9_4++List.replicate (b+40) 18++C9_5++List.replicate (d+22) 9++C9_6++List.replicate (e+22) 0++C9_7,some 0⟩:=by
  change (⟨((C9_0++List.replicate 4 9)++copies (List.replicate 1 9) u++((List.replicate 17 9++C9_1++List.replicate 3 18)++copies (List.replicate 1 18) v++((List.replicate 16 18++C9_2++List.replicate 7 0)++copies (List.replicate 1 0) w++((List.replicate 17 0++C9_3++List.replicate 5 9)++copies (List.replicate 1 9) a++((List.replicate 17 9++C9_4++List.replicate 17 18)++copies (List.replicate 1 18) b++((List.replicate 23 18++C9_5++List.replicate 5 9)++copies (List.replicate 1 9) d++((List.replicate 17 9++C9_6++List.replicate 5 0)++copies (List.replicate 1 0) e++(List.replicate 17 0++C9_7)))))))),some 0⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 4+u+17=u+21 by omega,
      show 3+v+16=v+19 by omega,
      show 7+w+17=w+24 by omega,
      show 5+a+17=a+22 by omega,
      show 17+b+23=b+40 by omega,
      show 5+d+17=d+22 by omega,
      show 5+e+17=e+22 by omega]
#print axioms shape0
#print axioms shape4
#print axioms shape8
#print axioms shape9
end Fusion196.NestedMultiwallBirth
