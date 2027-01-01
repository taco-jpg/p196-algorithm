import MultiwallCutMacro
import NestedIndependentTimer
import FoldedAliasHitTime
namespace Fusion196.NestedTripleBoundarySplice
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.MultiwallCutMacro Fusion196.FoldedAliasHitTime Lychrel196
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def sourcePhases:List Phase:=[
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B9990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBBBBB=@;6B?43=9B9?>07939848=6B5991>B?915A5A?>7=79A9;==;;97B=88=B;41614=1323A>304A99=0<5:>:9?9;B439095?>30<7250000000527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;919755779;05::507>A<A>5A?@?14?B>1995B6=84893970>?9B9=34?B6;@=BBBBBBB=@;6B?43=9B9?>07939848=6B5991>B?915A5A?>7=79A9?00?:099B83BB3919;5;431=1=A9304A99=0<5:>:9?9;B439095?>30<725000000",none,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNNNNND:ND0:NNNNND0000000:D:D000:NNDD0:D:NND:D::NNNNNNDD:ND0:NND0000:D000:ND00:NNND:D:NNNNNNND00000:ND0:D000000000000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD000000::D0:ND00:NNNND:NNND0:NND000:D:D0000000:NNNNND0:ND:NNNNNNNNNNNND:ND0:NNNNND0000000:D:D000:NNDD0:D:NND:D::NND0:ND:::D0:ND00::D:D00:D:NDD00:NNND:D:NNNNNNND00000:ND0:D000000000",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@99921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBBBBB8>3>A;9770B0<91>B6B@8A6>@;BB39B;93;><?<9@6@9?0488439@A7AA7B392<2963647?9709?00724<1:20<04A96B0B;;9714?4:0000000:4?4179;;B0B69A40<02:1<42700?9079?7463692<293B>::>?921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBBBBB8>3>A;9770B0<91>B6B@8A6>@;BB39B;93;><?<9@6@9?0;11;1299@A7AA7B392<2963647?9709?00724<1:20<04A96B0B;;9714?4:000000",none,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWWWWLCH>SVEM77;L;FM<SLAWJCKASUPWL>:WEM>PSQTQNJAUNI04884>:UKBVKBL39=F296364BIM7;:I0072?F<D2;F0?KMAL;WPEM71?I?D000000;D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>WSOOSIM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWWWWLCH>SVEM77;L;FM<SLAWJCKASUPWL>:WEM>PSQTQNJAUNI;E1<E1=::UKBVKBL39=F296364BIM7;:I0072?F<D2;F0?KMAL;WPEM71?I?D000000",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???699<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==7664<@<7=6???@?@<<;55;?99:;=5A7:56079674232334<7@?99;41A85::5100000015::58A14;99?@7<43323247697065:7A5=;:99?;55;<<>626;5<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==766232333<96???@?@<<;55;?99:;=5A7:56079674232334<7@?99;41A85::5100000",some 0,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND:::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND000:NND:D:NNNNNNNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND000000000:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNND00:D:D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND00000000:DD:NNNNNNNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND0000000",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<95>5@6>;<<><>663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;20000002;11;A>39300<=@49664648><B>0<;0@><74200<3;;3669=4=2<4766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<46466749>;<<><>663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;200000",some 0,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NNDD:D:D:NNNNNND00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D0000000:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00::D:D:D000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND000000::NNNNNND00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D000000",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>9466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@3332500000052333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@3332500000",some 0,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00:::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D000000000000000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D0000000000",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B56999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:000000:4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B5699999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:00000",some 0,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5A:::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D00000;D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5A:::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D00000",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@9927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:510000015:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@999927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:5100000",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND00000000:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNDDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND0000000",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>599999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:4=995>8:9?64668<15A<998A53?=:>4;;988:4;9@:974939?71861;2000002;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>599=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:4=99995>8:9?64668<15A<998A53?=:>4;;988:4;9@:974939?71861;200000",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNND:NNNND::NNNDD000:D:NDD0:D000:ND:DDD0:ND:NNNND00:D:DDD:D:NND0000:D0:NDDD:D0:NNND:NDD0:D:NNNDD000::D0000:D000000:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNND:NNNND::NNNDD000:D:NDD0:D000:ND:DDD0:ND:NNNND00:D:DDDDD:D:NND0000:D0:NDDD:D0:NNND:NDD0:D:NNNDD000::D0000:D000000",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA0:699<8B10;=8<<A43;?599B>;7;829:339AA0:30>19?8B79:?2@<32500000523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA0:69999<8B10;=8<<A43;?599B>;7;829:339AA0:30>19?8B79:?2@<32500000",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNND0:D0::D:D::D:ND:D0::ND::ND:D00:::D0:ND00:D0:ND:D:::D:D0:ND:NND0:ND:::NND:D0::D0::ND:D0:D::D:D::ND:ND0000000000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNND0:D0::D:D::D:ND:D0::ND::ND:D00:::D0:ND00:D0:ND:D:::::D:D0:ND:NND0:ND:::NND:D0::D0::ND:D0:D::D:D::ND:ND00000000",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B499999>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBB8>;=5<7A922089>:A;B@339;;B9=1@2?819967?;93<=0;?A?20>994B@3137B56?973;<99A:3@2A590779??2071849:B@@91;6=574:00000:475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B499>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBB8>;=5<7A922089>:A;B@339;;B9=1@2?819967?;93<=0;?A?20>99994B@3137B56?973;<99A:3@2A590779??2071849:B@@91;6=574:00000",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?:::::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWLCSPG@FBKM220C:SOVPWJ3>:PPWNG<J=I81996BTEM>QG;PTVI2;HMM?WJ313BL5AIM7>PQNNVD>J=K5907B:TI20718?:OWUJM<EAG57?D0000;D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWLCSPG@FBKM220C:SOVPWJ3>:PPWNG<J=I81996BTEM>QG;PTVI2;HMMMM?WJ313BL5AIM7>PQNNVD>J=K5907B:TI20718?:OWUJM<EAG57?D00000",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>99994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBA=7698:?7<428B469:;@:6=14;945898>9:B?==81=67428>>82549>=@:44:@>;<5A:5530894:9:=>97>A5<82789<>0:@>6;38:9<;51000015;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>94528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBA=7698:?7<428B469:;@:6=14;945898>9:B?==81=67428>>8254999>=@:44:@>;<5A:5530894:9:=>97>A5<82789<>0:@>6;38:9<;510000",some 0,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNND000:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D0000:ND000::NNND0:NNNND:ND000000:NNNNDD:ND:D000::ND:NND:D0:NNND0000000:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNND000:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D0000:ND000::::NNND0:NNNND:ND000000:NNNNDD:ND:D000::ND:NND:D0:NNND000000",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>8999999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBB@7?<BA1;@494A@9=914>1>639299:@BA902B<87A36=>84A99A4:9998>1991>:45<?1;:60@B9102899@9?<4A4>A95921>9>27A1063;200002;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>8999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBB@7?<BA1;@494A@9=914>1>639299:@BA902B<87A36=>84A99A4:999998>1991>:45<?1;:60@B9102899@9?<4A4>A95921>9>27A1063;20000",some 0,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D:::::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNND:NNND:ND00:NNNDD0:D:D000:::NNNDD0:ND0:D0:ND0:NNND:DDDD:D000:ND0:ND:ND0:NDD000:::NNND:D:NDD000:NND0:D000:D00000:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNND:NNND:ND00:NNNDD0:D:D000:::NNNDD0:ND0:D0:ND0:NNND:DDDDDD:D000:ND0:ND:ND0:NDD000:::NNND:D:NDD000:NND0:D000:D00000",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B9999990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBB=@;6B?43=9B9?>07939848=6B5991>B?915A5A?>7=79A9?00?:0999B83BB3919;5;431=1=A9304A99=0<5:>:9?9;B439095?>30<7250000527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B9990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBB=@;6B?43=9B9?>07939848=6B5991>B?915A5A?>7=79A9?00?:099999B83BB3919;5;431=1=A9304A99=0<5:>:9?9;B439095?>30<7250000",some 0,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNND:ND0:NNNNND0000000:D:D000:NNDD0:D:NND:D::NND0:ND::::D0:ND00::D:D00:D:NDD00:NNND:D:NNNNNNND00000:ND0:D000000000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNND:ND0:NNNNND0000000:D:D000:NNDD0:D:NND:D::NND0:ND::::::D0:ND00::D:D00:D:NDD00:NNND:D:NNNNNNND00000:ND0:D0000000",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@99999921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBB8>3>A;9770B0<91>B6B@8A6>@;BB39B;93;><?<9@6@9?0;11;12999@A7AA7B392<2963647?9709?00724<1:20<04A96B0B;;9714?4:0000:4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@99921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBB8>3>A;9770B0<91>B6B@8A6>@;BB39B;93;><?<9@6@9?0;11;1299999@A7AA7B392<2963647?9709?00724<1:20<04A96B0B;;9714?4:0000",some 0,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWLCH>SVEM77;L;FM<SLAWJCKASUPWL>:WEM>PSQTQNJAUNI;E1<E1=:::UKBVKBL39=F296364BIM7;:I0072?F<D2;F0?KMAL;WPEM71?I?D000;D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWLCH>SVEM77;L;FM<SLAWJCKASUPWL>:WEM>PSQTQNJAUNI;E1<E1=:::::UKBVKBL39=F296364BIM7;:I0072?F<D2;F0?KMAL;WPEM71?I?D0000",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???699999<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==766232333<996???@?@<<;55;?99:;=5A7:56079674232334<7@?99;41A85::5100015::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???699<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==766232333<99996???@?@<<;55;?99:;=5A7:56079674232334<7@?99;41A85::510000",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND::::::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND00000000:DDD:NNNNNNNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND000000:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND:::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND00000000:DDDDD:NNNNNNNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND000000",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<464667499>;<<><>663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;20002;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<46466749999>;<<><>663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;20000",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND000000:::NNNNNND00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D0000:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND000000:::::NNNNNND00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D00000",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>9999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@3332500052333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>999999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@333250000",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDDDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D000000000000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00:::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDDDDDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D000000000",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B56999999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:000:4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B5699999999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:0000",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5A::::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D00;D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5A::::::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D0000",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@9999927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:510015:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@999999927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:51000",some 0,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNDDDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND00000:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNDDDDDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND00000",0⟩
]
def sourcePhase (t:Nat):Phase:=sourcePhases.getD t ⟨"",none,"",0⟩
def targetPhases:List Phase:=[
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>99994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBA=7698:?7<428B469:;@:6=14;945898>9:B?==81=67428>>82549>=@:44:@>;<5A:5530894:9:=>97>A5<82789<>0:@>6;38:9<;51000015;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>94528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBA=7698:?7<428B469:;@:6=14;945898>9:B?==81=67428>>8254999>=@:44:@>;<5A:5530894:9:=>97>A5<82789<>0:@>6;38:9<;510000",some 0,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNND000:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D0000:ND000::NNND0:NNNND:ND000000:NNNNDD:ND:D000::ND:NND:D0:NNND0000000:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNND000:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D0000:ND000::::NNND0:NNNND:ND000000:NNNNDD:ND:D000::ND:NND:D0:NNND000000",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>8999999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBB@7?<BA1;@494A@9=914>1>639299:@BA902B<87A36=>84A99A4:9998>1991>:45<?1;:60@B9102899@9?<4A4>A95921>9>27A1063;200002;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>8999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBB@7?<BA1;@494A@9=914>1>639299:@BA902B<87A36=>84A99A4:999998>1991>:45<?1;:60@B9102899@9?<4A4>A95921>9>27A1063;20000",some 0,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D:::::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNND:NNND:ND00:NNNDD0:D:D000:::NNNDD0:ND0:D0:ND0:NNND:DDDD:D000:ND0:ND:ND0:NDD000:::NNND:D:NDD000:NND0:D000:D00000:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNND:NNND:ND00:NNNDD0:D:D000:::NNNDD0:ND0:D0:ND0:NNND:DDDDDD:D000:ND0:ND:ND0:NDD000:::NNND:D:NDD000:NND0:D000:D00000",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B9999990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBB=@;6B?43=9B9?>07939848=6B5991>B?915A5A?>7=79A9?00?:0999B83BB3919;5;431=1=A9304A99=0<5:>:9?9;B439095?>30<7250000527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B9990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBB=@;6B?43=9B9?>07939848=6B5991>B?915A5A?>7=79A9?00?:099999B83BB3919;5;431=1=A9304A99=0<5:>:9?9;B439095?>30<7250000",some 0,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNND:ND0:NNNNND0000000:D:D000:NNDD0:D:NND:D::NND0:ND::::D0:ND00::D:D00:D:NDD00:NNND:D:NNNNNNND00000:ND0:D000000000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNND:ND0:NNNNND0000000:D:D000:NNDD0:D:NND:D::NND0:ND::::::D0:ND00::D:D00:D:NDD00:NNND:D:NNNNNNND00000:ND0:D0000000",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@99999921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBB8>3>A;9770B0<91>B6B@8A6>@;BB39B;93;><?<9@6@9?0;11;12999@A7AA7B392<2963647?9709?00724<1:20<04A96B0B;;9714?4:0000:4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@99921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBB8>3>A;9770B0<91>B6B@8A6>@;BB39B;93;><?<9@6@9?0;11;1299999@A7AA7B392<2963647?9709?00724<1:20<04A96B0B;;9714?4:0000",some 0,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWLCH>SVEM77;L;FM<SLAWJCKASUPWL>:WEM>PSQTQNJAUNI;E1<E1=:::UKBVKBL39=F296364BIM7;:I0072?F<D2;F0?KMAL;WPEM71?I?D000;D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWLCH>SVEM77;L;FM<SLAWJCKASUPWL>:WEM>PSQTQNJAUNI;E1<E1=:::::UKBVKBL39=F296364BIM7;:I0072?F<D2;F0?KMAL;WPEM71?I?D0000",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???699999<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==766232333<996???@?@<<;55;?99:;=5A7:56079674232334<7@?99;41A85::5100015::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???699<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==766232333<99996???@?@<<;55;?99:;=5A7:56079674232334<7@?99;41A85::510000",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND::::::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND00000000:DDD:NNNNNNNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND000000:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND:::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND00000000:DDDDD:NNNNNNNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND000000",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<464667499>;<<><>663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;20002;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<46466749999>;<<><>663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;20000",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND000000:::NNNNNND00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D0000:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND000000:::::NNNNNND00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D00000",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>9999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@3332500052333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>999999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@333250000",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDDDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D000000000000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00:::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDDDDDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D000000000",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B56999999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:000:4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B5699999999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:0000",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5A::::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D00;D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5A::::::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D0000",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@9999927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:510015:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@999999927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:51000",some 0,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNDDDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND00000:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNDDDDDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND00000",0⟩
]
def targetPhase (t:Nat):Phase:=targetPhases.getD t ⟨"",none,"",0⟩
def cuts:List Nat:=[112, 223, 334, 389, 447]
def param (v w k g h i:Nat):Nat:=if i=112 then v else if i=223 then w else if i=334 then k else if i=389 then g else if i=447 then h else 0
def source (t v w k g h:Nat):Word:=word (sourcePhase t) (param v w k g h) cuts
theorem sourceValid0:Valid (sourcePhase 0) (sourcePhase 1) cuts:=by decide +kernel
theorem sourceValid1:Valid (sourcePhase 1) (sourcePhase 2) cuts:=by decide +kernel
theorem sourceValid2:Valid (sourcePhase 2) (sourcePhase 3) cuts:=by decide +kernel
theorem sourceValid3:Valid (sourcePhase 3) (sourcePhase 4) cuts:=by decide +kernel
theorem sourceValid4:Valid (sourcePhase 4) (sourcePhase 5) cuts:=by decide +kernel
theorem sourceValid5:Valid (sourcePhase 5) (sourcePhase 6) cuts:=by decide +kernel
theorem sourceValid6:Valid (sourcePhase 6) (sourcePhase 7) cuts:=by decide +kernel
theorem sourceValid7:Valid (sourcePhase 7) (sourcePhase 8) cuts:=by decide +kernel
theorem sourceValid8:Valid (sourcePhase 8) (sourcePhase 9) cuts:=by decide +kernel
theorem sourceValid9:Valid (sourcePhase 9) (sourcePhase 10) cuts:=by decide +kernel
theorem sourceValid10:Valid (sourcePhase 10) (sourcePhase 11) cuts:=by decide +kernel
theorem sourceValid11:Valid (sourcePhase 11) (sourcePhase 12) cuts:=by decide +kernel
theorem sourceValid12:Valid (sourcePhase 12) (sourcePhase 13) cuts:=by decide +kernel
theorem sourceValid13:Valid (sourcePhase 13) (sourcePhase 14) cuts:=by decide +kernel
theorem sourceValid14:Valid (sourcePhase 14) (sourcePhase 15) cuts:=by decide +kernel
theorem sourceValid15:Valid (sourcePhase 15) (sourcePhase 16) cuts:=by decide +kernel
theorem sourceValid16:Valid (sourcePhase 16) (sourcePhase 17) cuts:=by decide +kernel
theorem sourceValid17:Valid (sourcePhase 17) (sourcePhase 18) cuts:=by decide +kernel
theorem sourceStep (t v w k g h:Nat)(ht:t<18):CompleteStep (source t v w k g h) (source (t+1) v w k g h):=by
  apply step_of_valid
  have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8∨t=9∨t=10∨t=11∨t=12∨t=13∨t=14∨t=15∨t=16∨t=17:=by omega
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17
  · rw [h0];exact sourceValid0
  · rw [h1];exact sourceValid1
  · rw [h2];exact sourceValid2
  · rw [h3];exact sourceValid3
  · rw [h4];exact sourceValid4
  · rw [h5];exact sourceValid5
  · rw [h6];exact sourceValid6
  · rw [h7];exact sourceValid7
  · rw [h8];exact sourceValid8
  · rw [h9];exact sourceValid9
  · rw [h10];exact sourceValid10
  · rw [h11];exact sourceValid11
  · rw [h12];exact sourceValid12
  · rw [h13];exact sourceValid13
  · rw [h14];exact sourceValid14
  · rw [h15];exact sourceValid15
  · rw [h16];exact sourceValid16
  · rw [h17];exact sourceValid17
def target (t v w k g h:Nat):Word:=word (targetPhase t) (param v w k g h) cuts
theorem targetValid0:Valid (targetPhase 0) (targetPhase 1) cuts:=by decide +kernel
theorem targetValid1:Valid (targetPhase 1) (targetPhase 2) cuts:=by decide +kernel
theorem targetValid2:Valid (targetPhase 2) (targetPhase 3) cuts:=by decide +kernel
theorem targetValid3:Valid (targetPhase 3) (targetPhase 4) cuts:=by decide +kernel
theorem targetValid4:Valid (targetPhase 4) (targetPhase 5) cuts:=by decide +kernel
theorem targetValid5:Valid (targetPhase 5) (targetPhase 6) cuts:=by decide +kernel
theorem targetValid6:Valid (targetPhase 6) (targetPhase 7) cuts:=by decide +kernel
theorem targetValid7:Valid (targetPhase 7) (targetPhase 8) cuts:=by decide +kernel
theorem targetStep (t v w k g h:Nat)(ht:t<8):CompleteStep (target t v w k g h) (target (t+1) v w k g h):=by
  apply step_of_valid
  have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7:=by omega
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7
  · rw [h0];exact targetValid0
  · rw [h1];exact targetValid1
  · rw [h2];exact targetValid2
  · rw [h3];exact targetValid3
  · rw [h4];exact targetValid4
  · rw [h5];exact targetValid5
  · rw [h6];exact targetValid6
  · rw [h7];exact targetValid7
theorem same_target (v w k g h:Nat):source 18 v w k g h=target 8 v w k g h:=by
  unfold source target
  rw [show sourcePhase 18=targetPhase 8 from rfl]

theorem prefix_mem (p:Phase)(n:Nat→Nat)(i:Nat)(cs:List Nat)(x:Nat)
    (h:x∈segment p 0 i):x∈(word p n (i::cs)).pairs:=by
  unfold word stretch
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))

def width (w:Word):Nat:=2*w.pairs.length+w.center.toList.length
theorem sourceOdd (t v w k g h:Nat)(ht:t≤18):∃x∈(source t v w k g h).pairs,x%2=1:=by
  have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8∨t=9∨t=10∨t=11∨t=12∨t=13∨t=14∨t=15∨t=16∨t=17∨t=18:=by omega
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18
  · subst t
    have hp:5∈segment (sourcePhase 0) 0 112:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:15∈segment (sourcePhase 1) 0 112:=by decide +kernel
    exact ⟨15,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (sourcePhase 2) 0 112:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:11∈segment (sourcePhase 3) 0 112:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (sourcePhase 4) 0 112:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:7∈segment (sourcePhase 5) 0 112:=by decide +kernel
    exact ⟨7,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (sourcePhase 6) 0 112:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:11∈segment (sourcePhase 7) 0 112:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (sourcePhase 8) 0 112:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:7∈segment (sourcePhase 9) 0 112:=by decide +kernel
    exact ⟨7,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (sourcePhase 10) 0 112:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:11∈segment (sourcePhase 11) 0 112:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (sourcePhase 12) 0 112:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:15∈segment (sourcePhase 13) 0 112:=by decide +kernel
    exact ⟨15,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (sourcePhase 14) 0 112:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:11∈segment (sourcePhase 15) 0 112:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (sourcePhase 16) 0 112:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:7∈segment (sourcePhase 17) 0 112:=by decide +kernel
    exact ⟨7,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (sourcePhase 18) 0 112:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
theorem sourceWidth (v w k g h:Nat):width (source 0 v w k g h)=896+2*(v+w+k+g+h):=by
  change 2*((segment (sourcePhase 0) 0 112++List.replicate v (qAt (sourcePhase 0) 112)++((segment (sourcePhase 0) 112 223++List.replicate w (qAt (sourcePhase 0) 223)++((segment (sourcePhase 0) 223 334++List.replicate k (qAt (sourcePhase 0) 334)++((segment (sourcePhase 0) 334 389++List.replicate g (qAt (sourcePhase 0) 389)++((segment (sourcePhase 0) 389 447++List.replicate h (qAt (sourcePhase 0) 447)++((raw (sourcePhase 0)).drop 447))))))))))).length+(sourcePhase 0).center.toList.length=_
  simp only [List.length_append,List.length_replicate]
  have h0:(segment (sourcePhase 0) 0 112).length=112:=by decide +kernel
  have h1:(segment (sourcePhase 0) 112 223).length=111:=by decide +kernel
  have h2:(segment (sourcePhase 0) 223 334).length=111:=by decide +kernel
  have h3:(segment (sourcePhase 0) 334 389).length=55:=by decide +kernel
  have h4:(segment (sourcePhase 0) 389 447).length=58:=by decide +kernel
  have hTail:((raw (sourcePhase 0)).drop 447).length=1:=by decide +kernel
  have hC:(sourcePhase 0).center.toList.length=0:=by decide +kernel
  rw [h0,h1,h2,h3,h4,hTail,hC]
  omega
theorem sourceReal (v w k g h n:Nat)(h0:Realizes n (source 0 v w k g h)):
    ∀t,t≤18→Realizes (orbit n t) (source t v w k g h):=by
  intro t;induction t with
  |zero=>intro _;exact h0
  |succ t ih=>
    intro ht
    exact complete_numeric_step (sourceStep t v w k g h (by omega)) _ (ih (by omega))
theorem targetOdd (t v w k g h:Nat)(ht:t≤8):∃x∈(target t v w k g h).pairs,x%2=1:=by
  have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8:=by omega
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8
  · subst t
    have hp:1∈segment (targetPhase 0) 0 112:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:11∈segment (targetPhase 1) 0 112:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (targetPhase 2) 0 112:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:15∈segment (targetPhase 3) 0 112:=by decide +kernel
    exact ⟨15,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (targetPhase 4) 0 112:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:11∈segment (targetPhase 5) 0 112:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (targetPhase 6) 0 112:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:7∈segment (targetPhase 7) 0 112:=by decide +kernel
    exact ⟨7,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (targetPhase 8) 0 112:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
theorem targetWidth (v w k g h:Nat):width (target 0 v w k g h)=899+2*(v+w+k+g+h):=by
  change 2*((segment (targetPhase 0) 0 112++List.replicate v (qAt (targetPhase 0) 112)++((segment (targetPhase 0) 112 223++List.replicate w (qAt (targetPhase 0) 223)++((segment (targetPhase 0) 223 334++List.replicate k (qAt (targetPhase 0) 334)++((segment (targetPhase 0) 334 389++List.replicate g (qAt (targetPhase 0) 389)++((segment (targetPhase 0) 389 447++List.replicate h (qAt (targetPhase 0) 447)++((raw (targetPhase 0)).drop 447))))))))))).length+(targetPhase 0).center.toList.length=_
  simp only [List.length_append,List.length_replicate]
  have h0:(segment (targetPhase 0) 0 112).length=112:=by decide +kernel
  have h1:(segment (targetPhase 0) 112 223).length=111:=by decide +kernel
  have h2:(segment (targetPhase 0) 223 334).length=111:=by decide +kernel
  have h3:(segment (targetPhase 0) 334 389).length=55:=by decide +kernel
  have h4:(segment (targetPhase 0) 389 447).length=58:=by decide +kernel
  have hTail:((raw (targetPhase 0)).drop 447).length=2:=by decide +kernel
  have hC:(targetPhase 0).center.toList.length=1:=by decide +kernel
  rw [h0,h1,h2,h3,h4,hTail,hC]
  omega
theorem targetReal (v w k g h n:Nat)(h0:Realizes n (target 0 v w k g h)):
    ∀t,t≤8→Realizes (orbit n t) (target t v w k g h):=by
  intro t;induction t with
  |zero=>intro _;exact h0
  |succ t ih=>
    intro ht
    exact complete_numeric_step (targetStep t v w k g h (by omega)) _ (ih (by omega))
theorem target_shape (v w k g h:Nat):target 0 v w k g h=
    Fusion196.NestedIndependentTimer.shape 4 (4+v) 1 (4+w) 1 (4+k) (3+g) (4+h):=by
  change (⟨(segment (targetPhase 0) 0 112++List.replicate v (qAt (targetPhase 0) 112)++((segment (targetPhase 0) 112 223++List.replicate w (qAt (targetPhase 0) 223)++((segment (targetPhase 0) 223 334++List.replicate k (qAt (targetPhase 0) 334)++((segment (targetPhase 0) 334 389++List.replicate g (qAt (targetPhase 0) 389)++((segment (targetPhase 0) 389 447++List.replicate h (qAt (targetPhase 0) 447)++((raw (targetPhase 0)).drop 447)))))))))),(targetPhase 0).center⟩:Word)=_
  have h0:segment (targetPhase 0) 0 112=Fusion196.NestedIndependentTimer.A++List.replicate 4 9++Fusion196.NestedIndependentTimer.W++List.replicate 2 18:=by decide +kernel
  have hx0:qAt (targetPhase 0) 112=18:=by decide +kernel
  have h1:segment (targetPhase 0) 112 223=List.replicate 2 18++Fusion196.NestedIndependentTimer.R++List.replicate 1 9++Fusion196.NestedIndependentTimer.C++List.replicate 2 0:=by decide +kernel
  have hx1:qAt (targetPhase 0) 223=0:=by decide +kernel
  have h2:segment (targetPhase 0) 223 334=List.replicate 2 0++Fusion196.NestedIndependentTimer.A++List.replicate 1 9++Fusion196.NestedIndependentTimer.W++List.replicate 2 18:=by decide +kernel
  have hx2:qAt (targetPhase 0) 334=18:=by decide +kernel
  have h3:segment (targetPhase 0) 334 389=List.replicate 2 18++Fusion196.NestedIndependentTimer.R++List.replicate 0 9:=by decide +kernel
  have hx3:qAt (targetPhase 0) 389=9:=by decide +kernel
  have h4:segment (targetPhase 0) 389 447=List.replicate 3 9++Fusion196.NestedIndependentTimer.C++List.replicate 2 0:=by decide +kernel
  have hx4:qAt (targetPhase 0) 447=0:=by decide +kernel
  have hTail:(raw (targetPhase 0)).drop 447=List.replicate 2 0:=by decide +kernel
  have hC:(targetPhase 0).center=some 0:=by decide +kernel
  rw [h0,hx0,h1,hx1,h2,hx2,h3,hx3,h4,hx4,hTail,hC]
  unfold Fusion196.NestedIndependentTimer.shape
  simp only [List.append_assoc,Fusion196.SingletonRelay.repJoin]
  rw [show 2+(v+2)=4+v by omega]
  rw [show 2+(w+2)=4+w by omega]
  rw [show 2+(k+2)=4+k by omega]
  rw [show 0+(g+3)=3+g by omega]
  rw [←Fusion196.MultiwallRecharge.repSum,show (2+h)+2=4+h by omega]

theorem boundary_descent (v w k g h m:Nat)
    (hm:Realizes m (Fusion196.NestedIndependentTimer.shape 4 (4+v) 1 (4+w) 1 (4+k) (3+g) (4+h))):
    ∃ n,0<n∧Realizes n (source 0 v w k g h)∧
      width (source 0 v w k g h)+3=width (target 0 v w k g h)∧
      orbit n 19=orbit m 9∧∀j,FirstHit m j→FirstHit n (j+10):=by
  rw [←target_shape] at hm
  obtain ⟨n,hn,h0⟩:=complete_numeric_realization (sourceStep 0 v w k g h (by decide))
  have hS:=sourceReal v w k g h n h0
  have hT:=targetReal v w k g h m hm
  have hR:=hS 18 (by decide)
  have hQ:=hT 8 (by decide)
  rw [same_target] at hR
  have hEq:orbit n 19=orbit m 9:=same_next hR hQ
  refine ⟨n,hn,h0,?_,hEq,?_⟩
  · rw [sourceWidth,targetWidth];omega
  · intro j hh
    have hb:9≤j:=by
      by_cases hlt:j<9
      · have hp:=real_odd_not_palindrome _ _ (hT j (by omega)) (targetOdd j v w k g h (by omega))
        exact False.elim (hp hh.1)
      · omega
    have hN:∀i,i<19→¬Palindrome (orbit n i):=fun i hi=>real_odd_not_palindrome _ _ (hS i (by omega)) (sourceOdd i v w k g h (by omega))
    have hK:=common_future_hit hEq hN hh hb
    rw [show 19+(j-9)=j+10 by omega] at hK
    exact hK

#print axioms same_target
#print axioms target_shape
#print axioms boundary_descent
end Fusion196.NestedTripleBoundarySplice
