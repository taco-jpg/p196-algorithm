import MultiwallCutMacro
import MultiwallVariableRecharge

/-! SOURCE_ONLY / NOT COMPILED. Fifteen actual steps from four independent nine stocks.
One base loop cell at each cut was inserted to reuse the original Valid interface.
The center uses the original doubled coefficient. -/
namespace Fusion196.FifteenClockFourNineAncestor
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.MultiwallCutMacro
open Fusion196.MultiwallVariableRecharge (SafePath SafeWord of_family)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases : List Phase := [
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???699999999<?:8??1258507A99><>2010@0=0B:?<126<510:<A5?A?:48B067?6B57:?=<814999B06?@<>@<5?@A@4:=10A;A55A;<50@255790?8B52<:0<A72=00B4B1?5932<=199@>A795?524B;4AB2?@?2=5:71102<9<035B050@2:AB?527;102<1B1?:=>44999?",some 8,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND:::::::::NND:ND000000:NNNNND000:D:D:NNND00:D00:NND:NNND0:D00:D:D0:NNND00::::D0:NNNNND:NNND:ND0:NND0:NND0:D00000:D:D0:ND:ND0:D0:D:D:D000:ND:::NND00:D00:ND:ND:NND:D:D0000:NND00:D00:D:NNND00:D00:D:D:NNND0::::D",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>999999995<1B;;34:@:0??00:695021<262A2<534=4;2116?<;@<19A@1<?:>@;?1<85A29999@1=;>6:>5<;>@=:1731?4?;;?45;1<5::>B1:B@;55125??5611@:@4:;B6557499=:??B;:;49A3:?A6;>;66<0?220550516;@1:1<61@B;;4?230544@4;28999999:",some 18,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDDDDD:D:NND0:NND:ND0:D00000:D00:D:D00:D:D000:NNNND::ND:NNNNNND:D0:D:::::D:NND:ND:NNNNND000:D:NNND0:D:D:NNND:NNND0000:ND000:NND:NND0000:::NNNNNNND::D:NND:NND0:D:D00000000:ND:D:D0:NNND:D00000:D:D0:::::::N",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999999999<44A43791>12;;110=B:04345<5>64;696:2522=;64>549?=45<2:>4;44A;>69999<4749>19<54:>813>63::;44;9;244<12:A41B>3;:24;;;;<23=2=:14A=::>99972<<B423:9>81<?>3:3==42:540::0:2=3=4044=3=B43::560:89<:25A9999991",some 18,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::::D0:D0000:D0:ND00:NND0000:D:D0:D00:D000:ND0:D0::ND0:D:ND:D0:NND:::::D00::D::D0:ND00:D0:NND0:NND00:D0:ND0:ND:ND0:NNNND0:D:ND0:NNNNDDDD0:NND00:NND0:NND:D:ND0:D00:ND:D:D:D000:D:ND0:ND00:D::ND0:DDDDDDD:",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999999999499>96>B3835333217B11868;4<8=92=B=05:4573=98;99;79;4619:299?49>999949>998494;919A278=7123993035894351?93A9831593444557667139?8229999?556A947109A35<980877950;81112066869089687A9711;<10B9515;>9999994",some 16,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMM?::HMASL383533321BL1186CE?FCGM=RWG0@D457>GMCPNNEB:E46<:D=::I?:HMMMM?:HMM849?EM<:K27CG712399303589435<IM>KM8315934445576671>:I82=::::I55AKM471;:K3@FM8087795;E8111206686908968BKM71<PF1;LM51@PHMMMMMM?",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A45472999999999>>944@;><;;8866538@:29>>:67;<3<6==45659<:73B:2029A16:7;03<95:>44999>>449B<==61;;7:9?<;835<B<338=A=78675=;7B;46><7889:<=<=84=5>:4<9995;:;>7>;81:7;882B88?>@>52:922326<>>?98A?>??7A82354198?6677499999>;",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::::::NDD0:NNNNND000000:ND::NND0:ND:D:ND000::ND0:ND00::D0:D:D0:DD:ND0::::ND0::NNND0:ND:NNNND00:NND00:NND0000:ND:ND0:ND00::NNNND0:D:ND:DDDD:NNND:ND0:D:D00:D0:NNND0:DD0000:NNNDD:NNNND:D0000000:D0000::::::NN",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>599999999999999=4:643A@<<:6A=1699:1=?3584>779:<;951?7A15059>3=0@21749<199999999999A687=333@10<63A6;5B576A7@7?@<>;73@A39=95?@A916867A96<91:4999<3249@93A30@2A@5@AA;:>9;5095464=5::;9B?<:<;@>A46:82BA:=<>>99999994",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::NNDD0:D:D000::D:D:D000::D::::::::::::D00:D00:D0:D0:D:D:D00:D:D:NNNND0:ND::DD:NNDD0000:DD:DD:D::::D00::DD:D0:D:ND:NNNNNNND000000:D:NNNNNNNNNNNND0:D0:NNNNNNDDDDDDDD0",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<999999999999996:0=87?>661>?73=99047;7:@98??91639;3:@>3:0;98862<52>994499999999999>=@?6767<314=7>>2<@;>=>@<@;>6:3?7=?8969<;>?93<@<?>9>4940:99947499<98>71<6?=<=@@42:03;0B:8<96<1240B<6264>:?9=0A5A@286:999999999",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDDD:D:D0:ND00:ND0:DDD00:D:NDD:NDD00::D:NND:D:DD000:D0:DDD0::::::::::::NNND000:D00:D:ND:NNNNNNNNNND:D:D:ND00::NNNDD:NNNNNND000:DDDD00:::DD:D0:D:NNNNND0:D0:D:ND:DD:D000:ND000:NNNND:D:ND00:NNNNNNNNNN",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B499999999999999>026A?;9=<39;?769918?2@1=9B;;93<79281>980229A@<54;5899999999999999998>;=><?47296@9965>4:8:>6>49>08:@7;AB=954:;985>6<:099B8109999>99949B8?34>;868>=9501722A1B49>43481A5=4<992<072><?=5@=1000000000",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?::::::::::::::H02AVTPNRF>:PI76991CI=J<RNWPEM>F7928<HM802=:VUF5?E589999999999999999CSPRSQI4729AJMM6@H?DCOHAH?:H0COJBPVWGM5?OEM8@HAQD;::L81;::::HMMM?:LCI3?SE86CSGM50172=K<L?:H4348<K@G?FMM=F07=SQTG@UG1000000000",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>99999999999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBBBBBBBBBBBA=76989:;9;?=69@;:95996;;9>45898>9:A=3?9531B=:;941:98A91:9994499>>8A>9797:>>=93?51894:9:=>4977<99=98729<5379789:9<;5100000000",some 0,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDDDDDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNNNNNNNNNNNND000::NNNNND::NNDD000:NNND0000:NNNND:DD00:NNNDD0:DD:DD:DDDD0:::ND:NDD00:NNNDD:D0000:NNNND000:NNNDD00::D00000::NNND0000000000",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>8999999999999999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBBBBBBBBBBBBB@7?<BA91404<7>9=419;BB=34099:@BA902@78:9;63A82399309B>940999999999B?99?B?1::798:;2@B9102899B>?50079A>594;6>B>A91063;200000000",some 0,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D::::::::::::::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNNNNNNNNNNNNND:NNNDD000:D:NND0::NNND00:::NNNDD0:D0:NND0:D000000::NDD0::::::::::NNNNNND:ND00:ND:NDD000:::NND000::ND00:D:NNNDD000:D000000000",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B9999999999999990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBBBBBBBBBBBBB=@;6B?938094@9079393BB7781991>B?915<?A103=7>A46BB619A9991999999999A<00<B;411?BA136=A9304A99A:;;00?9?9;B92>9B:?930<72500000000",some 0,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDDDDDDDDDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNNNNNNNNNNNNND:NDD0000:DD00000:ND000000:NNDD0:NND00:D:ND0:ND0::DDDD::::::::::ND0:NND00:NND00:NDD00:NNNNNND0:NNNNNDD:NNNNDD0:D00000000000",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@99999999999999921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBBBBBBBBBBBBB8>3>A;97@0B9<91>B6B7AA?>@2BB39B;93;5<?3076@9?9=AA=39>9994999999999?5115B3923;B?36=7?9709?00@24311;0<04A9690B2;9714?4:00000000",some 0,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMMMMMMMMMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWWWWWWWWWWWWLCH>SVEMBJ;WNFM<SLALBVVTSJ=WL>:WEM>E@QI307AUNTNRVVG>:HMMM?:::::::::I511@L392>PWI3AGBIM7;:I0;J2431<E;F0?KM69;L=EM71?I?D00000000",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???699999999999999<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==7664<@<7=4499>>999999995;626><<;55;?99:;=5A7:56079674232334<7@?99;41A85::5100000000",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND:::::::::::::::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNNNNNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND000:NND:D0:::NDDDDDDDDD:D00:NNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND0000000000",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>999999999999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<95>5@699999999999999<2=4=9663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;200000000",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDDDDDDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNNNNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NNDD:D:D:::::::::::::::D:D:DD00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D000000000",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649999999999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>99999999999999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@3332500000000",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00:::::::::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDDDDDDDDDDDDDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D0000000000000",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B569999999999999999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:00000000",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5A::::::::::::::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D00000000",1⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List Nat := [60,126,192,255]
def param (u h v z i : Nat) : Nat := if i=60 then u else if i=126 then h else if i=192 then v else if i=255 then z else 0
def row (t u h v z : Nat) : Word := word (phase t) (param u h v z) cuts

def Edge (t : Nat) : Prop := Valid (phase t) (phase (t+1)) cuts
instance (t : Nat) : Decidable (Edge t) := by unfold Edge; infer_instance
theorem edge_0 : Edge 0 := by decide +kernel
theorem edge_1 : Edge 1 := by decide +kernel
theorem edge_2 : Edge 2 := by decide +kernel
theorem edge_3 : Edge 3 := by decide +kernel
theorem edge_4 : Edge 4 := by decide +kernel
theorem edge_5 : Edge 5 := by decide +kernel
theorem edge_6 : Edge 6 := by decide +kernel
theorem edge_7 : Edge 7 := by decide +kernel
theorem edge_8 : Edge 8 := by decide +kernel
theorem edge_9 : Edge 9 := by decide +kernel
theorem edge_10 : Edge 10 := by decide +kernel
theorem edge_11 : Edge 11 := by decide +kernel
theorem edge_12 : Edge 12 := by decide +kernel
theorem edge_13 : Edge 13 := by decide +kernel
theorem edge_14 : Edge 14 := by decide +kernel
theorem finite_edge (t : Nat) (ht : t < 15) : Edge t := by
  by_cases h0:t=0
  · rw [h0]; exact edge_0
  by_cases h1:t=1
  · rw [h1]; exact edge_1
  by_cases h2:t=2
  · rw [h2]; exact edge_2
  by_cases h3:t=3
  · rw [h3]; exact edge_3
  by_cases h4:t=4
  · rw [h4]; exact edge_4
  by_cases h5:t=5
  · rw [h5]; exact edge_5
  by_cases h6:t=6
  · rw [h6]; exact edge_6
  by_cases h7:t=7
  · rw [h7]; exact edge_7
  by_cases h8:t=8
  · rw [h8]; exact edge_8
  by_cases h9:t=9
  · rw [h9]; exact edge_9
  by_cases h10:t=10
  · rw [h10]; exact edge_10
  by_cases h11:t=11
  · rw [h11]; exact edge_11
  by_cases h12:t=12
  · rw [h12]; exact edge_12
  by_cases h13:t=13
  · rw [h13]; exact edge_13
  by_cases h14:t=14
  · rw [h14]; exact edge_14
  omega

theorem step_at (t u h v z : Nat) (ht : t < 15) : CompleteStep (row t u h v z) (row (t+1) u h v z) :=
  step_of_valid _ _ _ _ (finite_edge t ht)

def SafePre (t : Nat) : Prop := (segment (phase t) 0 60).any (fun q=>decide (9<q ∧ q≠11))=true
instance (t : Nat) : Decidable (SafePre t) := by unfold SafePre; infer_instance
theorem pre_0 : SafePre 0 := by decide +kernel
theorem pre_1 : SafePre 1 := by decide +kernel
theorem pre_2 : SafePre 2 := by decide +kernel
theorem pre_3 : SafePre 3 := by decide +kernel
theorem pre_4 : SafePre 4 := by decide +kernel
theorem pre_5 : SafePre 5 := by decide +kernel
theorem pre_6 : SafePre 6 := by decide +kernel
theorem pre_7 : SafePre 7 := by decide +kernel
theorem pre_8 : SafePre 8 := by decide +kernel
theorem pre_9 : SafePre 9 := by decide +kernel
theorem pre_10 : SafePre 10 := by decide +kernel
theorem pre_11 : SafePre 11 := by decide +kernel
theorem pre_12 : SafePre 12 := by decide +kernel
theorem pre_13 : SafePre 13 := by decide +kernel
theorem pre_14 : SafePre 14 := by decide +kernel
theorem pre_15 : SafePre 15 := by decide +kernel
theorem finite_safe (t : Nat) (ht : t ≤ 15) : SafePre t := by
  by_cases h0:t=0
  · rw [h0]; exact pre_0
  by_cases h1:t=1
  · rw [h1]; exact pre_1
  by_cases h2:t=2
  · rw [h2]; exact pre_2
  by_cases h3:t=3
  · rw [h3]; exact pre_3
  by_cases h4:t=4
  · rw [h4]; exact pre_4
  by_cases h5:t=5
  · rw [h5]; exact pre_5
  by_cases h6:t=6
  · rw [h6]; exact pre_6
  by_cases h7:t=7
  · rw [h7]; exact pre_7
  by_cases h8:t=8
  · rw [h8]; exact pre_8
  by_cases h9:t=9
  · rw [h9]; exact pre_9
  by_cases h10:t=10
  · rw [h10]; exact pre_10
  by_cases h11:t=11
  · rw [h11]; exact pre_11
  by_cases h12:t=12
  · rw [h12]; exact pre_12
  by_cases h13:t=13
  · rw [h13]; exact pre_13
  by_cases h14:t=14
  · rw [h14]; exact pre_14
  by_cases h15:t=15
  · rw [h15]; exact pre_15
  omega

theorem safe_at (t u h v z : Nat) (ht : t ≤ 15) : SafeWord (row t u h v z) := by
  obtain ⟨q,hq,hv⟩:=List.any_eq_true.mp (finite_safe t ht)
  have he : 9<q ∧ q≠11 := of_decide_eq_true hv
  refine ⟨q,?_,he⟩
  change q ∈ segment (phase t) 0 60 ++ List.replicate (param u h v z 60) (qAt (phase t) 60) ++ stretch (phase t) 60 (param u h v z) [126,192,255]
  simp only [List.mem_append]
  exact Or.inl (Or.inl hq)

theorem ancestor_path (u h v z : Nat) : SafePath 15 (row 0 u h v z) (row 15 u h v z) :=
  of_family (fun t=>row t u h v z) 15 (fun t ht=>step_at t u h v z ht) (fun t ht=>safe_at t u h v z ht)

#print axioms ancestor_path
end Fusion196.FifteenClockFourNineAncestor
