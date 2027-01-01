import SingletonRelay
namespace Fusion196.ArbitraryInnerOuterTimer
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase repSum)
open Fusion196.MultiwallCutMacro
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! A genuine P53 outer four-stock outerPrefix with a zero separation chamber.
The cut port at the embedded inner number is exactly the original initial
port with started=true. Thus any true inner CompleteStep of the same clock
can be embedded, including inner contacts, while the outer outerPrefix runs.
No assumption on inner stock shape or final center. -/
def entered (g : Nat) : State := { initial g with started := true }

theorem transition_entered (g x : Nat) (t : State)
    (h : Transition (initial g) x t) : Transition (entered g) x t := by
  unfold Transition at h ⊢
  rcases h with ⟨hq,hpos,hhi,hcarry,hnext⟩
  refine ⟨hq, ?_, hhi, ?_, ?_⟩
  · simp [entered]
  · simpa only [entered] using hcarry
  · simpa only [entered, nextState] using hnext

theorem walk_entered {g : Nat} {s : State} {xs ys : List Nat}
    (h : Walk (initial g) s xs ys) (hne : xs ≠ []) :
    Walk (entered g) s xs ys := by
  cases h with
  | nil => exact (hne rfl).elim
  | cons he hw =>
      simpa only [entered, emit] using
        (Walk.cons (transition_entered g _ _ he) hw)

def ClockStep (g : Nat) (a b : Word) : Prop :=
  ∃ s ys, g ≤ 1 ∧ Walk (initial g) s a.pairs ys ∧ Terminal s a.center ∧
    ys ++ (terminalExtra s a.center).toList = b.pairs ∧
    terminalCenter s a.center = b.center

def attachPrefix (P : List Nat) (a : Word) : Word :=
  ⟨P ++ a.pairs, a.center⟩

theorem embed_step {g : Nat} {P Q : List Nat} {a b : Word}
    (hp : Walk (initial g) (entered g) P Q)
    (hi : ClockStep g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix P a) (attachPrefix Q b) := by
  obtain ⟨s,ys,hg,hw,ht,ho,hc⟩ := hi
  refine ⟨g,s,Q++ys,hg,appendWalk hp (walk_entered hw hne),ht,?_,hc⟩
  simp only [attachPrefix, List.append_assoc, ho]

def phases : List Phase := [
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>999999999999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBBBBBBBBBBA=7698:?7<428B469:;@:6=14;945898>9:B?==81=67428>>825499999999999999>=@:44:@>;<5A:5530894:9:=>97>A5<82789<>0:@>6;38:9<;5100000000000000",none,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDDDDDDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNNNNNNNNNNND000:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D0000:ND000:::::::::::::::NNND0:NNNND:ND000000:NNNNDD:ND:D000::ND:NND:D0:NNND0000000000000000",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>89999999999999999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBBBBBBBBBBBB@7?<BA1;@494A@9=914>1>639299:@BA902B<87A36=>84A99A4:99999999999999998>1991>:45<?1;:60@B9102899@9?<4A4>A95921>9>27A1063;200000000000000",none,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D:::::::::::::::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNNNNNNNNNNNND:NNND:ND00:NNNDD0:D:D000:::NNNDD0:ND0:D0:ND0:NNND:DDDDDDDDDDDDDDDDD:D000:ND0:ND:ND0:NDD000:::NNND:D:NDD000:NND0:D000:D000000000000000",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B99999999999999990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBBBBBBBBBBBB=@;6B?43=9B9?>07939848=6B5991>B?915A5A?>7=79A9?00?:09999999999999999B83BB3919;5;431=1=A9304A99=0<5:>:9?9;B439095?>30<72500000000000000",none,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDDDDDDDDDDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNNNNNNNNNNNND:ND0:NNNNND0000000:D:D000:NNDD0:D:NND:D::NND0:ND:::::::::::::::::D0:ND00::D:D00:D:NDD00:NNND:D:NNNNNNND00000:ND0:D00000000000000000",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@999999999999999921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBBBBBBBBBBBB8>3>A;9770B0<91>B6B@8A6>@;BB39B;93;><?<9@6@9?0;11;129999999999999999@A7AA7B392<2963647?9709?00724<1:20<04A96B0B;;9714?4:00000000000000",none,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMMMMMMMMMMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWWWWWWWWWWWLCH>SVEM77;L;FM<SLAWJCKASUPWL>:WEM>PSQTQNJAUNI;E1<E1=::::::::::::::::UKBVKBL39=F296364BIM7;:I0072?F<D2;F0?KMAL;WPEM71?I?D0000000000000;",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???6999999999999999<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==766232333<9999999999999996???@?@<<;55;?99:;=5A7:56079674232334<7@?99;41A85::510000000000000",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND::::::::::::::::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNNNNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND00000000:DDDDDDDDDDDDDDDD:NNNNNNNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND000000000000000",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>9999999999999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<4646674999999999999999>;<<><>663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;20000000000000",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDDDDDDDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNNNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND000000::::::::::::::::NNNNNND00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D00000000000000",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:66499999999999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>99999999999999999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@333250000000000000",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDDDDDDDDDDDDDDDDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D000000000000000000",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<999999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B569999999999999999999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:0000000000000",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5A:::::::::::::::::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D000000000000;",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A45472999999999999999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBBBBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@99999999999999999927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:51000000000000",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::::::::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNNNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNDDDDDDDDDDDDDDDDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND00000000000000",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>5999999999999999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBBBBBBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:4=9999999999999999995>8:9?64668<15A<998A53?=:>4;;988:4;9@:974939?71861;2000000000000",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::::::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNNNNNNNNND:NNNND::NNNDD000:D:NDD0:D000:ND:DDD0:ND:NNNND00:D:DDDDDDDDDDDDDDDDDDD:D:NND0000:D0:NDDD:D0:NNND:NDD0:D:NNNDD000::D0000:D0000000000000",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<9999999999999999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBBBBBBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA0:6999999999999999999<8B10;=8<<A43;?599B>;7;829:339AA0:30>19?8B79:?2@<325000000000000",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNNNNNNNNND0:D0::D:D::D:ND:D0::ND::ND:D00:::D0:ND00:D0:ND:D:::::::::::::::::::D:D0:ND:NND0:ND:::NND:D0::D0::ND:D0:D::D:D::ND:ND000000000000000",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B4999999999999999999>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBBBBBBBBB8>;=5<7A922089>:A;B@339;;B9=1@2?819967?;93<=0;?A?20>9999999999999999994B@3137B56?973;<99A:3@2A590779??2071849:B@@91;6=574:000000000000",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?::::::::::::::::::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWWWWWWWWLCSPG@FBKM220C:SOVPWJ3>:PPWNG<J=I81996BTEM>QG;PTVI2;HMMMMMMMMMMMMMMMMMM?WJ313BL5AIM7>PQNNVD>J=K5907B:TI20718?:OWUJM<EAG57?D00000000000;",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>999999999999999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBBBBBBBA=7698:?7<428B469:;@:6=14;945898>9:B?==81=67428>>825499999999999999999>=@:44:@>;<5A:5530894:9:=>97>A5<82789<>0:@>6;38:9<;5100000000000",none,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDDDDDDDDDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNNNNNNNND000:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D0000:ND000::::::::::::::::::NNND0:NNNND:ND000000:NNNNDD:ND:D000::ND:NND:D0:NNND0000000000000",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>89999999999999999999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBBBBBBBBB@7?<BA1;@494A@9=914>1>639299:@BA902B<87A36=>84A99A4:99999999999999999998>1991>:45<?1;:60@B9102899@9?<4A4>A95921>9>27A1063;200000000000",none,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D::::::::::::::::::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNNNNNNNNND:NNND:ND00:NNNDD0:D:D000:::NNNDD0:ND0:D0:ND0:NNND:DDDDDDDDDDDDDDDDDDDD:D000:ND0:ND:ND0:NDD000:::NNND:D:NDD000:NND0:D000:D000000000000",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B99999999999999999990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBBBBBBBBB=@;6B?43=9B9?>07939848=6B5991>B?915A5A?>7=79A9?00?:09999999999999999999B83BB3919;5;431=1=A9304A99=0<5:>:9?9;B439095?>30<72500000000000",none,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDDDDDDDDDDDDDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNNNNNNNNND:ND0:NNNNND0000000:D:D000:NNDD0:D:NND:D::NND0:ND::::::::::::::::::::D0:ND00::D:D00:D:NDD00:NNND:D:NNNNNNND00000:ND0:D00000000000000",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@999999999999999999921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBBBBBBBBB8>3>A;9770B0<91>B6B@8A6>@;BB39B;93;><?<9@6@9?0;11;129999999999999999999@A7AA7B392<2963647?9709?00724<1:20<04A96B0B;;9714?4:00000000000",none,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMMMMMMMMMMMMMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWWWWWWWWLCH>SVEM77;L;FM<SLAWJCKASUPWL>:WEM>PSQTQNJAUNI;E1<E1=:::::::::::::::::::UKBVKBL39=F296364BIM7;:I0072?F<D2;F0?KMAL;WPEM71?I?D0000000000;",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???6999999999999999999<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==766232333<9999999999999999996???@?@<<;55;?99:;=5A7:56079674232334<7@?99;41A85::510000000000",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND:::::::::::::::::::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND00000000:DDDDDDDDDDDDDDDDDDD:NNNNNNNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND000000000000",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>9999999999999999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<4646674999999999999999999>;<<><>663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;20000000000",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDDDDDDDDDDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND000000:::::::::::::::::::NNNNNND00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D00000000000",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:66499999999999999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>99999999999999999999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@333250000000000",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00:::::::::::::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDDDDDDDDDDDDDDDDDDDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D000000000000000",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<999999999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B569999999999999999999999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:0000000000",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5A::::::::::::::::::::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D000000000;",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A45472999999999999999999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@99999999999999999999927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:51000000000",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::::::::::::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNDDDDDDDDDDDDDDDDDDDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND00000000000",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>5999999999999999999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBBBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:4=9999999999999999999995>8:9?64668<15A<998A53?=:>4;;988:4;9@:974939?71861;2000000000",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D::::::::::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNNNNNND:NNNND::NNNDD000:D:NDD0:D000:ND:DDD0:ND:NNNND00:D:DDDDDDDDDDDDDDDDDDDDDD:D:NND0000:D0:NDDD:D0:NNND:NDD0:D:NNNDD000::D0000:D0000000000",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<9999999999999999999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBBBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA0:6999999999999999999999<8B10;=8<<A43;?599B>;7;829:339AA0:30>19?8B79:?2@<325000000000",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDDDDDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNNNNNND0:D0::D:D::D:ND:D0::ND::ND:D00:::D0:ND00:D0:ND:D::::::::::::::::::::::D:D0:ND:NND0:ND:::NND:D0::D0::ND:D0:D::D:D::ND:ND000000000000",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B4999999999999999999999>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBBBBBB8>;=5<7A922089>:A;B@339;;B9=1@2?819967?;93<=0;?A?20>9999999999999999999994B@3137B56?973;<99A:3@2A590779??2071849:B@@91;6=574:000000000",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?:::::::::::::::::::::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWWWWWLCSPG@FBKM220C:SOVPWJ3>:PPWNG<J=I81996BTEM>QG;PTVI2;HMMMMMMMMMMMMMMMMMMMMM?WJ313BL5AIM7>PQNNVD>J=K5907B:TI20718?:OWUJM<EAG57?D00000000;",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>999999999999999999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBBBBA=7698:?7<428B469:;@:6=14;945898>9:B?==81=67428>>825499999999999999999999>=@:44:@>;<5A:5530894:9:=>97>A5<82789<>0:@>6;38:9<;5100000000",none,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDDDDDDDDDDDDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNNNNND000:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D0000:ND000:::::::::::::::::::::NNND0:NNNND:ND000000:NNNNDD:ND:D000::ND:NND:D0:NNND0000000000",0⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List Nat := [60,129,194,263]
def outerPrefix (t : Nat) (n : Nat → Nat) : List Nat := stretch (phase t) 0 n cuts

theorem valid0 :
    CutCheck (phase 0) (phase 1) 0 (initial (phase 0).g) cuts ∧
      endState (phase 0) = entered (phase 0).g := by decide +kernel
theorem walk0 (n : Nat → Nat) :
    Walk (initial (phase 0).g) (entered (phase 0).g)
      (outerPrefix 0 n) (outerPrefix 1 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid0.1
  have he : extra (phase 0) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid0.2, ho] using hw
theorem embed0 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 0).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 0 n) a)
      (attachPrefix (outerPrefix 1 n) b) :=
  embed_step (walk0 n) hi hne

theorem valid1 :
    CutCheck (phase 1) (phase 2) 0 (initial (phase 1).g) cuts ∧
      endState (phase 1) = entered (phase 1).g := by decide +kernel
theorem walk1 (n : Nat → Nat) :
    Walk (initial (phase 1).g) (entered (phase 1).g)
      (outerPrefix 1 n) (outerPrefix 2 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid1.1
  have he : extra (phase 1) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid1.2, ho] using hw
theorem embed1 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 1).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 1 n) a)
      (attachPrefix (outerPrefix 2 n) b) :=
  embed_step (walk1 n) hi hne

theorem valid2 :
    CutCheck (phase 2) (phase 3) 0 (initial (phase 2).g) cuts ∧
      endState (phase 2) = entered (phase 2).g := by decide +kernel
theorem walk2 (n : Nat → Nat) :
    Walk (initial (phase 2).g) (entered (phase 2).g)
      (outerPrefix 2 n) (outerPrefix 3 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid2.1
  have he : extra (phase 2) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid2.2, ho] using hw
theorem embed2 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 2).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 2 n) a)
      (attachPrefix (outerPrefix 3 n) b) :=
  embed_step (walk2 n) hi hne

theorem valid3 :
    CutCheck (phase 3) (phase 4) 0 (initial (phase 3).g) cuts ∧
      endState (phase 3) = entered (phase 3).g := by decide +kernel
theorem walk3 (n : Nat → Nat) :
    Walk (initial (phase 3).g) (entered (phase 3).g)
      (outerPrefix 3 n) (outerPrefix 4 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid3.1
  have he : extra (phase 3) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid3.2, ho] using hw
theorem embed3 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 3).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 3 n) a)
      (attachPrefix (outerPrefix 4 n) b) :=
  embed_step (walk3 n) hi hne

theorem valid4 :
    CutCheck (phase 4) (phase 5) 0 (initial (phase 4).g) cuts ∧
      endState (phase 4) = entered (phase 4).g := by decide +kernel
theorem walk4 (n : Nat → Nat) :
    Walk (initial (phase 4).g) (entered (phase 4).g)
      (outerPrefix 4 n) (outerPrefix 5 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid4.1
  have he : extra (phase 4) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid4.2, ho] using hw
theorem embed4 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 4).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 4 n) a)
      (attachPrefix (outerPrefix 5 n) b) :=
  embed_step (walk4 n) hi hne

theorem valid5 :
    CutCheck (phase 5) (phase 6) 0 (initial (phase 5).g) cuts ∧
      endState (phase 5) = entered (phase 5).g := by decide +kernel
theorem walk5 (n : Nat → Nat) :
    Walk (initial (phase 5).g) (entered (phase 5).g)
      (outerPrefix 5 n) (outerPrefix 6 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid5.1
  have he : extra (phase 5) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid5.2, ho] using hw
theorem embed5 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 5).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 5 n) a)
      (attachPrefix (outerPrefix 6 n) b) :=
  embed_step (walk5 n) hi hne

theorem valid6 :
    CutCheck (phase 6) (phase 7) 0 (initial (phase 6).g) cuts ∧
      endState (phase 6) = entered (phase 6).g := by decide +kernel
theorem walk6 (n : Nat → Nat) :
    Walk (initial (phase 6).g) (entered (phase 6).g)
      (outerPrefix 6 n) (outerPrefix 7 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid6.1
  have he : extra (phase 6) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid6.2, ho] using hw
theorem embed6 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 6).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 6 n) a)
      (attachPrefix (outerPrefix 7 n) b) :=
  embed_step (walk6 n) hi hne

theorem valid7 :
    CutCheck (phase 7) (phase 8) 0 (initial (phase 7).g) cuts ∧
      endState (phase 7) = entered (phase 7).g := by decide +kernel
theorem walk7 (n : Nat → Nat) :
    Walk (initial (phase 7).g) (entered (phase 7).g)
      (outerPrefix 7 n) (outerPrefix 8 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid7.1
  have he : extra (phase 7) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid7.2, ho] using hw
theorem embed7 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 7).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 7 n) a)
      (attachPrefix (outerPrefix 8 n) b) :=
  embed_step (walk7 n) hi hne

theorem valid8 :
    CutCheck (phase 8) (phase 9) 0 (initial (phase 8).g) cuts ∧
      endState (phase 8) = entered (phase 8).g := by decide +kernel
theorem walk8 (n : Nat → Nat) :
    Walk (initial (phase 8).g) (entered (phase 8).g)
      (outerPrefix 8 n) (outerPrefix 9 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid8.1
  have he : extra (phase 8) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid8.2, ho] using hw
theorem embed8 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 8).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 8 n) a)
      (attachPrefix (outerPrefix 9 n) b) :=
  embed_step (walk8 n) hi hne

theorem valid9 :
    CutCheck (phase 9) (phase 10) 0 (initial (phase 9).g) cuts ∧
      endState (phase 9) = entered (phase 9).g := by decide +kernel
theorem walk9 (n : Nat → Nat) :
    Walk (initial (phase 9).g) (entered (phase 9).g)
      (outerPrefix 9 n) (outerPrefix 10 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid9.1
  have he : extra (phase 9) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid9.2, ho] using hw
theorem embed9 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 9).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 9 n) a)
      (attachPrefix (outerPrefix 10 n) b) :=
  embed_step (walk9 n) hi hne

theorem valid10 :
    CutCheck (phase 10) (phase 11) 0 (initial (phase 10).g) cuts ∧
      endState (phase 10) = entered (phase 10).g := by decide +kernel
theorem walk10 (n : Nat → Nat) :
    Walk (initial (phase 10).g) (entered (phase 10).g)
      (outerPrefix 10 n) (outerPrefix 11 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid10.1
  have he : extra (phase 10) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid10.2, ho] using hw
theorem embed10 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 10).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 10 n) a)
      (attachPrefix (outerPrefix 11 n) b) :=
  embed_step (walk10 n) hi hne

theorem valid11 :
    CutCheck (phase 11) (phase 12) 0 (initial (phase 11).g) cuts ∧
      endState (phase 11) = entered (phase 11).g := by decide +kernel
theorem walk11 (n : Nat → Nat) :
    Walk (initial (phase 11).g) (entered (phase 11).g)
      (outerPrefix 11 n) (outerPrefix 12 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid11.1
  have he : extra (phase 11) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid11.2, ho] using hw
theorem embed11 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 11).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 11 n) a)
      (attachPrefix (outerPrefix 12 n) b) :=
  embed_step (walk11 n) hi hne

theorem valid12 :
    CutCheck (phase 12) (phase 13) 0 (initial (phase 12).g) cuts ∧
      endState (phase 12) = entered (phase 12).g := by decide +kernel
theorem walk12 (n : Nat → Nat) :
    Walk (initial (phase 12).g) (entered (phase 12).g)
      (outerPrefix 12 n) (outerPrefix 13 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid12.1
  have he : extra (phase 12) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid12.2, ho] using hw
theorem embed12 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 12).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 12 n) a)
      (attachPrefix (outerPrefix 13 n) b) :=
  embed_step (walk12 n) hi hne

theorem valid13 :
    CutCheck (phase 13) (phase 14) 0 (initial (phase 13).g) cuts ∧
      endState (phase 13) = entered (phase 13).g := by decide +kernel
theorem walk13 (n : Nat → Nat) :
    Walk (initial (phase 13).g) (entered (phase 13).g)
      (outerPrefix 13 n) (outerPrefix 14 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid13.1
  have he : extra (phase 13) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid13.2, ho] using hw
theorem embed13 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 13).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 13 n) a)
      (attachPrefix (outerPrefix 14 n) b) :=
  embed_step (walk13 n) hi hne

theorem valid14 :
    CutCheck (phase 14) (phase 15) 0 (initial (phase 14).g) cuts ∧
      endState (phase 14) = entered (phase 14).g := by decide +kernel
theorem walk14 (n : Nat → Nat) :
    Walk (initial (phase 14).g) (entered (phase 14).g)
      (outerPrefix 14 n) (outerPrefix 15 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid14.1
  have he : extra (phase 14) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid14.2, ho] using hw
theorem embed14 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 14).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 14 n) a)
      (attachPrefix (outerPrefix 15 n) b) :=
  embed_step (walk14 n) hi hne

theorem valid15 :
    CutCheck (phase 15) (phase 16) 0 (initial (phase 15).g) cuts ∧
      endState (phase 15) = entered (phase 15).g := by decide +kernel
theorem walk15 (n : Nat → Nat) :
    Walk (initial (phase 15).g) (entered (phase 15).g)
      (outerPrefix 15 n) (outerPrefix 16 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid15.1
  have he : extra (phase 15) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid15.2, ho] using hw
theorem embed15 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 15).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 15 n) a)
      (attachPrefix (outerPrefix 16 n) b) :=
  embed_step (walk15 n) hi hne

theorem valid16 :
    CutCheck (phase 16) (phase 17) 0 (initial (phase 16).g) cuts ∧
      endState (phase 16) = entered (phase 16).g := by decide +kernel
theorem walk16 (n : Nat → Nat) :
    Walk (initial (phase 16).g) (entered (phase 16).g)
      (outerPrefix 16 n) (outerPrefix 17 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid16.1
  have he : extra (phase 16) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid16.2, ho] using hw
theorem embed16 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 16).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 16 n) a)
      (attachPrefix (outerPrefix 17 n) b) :=
  embed_step (walk16 n) hi hne

theorem valid17 :
    CutCheck (phase 17) (phase 18) 0 (initial (phase 17).g) cuts ∧
      endState (phase 17) = entered (phase 17).g := by decide +kernel
theorem walk17 (n : Nat → Nat) :
    Walk (initial (phase 17).g) (entered (phase 17).g)
      (outerPrefix 17 n) (outerPrefix 18 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid17.1
  have he : extra (phase 17) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid17.2, ho] using hw
theorem embed17 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 17).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 17 n) a)
      (attachPrefix (outerPrefix 18 n) b) :=
  embed_step (walk17 n) hi hne

theorem valid18 :
    CutCheck (phase 18) (phase 19) 0 (initial (phase 18).g) cuts ∧
      endState (phase 18) = entered (phase 18).g := by decide +kernel
theorem walk18 (n : Nat → Nat) :
    Walk (initial (phase 18).g) (entered (phase 18).g)
      (outerPrefix 18 n) (outerPrefix 19 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid18.1
  have he : extra (phase 18) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid18.2, ho] using hw
theorem embed18 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 18).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 18 n) a)
      (attachPrefix (outerPrefix 19 n) b) :=
  embed_step (walk18 n) hi hne

theorem valid19 :
    CutCheck (phase 19) (phase 20) 0 (initial (phase 19).g) cuts ∧
      endState (phase 19) = entered (phase 19).g := by decide +kernel
theorem walk19 (n : Nat → Nat) :
    Walk (initial (phase 19).g) (entered (phase 19).g)
      (outerPrefix 19 n) (outerPrefix 20 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid19.1
  have he : extra (phase 19) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid19.2, ho] using hw
theorem embed19 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 19).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 19 n) a)
      (attachPrefix (outerPrefix 20 n) b) :=
  embed_step (walk19 n) hi hne

theorem valid20 :
    CutCheck (phase 20) (phase 21) 0 (initial (phase 20).g) cuts ∧
      endState (phase 20) = entered (phase 20).g := by decide +kernel
theorem walk20 (n : Nat → Nat) :
    Walk (initial (phase 20).g) (entered (phase 20).g)
      (outerPrefix 20 n) (outerPrefix 21 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid20.1
  have he : extra (phase 20) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid20.2, ho] using hw
theorem embed20 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 20).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 20 n) a)
      (attachPrefix (outerPrefix 21 n) b) :=
  embed_step (walk20 n) hi hne

theorem valid21 :
    CutCheck (phase 21) (phase 22) 0 (initial (phase 21).g) cuts ∧
      endState (phase 21) = entered (phase 21).g := by decide +kernel
theorem walk21 (n : Nat → Nat) :
    Walk (initial (phase 21).g) (entered (phase 21).g)
      (outerPrefix 21 n) (outerPrefix 22 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid21.1
  have he : extra (phase 21) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid21.2, ho] using hw
theorem embed21 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 21).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 21 n) a)
      (attachPrefix (outerPrefix 22 n) b) :=
  embed_step (walk21 n) hi hne

theorem valid22 :
    CutCheck (phase 22) (phase 23) 0 (initial (phase 22).g) cuts ∧
      endState (phase 22) = entered (phase 22).g := by decide +kernel
theorem walk22 (n : Nat → Nat) :
    Walk (initial (phase 22).g) (entered (phase 22).g)
      (outerPrefix 22 n) (outerPrefix 23 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid22.1
  have he : extra (phase 22) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid22.2, ho] using hw
theorem embed22 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 22).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 22 n) a)
      (attachPrefix (outerPrefix 23 n) b) :=
  embed_step (walk22 n) hi hne

theorem valid23 :
    CutCheck (phase 23) (phase 24) 0 (initial (phase 23).g) cuts ∧
      endState (phase 23) = entered (phase 23).g := by decide +kernel
theorem walk23 (n : Nat → Nat) :
    Walk (initial (phase 23).g) (entered (phase 23).g)
      (outerPrefix 23 n) (outerPrefix 24 n) := by
  obtain ⟨hw,ho⟩ := cut_walk _ _ _ _ n _ valid23.1
  have he : extra (phase 23) = [] := by decide +kernel
  rw [he, List.append_nil] at ho
  simpa only [outerPrefix, valid23.2, ho] using hw
theorem embed23 (n : Nat → Nat) (a b : Word)
    (hi : ClockStep (phase 23).g a b) (hne : a.pairs ≠ []) :
    CompleteStep (attachPrefix (outerPrefix 23 n) a)
      (attachPrefix (outerPrefix 24 n) b) :=
  embed_step (walk23 n) hi hne

def A : List Nat := [1,5,11,12,9,10,8,3,11,6,14,16,10,0,14,12,9,8,7,2,8,12,5,17,14,7,9,14,13,10,9,10,4,9,8,0,3,5,5,10,17,5,12,11,14,16,10,4,4,10,16,13,14]
def W : List Nat := [4,5,2,8,14,14,8,2,4,7,6,13,1,8,13,13,15,18,10,9,14,8,9,8,5,4,9,11,4,1,13,6,10,16,11,10,9,6,4,18,8,2,4,12,7,15,10,8,9,6,7,13,17]
def R : List Nat := [17,13,7,6,9,8,10,15,7,12,4,2,8,18,4,6,9,10,11,16,10,6,13,1,4,11,9,4,5,8,9,8,14,9,10,18,15,13,13,8,1,13,6,7,4,2,8,14,14,8,2,5,4]
def C : List Nat := [14,13,16,10,4,4,10,16,14,11,12,5,17,10,5,5,3,0,8,9,4,10,9,10,13,14,9,7,14,17,5,12,8,2,7,8,9,12,14,0,10,16,14,6,11,3,8,10,9,12,11,5,1]
def shape (a b c d : Nat) : List Nat :=
  A++List.replicate a 9++W++List.replicate b 18++R++List.replicate c 9++
    C++List.replicate d 0
theorem entry (n : Nat → Nat) : outerPrefix 0 n = shape (n 60 + 14) (n 129 + 14) (n 194 + 14) (n 263 + 14) := by
  change (A++List.replicate 7 9)++List.replicate (n 60) 9++((List.replicate 7 9++W++List.replicate 9 18)++List.replicate (n 129) 18++((List.replicate 5 18++R++List.replicate 7 9)++List.replicate (n 194) 9++((List.replicate 7 9++C++List.replicate 9 0)++List.replicate (n 263) 0++(List.replicate 5 0)))) = _
  simp only [shape, List.append_assoc, Fusion196.SingletonRelay.repJoin, ←repSum]
  rw [show 7 + n 60 + 7 = n 60 + 14 by omega,
    show 9 + n 129 + 5 = n 129 + 14 by omega,
    show 7 + n 194 + 7 = n 194 + 14 by omega,
    show 9 + n 263 + 5 = n 263 + 14 by omega]
theorem return_shape (n : Nat → Nat) : outerPrefix 24 n = shape (n 60 + 20) (n 129 + 8) (n 194 + 20) (n 263 + 8) := by
  change (A++List.replicate 7 9)++List.replicate (n 60) 9++((List.replicate 13 9++W++List.replicate 3 18)++List.replicate (n 129) 18++((List.replicate 5 18++R++List.replicate 7 9)++List.replicate (n 194) 9++((List.replicate 13 9++C++List.replicate 3 0)++List.replicate (n 263) 0++(List.replicate 5 0)))) = _
  simp only [shape, List.append_assoc, Fusion196.SingletonRelay.repJoin, ←repSum]
  rw [show 7 + n 60 + 13 = n 60 + 20 by omega,
    show 3 + n 129 + 5 = n 129 + 8 by omega,
    show 7 + n 194 + 13 = n 194 + 20 by omega,
    show 3 + n 263 + 5 = n 263 + 8 by omega]

#print axioms embed_step
#print axioms embed0
#print axioms embed1
#print axioms embed2
#print axioms embed3
#print axioms embed4
#print axioms embed5
#print axioms embed6
#print axioms embed7
#print axioms embed8
#print axioms embed9
#print axioms embed10
#print axioms embed11
#print axioms embed12
#print axioms embed13
#print axioms embed14
#print axioms embed15
#print axioms embed16
#print axioms embed17
#print axioms embed18
#print axioms embed19
#print axioms embed20
#print axioms embed21
#print axioms embed22
#print axioms embed23
#print axioms entry
#print axioms return_shape
end Fusion196.ArbitraryInnerOuterTimer
