import MultiwallCutMacro
import NeutralSwitchNumeric
namespace Fusion196.NeutralPhaseAlignedBirth
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily Fusion196.MultiwallCutMacro
open Fusion196.MultiwallRecharge (Phase)
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def phases:List Phase:=[
⟨"2;3601A72>9>12959A>4A4<?9@9982019AAB<3;=;BB3=:A=625;75:466<9>29B>:@>288A?7<969@5>:<;>8==909999999999<96B2>?<1?>40>B6886B>04>?1<?>2B69<993<BBBBBB>BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBABBBBBBBBBB@5999A905B9987?<:?185=6A58A<4<A85A6=581?:<?7899B509A9999999999930038?64<7B0>A519;88::>:442A71;?098>6;563A<<?35?446>@99?;=044=33>98@15;8",none,"0:D000:D0:NND000::ND:D:NNNDDD000::NNND:NNNND:NNND00:D0:D00:NND::NNNND00:ND:DD::D:NNNND:NDD:::::::::::DD:D:NND:ND0:ND000:ND0:ND:NND:D::DDD:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNND::::DD0:DDD0:NNND00:D:D0:ND:ND0:D:D00:NNND0:::D0::DDDDDDDDDDDD0000:D0:D:D:ND0::D0:NNND00:D0:ND00:D:D00:NNND0:D00:NNNNNND00:D0:DD:D0:D0",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039?@B58384BA872@7=4;2?;09<=50969A:2>95@A?;@49>9<<92649B7792999999999949>@69<54;9919A=@@=A9199;45<96@>949985BBBBBB:BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB@BBBBBBBBBB=<999>91;@99A?;62;3@;6>>;A?5:5?A;>>6;@3;26;?A99@;19>999999999997006A:=94@@29?;392AA12:1985>?33;1BA8>2;<7?66;7;:98=9>00<4718967789B<3;2A",none,"000:D0:ND00000:NNNNNNND:D:NNND00::NND0000:ND00:D:D:D:ND::ND000::ND:DD:NNNND::NNNDD00::D00000000000000::ND::D0:DDD::NNNNNDD:::D0:DD:NDD0000:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNDD:NNNNNND0:D:ND:NNNND:D:NNNND:ND:D0:NNNNNND::DDDDDDDDDDDD000:NNDD:ND::ND00:ND0:D000:ND0:D:ND:D:ND:D0:D:NDD:NND0:D00000000::ND:D:N",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079;>A;@6@9A?A>5<@6:26;32957;0B=9?1689<=@<4=:9906595<99@?>B4BBBBBBBBBB999=>94;929949?8>>8?949929;49>=999BB@;ABBBBB2BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB>BBBBBBBBBB860009943>00@<3=528=3>9:4@;<0<;@4:9>3=825=3<@00>349899999999999?00=?279:==69;37B5??3503B@;9;7724A?B8635@:==2@319B7091149>2@B<>>A9A5826?",none,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:PSVPJAUNVTVH@QJAD2AE3295BE;WRNI16C:QRUF?RDMM0659@QNNUTSL?WWWWWWWWWWNNNRHM?EM299?:ICSHCIM499=:E?:SRNNNWWUPVWWWWL=WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWSWWWWWWWWWL86000994>H0;UF>G52CG>SND?UPF;QPJ?ONH>G82@G>QJ0;H349C:::::::::::I0;RI2B:ORGA:E3BL@TI350>WUPNE772?VTL863@UORG=J3<:L70911?:H=UWQSSVNK582AT",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A17=:9==78>>=:8:=738855;><929=4677>B27;:78509:6;>>8307=;>==BBBBBBBBB900494>61<;B=>5>=:=>5>=B;<16>494009B@9:ABBBB;;BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB>>BBBBBBBBBA>6009B=78507:6797:<78515;953359;51587<:7976:70587=AB99999999995604:89A058:@15:@>;<9853<@9229>96<>?A>98<85869:4;8@79:25>479@<8:=88==:8<",some 12,"00:ND0:D0:NNNND:D0000000000000:D:D0:NNNND0:NNND:ND00000:NNDD::D000:ND0:ND000::D:NND000:NNNNNNNNNNNNNDD0000:D0:NNNND:NNNND:NNNND0:D0000::NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNND00::ND0000:D000:ND0000:DD000::D0000:ND000:D0000:NNDDDDDDDDDDD000:D::D00:ND0:NNNNDD00:NDD0::DD:NNNNDD:D000::D:D:D::D0:D0::ND:ND0:NND:N",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@>3?72087?A9:81B17?6@@:;3:596969<>?9A5?31?@:190>3:9A60?74:88BBBBBBBBA9108B98=354B89<98289<98B453=89B8019A>02@BBBB44BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB::BBBBBBBBB@9=019A7?@:0?0=>B?15?@:2;29;66;92;2:@?51?B>=0?0:@?7@A9999999999;<090B9>1:A1=3;1>:459A:75=955989>5:<@99B4A:@=90:2B<@905;89?9=5B17AA781B5",some 6,"0:D0:NND0000:NND0000000:NNND:ND:ND:D0000:NNND0:D0:D:NNND:D0000::NNNND:D0:NND00:D:NND0:D0:D0:NNNNNNNNDD00:DD:D00:D::DD00::DD:D00:D::D00::ND0:NNNND0:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNND0::D:NND:D:NNND0:NND:D::D0:DD:D:NND0:NNND:D:NND:NNNNNNNNNNNNND00:NND:ND:D:D:ND0::ND0:DD000::D:NNNNND:NNNDD:D:NNDD0:D::NND:D0:ND00:D0",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=98:?40@?;@01A3@3?:>=>2380;B<B=95:<0?<:73;>13B18810?=1:?90AAABBBBBBB?930A@9B67:9@B949A4A949B@9:76B9@A039?915=BBBA99ABBBBBBBBBBBBBBBBBBBBBBBBBBBBBB22BBBBBBBBB>07139>@;>12:27:B;3;;>162692==296261>;;3;B:72:21>;@=@0000000000451B1A0941?46824919;9?1?;69;:BA98<16>00A:?2>79206A6=91;2B9;07<@3????@3@;",some 12,"00000:DD:D0000:NNNND:D:DD:DD000:DD:ND0:NNND0:D:D:NNNND000:NNNNDD:ND:NND0:ND0:D0000:ND:NDD:NNNNNNNNNNDD0:NNND0:NNNDD::D:DD::NNND0:NNND0::DD0:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNND0:NNNNNNNNND000::NNND0:D0:NND:NND00000:ND00000:NND:NND0:D0:NNNND000000000000:D:D000:D000000::NND:ND::NNNDD:D0:D0:NND:D0000:D:DD:D:NND0:ND:NNNND:NN",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6569B1;91=<4=13>8<8;2:8956@13B6B79<152;61?73937@3@@21;741;92?@@BBBBBBB;971?>0A=?10>A9:9>:>9:9A>01?=A0>?179:93;7BBB@00@BBBBBBBBBBBBBBBBBBBBBBBBBBBBBA55ABBBBBBBB91>2799>493505?1B383493<4<B5775B<4<394383B1?505394>8=10000000008:3@4>1B83:9<@48B3930;4;3>932B?9B43=811?2;68?B40=>>69426A031?5=8;<<<=8=4",some 6,";D466BQNUUG0=OK7;L6@L?WSNSJM@D65A:L<EM<RF?G1>HCFCE=D895AJ1>LALB:F15=E6<I7393BJ>UJ2<E74<EM=TUUWWWWWWWEM7<TH;VRI1;SVNONSOSNONVH0<TRK;SI1B:DM>EBWWWJ0;UWWWWWWWWWWWWWWWWWWWWWWWWWWWWWK5@VWWWWWWWLM<H2B::H49350@I<L38349>F?QL577@WF?F39438>L<I50539?HCG1000000000CD>J?H<L8>ONQJ4CL393;E?E>HM3=WTNL4>G81<I=E6CTL4;RSH6942AK03<I@GCPQQQGCG4",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;;@8:31;5778548=;;:439A>;=84<??@A24674877=:<<:>::>9339;531<8=>@BBBBBB;1A87;58<:715=8115665118=517:<85;78A00=59@BB@707@BBBBBBBBBBBBBBBBBBBBBBBBBBBBA=:=ABBBBBBB8;679A949=<855;7:<;;7=<677<><><><776<=7;;<:7;558<=9=<5100000000894:;96:A;413:;<A<<<3266584=5;?69=77<927848>>?=449:;?=68>8347;9<:5667<<8:",none,"00:NNND0:ND00::D::NNNNND0:D:D0:NND:D0:D000000:NNND0::NNND0:NNNND0000000:NNNNNNNNDD0::D00:D:NNNNNNNNND:D0:D0:ND00:D000000000:D00:ND0:D0:D0:D::NNND00:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNND:D0::DD::ND00:D:NNND:ND00:NNNNNND00:ND:NNND:D00:NNNND000000000000:NDD:NND00:NNNNNND000000:D:ND::D0:DD0000:NNND0::NNND0:D000:NNND000:ND:N",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?34=B0732;>>@:8A7441979?:47A95<<>?58<>8@>?72662:22997792;634B7:>BBBBBB34>A?2;A51?2;6A22:<<:22A6;2?15A;2?A>116<9=BB=?0?=BBBBBBBBBBBBBBBBBBBBBBBBBBBB@828@BBBBBBAB2=?9>9:975A:;2@1643@75=>?5:6:6:5?>=57@3461@2;:A58085;200000000@B9139>1@3927146@66574<<:@96<3;>96??495>@8A9:<799914<7=A8A68?3061;<<?55B1",none,"0:D0000:DD000::NNND:D0::ND:NNND0:ND000:NNNND:D00000::ND0:DD:NNND0:ND:NND0000:D0000000:D00:D:NNNNNNND0:NND:ND0:D:D:D0:NNND0:D:D:D0:ND:NND00:NNNNNND:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNND00:NNNNNNNND:NNNNNDD0:NND:D000:D0:NND:D:D:D:NND0:D000:D:NND0000:D00000000:NDD0::D:D000000:D0000:NNNDD:D:NDD:ND00:ND:NNND00000:D:ND:D0:D000:NNND0:D0",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;797A1>653::>1B>?882B?9;19?>9<56:;;A59B=:;?4<<5054BB>>B52=69@@1:BBBBBA799@;63?;3:62>>55166155>>26:3;?36;@932=508BB8;2;8BBBBBBBBBBBBBBBBBBBBBBBBBBBB=A4A=BBBBBB@A67<0:019?;?236<3<87<?;7:;<0>0>0<;:7;?<78<3<632?;@0@;2500000001=A937984<7B4>28=<=<:>9562=9>48399>;;9B;9=B?025?BBB294@7?B>=A:70<3366;;;@3",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D00:D:D00:NND:NND00:NNND::NNND0:NNND::NNNND:ND000:NNNND0:D::ND:NNNNNND:::ND0:ND:D0:ND0000000:ND0:D:ND0:NDD0:D00:ND:D:D:NNNNNNNNNNNNNNNNNNNNNNNNNNNNND:NNNNNNNNND0:D:D0::NND00:D:D0:NND:NND:D:D:NND:NND0:D:D00:NND:ND000000000:NDD0000:D:D:D0:NNNNNDD00:NND00:::NNNNNNNNND00:NNND00:D:NNNNND0:D000:NNND0",0⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def param (u v w k:Nat):Nat:=if k=95 then u else if k=160 then v else w
def row (t u v w:Nat):Word:=word (phase t) (param u v w) [95,160,245]
def Gate (t:Nat):Prop:=Valid (phase t) (phase (t+1)) [95,160,245]
instance (t:Nat):Decidable (Gate t):=by unfold Gate;infer_instance
def GoodPrefix (t:Nat):Prop:=(segment (phase t) 0 95).any (fun x=>decide (9<x∧x≠11))=true
instance (t:Nat):Decidable (GoodPrefix t):=by unfold GoodPrefix;infer_instance
theorem check0:Gate 0 ∧ GoodPrefix 0:=by decide +kernel
theorem check1:Gate 1 ∧ GoodPrefix 1:=by decide +kernel
theorem check2:Gate 2 ∧ GoodPrefix 2:=by decide +kernel
theorem check3:Gate 3 ∧ GoodPrefix 3:=by decide +kernel
theorem check4:Gate 4 ∧ GoodPrefix 4:=by decide +kernel
theorem check5:Gate 5 ∧ GoodPrefix 5:=by decide +kernel
theorem check6:Gate 6 ∧ GoodPrefix 6:=by decide +kernel
theorem check7:Gate 7 ∧ GoodPrefix 7:=by decide +kernel
theorem check8:Gate 8 ∧ GoodPrefix 8:=by decide +kernel
theorem allGate (t:Nat)(ht:t<9):Gate t∧GoodPrefix t:=by
  by_cases h0:t=0
  · rw [h0];exact check0
  by_cases h1:t=1
  · rw [h1];exact check1
  by_cases h2:t=2
  · rw [h2];exact check2
  by_cases h3:t=3
  · rw [h3];exact check3
  by_cases h4:t=4
  · rw [h4];exact check4
  by_cases h5:t=5
  · rw [h5];exact check5
  by_cases h6:t=6
  · rw [h6];exact check6
  by_cases h7:t=7
  · rw [h7];exact check7
  by_cases h8:t=8
  · rw [h8];exact check8
  omega
theorem clocked (t u v w:Nat)(ht:t<9):CompleteStep (row t u v w) (row (t+1) u v w):=
  step_of_valid _ _ _ _ (allGate t ht).1
theorem lastGood:GoodPrefix 9:=by decide +kernel
theorem all_high (t u v w:Nat)(ht:t≤9):∃x∈(row t u v w).pairs,9<x∧x≠11:=by
  have h:GoodPrefix t:=by
    by_cases he:t=9
    · rw [he];exact lastGood
    exact (allGate t (by omega)).2
  obtain ⟨x,hx,hh⟩:=List.any_eq_true.mp h
  refine ⟨x,?_,of_decide_eq_true hh⟩
  unfold row word
  simp only [stretch]
  exact List.mem_append_left _ (List.mem_append_left _ hx)

def P0(t:Nat):List Nat:=segment (phase t) 0 95
def P1(t:Nat):List Nat:=segment (phase t) 95 160
def P2(t:Nat):List Nat:=segment (phase t) 160 245
def P3(t:Nat):List Nat:=(raw (phase t)).drop 245
def x(t:Nat):Nat:=qAt (phase t) 95
def y(t:Nat):Nat:=qAt (phase t) 160
def z(t:Nat):Nat:=qAt (phase t) 245
def prefix0(t:Nat):List Nat:=P0 t
def prefix1(t u:Nat):List Nat:=P0 t++List.replicate u (x t)++P1 t
def prefix2(t u v:Nat):List Nat:=prefix1 t u++List.replicate v (y t)++P2 t
theorem row_shape(t u v w:Nat):row t u v w=
    ⟨prefix2 t u v++List.replicate w (z t)++P3 t,(phase t).center⟩:=by
  unfold row word prefix2 prefix1 P0 P1 P2 P3 x y z param
  simp only [stretch]
  simp [List.append_assoc]

theorem sumApp (a b:List Nat):(a++b).sum=a.sum+b.sum:=by
  induction a with
  |nil=>simp
  |cons x a ih=>simp [ih,Nat.add_assoc]
theorem sumRep (n x:Nat):(List.replicate n x).sum=n*x:=by
  induction n with
  |zero=>simp
  |succ n ih=>simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
theorem sums0:(P0 0).sum=895∧(P1 0).sum=806∧(P2 0).sum=1052∧(P3 0).sum=649∧x 0=9∧y 0=18∧z 0=9∧(phase 0).center=none:=by decide +kernel
theorem sums5:(P0 5).sum=873∧(P1 5).sum=828∧(P2 5).sum=909∧(P3 5).sum=624∧x 5=18∧y 5=18∧z 5=0∧(phase 5).center=some 12:=by decide +kernel
theorem sums7:(P0 7).sum=882∧(P1 7).sum=675∧(P2 7).sum=1008∧x 7=18∧y 7=18:=by decide +kernel
theorem source_charges (u v:Nat):
    (prefix0 0).sum%9=4 ∧ (prefix1 0 u).sum%9=0 ∧ (prefix2 0 u v).sum%9=8:=by
  obtain ⟨e0,e1,e2,_,ex,ey,_,_⟩:=sums0
  refine ⟨?_,?_,?_⟩ <;> simp only [prefix0,prefix1,prefix2,sumApp,sumRep,e0,e1,e2,ex,ey] <;> first | decide | omega
theorem target_charges (u v:Nat):
    (prefix0 5).sum%9=0 ∧ (prefix1 5 u).sum%9=0 ∧ (prefix2 5 u v).sum%9=0:=by
  obtain ⟨e0,e1,e2,_,ex,ey,_,_⟩:=sums5
  refine ⟨?_,?_,?_⟩ <;> simp only [prefix0,prefix1,prefix2,sumApp,sumRep,e0,e1,e2,ex,ey] <;> first | decide | omega
theorem target7_charges (u v:Nat):
    (prefix0 7).sum%9=0 ∧ (prefix1 7 u).sum%9=0 ∧ (prefix2 7 u v).sum%9=0:=by
  obtain ⟨e0,e1,e2,ex,ey⟩:=sums7
  refine ⟨?_,?_,?_⟩ <;> simp only [prefix0,prefix1,prefix2,sumApp,sumRep,e0,e1,e2,ex,ey] <;> first | decide | omega
theorem source_mass (u v w:Nat):((row 0 u v w).pairs.sum+((row 0 u v w).center.getD 0)/2)%9=0:=by
  obtain ⟨e0,e1,e2,e3,ex,ey,ez,ec⟩:=sums0
  rw [row_shape]
  simp only [prefix2,prefix1,sumApp,sumRep,e0,e1,e2,e3,ex,ey,ez,ec,Option.getD_some,Option.getD_none]
  omega
theorem target_mass (u v w:Nat):((row 5 u v w).pairs.sum+((row 5 u v w).center.getD 0)/2)%9=0:=by
  obtain ⟨e0,e1,e2,e3,ex,ey,ez,ec⟩:=sums5
  rw [row_shape]
  simp only [prefix2,prefix1,sumApp,sumRep,e0,e1,e2,e3,ex,ey,ez,ec,Option.getD]
  omega
theorem births:
    x 0=9 ∧ y 0=18 ∧ z 0=9 ∧
    x 2=18 ∧ y 2=18 ∧ z 2=9 ∧
    x 5=18 ∧ y 5=18 ∧ z 5=0 ∧
    x 7=18 ∧ y 7=18 ∧ z 7=0 ∧ (phase 7).center=none:=by decide +kernel
theorem initial_odd(u v w:Nat):∃a∈(row 0 u v w).pairs,a%2=1:=by
  refine ⟨11,?_,by decide⟩
  unfold row word
  simp only [stretch]
  exact List.mem_append_left _ (List.mem_append_left _ (by decide +kernel : 11∈segment (phase 0) 0 95))

theorem high_safe (n:Nat)(w:Word)(h:Realizes n w)
    (hh:∃x∈w.pairs,9<x∧x≠11):¬Lychrel196.Palindrome (Lychrel196.step n):=by
  obtain ⟨L,d,hcan,hfold⟩:=h
  obtain ⟨x,hx,hxH,hx11⟩:=hh
  have hP:=congrArg Word.pairs hfold
  rw [←hP] at hx
  change x∈List.ofFn (fun i:Fin (L/2)=>columnSum d L i.val) at hx
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hx
  have hLi:i.val<L:=by have e:=i.isLt;omega
  intro hp
  rw [←hcan.2.2.2] at hp
  rcases (step_palindrome_iff d L hcan.1 hcan.2.1 hcan.2.2.1).mp hp with hlo|hex
  · have e:=hlo i.val hLi;omega
  · have e:=hex.2 i.val hLi;omega

theorem numeric(u v w:Nat):∃n,0<n∧¬Lychrel196.Palindrome n∧
    (∀t,t≤9→Realizes (Lychrel196.orbit n t) (row t u v w))∧
    (∀t,t≤9→¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.orbit n t))):=by
  obtain ⟨n,hn,hR⟩:=complete_numeric_realization (clocked 0 u v w (by decide))
  have hr:∀t,t≤9→Realizes (Lychrel196.orbit n t) (row t u v w):=by
    intro t ht
    induction t with
    |zero=>exact hR
    |succ t ih=>exact complete_numeric_step (clocked t u v w (by omega)) _ (ih (by omega))
  exact ⟨n,hn,real_odd_not_palindrome _ _ hR (initial_odd u v w),hr,fun t ht=>high_safe _ _ (hr t ht) (all_high t u v w ht)⟩
#print axioms clocked
#print axioms row_shape
#print axioms source_charges
#print axioms target_charges
#print axioms target7_charges
#print axioms source_mass
#print axioms target_mass
#print axioms births
#print axioms numeric
end Fusion196.NeutralPhaseAlignedBirth
