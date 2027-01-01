import MultiwallCutMacro
import NeutralSwitchNumeric
namespace Fusion196.StandaloneDualHigh
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily Fusion196.MultiwallCutMacro
open Fusion196.MultiwallRecharge (Phase)
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def phases:List Phase:=[
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>5999999999994;6@B99;5:1:48:2042800623?6<><<?0;6866<<6686;0?<<><6?3260082402:84:1:5;99B@6;49999999",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D000000000000:D:NNNND:D:D0:D000000000:D:NNNND:D000:ND000:D:NNNND:D000000000:D0:D:D:NNNND:D00000000",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8;BBBBBBBBBBB92>=B003<0409A05084@00<47:>5:66;22=@<=55=<@=22;66:5>:74<00@48050A9040<300B=>29BBBBBBB",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:NNNNNNNNNNNDD:NND00:D00::D0000:D0:D0:ND:D0:D0:NNND0:NNND0:D0:D:ND0:D0:D0000:DD00:D00:NND::NNNNNNN",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B3BBBBBBBBBBA9698A10741819>1:0@9<1149?19<0==2557>67;;76>7552==0<91?9411<9@0:1>91814701A8969ABBBBBB",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL>WWWWWWWWWWKM69CK107418<:H<D;UNF11?:I<:F;RG255BH6BPE7AH755=RG;FM<IM41<QNJ;D<HM181470<K89A:VWWWWWW",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@<<BBBBBBBBBA7@?A@917;599;4621773425>57;234867:<<;=949=;<<:768432;75>5243771264;995;719@A?@7ABBBBB",some 18,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNNNNNNNNNNND:NNNDD0:D:::D000000000:D0:D00000:NNNNDD::NNNND00000:D0:D000000000:DDD:D0::NNND:NNNNNN",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>66BBBBBBBBB?@=<@=93?2<9929<42>>684;8;?2568@<?166479:974661?<@8652?;8;486>>24<9299<2?39=@<=@?BBBBB",some 18,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D0:NNNNNNNNNNNNNNDD:D:DDD::D0:ND00:D:ND000:NND0000::DD0000:NND000:ND:D00:ND0:DD:::D:D::NNNNNNNNNNN",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38==ABBBBBBBB<>86>798:64996949599=@92B3;5:<A=6;3<<8?909?8<<3;6=A<:5;3B29@=99594969946:897>68><BBBBB",some 18,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:NNNNNNNNNNNND0:D00:D00000000:::NDD:D:D:NNND:D:ND:DD::D:ND:D:NNND:D:D::NDDD00000000:D00:D0:NNNNNNN",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A78@BBBBBBBB69A=8?BA0=8BB<B8B;997=96@82<16@7>2855B:929:B5582>7@61<28@69=799;B8B<BB8=0AB?8=A96BBBBB",some 18,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBK7CUWWWWWWWLA:VGCTWK;GCWWQLCWEMMBGMAJ8=F1AJBH285@WDM=:OL558=HBJ6<F2CJA:GB::PLCWQWLCG;VWICRKMAWWWWW",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@?????@BBBBBBB?@7<<>?A84<AB<<AA;19A;3@=?:547=><7:=:>:0<<0:>:=:7<>=745:?=@3;A91;AA<<BA<48A?><<7@?BBBBB",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNNNNNNNNNNNNNND:NNNND0:NNNNNNND::ND:NNND00:NND:NNNND:ND:NNNND:NND00:NNND:NDD:NNNNNNND0:NNNND:NNNNNNN",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<<<<>BBBBBBB<=@56:<?A95@B66@@349?38=8<1;8?7:5@182:125521:281@5:7?8;1<8=83?943@@66B@59A?<:65@=<BBBBB",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNNNNNNNNNNNNND0:NNNDD:ND0:ND0::D0:D:D:D:D:D:D00:D00000:D00:D:D:D:D:D:D0:DD0:ND0:ND::NNND0:NNNNNNNN",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:66666:BBBBBBB68=;=16<?9<=A====799:7A6B442B:@0<<3@5034::4305@3<<0@:B244B6A7:997====A=<9?<61=;=86BBBBB",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D0000:NNNNNNND0:NND0:NNNNNNNNND:::D:D:D00:NND:ND:D000:ND000:D:ND:NND00:D:D:DDD:NNNNNNNNND0:NND0:NNNNN",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<<<=1BBBBBBA=A7473=5<068@8887@990@>>@985A2=2558<;06911960;<8552=2A589@>>@099@7888@860<5=3747A=ABBBB",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RQQQG<WWWWWWVRK747>G@F06CJ888BJMM;USSJM8@K=G255CQE0691196;PF855=G=K5C:USSJ;::J788CJ86;F@G374BVRVWWWW",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A45476675:BBBBBA<<?;;:79836>??@@?>69:7<:<6B==:667:=;526?:2:?625;=:766:==B6<:<7:96>?@@??>63897:;;?<<ABBB",some 18,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000000:NNNNNNNNNNNND0000:NNNNNND::D:NND:NNND00:NND00:ND:ND00:NND00:NNND:NND:DD:NNNNNND0000:NNNNNNNNNN",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8><<>;1BBBBB@66<441?B@6=9<<>><9>90@525>A881=<?183;4=;161;=4;381?<=188A>525@09>9<>><<9=6@B?144<66@BBB",some 18,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:NNNND:NNNNND0:D00:NND:NNNNNNNNDD:D00:ND00:NND00:D:ND00:ND:D00:NND00:ND00:D::NNNNNNNND:NND00:D0:NNNN",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B966:34ABBBB===4983;B=>7066::60992<;4;9?A@376;3@72:733<337:27@3;673@A?9;4;<29906::6607>=B;3894===BBB",some 18,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:DD0:D0:NNNNNNND000:NNND000:ND0000:ND:NNNND00:D:D0:D00:D00:D0:D:D00:NNNND:ND0000:ND000:NNND000:NNNNNN",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@9==079?BBBB8879B@73B89?0<=11=0BB553:30<@=7>=28<?50?67476?05?<82=>7=@<03:355BB0=11=<0?98B37@B9788BBB",some 18,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UNRG0B:TWWWL88B:WJ7>LC:I;QG1<G;WL55>D3;QUGBSG2CQI5;I6747AI0@TF8=RHBRUF0>D35@WL;G1<RF;IMCL3BULM78CWWW",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:74847A5?BBBA@?A8@>:<AB563752549B>:84433:;;<96:;9;56<=;;=<65;9;:69<;;:33448:>B945257365BA<:>@8A?@ABBB",none,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:D0000:D:NNNNNNND:NNNNND0000000::NND0000:NNNDD:NNND0:NNNNND0:NNND::NNND0000:NNDD0000000:NNNNND:NNNNNNN",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1990?8@8?><;BBB@><?B=:26@A;<6>:4:99A:1A886714459>1403;=584485=;3041>954417688A1:A99:4:>6<;A@62:=B?<>@BBB",none,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D:D:NNNNNNNNNNNNND0:NNND:ND:NNNND:D0000000::D000:ND00000:ND000:DD0000000:D:NNNND:ND:NNND0:NNNNNNNNNN",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB1:B<B;:64BBB>:6<B815==@45>91:100@14>A@<>288;98380737;@88@;73708389;882><@A>41@001:19>54@==518B<6:>BBB",none,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND:NNNNND0:NNNND:ND00:NND0:DD:D00:D0:NNNND00:DD000000:ND0:ND000000::D00:NNNND0:D00:D::D0:NND00:ND:NNNNN",0⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def param (u v:Nat)(k:Nat):Nat:=if k=59 then u else v
def row (t u v:Nat):Word:=word (phase t) (param u v) [59,147]
def Gate (t:Nat):Prop:=Valid (phase t) (phase (t+1)) [59,147]
instance (t:Nat):Decidable (Gate t):=by unfold Gate;infer_instance
def GoodPrefix (t:Nat):Prop:=(segment (phase t) 0 59).any (fun x=>decide (9<x∧x≠11))=true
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
theorem check9:Gate 9 ∧ GoodPrefix 9:=by decide +kernel
theorem check10:Gate 10 ∧ GoodPrefix 10:=by decide +kernel
theorem check11:Gate 11 ∧ GoodPrefix 11:=by decide +kernel
theorem check12:Gate 12 ∧ GoodPrefix 12:=by decide +kernel
theorem check13:Gate 13 ∧ GoodPrefix 13:=by decide +kernel
theorem check14:Gate 14 ∧ GoodPrefix 14:=by decide +kernel
theorem check15:Gate 15 ∧ GoodPrefix 15:=by decide +kernel
theorem check16:Gate 16 ∧ GoodPrefix 16:=by decide +kernel
theorem allGate (t:Nat)(ht:t<17):Gate t∧GoodPrefix t:=by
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
  by_cases h9:t=9
  · rw [h9];exact check9
  by_cases h10:t=10
  · rw [h10];exact check10
  by_cases h11:t=11
  · rw [h11];exact check11
  by_cases h12:t=12
  · rw [h12];exact check12
  by_cases h13:t=13
  · rw [h13];exact check13
  by_cases h14:t=14
  · rw [h14];exact check14
  by_cases h15:t=15
  · rw [h15];exact check15
  by_cases h16:t=16
  · rw [h16];exact check16
  omega
theorem clocked (t u v:Nat)(ht:t<17):CompleteStep (row t u v) (row (t+1) u v):=
  step_of_valid _ _ _ _ (allGate t ht).1
theorem lastGood:GoodPrefix 17:=by decide +kernel
theorem all_high (t u v:Nat)(ht:t≤17):∃x∈(row t u v).pairs,9<x∧x≠11:=by
  have h:GoodPrefix t:=by
    by_cases he:t=17
    · rw [he];exact lastGood
    exact (allGate t (by omega)).2
  obtain ⟨x,hx,hh⟩:=List.any_eq_true.mp h
  refine ⟨x,?_,of_decide_eq_true hh⟩
  unfold row word
  simp only [stretch]
  exact List.mem_append_left _ (List.mem_append_left _ hx)

def H0:List Nat:=[2,11,1,6,8,1,7,15,9,3,9,4,7,9,10,16,9,11,4,10,8,8,9,11,11,4,14,10,13,15,3,5,17,8,9,9,12,17,5,1,12,8,6,6,4,6,15,9,10,8,14,5]
def M0:List Nat:=[4,11,6,16,18,9,9,11,5,10,1,10,4,8,10,2,0,4,2,8,0,0,6,2,3,15,6,12,14,12,12,15,0,11,6,8,6,6,12,12,6,6,8,6,11,0,15,12,12,14,12,6,15,3,2,6,0,0,8,2,4,0,2,10,8,4,10,1,10,5,11,9,9,18,16,6,11,4]
def A139:List Nat:=[5,2,7,12,0,3,14,15,5,9,0,9,3,4,18,11,9,15,9,10,14,10,5,12,0,13,9,9,17,4,0,3,9,17,13,1,13,1,3,4,11,5,11,9,1,9,3,18,18,1,10,18,12,18,11,10,6,4]
def Mout:List Nat:=[14,10,6,12,18,8,1,5,13,13,16,4,5,14,9,1,10,1,0,0,16,1,4,14,17,16,12,14,2,8,8,11,9,8,3,8,0,7,3,7,11,16,8,8,16,11,7,3,7,0,8,3,8,9,11,8,8,2,14,12,16,17,14,4,1,16,0,0,1,10,1,9,14,5,4,16,13,13,5,1,8,18,12,6,10,14]
theorem repJoin (a b x:Nat)(s:List Nat):
    List.replicate a x++(List.replicate b x++s)=List.replicate (a+b) x++s:=by
  rw [←List.append_assoc,List.replicate_append_replicate]
theorem shape0 (u v:Nat):row 0 u v=⟨H0++List.replicate (u+11) 9++M0++List.replicate (v+7) 9,none⟩:=by
  change (⟨(H0++List.replicate 7 9)++List.replicate u 9++((List.replicate 4 9++M0++List.replicate 6 9)++List.replicate v 9++List.replicate 1 9),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 7+u+4=u+11 by omega,show 6+v+1=v+7 by omega]
theorem shape17 (u v:Nat):row 17 u v=⟨A139++List.replicate (u+3) 18++Mout++List.replicate (v+3) 18,none⟩:=by
  change (⟨(A139++List.replicate 1 18)++List.replicate u 18++((List.replicate 2 18++Mout)++List.replicate v 18++List.replicate 3 18),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 1+u+2=u+3 by omega]

theorem high_safe (z:Nat)(w:Word)(h:Realizes z w)
    (hh:∃x∈w.pairs,9<x∧x≠11):¬Lychrel196.Palindrome (Lychrel196.step z):=by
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
theorem numeric (u v:Nat):∃z,0<z∧
  (∀t,t≤17→Realizes (Lychrel196.orbit z t) (row t u v)) ∧
  (∀t,t≤17→¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.orbit z t))):=by
  obtain ⟨z,hz,hR⟩:=complete_numeric_realization (clocked 0 u v (by decide))
  have hr:∀t,t≤17→Realizes (Lychrel196.orbit z t) (row t u v):=by
    intro t ht
    induction t with
    |zero=>exact hR
    |succ t ih=>exact complete_numeric_step (clocked t u v (by omega)) _ (ih (by omega))
  exact ⟨z,hz,hr,fun t ht=>high_safe _ _ (hr t ht) (all_high t u v ht)⟩
#print axioms clocked
#print axioms shape0
#print axioms shape17
#print axioms numeric
end Fusion196.StandaloneDualHigh
