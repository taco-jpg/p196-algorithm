import MultiwallCutMacro
import NeutralSwitchNumeric
namespace Fusion196.P53NeutralCenteredBirth
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily Fusion196.MultiwallCutMacro
open Fusion196.MultiwallRecharge (Phase)
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def phases:List Phase:=[
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>899999999::;;:9=4;;150;:5?54<>1?@;:1666@@1;;?>;<9;>;14A@5:=1999999999<96B2>?<1?>40>B6886B>04>?1<?>2B69<993<BBBBBB>BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBABBBBBBBBBB@5999A905B9987?<:?185=6A58A<4<A85A6=581?:<?7899B509A999999999",some 2,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D:::::::::NNNNNND:ND00:ND:D0:ND:NNND000:ND:NNNNNNNNND0:ND:ND::::::::::DD:D:NND:ND0:ND000:ND0:ND:NND:D::DDD:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNND::::DD0:DDD0:NNND00:D:D0:ND:ND0:D:D00:NNND0:::D0::DDDDDDDDDD",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B999999991244207:333:131<:;9594;>413<<===434<:4604:339?=<17499999999949>@69<54;9919A=@@=A9199;45<96@>949985BBBBBB:BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB@BBBBBBBBBB=<999>91;@99A?;62;3@;6>>;A?5:5?A;>>6;@3;26;?A99@;19>999999999",some 6,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDDDD000000:D00:D00:NNDD00:ND00:NNNND00:ND000:D0::NND000000000000::ND::D0:DDD::NNNNNDD:::D0:DD:NDD0000:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNDD:NNNNNND0:D:ND:NNNND:D:NNNND:ND:D0:NNNNNND::DDDDDDDDDD",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@99999999348840?076703635239;B93992756887969519<090779;853>8BBBBBBBBB999=>94;929949?8>>8?949929;49>=999BB@;ABBBBB2BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB>BBBBBBBBBB860009943>00@<3=528=3>9:4@;<0<;@4:9>3=825=3<@00>3498999999999",some 14,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMMMM34884;I0767036352>:PLM39927568879695<:F0907B:E85>HCWWWWWWWWWNNNRHM?EM299?:ICSHCIM499=:E?:SRNNNWWUPVWWWWL=WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWSWWWWWWWWWL86000994>H0;UF>G52CG>SND?UPF;QPJ?ONH>G82@G>QJ0;H349C:::::::::",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???69999999=7<@<4667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBB900494>61<;B=>5>=:=>5>=B;<16>494009B@9:ABBBB;;BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB>>BBBBBBBBBA>6009B=78507:6797:<78515;953359;51587<:7976:70587=AB999999994",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND::::::::D:NND000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNDD0000:D0:NNNND:NNNND:NNNND0:D0000::NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNND00::ND0000:D000:ND0000:DD000::D0000:ND000:D0000:NNDDDDDDDDD0",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>99999996@5>59<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBA9108B98=354B89<98289<98B453=89B8019A>02@BBBB44BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB::BBBBBBBBB@9=019A7?@:0?0=>B?15?@:2;29;66;92;2:@?51?B>=0?0:@?7@A999999999",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDDDD:D:D::NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNDD00:DD:D00:D::DD00::DD:D00:D::D00::ND0:NNNND0:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNND0::D:NND:D:NNND0:NND:D::D0:DD:D:NND0:NNND:D:NND:NNNNNNNNNNN",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:66499999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBB?930A@9B67:9@B949A4A949B@9:76B9@A039?915=BBBA99ABBBBBBBBBBBBBBBBBBBBBBBBBBBBBB22BBBBBBBBB>07139>@;>12:27:B;3;;>162692==296261>;;3;B:72:21>;@=@000000000",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00:::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNDD0:NNND0:NNNDD::D:DD::NNND0:NNND0::DD0:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNNND0:NNNNNNNNND000::NNND0:D0:NND:NND00000:ND00000:NND:NND0:D0:NNNND000000000",0⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def param(a b c d k:Nat):Nat:=if k=57 then a else if k=115 then b else if k=180 then c else d
def row(t a b c d:Nat):Word:=word (phase t) (param a b c d) [57,115,180,265]
def Gate(t:Nat):Prop:=Valid (phase t) (phase (t+1)) [57,115,180,265]
instance (t:Nat):Decidable (Gate t):=by unfold Gate;infer_instance
def GoodPrefix(t:Nat):Prop:=(segment (phase t) 0 57).any (fun x=>decide (9<x∧x≠11))=true
instance (t:Nat):Decidable (GoodPrefix t):=by unfold GoodPrefix;infer_instance
theorem check0:Gate 0 ∧ GoodPrefix 0:=by decide +kernel
theorem check1:Gate 1 ∧ GoodPrefix 1:=by decide +kernel
theorem check2:Gate 2 ∧ GoodPrefix 2:=by decide +kernel
theorem check3:Gate 3 ∧ GoodPrefix 3:=by decide +kernel
theorem check4:Gate 4 ∧ GoodPrefix 4:=by decide +kernel
theorem allGate(t:Nat)(ht:t<5):Gate t∧GoodPrefix t:=by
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
  omega
theorem clocked(t a b c d:Nat)(ht:t<5):CompleteStep (row t a b c d) (row (t+1) a b c d):=
  step_of_valid _ _ _ _ (allGate t ht).1
theorem lastGood:GoodPrefix 5:=by decide +kernel
theorem all_high(t a b c d:Nat)(ht:t≤5):∃x∈(row t a b c d).pairs,9<x∧x≠11:=by
  have h:GoodPrefix t:=by
    by_cases he:t=5
    · rw [he];exact lastGood
    exact (allGate t (by omega)).2
  obtain ⟨x,hx,hh⟩:=List.any_eq_true.mp h
  refine ⟨x,?_,of_decide_eq_true hh⟩
  unfold row word
  simp only [stretch]
  exact List.mem_append_left _ (List.mem_append_left _ hx)

def Sj(t k:Nat):List Nat:=
  if k=0 then segment (phase t) 0 57
  else if k=1 then segment (phase t) 57 115
  else if k=2 then segment (phase t) 115 180
  else if k=3 then segment (phase t) 180 265
  else (raw (phase t)).drop 265
def x(t k:Nat):Nat:=qAt (phase t) (if k=0 then 57 else if k=1 then 115 else if k=2 then 180 else 265)
def pre0(t:Nat):List Nat:=Sj t 0
def pre1(t a:Nat):List Nat:=Sj t 0++List.replicate a (x t 0)++Sj t 1
def pre2(t a b:Nat):List Nat:=Sj t 0++List.replicate a (x t 0)++Sj t 1++List.replicate b (x t 1)++Sj t 2
def pre3(t a b c:Nat):List Nat:=Sj t 0++List.replicate a (x t 0)++Sj t 1++List.replicate b (x t 1)++Sj t 2++List.replicate c (x t 2)++Sj t 3
theorem row_shape(t a b c d:Nat):row t a b c d=⟨pre3 t a b c++List.replicate d (x t 3)++Sj t 4,(phase t).center⟩:=by
  unfold row word pre3 Sj x param
  simp only [stretch]
  simp [List.append_assoc]
theorem sumApp (a b:List Nat):(a++b).sum=a.sum+b.sum:=by
  induction a with
  |nil=>simp
  |cons x a ih=>simp [ih,Nat.add_assoc]
theorem sumRep(n x:Nat):(List.replicate n x).sum=n*x:=by
  induction n with
  |zero=>simp
  |succ n ih=>simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
theorem sums0:(Sj 0 0).sum=467∧(Sj 0 1).sum=536∧(Sj 0 2).sum=806∧(Sj 0 3).sum=1052∧(Sj 0 4).sum=36∧x 0 0=9∧x 0 1=9∧x 0 2=18∧x 0 3=9∧(phase 0).center=some 2:=by decide +kernel
theorem sums5:(Sj 5 0).sum=441∧(Sj 5 1).sum=621∧(Sj 5 2).sum=828∧(Sj 5 3).sum=909∧(Sj 5 4).sum=0∧x 5 0=9∧x 5 1=18∧x 5 2=18∧x 5 3=0∧(phase 5).center=none:=by decide +kernel
theorem source_charges(a b c:Nat):
    (pre0 0).sum%9=8∧(pre1 0 a).sum%9=4∧(pre2 0 a b).sum%9=0∧(pre3 0 a b c).sum%9=8:=by
  obtain ⟨s0,s1,s2,s3,_,x0,x1,x2,_,_⟩:=sums0
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [pre0,pre1,pre2,pre3,sumApp,sumRep,s0,s1,s2,s3,x0,x1,x2] <;> omega
theorem target_charges(a b c:Nat):
    (pre0 5).sum%9=0∧(pre1 5 a).sum%9=0∧(pre2 5 a b).sum%9=0∧(pre3 5 a b c).sum%9=0:=by
  obtain ⟨s0,s1,s2,s3,_,x0,x1,x2,_,_⟩:=sums5
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [pre0,pre1,pre2,pre3,sumApp,sumRep,s0,s1,s2,s3,x0,x1,x2] <;> omega
theorem source_mass(a b c d:Nat):((row 0 a b c d).pairs.sum+((row 0 a b c d).center.getD 0)/2)%9=0:=by
  obtain ⟨s0,s1,s2,s3,s4,x0,x1,x2,x3,ec⟩:=sums0
  rw [row_shape]
  simp only [pre3,sumApp,sumRep,s0,s1,s2,s3,s4,x0,x1,x2,x3,ec,Option.getD]
  omega
theorem target_mass(a b c d:Nat):((row 5 a b c d).pairs.sum+((row 5 a b c d).center.getD 0)/2)%9=0:=by
  obtain ⟨s0,s1,s2,s3,s4,x0,x1,x2,x3,ec⟩:=sums5
  rw [row_shape]
  simp only [pre3,sumApp,sumRep,s0,s1,s2,s3,s4,x0,x1,x2,x3,ec,Option.getD]
  omega

def P6:List Nat:=[2,11,3,6,0,1,17,7,2,14,9,14,1,2,9,5,9,17,14,4,17,4,12,15,9,16,9,9,8,2,0,1,9,18,16,0,6,10,11,1,15,12,5,4,10,14,1,9,9,1,14,8,9]
def D0:List Nat:=[10,10,11,11,10,9,13,4,11,11,1,5,0,11,10,5,15,5,4,12,14,1,15,16,11,10,1,6,6,6,16,16,1,11,11,15,14,11,12,9,11,14,11,1,4,17,16,5,10,13,1]
def D1:List Nat:=[12,9,6,18,2,14,15,12,1,15,14,4,0,14,18,6,8,8,6,18,14,0,4,14,15,1,12,15,14,2,18,6,9,12,9,9,3,12,18,18,18,18,18,18,14]
def D2:List Nat:=[17,18,18,18,18,18,18,18,18,18,18,16,5,9,9,9,17,9,0,5,18,9,9,8,7,15,12,10,15,1,8,5,13,6,17,5,8,17,12,4,12,17,8,5,17,6,13,5,8,1,15,10,12,15,7,8,9,9,18,5,0,9,17]
def P11:List Nat:=[5,2,3,3,3,16,9,7,18,6,0,1,5,8,13,9,18,12,12,8,12,8,17,9,6,18,9,2,5,3,2,13,10,5,15,8,4,0,1,4,8,3,3,7,12,13,9,6,10,6,6,4,9]
def W11:List Nat:=[14,12,12,8,12,9,5,6,11,15,15,10,14,17,18,14,10,3,13,8,5,16,15,13,16,9,0,12,9,1,10,6,10,6,6,0,9,5,10,13,17,18,12,0,11,9,2,15,15,15,16,13]
def C1:List Nat:=[15,9,3,0,17,16,9,18,6,7,10,9,16,18,9,4,9,17,4,17,9,4,9,18,16,9,10,7,6,18,9,16,17,0,3,9,15,9,1,5,13,18,18,18,17,9,9,17]
def C2:List Nat:=[2,2,18,18,18,18,18,18,18,18,18,14,0,7,1,3,9,14,16,11,14,1,2,10,2,7,10,18,11,3,11,11,14,1,6,2,6,9,2,13,13,2,9,6,2,6,1,14,11,11,3,11,18,10,7,2,10,2,1,14,11,16,13,16]
theorem repJoin(a b x:Nat)(s:List Nat):
    List.replicate a x++(List.replicate b x++s)=List.replicate (a+b) x++s:=by
  rw [←List.append_assoc,List.replicate_append_replicate]
theorem shape0(a b c d:Nat):
    row 0 a b c d=⟨P6++List.replicate (a+7) 9++D0++List.replicate (b+9) 9++D1++List.replicate (c+32) 18++D2++List.replicate (d+9) 9,some 2⟩:=by
  change (⟨(P6++List.replicate 4 9)++List.replicate a 9++((List.replicate 3 9++D0++List.replicate 4 9)++List.replicate b 9++((List.replicate 5 9++D1++List.replicate 15 18)++List.replicate c 18++((List.replicate 17 18++D2++List.replicate 5 9)++List.replicate d 9++List.replicate 4 9))),some 2⟩:Word)=_
  simp only [List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 4+a+3=a+7 by omega,show 4+b+5=b+9 by omega,show 15+c+17=c+32 by omega,show 5+d+4=d+9 by omega]
theorem shape5(a b c d:Nat):
    row 5 a b c d=⟨P11++List.replicate (a+7) 9++W11++List.replicate (b+7) 18++C1++List.replicate (c+30) 18++C2++List.replicate (d+9) 0,none⟩:=by
  change (⟨(P11++List.replicate 4 9)++List.replicate a 9++((List.replicate 3 9++W11++List.replicate 3 18)++List.replicate b 18++((List.replicate 4 18++C1++List.replicate 13 18)++List.replicate c 18++((List.replicate 17 18++C2++List.replicate 4 0)++List.replicate d 0++List.replicate 5 0))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 4+a+3=a+7 by omega,show 3+b+4=b+7 by omega,show 13+c+17=c+30 by omega,show 4+d+5=d+9 by omega]
theorem true_centers:
    (phase 0).center=some 2∧(phase 1).center=some 6∧(phase 2).center=some 14∧
    (phase 3).center=none∧(phase 4).center=none∧(phase 5).center=none:=by decide +kernel
theorem target_ports:
    (phase 5).g=0∧state (phase 5) 60=⟨0,0,1,-1,true⟩∧
    state (phase 5) 112=⟨0,1,1,-1,true⟩:=by decide +kernel
theorem initial_odd(a b c d:Nat):∃v∈(row 0 a b c d).pairs,v%2=1:=by
  refine ⟨11,?_,by decide⟩
  unfold row word
  simp only [stretch]
  exact List.mem_append_left _ (List.mem_append_left _ (by decide +kernel : 11∈segment (phase 0) 0 57))
theorem high_safe (n:Nat)(w:Word)(h:Realizes n w)(hh:∃v∈w.pairs,9<v∧v≠11):
    ¬Lychrel196.Palindrome (Lychrel196.step n):=by
  obtain ⟨L,d,hcan,hfold⟩:=h
  obtain ⟨v,hv,hvH,hv11⟩:=hh
  have hP:=congrArg Word.pairs hfold
  rw [←hP] at hv
  change v∈List.ofFn (fun i:Fin (L/2)=>columnSum d L i.val) at hv
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hv
  have hLi:i.val<L:=by have e:=i.isLt;omega
  intro hp
  rw [←hcan.2.2.2] at hp
  rcases (step_palindrome_iff d L hcan.1 hcan.2.1 hcan.2.2.1).mp hp with hlo|hex
  · have e:=hlo i.val hLi;omega
  · have e:=hex.2 i.val hLi;omega
theorem numeric(a b c d:Nat):∃n,0<n∧¬Lychrel196.Palindrome n∧
    (∀t,t≤5→Realizes (Lychrel196.orbit n t) (row t a b c d))∧
    (∀t,t≤5→¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.orbit n t))):=by
  obtain ⟨n,hn,hR⟩:=complete_numeric_realization (clocked 0 a b c d (by decide))
  have hr:∀t,t≤5→Realizes (Lychrel196.orbit n t) (row t a b c d):=by
    intro t ht
    induction t with
    |zero=>exact hR
    |succ t ih=>exact complete_numeric_step (clocked t a b c d (by omega)) _ (ih (by omega))
  exact ⟨n,hn,real_odd_not_palindrome _ _ hR (initial_odd a b c d),hr,fun t ht=>high_safe _ _ (hr t ht) (all_high t a b c d ht)⟩
#print axioms clocked
#print axioms source_charges
#print axioms target_charges
#print axioms source_mass
#print axioms target_mass
#print axioms shape0
#print axioms shape5
#print axioms true_centers
#print axioms target_ports
#print axioms numeric
end Fusion196.P53NeutralCenteredBirth
