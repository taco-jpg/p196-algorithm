import MultiwallTimerData
import NeutralSwitchNumeric
namespace Fusion196.CanonicalFourNineBirth
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily Fusion196.MultiwallCutMacro
open Fusion196.MultiwallRecharge (Phase)
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def phases:List Phase:=[
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>8999999999999999999::;;:9=4;;150;:5?54<>1?@;:1666@@1;;?>;<9;>;14A@5:=199999999999999999>5?:;<46B>89A@9:>621A16;159<07979::0??A46;64@45@B<:999999999999999998600670<50:;@01;18A102899@9?:2079A>5921<49:771:5;7A999999994",none,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D:::::::::::::::::::NNNNNND:ND00:ND:D0:ND:NNND000:ND:NNNNNNNNND0:ND:ND::::::::::::::::::D:NNND0:ND::NNNND00:D0:D0::D000::ND:NND0:D0:D0:NNNDDDDDDDDDDDDDDDDDD000000:D0:NND0:D0:D000:::NNND00::ND000:D::D00:D:D:DDDDDDDDD0",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B9999999999999999991244207:333:131<:;9594;>413<<===434<:4604:339?=<174999999999999999998<;2459=A9B9?>029=43>3=23;941>B?9112;<?9=2=9<9;=B6199999999999999999A<00<>14;114=1323A>304A99=0<150?9?9;B434:90?>30<2@>999999999",none,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDDDDDDDDDDDDDD000000:D00:D00:NNDD00:ND00:NNNND00:ND000:D0::NND00000000000000000000:ND00::NNNNNND0::D0:D:D0:DD0:NNDD00:NNNND:NNNNNND0::::::::::::::::::ND0:ND0:D00:D000:ND00:NNND:D00:NNNNND00:DD:ND0:D:NNNNNNNNNNN",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@999999999999999999348840?076703635239;B93992756887969519<090779;853>8BBBBBBBBBBBBBBBBBA5358;97@0B0<91596978865729939B;932536<076706048A=399999999999999999?5115939232963647?9709?007243:1;0<04A969092;97146=:000000000",none,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMMMMMMMMMMMMMM34884;I0767036352>:PLM39927568879695<:F0907B:E85>HCWWWWWWWWWWWWWWWWWK535CEMBJ;L;FM15969788657299>:WEM3253AF07670604CVG>:::::::::::::::::I511593923296364BIM7;:I00724>D<E;F0?KM6909=EM714ARD000000000",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???699999999999999999=7<@<4667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBBBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==7664<@<7=99999999999999995;626><<;55;?99:;=5A7:56079674232334<7@?99;41A85::5100000000",some 0,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND::::::::::::::::::D:NND000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNNNNNNNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND000:NND:DDDDDDDDDDDDDDDDD:D00:NNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND0000000000",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>999999999999999996@5>59<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBBBBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<95>5@69999999999999999<2=4=9663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;200000000",some 0,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDDDDDDDDDDDDDD:D:D::NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNNNNNNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NNDD:D:D:::::::::::::::::D:D:DD00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D000000000",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999999999999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBBBBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>9999999999999999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@3332500000000",some 0,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00:::::::::::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDDDDDDDDDDDDDDDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D0000000000000",0⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def param:=Fusion196.MultiwallTimerData.param4
def row(t a b c d:Nat):Word:=word (phase t) (param a b c d) [54,126,192,262]
def Gate(t:Nat):Prop:=Valid (phase t) (phase (t+1)) [54,126,192,262]
instance (t:Nat):Decidable (Gate t):=by unfold Gate;infer_instance
def GoodPrefix(t:Nat):Prop:=(segment (phase t) 0 54).any (fun x=>decide (9<x∧x≠11))=true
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
  if k=0 then segment (phase t) 0 54
  else if k=1 then segment (phase t) 54 126
  else if k=2 then segment (phase t) 126 192
  else if k=3 then segment (phase t) 192 262
  else (raw (phase t)).drop 262
def x(t k:Nat):Nat:=qAt (phase t) (if k=0 then 54 else if k=1 then 126 else if k=2 then 192 else 262)
def pre0(t:Nat):List Nat:=Sj t 0
def pre1(t a:Nat):List Nat:=Sj t 0++List.replicate a (x t 0)++Sj t 1
def pre2(t a b:Nat):List Nat:=Sj t 0++List.replicate a (x t 0)++Sj t 1++List.replicate b (x t 1)++Sj t 2
def pre3(t a b c:Nat):List Nat:=Sj t 0++List.replicate a (x t 0)++Sj t 1++List.replicate b (x t 1)++Sj t 2++List.replicate c (x t 2)++Sj t 3
theorem row_shape(t a b c d:Nat):row t a b c d=⟨pre3 t a b c++List.replicate d (x t 3)++Sj t 4,(phase t).center⟩:=by
  unfold row word pre3 Sj x param
  simp only [stretch]
  simp [Fusion196.MultiwallTimerData.param4,List.append_assoc]
theorem sumApp (a b:List Nat):(a++b).sum=a.sum+b.sum:=by
  induction a with
  |nil=>simp
  |cons x a ih=>simp [ih,Nat.add_assoc]
theorem sumRep(n x:Nat):(List.replicate n x).sum=n*x:=by
  induction n with
  |zero=>simp
  |succ n ih=>simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
theorem sums0:(Sj 0 0).sum=440∧(Sj 0 1).sum=662∧(Sj 0 2).sum=609∧(Sj 0 3).sum=535∧(Sj 0 4).sum=31∧x 0 0=9∧x 0 1=9∧x 0 2=9∧x 0 3=9∧(phase 0).center=none:=by decide +kernel
theorem sums5:(Sj 5 0).sum=414∧(Sj 5 1).sum=756∧(Sj 5 2).sum=774∧(Sj 5 3).sum=522∧(Sj 5 4).sum=0∧x 5 0=9∧x 5 1=18∧x 5 2=9∧x 5 3=0∧(phase 5).center=some 0:=by decide +kernel
theorem source_charges(a b c:Nat):
    (pre0 0).sum%9=8∧(pre1 0 a).sum%9=4∧(pre2 0 a b).sum%9=1∧(pre3 0 a b c).sum%9=5:=by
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

theorem target_phase:phase 5=Fusion196.MultiwallTimerData.thickPhase 11:=by rfl
theorem canonical_target(a b c d:Nat):row 5 a b c d=Fusion196.MultiwallTimerData.thickRow 11 a b c d:=by
  unfold row Fusion196.MultiwallTimerData.thickRow
  rw [target_phase]
  rfl
theorem source_stocks:x 0 0=9∧x 0 1=9∧x 0 2=9∧x 0 3=9∧(phase 0).center=none:=by decide +kernel
theorem target_stocks:x 5 0=9∧x 5 1=18∧x 5 2=9∧x 5 3=0∧(phase 5).center=some 0:=by decide +kernel
theorem initial_odd(a b c d:Nat):∃v∈(row 0 a b c d).pairs,v%2=1:=by
  refine ⟨11,?_,by decide⟩
  unfold row word
  simp only [stretch]
  exact List.mem_append_left _ (List.mem_append_left _ (by decide +kernel : 11∈segment (phase 0) 0 54))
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
#print axioms canonical_target
#print axioms source_charges
#print axioms target_charges
#print axioms source_mass
#print axioms target_mass
#print axioms source_stocks
#print axioms target_stocks
#print axioms numeric
end Fusion196.CanonicalFourNineBirth
