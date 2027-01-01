import SingletonRelay
namespace Fusion196.P53PureDoubleSplit
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase repSum)
open Fusion196.MultiwallCutMacro
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases:List Phase:=[
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBB::556705;1@@4:450=4=4:>5:486?:51@;4?1;>>?00@226216999999<A>7A116;61<002205?116:0>B:9:>59;1251<20:0;@45;;135499999?06;679@;0:0071:1@:;?;:>:=;?>:?@1?>;89?66;61669=4:A>999990@6:>75?:05:14?4;@15:?6820;410150?>6:4@@1;507655:=1<9999947",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNND00000:D:ND:D00:D:D:ND:D00:ND0:ND:D:NNND0:D00000:::::::NND:D00:D0:D00000:D00:D:NNNNND::D000:D0:D:ND0:ND000::::::D0:D0::ND:D000:D:NNNNNNNNNNNNNND:NND::D0:D000::D:NNDDDDDD:D:ND0:ND0:D0:D:ND0:ND000:D00000:ND:D:ND:D00000:ND:DDDDDD00",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBB21;:<>0;24==:09:16:6:19<09@=;1;3=3::43::;11<54<42=9999995@9@>32=2=3410440;:32=029B2029<9234:3451023=9;3336:999999:1=2=?9=32010>304=24<42:284<:2<=4;:3B9:==2=2<=96:1@9999992<>19?;;11;039::3=3;1;=@4129202:1;9>0:==42;0><:;1744999999>",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNND0:NNND:D0:NND::D0:D:D::D::NND:D:D:ND0:NND0:D0:D0:DDDDDDD:NNND0:D:D000000:ND0:D0::D00::DD00:D000000:NND000:NNNNNNND:D:NNND0000:D00:D0:D0:D00:ND:ND:ND:NNNND:D:NDD:D:DDDDDDD:ND::NND0:D0::ND:D:D:NND000000:D:NND:NND0:D:NNND000:::::::N",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBA53326922597812903=0>049429=83428681197123334;94956999999<=0>975666782088131756159@505949569078:2047703766=100000014667<0774021870965949505@951657:318A0287666579>04<99999965949;43332179118682438=924B405043092187952296233>899999999",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWK5332692259781290>G;H0494=:G8342868119712333?EM495A::::::QG;HM756667820881317561@:J50594956907CD204770376AG10000001466BF077402187096594950@JM5165BD31CK02876665B:H0?FMMMMMM659?:E4333217911868243CGM2?L40504309218795229623>H899999999",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@9999927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:510000015:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBB",some 18,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNDDDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND00000000:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNN",0⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def cuts:List Nat:=[54,112,169,226,283,340]
def param (u v y w z k i:Nat):Nat:=if i=54 then u else if i=112 then v else if i=169 then y else if i=226 then w else if i=283 then z else if i=340 then k else 0
def row (t u v y w z k:Nat):Word:=word (phase t) (param u v y w z k) cuts
theorem valid0:Valid (phase 0) (phase 1) cuts:=by decide +kernel
theorem step0 (u v y w z k:Nat):CompleteStep (row 0 u v y w z k) (row 1 u v y w z k):=step_of_valid _ _ _ _ valid0
theorem valid1:Valid (phase 1) (phase 2) cuts:=by decide +kernel
theorem step1 (u v y w z k:Nat):CompleteStep (row 1 u v y w z k) (row 2 u v y w z k):=step_of_valid _ _ _ _ valid1
theorem valid2:Valid (phase 2) (phase 3) cuts:=by decide +kernel
theorem step2 (u v y w z k:Nat):CompleteStep (row 2 u v y w z k) (row 3 u v y w z k):=step_of_valid _ _ _ _ valid2
def A0:List Nat:=[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14]
def B0:List Nat:=[4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,17,7,16]
def C0:List Nat:=[10,10,5,5,6,7,0,5,11,1,16,16,4,10,4,5,0,13,4,13,4,10,14,5,10,4,8,6,15,10,5,1,16,11,4,15,1,11,14,14,15,0,0,16,2,2,6,2,1,6]
def D0:List Nat:=[12,17,14,7,17,1,1,6,11,6,1,12,0,0,2,2,0,5,15,1,1,6,10,0,14,18,10,9,10,14,5,9,11,1,2,5,1,12,2,0,10,0,11,16,4,5,11,11,1,3,5,4]
def E0:List Nat:=[15,0,6,11,6,7,9,16,11,0,10,0,0,7,1,10,1,16,10,11,15,11,10,14,10,13,11,15,14,10,15,16,1,15,14,11,8,9,15,6,6,11,6,1,6,6,9,13,4,10,17,14]
def F0:List Nat:=[0,16,6,10,14,7,5,15,10,0,5,10,1,4,15,4,11,16,1,5,10,15,6,8,2,0,11,4,1,0,1,5,0,15,14,6,10,4,16,16,1,11,5,0,7,6,5,5,10,13,1,12]
def G0:List Nat:=[4,7]
theorem shape0 (u v y w z k:Nat):
    row 0 u v y w z k=⟨A0++List.replicate (u+5) 9++B0++List.replicate (v+6) 18++C0++List.replicate (y+6) 9++D0++List.replicate (w+5) 9++E0++List.replicate (z+5) 9++F0++List.replicate (k+5) 9++G0,none⟩:=by
  change (⟨(A0++List.replicate 1 9)++List.replicate u 9++((List.replicate 4 9++B0++List.replicate 1 18)++List.replicate v 18++((List.replicate 5 18++C0++List.replicate 2 9)++List.replicate y 9++((List.replicate 4 9++D0++List.replicate 1 9)++List.replicate w 9++((List.replicate 4 9++E0++List.replicate 1 9)++List.replicate z 9++((List.replicate 4 9++F0++List.replicate 1 9)++List.replicate k 9++(List.replicate 4 9++G0)))))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 1+u+4=u+5 by omega,show 1+v+5=v+6 by omega,show 2+y+4=y+6 by omega,show 1+w+4=w+5 by omega,show 1+z+4=z+5 by omega,show 1+k+4=k+5 by omega]

def A1:List Nat:=[5,2,3,3,3,16,9,7,18,6,0,1,5,8,13,9,18,12,12,8,12,8,17,9,6,18,9,2,5,3,2,13,10,5,15,8,4,0,1,4,8,3,3,7,12,13,9,6,10,6,6,4]
def B1:List Nat:=[14,12,12,8,12,9,5,6,11,15,15,10,14,17,18,14,10,3,13,8,5,16,15,13,16,9,0,12,9,1,10,6,10,6,6,0,9,5,10,13,17,18,12,0,11,9,2,15,15,15,16,13]
def C1:List Nat:=[2,1,11,10,12,14,0,11,2,4,13,13,10,0,9,10,1,6,10,6,10,1,9,12,0,9,16,13,11,1,11,3,13,3,10,10,4,3,10,10,11,1,1,12,5,4,12,4,2,13]
def D1:List Nat:=[5,16,9,16,14,3,2,13,2,13,3,4,1,0,4,4,0,11,10,3,2,13,0,2,9,18,2,0,2,9,12,9,2,3,4,10,3,4,5,1,0,2,3,13,9,11,3,3,3,6,10]
def E1:List Nat:=[10,1,13,2,13,15,9,13,3,2,0,1,0,14,3,0,4,13,2,4,12,4,2,10,2,8,4,12,10,2,12,13,4,11,10,3,18,9,10,13,13,2,13,2,12,13,9,6,10,1,16]
def F1:List Nat:=[2,12,14,1,9,15,11,11,1,1,11,0,3,9,10,10,3,13,3,11,1,11,13,16,4,1,2,9,2,0,2,10,1,11,9,14,0,10,13,13,4,2,11,0,14,12,10,11,1,7,4,4]
def G1:List Nat:=[14]
theorem shape1 (u v y w z k:Nat):
    row 1 u v y w z k=⟨A1++List.replicate (u+7) 9++B1++List.replicate (v+6) 18++C1++List.replicate (y+6) 9++D1++List.replicate (w+6) 9++E1++List.replicate (z+6) 9++F1++List.replicate (k+6) 9++G1,none⟩:=by
  change (⟨(A1++List.replicate 2 9)++List.replicate u 9++((List.replicate 5 9++B1++List.replicate 1 18)++List.replicate v 18++((List.replicate 5 18++C1++List.replicate 2 9)++List.replicate y 9++((List.replicate 4 9++D1++List.replicate 2 9)++List.replicate w 9++((List.replicate 4 9++E1++List.replicate 2 9)++List.replicate z 9++((List.replicate 4 9++F1++List.replicate 1 9)++List.replicate k 9++(List.replicate 5 9++G1)))))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 2+u+5=u+7 by omega,show 1+v+5=v+6 by omega,show 2+y+4=y+6 by omega,show 2+w+4=w+6 by omega,show 2+z+4=z+6 by omega,show 1+k+5=k+6 by omega]

def A2:List Nat:=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
def B2:List Nat:=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
def C2:List Nat:=[17,5,3,3,2,6,9,2,2,5,9,7,8,1,2,9,0,3,13,0,14,0,4,9,4,2,9,13,8,3,4,2,8,6,8,1,1,9,7,1,2,3,3,3,4,11,9,4,9,5,6]
def D2:List Nat:=[12,13,0,14,9,7,5,6,6,6,7,8,2,0,8,8,1,3,1,7,5,6,1,5,9,16,5,0,5,9,4,9,5,6,9,0,7,8,10,2,0,4,7,7,0,3,7,6,6,13,1]
def E2:List Nat:=[1,4,6,6,7,12,0,7,7,4,0,2,1,8,7,0,9,6,5,9,4,9,5,0,5,16,9,5,1,6,5,7,10,3,1,8,17,0,2,8,7,6,6,6,5,7,9,14,0,4,12]
def F2:List Nat:=[6,5,9,4,9,11,4,3,3,3,2,1,7,9,1,1,8,6,8,2,4,3,8,13,9,2,4,18,4,0,5,0,4,3,0,9,2,1,8,7,9,5,2,2,9,6,2,3,3,14,8]
def G2:List Nat:=[]
theorem shape2 (u v y w z k:Nat):
    row 2 u v y w z k=⟨A2++List.replicate (u+9) 9++B2++List.replicate (v+5) 18++C2++List.replicate (y+6) 9++D2++List.replicate (w+6) 0++E2++List.replicate (z+6) 9++F2++List.replicate (k+8) 9,none⟩:=by
  change (⟨(A2++List.replicate 3 9)++List.replicate u 9++((List.replicate 6 9++B2++List.replicate 1 18)++List.replicate v 18++((List.replicate 4 18++C2++List.replicate 2 9)++List.replicate y 9++((List.replicate 4 9++D2++List.replicate 2 0)++List.replicate w 0++((List.replicate 4 0++E2++List.replicate 2 9)++List.replicate z 9++((List.replicate 4 9++F2++List.replicate 2 9)++List.replicate k 9++(List.replicate 6 9)))))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 3+u+6=u+9 by omega,show 1+v+4=v+5 by omega,show 2+y+4=y+6 by omega,show 2+w+4=w+6 by omega,show 2+z+4=z+6 by omega,show 2+k+6=k+8 by omega]

def A3:List Nat:=[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2]
def B3:List Nat:=[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17]
def C3:List Nat:=[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,16]
def D3:List Nat:=[2,7,4,5,4,17,12,11,12,12,13,15,10,2,8,16,9,4,4,8,12,11,7,6,15,6,12,5,5,14,13,13,14,11,15,9,7,15,9,3,2,4,11,14,7,3,10,13,12,10,5,1]
def E3:List Nat:=[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2]
def F3:List Nat:=[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17]
def G3:List Nat:=[]
theorem shape3 (u v y w z k:Nat):
    row 3 u v y w z k=⟨A3++List.replicate (u+8) 9++B3++List.replicate (v+4) 18++C3++List.replicate (y+5) 9++D3++List.replicate (w+5) 0++E3++List.replicate (z+5) 9++F3++List.replicate (k+7) 18,some 18⟩:=by
  change (⟨(A3++List.replicate 2 9)++List.replicate u 9++((List.replicate 6 9++B3++List.replicate 0 18)++List.replicate v 18++((List.replicate 4 18++C3++List.replicate 1 9)++List.replicate y 9++((List.replicate 4 9++D3++List.replicate 1 0)++List.replicate w 0++((List.replicate 4 0++E3++List.replicate 1 9)++List.replicate z 9++((List.replicate 4 9++F3++List.replicate 1 18)++List.replicate k 18++(List.replicate 6 18)))))),some 18⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 2+u+6=u+8 by omega,show 0+v+4=v+4 by omega,show 1+y+4=y+5 by omega,show 1+w+4=w+5 by omega,show 1+z+4=z+5 by omega,show 1+k+6=k+7 by omega]

theorem periodic_walls : E3=A3 ∧ F3=B3 ∧ C3=(A3.map (fun q=>18-q)) ∧ D3=A3.reverse ∧ B3=C3.reverse:=by decide +kernel
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms shape0
#print axioms shape1
#print axioms shape2
#print axioms shape3
#print axioms periodic_walls
end Fusion196.P53PureDoubleSplit
