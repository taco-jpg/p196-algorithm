import P53RepeatedNeutralIslands
namespace Fusion196.P53IslandAlphabet
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase check_sound)
open Fusion196.MultiwallCutMacro Fusion196.P53RepeatedNeutralIslands
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def expandedData : List Phase := [⟨"6;05?845:5A1205>4::9:>:4604B65:?16;>>;;4?50:?<1@1;6499999<A>7A116;61<002205?116:0>B:9:>59;1251<20:0;@45;;13549999?06;679@;0:0071:1@:;?;:>:=;?>:?@1?>;89?66;61669=4:A>999990@6:>75?:05:14?4;@15:?6820;410150?>6:4@@1;507655:=1<9",none,"D:D0:D00:D:D000:D:NNNNND000:D0:ND0:NNNND:D0:NND:D:D0::::::NND:D00:D0:D00000:D00:D:NNNNND::D000:D0:D:ND0:ND000:::::D0:D0::ND:D000:D:NNNNNNNNNNNNNND:NND::D0:D000::D:NNDDDDDD:D:ND0:ND0:D0:D:ND0:ND000:D00000:ND:D:ND:D00000:ND:DD",0⟩,
⟨">21;:A8;0<>340;8:1202:19<09@=;1;3=3::43::;11<54<42=9999995@9@>32=2=3410440;:32=029B2029<9234:3451023=9;3336:99999:1=2=?9=32010>304=24<42:284<:2<=4;:3B9:==2=2<=96:1@9999992<>19?;;11;039::3=3;1;=@4129202:1;9>0:==42;0><:;17449",none,":D0:NND:D:ND00:D:D000:D::D::NND:D:D:ND0:NND0:D0:D0:DDDDDDD:NNND0:D:D000000:ND0:D0::D00::DD00:D000000:NND000:NNNNNND:D:NNND0000:D00:D0:D0:D00:ND:ND:ND:NNNND:D:NDD:D:DDDDDDD:ND::NND0:D0::ND:D:D:NND000000:D:NND:NND0:D:NNND000::",0⟩,
⟨"85332?B22597812B03405049429=83428681197123334;94956999999<=0>975666782088131756159@505949569078:2047703766=10000014667<0774021870965949505@951657:318A0287666579>04<99999965949;43332179118682438=924B405043092187952296233>899",none,"98533=TL2259781=L034050494=:G8342868119712333?EM495A::::::QG;HM756667820881317561@:J50594956907CD204770376AG1000001466BF077402187096594950@JM5165BD31CK02876665B:H0?FMMMMMM659?:E4333217911868243CGM2?L40504309218795229623>H899",1⟩,
⟨"A=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@9999927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:51000015:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=AB",none,"NND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNDDDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND0000000:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNN",0⟩]
def bigSeg := atPhase expandedData
def ePad (a:Nat×Pad) (i:Nat):Nat:=if i=54 then a.1 else if i=109 then a.2.1 else if i=166 then a.2.2.1 else if i=222 then a.2.2.2 else 0
def bigTile (t:Nat) (a:Nat×Pad):List Nat:=stretch (bigSeg t) 0 (ePad a) [54,109,166,222]
inductive Choice where
  | simple : Pad→Choice
  | expanded : Nat×Pad→Choice
def letter (t:Nat):Choice→List Nat
  | .simple a=>tile t a
  | .expanded a=>bigTile t a
def letters (t:Nat):List Choice→List Nat
  | []=>[]
  | a::xs=>letter t a++letters t xs
def word (t:Nat) (p:Nat×Nat×Nat×Nat) (xs:List Choice) (k:Nat):Word:=
  ⟨headWord t p++letters t xs++tailWord t k,(post t).center⟩

theorem bigWalk0 (a:Nat×Pad):Walk (state (seg 0) 0) (state (seg 0) 0) (bigTile 0 a) (bigTile 1 a):=by
  have h:CutCheck (bigSeg 0) (bigSeg 1) 0 (state (bigSeg 0) 0) [54,109,166,222]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (ePad a) _ h
  have hExtra:extra (bigSeg 0)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hStart:state (bigSeg 0) 0=state (seg 0) 0:=by decide +kernel
  have hEnd:endState (bigSeg 0)=state (seg 0) 0:=by decide +kernel
  rw [hStart,hEnd] at hw
  exact hw
theorem oneWalk0 (a:Choice):Walk (state (seg 0) 0) (state (seg 0) 0) (letter 0 a) (letter 1 a):=by
  cases a with
  | simple a => exact tw0 a
  | expanded a => exact bigWalk0 a
theorem lettersWalk0 (xs:List Choice):Walk (state (seg 0) 0) (state (seg 0) 0) (letters 0 xs) (letters 1 xs):=by
  induction xs with
  | nil => exact check_sound _ _ [] [] [] (by decide +kernel)
  | cons a xs ih => exact appendWalk (oneWalk0 a) ih
theorem step0 (p:Nat×Nat×Nat×Nat) (xs:List Choice) (k:Nat):
    CompleteStep (word 0 p xs k) (word 1 p xs k):=by
  refine ⟨0,endState (post 0),(word 1 p xs k).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [word,List.append_assoc] using appendWalk (appendWalk (pw0 p) (lettersWalk0 xs)) (sw0 k)
  · change Terminal (endState (post 0)) (post 0).center
    decide +kernel
  · have h:terminalExtra (endState (post 0)) (post 0).center=none:=by decide +kernel
    change (word 1 p xs k).pairs++(terminalExtra (endState (post 0)) (post 0).center).toList=_
    rw [h]
    simp
  · change terminalCenter (endState (post 0)) (post 0).center=(post 1).center
    decide +kernel

theorem bigWalk1 (a:Nat×Pad):Walk (state (seg 1) 0) (state (seg 1) 0) (bigTile 1 a) (bigTile 2 a):=by
  have h:CutCheck (bigSeg 1) (bigSeg 2) 0 (state (bigSeg 1) 0) [54,109,166,222]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (ePad a) _ h
  have hExtra:extra (bigSeg 1)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hStart:state (bigSeg 1) 0=state (seg 1) 0:=by decide +kernel
  have hEnd:endState (bigSeg 1)=state (seg 1) 0:=by decide +kernel
  rw [hStart,hEnd] at hw
  exact hw
theorem oneWalk1 (a:Choice):Walk (state (seg 1) 0) (state (seg 1) 0) (letter 1 a) (letter 2 a):=by
  cases a with
  | simple a => exact tw1 a
  | expanded a => exact bigWalk1 a
theorem lettersWalk1 (xs:List Choice):Walk (state (seg 1) 0) (state (seg 1) 0) (letters 1 xs) (letters 2 xs):=by
  induction xs with
  | nil => exact check_sound _ _ [] [] [] (by decide +kernel)
  | cons a xs ih => exact appendWalk (oneWalk1 a) ih
theorem step1 (p:Nat×Nat×Nat×Nat) (xs:List Choice) (k:Nat):
    CompleteStep (word 1 p xs k) (word 2 p xs k):=by
  refine ⟨0,endState (post 1),(word 2 p xs k).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [word,List.append_assoc] using appendWalk (appendWalk (pw1 p) (lettersWalk1 xs)) (sw1 k)
  · change Terminal (endState (post 1)) (post 1).center
    decide +kernel
  · have h:terminalExtra (endState (post 1)) (post 1).center=none:=by decide +kernel
    change (word 2 p xs k).pairs++(terminalExtra (endState (post 1)) (post 1).center).toList=_
    rw [h]
    simp
  · change terminalCenter (endState (post 1)) (post 1).center=(post 2).center
    decide +kernel

theorem bigWalk2 (a:Nat×Pad):Walk (state (seg 2) 0) (state (seg 2) 0) (bigTile 2 a) (bigTile 3 a):=by
  have h:CutCheck (bigSeg 2) (bigSeg 3) 0 (state (bigSeg 2) 0) [54,109,166,222]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (ePad a) _ h
  have hExtra:extra (bigSeg 2)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hStart:state (bigSeg 2) 0=state (seg 2) 0:=by decide +kernel
  have hEnd:endState (bigSeg 2)=state (seg 2) 0:=by decide +kernel
  rw [hStart,hEnd] at hw
  exact hw
theorem oneWalk2 (a:Choice):Walk (state (seg 2) 0) (state (seg 2) 0) (letter 2 a) (letter 3 a):=by
  cases a with
  | simple a => exact tw2 a
  | expanded a => exact bigWalk2 a
theorem lettersWalk2 (xs:List Choice):Walk (state (seg 2) 0) (state (seg 2) 0) (letters 2 xs) (letters 3 xs):=by
  induction xs with
  | nil => exact check_sound _ _ [] [] [] (by decide +kernel)
  | cons a xs ih => exact appendWalk (oneWalk2 a) ih
theorem step2 (p:Nat×Nat×Nat×Nat) (xs:List Choice) (k:Nat):
    CompleteStep (word 2 p xs k) (word 3 p xs k):=by
  refine ⟨1,endState (post 2),(word 3 p xs k).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [word,List.append_assoc] using appendWalk (appendWalk (pw2 p) (lettersWalk2 xs)) (sw2 k)
  · change Terminal (endState (post 2)) (post 2).center
    decide +kernel
  · have h:terminalExtra (endState (post 2)) (post 2).center=none:=by decide +kernel
    change (word 3 p xs k).pairs++(terminalExtra (endState (post 2)) (post 2).center).toList=_
    rw [h]
    simp
  · change terminalCenter (endState (post 2)) (post 2).center=(post 3).center
    decide +kernel

#print axioms step0
#print axioms step1
#print axioms step2
end Fusion196.P53IslandAlphabet
