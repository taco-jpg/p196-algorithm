import P53NeutralSplitRelay
namespace Fusion196.P53RepeatedNeutralIslands
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase check_sound repeat_column)
open Fusion196.MultiwallCutMacro
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def prefixes : List Phase := [⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<464667499999?06;679@;0:0071:1@:;?;:>:=;?>:?@1?>;89?66;61669=4:A>999990@6:>75?:05:14?4;@15:?6820;410150?>6:4@@1;507655:=1<9",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND000000::::::D0:D0::ND:D000:D:NNNNNNNNNNNNNND:NND::D0:D000::D:NNDDDDDD:D:ND0:ND0:D0:D:ND0:ND000:D00000:ND:D:ND:D00000:ND:DD",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>999999:1=2=?9=32010>304=24<42:284<:2<=4;:3B9:==2=2<=96:1@9999992<>19?;;11;039::3=3;1;=@4129202:1;9>0:==42;0><:;17449",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNNNNNNNND:D:NNND0000:D00:D0:D0:D00:ND:ND:ND:NNNND:D:NDD:D:DDDDDDD:ND::NND0:D0::ND:D:D:NND000000:D:NND:NND0:D:NNND000::",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B56:00000014667<0774021870965949505@951657:318A0287666579>04<99999965949;43332179118682438=924B405043092187952296233>899",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5AD0000001466BF077402187096594950@JM5165BD31CK02876665B:H0?FMMMMMM659?:E4333217911868243CGM2?L40504309218795229623>H899",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;710000015:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=AB",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNND00000000:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNN",0⟩]
def tilesData : List Phase := [⟨"6;05?845:5A1205>4::9:>:4604B65:?16;>>;;4?50:?<1@1;8749999?06;679@;0:0071:1@:;?;:>:=;?>:?@1?>;89?66;61669=4:A>999990@6:>75?:05:14?4;@15:?6820;410150?>6:4@@1;507655:=1<9",none,"D:D0:D00:D:D000:D:NNNNND000:D0:ND0:NNNND:D0:NND:D:D00:::::D0:D0::ND:D000:D:NNNNNNNNNNNNNND:NND::D0:D000::D:NNDDDDDD:D:ND0:ND0:D0:D:ND0:ND000:D00000:ND:D:ND:D00000:ND:DD",0⟩,
⟨">21;:A8;0<>340;8:1202:19<09@=;1;3=3::43::;11<54<42A>99999:1=2=?9=32010>304=24<42:284<:2<=4;:3B9:==2=2<=96:1@9999992<>19?;;11;039::3=3;1;=@4129202:1;9>0:==42;0><:;17449",none,":D0:NND:D:ND00:D:D000:D::D::NND:D:D:ND0:NND0:D0:D0:NNNNNNND:D:NNND0000:D00:D0:D0:D00:ND:ND:ND:NNNND:D:NDD:D:DDDDDDD:ND::NND0:D0::ND:D:D:NND000000:D:NND:NND0:D:NNND000::",0⟩,
⟨"85332?B22597812B03405049429=83428681197123334;9495?:0000014667<0774021870965949505@951657:318A0287666579>04<99999965949;43332179118682438=924B405043092187952296233>899",none,"98533=TL2259781=L034050494=:G8342868119712333?EM49@TD000001466BF077402187096594950@JM5165BD31CK02876665B:H0?FMMMMMM659?:E4333217911868243CGM2?L40504309218795229623>H899",1⟩,
⟨"A=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;71000015:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=AB",none,"NND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNND0000000:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNN",0⟩]
def suffixes : List Phase := [⟨"999947",none,"DDDDD00",0⟩,
⟨"99999>",none,"::::::N",0⟩,
⟨"999999",none,"9999999",1⟩,
⟨"BBBBBB",some 18,"NNNNNNN",0⟩]
def atPhase (ls:List Phase) (t:Nat):Phase:=ls.getD t ⟨"",none,"",0⟩
def pre := atPhase prefixes
def seg := atPhase tilesData
def post := atPhase suffixes
abbrev Pad := Nat × Nat × Nat
def pPad (a:Nat×Nat×Nat×Nat) (i:Nat):Nat:=if i=54 then a.1 else if i=112 then a.2.1 else if i=170 then a.2.2.1 else if i=227 then a.2.2.2 else 0
def tPad (a:Pad) (i:Nat):Nat:=if i=53 then a.1 else if i=110 then a.2.1 else if i=166 then a.2.2 else 0
def headWord (t:Nat) (a:Nat×Nat×Nat×Nat):List Nat:=stretch (pre t) 0 (pPad a) [54,112,170,227]
def tile (t:Nat) (a:Pad):List Nat:=stretch (seg t) 0 (tPad a) [53,110,166]
def tailWord (t k:Nat):List Nat:=stretch (post t) 0 (fun _=>k) [0]
def tiles (t:Nat):List Pad→List Nat
  | []=>[]
  | a::xs=>tile t a++tiles t xs
def root (t:Nat) (p:Nat×Nat×Nat×Nat) (xs:List Pad) (k:Nat):Word:=
  ⟨headWord t p++tiles t xs++tailWord t k,(post t).center⟩


theorem pw0 (p:Nat×Nat×Nat×Nat):Walk (initial 0) (state (seg 0) 0) (headWord 0 p) (headWord 1 p):=by
  have h:CutCheck (pre 0) (pre 1) 0 (initial 0) [54,112,170,227]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (pPad p) _ h
  have hExtra:extra (pre 0)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hSame:endState (pre 0)=state (seg 0) 0:=by decide +kernel
  rw [hSame] at hw
  exact hw

theorem tw0 (a:Pad):Walk (state (seg 0) 0) (state (seg 0) 0) (tile 0 a) (tile 1 a):=by
  have h:CutCheck (seg 0) (seg 1) 0 (state (seg 0) 0) [53,110,166]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (tPad a) _ h
  have hExtra:extra (seg 0)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hSame:endState (seg 0)=state (seg 0) 0:=by decide +kernel
  rw [hSame] at hw
  exact hw

theorem sw0 (k:Nat):Walk (state (seg 0) 0) (endState (post 0)) (tailWord 0 k) (tailWord 1 k):=by
  have h:CutCheck (post 0) (post 1) 0 (state (post 0) 0) [0]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (fun _=>k) _ h
  have hExtra:extra (post 0)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hSame:state (post 0) 0=state (seg 0) 0:=by decide +kernel
  rw [hSame] at hw
  exact hw

theorem allTiles0 (xs:List Pad):Walk (state (seg 0) 0) (state (seg 0) 0) (tiles 0 xs) (tiles 1 xs):=by
  induction xs with
  | nil => exact check_sound _ _ [] [] [] (by decide +kernel)
  | cons a xs ih => exact appendWalk (tw0 a) ih

theorem step0 (p:Nat×Nat×Nat×Nat) (xs:List Pad) (k:Nat):
    CompleteStep (root 0 p xs k) (root 1 p xs k):=by
  refine ⟨0,endState (post 0),(root 1 p xs k).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [root,List.append_assoc] using appendWalk (appendWalk (pw0 p) (allTiles0 xs)) (sw0 k)
  · change Terminal (endState (post 0)) (post 0).center
    decide +kernel
  · have h:terminalExtra (endState (post 0)) (post 0).center=none:=by decide +kernel
    change (root 1 p xs k).pairs++(terminalExtra (endState (post 0)) (post 0).center).toList=_
    rw [h]
    simp
  · change terminalCenter (endState (post 0)) (post 0).center=(post 1).center
    decide +kernel

theorem pw1 (p:Nat×Nat×Nat×Nat):Walk (initial 0) (state (seg 1) 0) (headWord 1 p) (headWord 2 p):=by
  have h:CutCheck (pre 1) (pre 2) 0 (initial 0) [54,112,170,227]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (pPad p) _ h
  have hExtra:extra (pre 1)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hSame:endState (pre 1)=state (seg 1) 0:=by decide +kernel
  rw [hSame] at hw
  exact hw

theorem tw1 (a:Pad):Walk (state (seg 1) 0) (state (seg 1) 0) (tile 1 a) (tile 2 a):=by
  have h:CutCheck (seg 1) (seg 2) 0 (state (seg 1) 0) [53,110,166]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (tPad a) _ h
  have hExtra:extra (seg 1)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hSame:endState (seg 1)=state (seg 1) 0:=by decide +kernel
  rw [hSame] at hw
  exact hw

theorem sw1 (k:Nat):Walk (state (seg 1) 0) (endState (post 1)) (tailWord 1 k) (tailWord 2 k):=by
  have h:CutCheck (post 1) (post 2) 0 (state (post 1) 0) [0]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (fun _=>k) _ h
  have hExtra:extra (post 1)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hSame:state (post 1) 0=state (seg 1) 0:=by decide +kernel
  rw [hSame] at hw
  exact hw

theorem allTiles1 (xs:List Pad):Walk (state (seg 1) 0) (state (seg 1) 0) (tiles 1 xs) (tiles 2 xs):=by
  induction xs with
  | nil => exact check_sound _ _ [] [] [] (by decide +kernel)
  | cons a xs ih => exact appendWalk (tw1 a) ih

theorem step1 (p:Nat×Nat×Nat×Nat) (xs:List Pad) (k:Nat):
    CompleteStep (root 1 p xs k) (root 2 p xs k):=by
  refine ⟨0,endState (post 1),(root 2 p xs k).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [root,List.append_assoc] using appendWalk (appendWalk (pw1 p) (allTiles1 xs)) (sw1 k)
  · change Terminal (endState (post 1)) (post 1).center
    decide +kernel
  · have h:terminalExtra (endState (post 1)) (post 1).center=none:=by decide +kernel
    change (root 2 p xs k).pairs++(terminalExtra (endState (post 1)) (post 1).center).toList=_
    rw [h]
    simp
  · change terminalCenter (endState (post 1)) (post 1).center=(post 2).center
    decide +kernel

theorem pw2 (p:Nat×Nat×Nat×Nat):Walk (initial 1) (state (seg 2) 0) (headWord 2 p) (headWord 3 p):=by
  have h:CutCheck (pre 2) (pre 3) 0 (initial 1) [54,112,170,227]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (pPad p) _ h
  have hExtra:extra (pre 2)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hSame:endState (pre 2)=state (seg 2) 0:=by decide +kernel
  rw [hSame] at hw
  exact hw

theorem tw2 (a:Pad):Walk (state (seg 2) 0) (state (seg 2) 0) (tile 2 a) (tile 3 a):=by
  have h:CutCheck (seg 2) (seg 3) 0 (state (seg 2) 0) [53,110,166]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (tPad a) _ h
  have hExtra:extra (seg 2)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hSame:endState (seg 2)=state (seg 2) 0:=by decide +kernel
  rw [hSame] at hw
  exact hw

theorem sw2 (k:Nat):Walk (state (seg 2) 0) (endState (post 2)) (tailWord 2 k) (tailWord 3 k):=by
  have h:CutCheck (post 2) (post 3) 0 (state (post 2) 0) [0]:=by decide +kernel
  obtain ⟨hw,hy⟩:=cut_walk _ _ _ _ (fun _=>k) _ h
  have hExtra:extra (post 2)=[]:=by decide +kernel
  rw [hExtra,List.append_nil] at hy
  rw [hy] at hw
  have hSame:state (post 2) 0=state (seg 2) 0:=by decide +kernel
  rw [hSame] at hw
  exact hw

theorem allTiles2 (xs:List Pad):Walk (state (seg 2) 0) (state (seg 2) 0) (tiles 2 xs) (tiles 3 xs):=by
  induction xs with
  | nil => exact check_sound _ _ [] [] [] (by decide +kernel)
  | cons a xs ih => exact appendWalk (tw2 a) ih

theorem step2 (p:Nat×Nat×Nat×Nat) (xs:List Pad) (k:Nat):
    CompleteStep (root 2 p xs k) (root 3 p xs k):=by
  refine ⟨1,endState (post 2),(root 3 p xs k).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [root,List.append_assoc] using appendWalk (appendWalk (pw2 p) (allTiles2 xs)) (sw2 k)
  · change Terminal (endState (post 2)) (post 2).center
    decide +kernel
  · have h:terminalExtra (endState (post 2)) (post 2).center=none:=by decide +kernel
    change (root 3 p xs k).pairs++(terminalExtra (endState (post 2)) (post 2).center).toList=_
    rw [h]
    simp
  · change terminalCenter (endState (post 2)) (post 2).center=(post 3).center
    decide +kernel

theorem safe_row (t:Nat) (p:Nat×Nat×Nat×Nat) (xs:List Pad) (k:Nat) (ht:t<4):
    ∃ x : Nat, x ∈ (root t p xs k).pairs ∧ 9 < x ∧ x ≠ 11:=by
  have hh:t=0∨t=1∨t=2∨t=3:=by omega
  rcases hh with rfl|rfl|rfl|rfl
  · refine ⟨17,?_,by decide,by decide⟩
    have h:17∈segment (pre 0) 0 54:=by decide +kernel
    simp only [root,headWord,stretch,List.mem_append,h,true_or,or_true]
  · refine ⟨16,?_,by decide,by decide⟩
    have h:16∈segment (pre 1) 0 54:=by decide +kernel
    simp only [root,headWord,stretch,List.mem_append,h,true_or,or_true]
  · refine ⟨10,?_,by decide,by decide⟩
    have h:10∈segment (pre 2) 0 54:=by decide +kernel
    simp only [root,headWord,stretch,List.mem_append,h,true_or,or_true]
  · refine ⟨10,?_,by decide,by decide⟩
    have h:10∈segment (pre 3) 0 54:=by decide +kernel
    simp only [root,headWord,stretch,List.mem_append,h,true_or,or_true]

#print axioms step0
#print axioms step1
#print axioms step2
#print axioms safe_row
end Fusion196.P53RepeatedNeutralIslands
