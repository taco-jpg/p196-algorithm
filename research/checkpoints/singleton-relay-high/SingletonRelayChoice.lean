import MultiwallCutMacro
import MultiwallRechargeEndpoints

/-!
Same-width selectable singleton relay, with an independently repeatable
four-column conversion gate. Boolean true selects spacer 10 (centered high
birth); false selects spacer 15 (centered zero birth). The prior 18 shield
and exterior nine stock are common. Gate 4,4,14,14 -> 9,9,9,9 ->
18,18,18,18 or 0,0,0,0. The primitive four-column conversion also appears
in NeutralSwitchOriginal31; its use at the relay's true-center seam with
an independent rank selector is the construction here.

Direct arithmetic and self-loop checks passed. This Lean 4.19 certificate
source has not been compiled by the publishing agent. It is a finite
two-step family, not an all-time Lychrel seed or renewal.
-/
namespace Fusion196.SingletonRelayChoice
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase check_sound repeat_column)
open Fusion196.MultiwallCutMacro
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def highPhases : List Phase := [
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A45472999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@:999994",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNNDDDDDD0",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>5999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:4>1999999",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNND:NNNND::NNNDD000:D:NDD0:D000:ND:DDD0:ND:NNNND00:D:D0000000",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<9999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA0:83BBBBBB",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNND0:D0::D:D::D:ND:D0::ND::ND:D00:::D0:ND00:D0:ND:D0:NNNNNN",0⟩
]
def lowPhases : List Phase := [
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A45472999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@?999994",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNNDDDDDD0",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>5999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:4>;999999",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNND:NNNND::NNNDD000:D:NDD0:D000:ND:DDD0:ND:NNNND00:D:NNNNNNNN",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<9999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA0:94000000",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNND0:D0::D:D::D:ND:D0::ND::ND:D00:::D0:ND00:D0:ND:DD0000000",0⟩
]
def phase (b:Bool) (t:Nat):Phase:=(if b then highPhases else lowPhases).getD t ⟨"",none,"",0⟩
def st (b:Bool) (t i:Nat):State:=state (phase b t) i
def fixed (b:Bool) (t a z:Nat):List Nat:=segment (phase b t) a z
def col (b:Bool) (t i:Nat):Nat:=qAt (phase b t) i
def gate (b:Bool) (t:Nat):List Nat:=
  if t=0 then [4,4,14,14] else if t=1 then [9,9,9,9] else
    if b then [18,18,18,18] else [0,0,0,0]
def row (b:Bool) (t u v w k:Nat):Word:=
  ⟨fixed b t 0 54++List.replicate u (col b t 54)++
    fixed b t 54 111++List.replicate v (col b t 111)++
    fixed b t 111 169++List.replicate w (col b t 169)++
    copies (gate b t) k++fixed b t 169 174,none⟩

theorem pre0 (b:Bool):Walk (initial 0) (st b 0 54)
    (fixed b 0 0 54) (fixed b 1 0 54):=by
  cases b
  · exact check_sound _ _ _ _ (labels (phase false 0) 0 54) (by decide +kernel)
  · exact check_sound _ _ _ _ (labels (phase true 0) 0 54) (by decide +kernel)

theorem mid0 (b:Bool):Walk (st b 0 54) (st b 0 111)
    (fixed b 0 54 111) (fixed b 1 54 111):=by
  cases b
  · exact check_sound _ _ _ _ (labels (phase false 0) 54 111) (by decide +kernel)
  · exact check_sound _ _ _ _ (labels (phase true 0) 54 111) (by decide +kernel)

theorem wall0 (b:Bool):Walk (st b 0 111) (st b 0 169)
    (fixed b 0 111 169) (fixed b 1 111 169):=by
  cases b
  · exact check_sound _ _ _ _ (labels (phase false 0) 111 169) (by decide +kernel)
  · exact check_sound _ _ _ _ (labels (phase true 0) 111 169) (by decide +kernel)

theorem tail0 (b:Bool):Walk (st b 0 169) (st b 0 174)
    (fixed b 0 169 174) (fixed b 1 169 174):=by
  cases b
  · exact check_sound _ _ _ _ (labels (phase false 0) 169 174) (by decide +kernel)
  · exact check_sound _ _ _ _ (labels (phase true 0) 169 174) (by decide +kernel)

theorem loop0u (b:Bool) (n:Nat):Walk (st b 0 54) (st b 0 54)
    (List.replicate n (col b 0 54)) (List.replicate n (col b 1 54)):=by
  cases b <;> exact repeat_column _ _ _ n (by decide +kernel) (by decide +kernel)

theorem loop0v (b:Bool) (n:Nat):Walk (st b 0 111) (st b 0 111)
    (List.replicate n (col b 0 111)) (List.replicate n (col b 1 111)):=by
  cases b <;> exact repeat_column _ _ _ n (by decide +kernel) (by decide +kernel)

theorem loop0w (b:Bool) (n:Nat):Walk (st b 0 169) (st b 0 169)
    (List.replicate n (col b 0 169)) (List.replicate n (col b 1 169)):=by
  cases b <;> exact repeat_column _ _ _ n (by decide +kernel) (by decide +kernel)

theorem pre1 (b:Bool):Walk (initial 0) (st b 1 54)
    (fixed b 1 0 54) (fixed b 2 0 54):=by
  cases b
  · exact check_sound _ _ _ _ (labels (phase false 1) 0 54) (by decide +kernel)
  · exact check_sound _ _ _ _ (labels (phase true 1) 0 54) (by decide +kernel)

theorem mid1 (b:Bool):Walk (st b 1 54) (st b 1 111)
    (fixed b 1 54 111) (fixed b 2 54 111):=by
  cases b
  · exact check_sound _ _ _ _ (labels (phase false 1) 54 111) (by decide +kernel)
  · exact check_sound _ _ _ _ (labels (phase true 1) 54 111) (by decide +kernel)

theorem wall1 (b:Bool):Walk (st b 1 111) (st b 1 169)
    (fixed b 1 111 169) (fixed b 2 111 169):=by
  cases b
  · exact check_sound _ _ _ _ (labels (phase false 1) 111 169) (by decide +kernel)
  · exact check_sound _ _ _ _ (labels (phase true 1) 111 169) (by decide +kernel)

theorem tail1 (b:Bool):Walk (st b 1 169) (st b 1 174)
    (fixed b 1 169 174) (fixed b 2 169 174):=by
  cases b
  · exact check_sound _ _ _ _ (labels (phase false 1) 169 174) (by decide +kernel)
  · exact check_sound _ _ _ _ (labels (phase true 1) 169 174) (by decide +kernel)

theorem loop1u (b:Bool) (n:Nat):Walk (st b 1 54) (st b 1 54)
    (List.replicate n (col b 1 54)) (List.replicate n (col b 2 54)):=by
  cases b <;> exact repeat_column _ _ _ n (by decide +kernel) (by decide +kernel)

theorem loop1v (b:Bool) (n:Nat):Walk (st b 1 111) (st b 1 111)
    (List.replicate n (col b 1 111)) (List.replicate n (col b 2 111)):=by
  cases b <;> exact repeat_column _ _ _ n (by decide +kernel) (by decide +kernel)

theorem loop1w (b:Bool) (n:Nat):Walk (st b 1 169) (st b 1 169)
    (List.replicate n (col b 1 169)) (List.replicate n (col b 2 169)):=by
  cases b <;> exact repeat_column _ _ _ n (by decide +kernel) (by decide +kernel)

theorem gateWalk0 (b:Bool):Walk (st b 0 169) (st b 0 169) (gate b 0) (gate b 1):=by
  cases b
  · exact check_sound _ _ _ _
      [⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,0,-1,true⟩] (by decide +kernel)
  · exact check_sound _ _ _ _
      [⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,0,-1,true⟩] (by decide +kernel)

theorem gateWalk1 (b:Bool):Walk (st b 1 169) (st b 1 169) (gate b 1) (gate b 2):=by
  cases b
  · exact check_sound _ _ _ _ (List.replicate 4 (st false 1 169)) (by decide +kernel)
  · exact check_sound _ _ _ _ (List.replicate 4 (st true 1 169)) (by decide +kernel)

theorem step0 (b:Bool) (u v w k:Nat):CompleteStep (row b 0 u v w k) (row b 1 u v w k):=by
  refine ⟨0,st b 0 174,(row b 1 u v w k).pairs,by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk
      (pre0 b) (loop0u b u)) (mid0 b)) (loop0v b v)) (wall0 b)) (loop0w b w))
      (repeatWalk (gateWalk0 b) k)) (tail0 b)
  · cases b <;> decide +kernel
  · change (row b 1 u v w k).pairs++(terminalExtra (st b 0 174) none).toList=_
    have h:terminalExtra (st b 0 174) none=none:=by cases b <;> decide +kernel
    rw [h]
    simp
  · cases b <;> decide +kernel

theorem step1 (b:Bool) (u v w k:Nat):CompleteStep (row b 1 u v w k) (row b 2 u v w k):=by
  refine ⟨0,st b 1 174,(row b 2 u v w k).pairs,by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk
      (pre1 b) (loop1u b u)) (mid1 b)) (loop1v b v)) (wall1 b)) (loop1w b w))
      (repeatWalk (gateWalk1 b) k)) (tail1 b)
  · cases b <;> decide +kernel
  · change (row b 2 u v w k).pairs++(terminalExtra (st b 1 174) none).toList=_
    have h:terminalExtra (st b 1 174) none=none:=by cases b <;> decide +kernel
    rw [h]
    simp
  · cases b <;> decide +kernel

theorem safe_row (b:Bool) (t u v w k:Nat) (ht:t<3):
    ∃q,q∈(row b t u v w k).pairs∧9<q∧q≠11:=by
  have ht0:t=0∨t=1∨t=2:=by omega
  rcases ht0 with rfl|rfl|rfl
  · have h:12∈fixed b 0 0 54:=by cases b <;> decide +kernel
    exact ⟨12,by simp only [row,List.mem_append];exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))),by decide,by decide⟩
  · have h:14∈fixed b 1 0 54:=by cases b <;> decide +kernel
    exact ⟨14,by simp only [row,List.mem_append];exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))),by decide,by decide⟩
  · have h:12∈fixed b 2 0 54:=by cases b <;> decide +kernel
    exact ⟨12,by simp only [row,List.mem_append];exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))),by decide,by decide⟩

#print axioms gateWalk0
#print axioms gateWalk1
#print axioms step0
#print axioms step1
#print axioms safe_row
end Fusion196.SingletonRelayChoice
