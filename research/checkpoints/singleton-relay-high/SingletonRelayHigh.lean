import MultiwallCutMacro
import MultiwallRechargeEndpoints

/-!
Exact high-birth companion of SingletonRelay (source blob
094db366945652bf40a87d6d6115d0d86435de61).
Insert one q=10 column between revW1 and the terminal nine stock.
This preserves the exterior and old high stock for both flat steps;
the new true terminal nine stock becomes 18 rather than 0.

Independent arithmetic check: each complete row has the actual low
carry from 0, backward high carry from the true even center, no
overflow, and all three insertion cuts have literal self-loops.
This source is a candidate Lean 4.19 kernel certificate, not yet
compiled in the publishing agent's environment. Requires the
multiwall-variable-recharge checkpoint dependencies on LEAN_PATH.
No all-time closure is asserted.
-/
namespace Fusion196.SingletonRelayHigh
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase repSum)
open Fusion196.MultiwallCutMacro
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases : List Phase := [
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A45472999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;@:999994",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNNNNDDDDDD0",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>5999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:4>1999999",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNND:NNNND::NNNDD000:D:NDD0:D000:ND:DDD0:ND:NNNND00:D:D0000000",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<9999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA0:83BBBBBB",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNND0:D0::D:D::D:ND:D0::ND::ND:D00:::D0:ND00:D0:ND:D0:NNNNNN",0⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def cuts:List Nat:=[54,111,169]
def param (u v w i:Nat):Nat:=if i=54 then u else if i=111 then v else if i=169 then w else 0
def row (t u v w:Nat):Word:=word (phase t) (param u v w) cuts
theorem valid0 : Valid (phase 0) (phase 1) cuts:=by decide +kernel
theorem valid1 : Valid (phase 1) (phase 2) cuts:=by decide +kernel
theorem step0 (u v w:Nat):CompleteStep (row 0 u v w) (row 1 u v w):=
  step_of_valid _ _ _ _ valid0
theorem step1 (u v w:Nat):CompleteStep (row 1 u v w) (row 2 u v w):=
  step_of_valid _ _ _ _ valid1

def P1:List Nat:=[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2,9]
def W1:List Nat:=[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17]
def W1r:List Nat:=[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,16]
def A1:List Nat:=[2,11,1,6,8,1,7,15,9,3,9,4,7,9,10,16,9,11,4,10,8,8,9,11,11,4,14,10,13,15,3,5,17,8,9,9,12,17,5,1,12,8,6,6,4,6,15,9,10,8,14,5]
def B1:List Nat:=[13,4,10,8,9,3,12,14,12,12,10,6,17,13,1,6,9,9,10,1,13,15,3,5,8,4,14,7,7,9,10,10,8,14,7,9,2,8,9,11,14,9,15,9,3,11,17,10,12,17,7,16]
def C1h:List Nat:=[16,7,17,12,10,17,11,3,9,15,9,14,11,9,8,2,9,7,14,8,10,10,9,7,7,14,4,8,5,3,15,13,1,10,9,9,6,1,13,17,6,10,12,12,14,12,3,9,8,10,4,14,1]
def A2:List Nat:=[5,2,3,12,16,2,15,10,9,7,18,8,15,9,1,14,0,3,10,0,17,17,9,3,3,10,9,2,8,11,7,11,14,18,9,9,5,15,11,3,4,17,12,12,8,13,11,0,1,18,8,12]
def B2:List Nat:=[6,10,0,17,18,7,5,10,6,6,1,14,15,7,3,13,9,9,0,4,7,11,7,10,16,9,8,15,15,9,1,1,18,8,15,18,4,17,9,3,10,0,11,9,8,3,16,2,6,15,16,13]
def C2h:List Nat:=[13,16,15,6,2,16,3,8,9,11,0,10,3,9,17,4,18,15,8,18,1,1,9,15,15,8,9,16,10,7,11,7,4,0,9,9,13,3,7,15,14,1,6,6,10,5,7,18,17,0,10,8,3]

theorem repJoin (a b x:Nat) (s:List Nat):
    List.replicate a x++(List.replicate b x++s)=List.replicate (a+b) x++s:=by
  rw [←List.append_assoc,←repSum]

theorem entry (u v w:Nat):
    row 0 u v w=⟨P1++List.replicate (u+5) 9++W1++List.replicate (v+5) 18++
       (W1r++[10])++List.replicate (w+5) 9++[4],none⟩:=by
  change (⟨(P1++List.replicate 1 9)++List.replicate u 9++
    ((List.replicate 4 9++W1++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++(W1r++[10])++List.replicate 1 9)++List.replicate w 9++
    (List.replicate 4 9++[4]))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 1+u+4=u+5 by omega,show 1+v+4=v+5 by omega,show 1+w+4=w+5 by omega]

theorem centered_nine (u v w:Nat):
    row 1 u v w=⟨A1++List.replicate (u+6) 9++B1++List.replicate (v+5) 18++
       C1h++List.replicate (w+6) 9,none⟩:=by
  change (⟨(A1++List.replicate 2 9)++List.replicate u 9++
    ((List.replicate 4 9++B1++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C1h++List.replicate 1 9)++List.replicate w 9++
    List.replicate 5 9)),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 2+u+4=u+6 by omega,show 1+v+4=v+5 by omega,show 1+w+5=w+6 by omega]

theorem centered_high (u v w:Nat):
    row 2 u v w=⟨A2++List.replicate (u+6) 9++B2++List.replicate (v+5) 18++
       C2h++List.replicate (w+6) 18,none⟩:=by
  change (⟨(A2++List.replicate 2 9)++List.replicate u 9++
    ((List.replicate 4 9++B2++List.replicate 1 18)++List.replicate v 18++
    ((List.replicate 4 18++C2h++List.replicate 1 18)++List.replicate w 18++
    List.replicate 5 18)),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 2+u+4=u+6 by omega,show 1+v+4=v+5 by omega,show 1+w+5=w+6 by omega]

theorem safe_row (t u v w:Nat) (ht:t<3):
    ∃q,q∈(row t u v w).pairs∧9<q∧q≠11:=by
  have ht0:t=0∨t=1∨t=2:=by omega
  rcases ht0 with rfl|rfl|rfl
  · have h:∃q,q∈P1∧9<q∧q≠11:=⟨12,by decide,by decide,by decide⟩
    obtain ⟨q,hq,h9,h11⟩:=h
    rw [entry]
    exact ⟨q,by simp only [List.mem_append];exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))),h9,h11⟩
  · have h:∃q,q∈A1∧9<q∧q≠11:=⟨14,by decide,by decide,by decide⟩
    obtain ⟨q,hq,h9,h11⟩:=h
    rw [centered_nine]
    exact ⟨q,by simp only [List.mem_append];exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq)))),h9,h11⟩
  · have h:∃q,q∈A2∧9<q∧q≠11:=⟨12,by decide,by decide,by decide⟩
    obtain ⟨q,hq,h9,h11⟩:=h
    rw [centered_high]
    exact ⟨q,by simp only [List.mem_append];exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq)))),h9,h11⟩

#print axioms step0
#print axioms step1
#print axioms entry
#print axioms centered_nine
#print axioms centered_high
#print axioms safe_row
end Fusion196.SingletonRelayHigh
