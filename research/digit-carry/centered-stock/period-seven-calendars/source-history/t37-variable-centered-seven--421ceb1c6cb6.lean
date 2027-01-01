import TernaryLowCenter
namespace Fusion196.T37VariableCenteredSeven
open Agent107.FoldedTransducer Fusion196.MixedAncestorWalk Fusion196.P53Chiral3Center
open Fusion196.TernaryLowCenter DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
structure CenteredRow where
 g : Nat
 q : List Nat
 l : List Nat
 h : List Nat
 gain : Nat
 e : Nat
 head : List Nat
instance : Inhabited CenteredRow := ⟨⟨0,[],[],[],0,0,[]⟩⟩
def rows : List CenteredRow := [
  ⟨1,[12,12,8,8,8,12,12],[1,1,1,0,0,0,1],[1,1,0,0,0,1,1],0,0,[16,16,2]⟩,
  ⟨0,[6,6,11,16,16,11,6],[0,0,0,1,1,1,1],[0,0,1,1,1,1,0],0,1,[7,14,9]⟩,
  ⟨1,[12,13,3,14,14,3,13],[1,1,1,0,1,1,0],[1,1,0,1,1,0,1],0,1,[15,8,9]⟩,
  ⟨0,[7,7,8,10,8,7,7],[0,0,0,0,1,0,0],[0,0,0,1,0,0,0],1,0,[6,14,17]⟩,
  ⟨1,[14,14,17,0,17,14,14],[1,1,1,1,0,1,1],[1,1,1,0,1,1,1],1,0,[13,9,16]⟩,
  ⟨0,[10,10,13,8,8,13,10],[1,1,1,1,0,0,1],[1,1,1,0,0,1,1],1,1,[4,4,7]⟩,
  ⟨0,[2,2,7,17,17,7,2],[0,0,0,0,1,1,0],[0,0,0,1,1,0,0],1,1,[8,8,14]⟩,
  ⟨1,[4,4,15,15,15,15,4],[0,0,0,1,1,1,1],[0,0,1,1,1,1,0],1,1,[16,17,9]⟩,
  ⟨0,[8,10,12,12,12,10,8],[0,0,1,1,1,1,1],[0,1,1,1,1,1,0],2,0,[7,15,8]⟩,
  ⟨1,[17,1,6,6,6,1,17],[1,1,0,0,0,0,0],[1,0,0,0,0,0,1],2,0,[15,10,17]⟩,
  ⟨0,[16,9,7,12,12,7,9],[0,1,1,0,1,1,0],[1,0,0,1,1,0,1],2,1,[6,7,9]⟩,
  ⟨1,[12,9,16,5,5,16,9],[1,1,1,1,0,0,1],[1,1,1,0,0,1,1],2,1,[12,15,9]⟩,
  ⟨0,[3,7,12,10,12,7,3],[0,0,0,1,1,1,0],[0,0,1,1,1,0,0],3,0,[3,9,5]⟩,
  ⟨0,[6,15,5,2,5,15,6],[0,0,1,0,0,0,1],[0,1,0,0,0,1,0],3,0,[6,18,10]⟩,
  ⟨1,[13,10,11,4,11,10,13],[1,1,1,1,0,1,1],[1,1,1,0,1,1,1],3,0,[13,17,1]⟩,
  ⟨0,[8,5,3,6,6,3,5],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],3,1,[4,12,9]⟩,
  ⟨0,[16,10,6,12,12,6,10],[1,1,1,0,1,1,0],[1,1,0,1,1,0,1],3,1,[9,4,9]⟩,
  ⟨1,[14,1,14,5,5,14,1],[0,1,0,1,0,0,1],[1,0,1,0,0,1,0],3,1,[18,8,18]⟩,
  ⟨1,[6,6,10,10,10,6,6],[0,0,0,1,1,1,0],[0,0,1,1,1,0,0],4,0,[9,17,17]⟩,
  ⟨1,[12,12,7,2,2,7,12],[1,1,1,0,0,0,0],[1,1,0,0,0,0,1],4,1,[10,7,16]⟩,
  ⟨0,[6,10,9,4,9,10,6],[0,0,1,1,0,0,1],[0,1,0,0,1,1,0],5,0,[1,8,14]⟩,
  ⟨0,[13,0,9,10,9,0,13],[1,1,0,0,1,1,0],[1,0,1,1,0,0,1],5,0,[2,17,9]⟩,
  ⟨0,[7,2,9,0,9,2,7],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],5,0,[5,15,0]⟩,
  ⟨1,[14,4,18,0,18,4,14],[1,1,0,1,0,1,0],[1,0,1,0,1,0,1],5,0,[11,10,1]⟩,
  ⟨0,[10,9,13,9,9,13,9],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],5,1,[2,3,2]⟩,
  ⟨0,[2,0,8,0,0,8,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],5,1,[4,6,4]⟩,
  ⟨0,[4,0,16,0,0,16,0],[0,0,0,1,0,0,1],[0,0,1,0,0,1,0],5,1,[8,12,8]⟩,
  ⟨1,[8,1,12,1,1,12,1],[0,0,0,1,0,0,1],[0,0,1,0,0,1,0],5,1,[17,4,17]⟩,
  ⟨0,[9,4,4,2,4,4,9],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],6,0,[8,12,12]⟩,
  ⟨1,[18,8,8,4,8,8,18],[1,1,0,0,0,0,0],[1,0,0,0,0,0,1],6,0,[17,5,6]⟩,
  ⟨0,[18,17,16,12,12,16,17],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],6,1,[8,13,11]⟩,
  ⟨1,[18,16,14,6,6,14,16],[1,1,1,1,0,0,1],[1,1,1,0,0,1,1],6,1,[17,7,3]⟩,
  ⟨0,[16,12,11,12,11,12,16],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],7,0,[8,15,10]⟩,
  ⟨1,[14,6,4,6,4,6,14],[1,1,0,0,0,0,0],[1,0,0,0,0,0,1],7,0,[17,11,2]⟩,
  ⟨0,[10,11,10,10,10,10,11],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],7,1,[8,10,4]⟩,
  ⟨1,[2,4,2,2,2,2,4],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],7,1,[17,0,10]⟩,
  ⟨0,[6,6,4,4,4,6,6],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],8,0,[8,8,1]⟩,
  ⟨0,[12,12,8,8,8,12,12],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],8,0,[16,16,2]⟩
]
def row (t : Nat) : CenteredRow := rows[t]!
def base (j : Fin 7) : Nat := 7+(7-j.val)%7
def advance (j : Fin 7) : Fin 7 := ⟨(j.val+6)%7, by omega⟩
def next (t : Fin 37) : Fin 37 := ⟨(t.val+1)%37, by omega⟩
def shift (r : CenteredRow) (j : Fin 7) (i : Nat) : Nat :=
 (i+7-(base j+r.gain)%7)%7
def raw (r : CenteredRow) (j : Fin 7) (i : Nat) : Nat := r.q[shift r j i]!
def cut (r : CenteredRow) (j : Fin 7) (i : Nat) : State :=
 let x:=shift r j i
 ⟨r.g,r.l[x]!,r.h[x]!,if r.g=0 then -1 else ↑((r.q[(x+6)%7]!+r.h[x]!)%10),true⟩
def center (r : CenteredRow) : Option Nat := if r.e=0 then none else some r.q[0]!
def phase (j : Fin 7) (t : Fin 37) : Phase :=
 let r:=row t.val
 let s:=row (t.val+1)
 let m:=base j+r.gain
 let n:=base j+s.gain
 ⟨r.g,(List.range 7).map (raw r j),(List.range 7).map (raw s j),cut r j 0,
  (List.range 7).map (fun i=>cut r j (i+1)),(List.range m).map (raw r j),(List.range m).map (raw s j),
  (List.range m).map (fun i=>cut r j (i+1)),cut r j m,center r,(List.range n).map (raw s j),center s⟩
def phaseJ (j : Fin 7) (t : Fin 37) : Fin 7 := if t.val=36 then advance j else j
def wrapCount (j : Fin 7) : Nat := if j.val=1 then 2 else 1

theorem all_good : ∀ j : Fin 7, ∀ t : Fin 37, GoodLow (phase j t) := by decide

theorem body_link : ∀ j : Fin 7, ∀ t : Fin 37,
 (phase j t).bodyNext=(phase (phaseJ j t) (next t)).body := by decide

theorem center_link : ∀ j : Fin 7, ∀ t : Fin 37,
 (phase j t).cNext=(phase (phaseJ j t) (next t)).c := by decide

theorem tail_link : ∀ j : Fin 7, ∀ t : Fin 37,
 (phase j t).tailNext=
 (if t.val=36 then rep (phase (advance j) 0).body (wrapCount j) else [])++
 (phase (phaseJ j t) (next t)).tail := by decide

/-- True centered all-width physical step conditional on an exterior matching the exact port. -/
theorem phase_step (j : Fin 7) (t : Fin 37) (L R : List Nat) (n : Nat)
 (hExt : Walk (initial (phase j t).g) L R (phase j t).p) :
 ∃q:Nat→Nat,Admissible (width (word L (phase j t) n)) q∧
 foldPrefix (width (word L (phase j t) n)) q=word L (phase j t) n∧
 foldPrefix (nextWidth q (width (word L (phase j t) n))) (nextColumns q (width (word L (phase j t) n)))=outWord R (phase j t) n := by
 let P:=phase j t
 obtain ⟨hg,hb,hc,hT,hOut,hC⟩:=all_good j t
 have hB:=check_sound _ _ _ _ _ hb
 have hCw:=check_sound _ _ _ _ _ hc
 have hW:Walk (initial P.g) (L++rep P.body n++P.tail) (R++rep P.bodyNext n++P.tailEmit) P.z := by
  exact (hExt.append (hB.repeat n)).append hCw
 obtain ⟨q,hAd,hFold,hNext⟩:=walk_physical (word L P n) _ P.g P.z hg hW hT
 refine ⟨q,hAd,hFold,?_⟩
 rw [hNext]
 simp only [outWord,word,P,List.append_assoc,hOut,hC]
def headPorts : List (List State) := [
  [⟨1,1,1,7,true⟩,⟨1,1,0,6,true⟩,⟨1,0,0,2,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩],
  [⟨1,1,0,5,true⟩,⟨1,0,0,8,true⟩,⟨1,0,0,9,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩],
  [⟨1,1,1,4,true⟩,⟨1,1,1,0,true⟩,⟨1,1,0,6,true⟩],
  [⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],
  [⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩],
  [⟨1,1,1,7,true⟩,⟨1,1,1,8,true⟩,⟨1,1,1,0,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩],
  [⟨1,1,1,6,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,7,true⟩],
  [⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩],
  [⟨1,1,1,3,true⟩,⟨1,1,0,5,true⟩,⟨1,1,0,9,true⟩],
  [⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,0,-1,true⟩],
  [⟨1,1,1,4,true⟩,⟨1,1,0,7,true⟩,⟨1,0,0,1,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩],
  [⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],
  [⟨1,1,0,8,true⟩,⟨1,0,1,9,true⟩,⟨1,1,0,8,true⟩],
  [⟨1,0,1,0,true⟩,⟨1,1,1,8,true⟩,⟨1,1,0,7,true⟩],
  [⟨1,1,0,0,true⟩,⟨1,0,1,8,true⟩,⟨1,1,0,6,true⟩],
  [⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩],
  [⟨1,1,1,2,true⟩,⟨1,1,0,0,true⟩,⟨1,0,0,1,true⟩],
  [⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],
  [⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩],
  [⟨1,1,0,7,true⟩,⟨1,0,1,5,true⟩,⟨1,1,0,7,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩],
  [⟨1,1,0,7,true⟩,⟨1,0,0,5,true⟩,⟨1,0,0,6,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,0,-1,true⟩],
  [⟨1,1,0,7,true⟩,⟨1,0,0,7,true⟩,⟨1,0,0,3,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩],
  [⟨1,1,1,8,true⟩,⟨1,1,0,1,true⟩,⟨1,0,0,2,true⟩],
  [⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩],
  [⟨1,1,0,7,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,0,true⟩],
  [⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩]
]
local instance : Inhabited State := ⟨initial 0⟩
def headCheck (t:Fin 37) : Prop :=
 check (initial (row t.val).g) (headPorts[t.val]!).getLast! (row t.val).head (row (t.val+1)).head headPorts[t.val]! = true
instance (t:Fin 37) : Decidable (headCheck t) := by unfold headCheck;infer_instance

theorem head_checked : ∀ t:Fin 37,headCheck t := by decide

theorem head_walk (t:Fin 37) : Walk (initial (row t.val).g) (row t.val).head (row (t.val+1)).head (headPorts[t.val]!).getLast! := by
 exact check_sound _ _ _ _ _ (head_checked t)

theorem head_wrap : (row 37).head=(row 0).head := by decide
#print axioms all_good
#print axioms body_link
#print axioms center_link
#print axioms tail_link
#print axioms phase_step
#print axioms head_checked
#print axioms head_walk
#print axioms head_wrap
end Fusion196.T37VariableCenteredSeven
