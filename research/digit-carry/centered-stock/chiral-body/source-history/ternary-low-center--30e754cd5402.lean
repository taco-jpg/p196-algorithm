import Recovery962P53Chiral3Center
namespace Fusion196.TernaryLowCenter
open Agent107.FoldedTransducer Fusion196.MixedAncestorWalk Fusion196.P53Chiral3Center
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

def table : List Phase := [
⟨0,[5,5,2],[10,10,4],⟨0,0,0,-1,true⟩,[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],[5,5,2,5,5,2,5],[10,10,4,10,10,4,10],[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,none,[10,10,4,10,10,4,10],none⟩,
⟨1,[10,10,4],[5,2,5],⟨1,0,1,5,true⟩,[⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩],[10,10,4,10,10,4,10],[5,2,5,5,2,5,5],[⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩],⟨1,1,1,1,true⟩,none,[5,2,5,5,2,5,5],(some 2)⟩,
⟨0,[5,2,5],[10,4,10],⟨0,0,0,-1,true⟩,[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],[5,2,5,5,2,5,5],[10,4,10,10,4,10,10],[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,(some 2),[10,4,10,10,4,10,10],(some 4)⟩,
⟨1,[10,4,10],[2,5,5],⟨1,1,1,1,true⟩,[⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩],[10,4,10,10,4,10,10],[2,5,5,2,5,5,2],[⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩],⟨1,1,0,0,true⟩,(some 4),[2,5,5,2,5,5,2,5],none⟩,
⟨0,[2,5,5],[4,10,10],⟨0,0,0,-1,true⟩,[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],[2,5,5,2,5,5,2,5],[4,10,10,4,10,10,4,10],[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,none,[4,10,10,4,10,10,4,10],none⟩,
⟨1,[4,10,10],[5,5,2],⟨1,1,0,0,true⟩,[⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩],[4,10,10,4,10,10,4,10],[5,5,2,5,5,2,5,5],[⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩],⟨1,1,1,1,true⟩,none,[5,5,2,5,5,2,5,5],(some 2)⟩,
⟨0,[5,5,2],[10,10,4],⟨0,0,0,-1,true⟩,[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],[5,5,2,5,5,2,5,5],[10,10,4,10,10,4,10,10],[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,(some 2),[10,10,4,10,10,4,10,10],(some 4)⟩,
⟨1,[10,10,4],[5,2,5],⟨1,0,1,5,true⟩,[⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩],[10,10,4,10,10,4,10,10],[5,2,5,5,2,5,5,2],[⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩],⟨1,1,0,0,true⟩,(some 4),[5,2,5,5,2,5,5,2,5],none⟩,
⟨0,[5,2,5],[10,4,10],⟨0,0,0,-1,true⟩,[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],[5,2,5,5,2,5,5,2,5],[10,4,10,10,4,10,10,4,10],[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,none,[10,4,10,10,4,10,10,4,10],none⟩,
⟨1,[10,4,10],[2,5,5],⟨1,1,1,1,true⟩,[⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩],[10,4,10,10,4,10,10,4,10],[2,5,5,2,5,5,2,5,5],[⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩],⟨1,1,1,1,true⟩,none,[2,5,5,2,5,5,2,5,5],(some 2)⟩,
⟨0,[2,5,5],[4,10,10],⟨0,0,0,-1,true⟩,[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],[2,5,5,2,5,5,2,5,5],[4,10,10,4,10,10,4,10,10],[⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,(some 2),[4,10,10,4,10,10,4,10,10],(some 4)⟩,
⟨1,[4,10,10],[5,5,2],⟨1,1,0,0,true⟩,[⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩],[4,10,10,4,10,10,4,10,10],[5,5,2,5,5,2,5,5,2],[⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩,⟨1,0,1,5,true⟩,⟨1,1,1,1,true⟩,⟨1,1,0,0,true⟩],⟨1,1,0,0,true⟩,(some 4),[5,5,2,5,5,2,5,5,2,5],none⟩
]
def phase (t:Fin 12):Phase:=table[t.val]!

def GoodLow (P:Phase):Prop:=
 P.g≤1 ∧ check P.p P.p P.body P.bodyNext P.bp=true ∧
 check P.p P.z P.tail P.tailEmit P.tp=true ∧ Terminal P.z P.c ∧
 P.tailEmit++(terminalExtra P.z P.c).toList=P.tailNext ∧ terminalCenter P.z P.c=P.cNext
instance (P:Phase):Decidable (GoodLow P):=by unfold GoodLow;infer_instance

theorem all_good : ∀t:Fin 12,GoodLow (phase t):=by decide

theorem body_link : ∀t:Fin 12,(phase t).bodyNext=(phase ⟨(t.val+1)%12,by omega⟩).body:=by decide

theorem center_link : ∀t:Fin 12,(phase t).cNext=(phase ⟨(t.val+1)%12,by omega⟩).c:=by decide

theorem tail_link : ∀t:Fin 12,(phase t).tailNext=
    (if t.val=11 then (phase 0).body else [])++(phase ⟨(t.val+1)%12,by omega⟩).tail:=by decide

theorem flat_growth : ∀t:Fin 12,(phase t).g=t.val%2:=by decide

/-- Genuine physical center and arbitrary body repetition, without the
unnecessary assumption that the body itself has a high cell on F rows.
The true exterior is still required and is the sole unsupplied piece. -/
theorem phase_step (t:Fin 12)(L R:List Nat)(n:Nat)
 (hExt:Walk (initial (phase t).g) L R (phase t).p):
 ∃q:Nat→Nat,Admissible (width (word L (phase t) n)) q∧
 foldPrefix (width (word L (phase t) n)) q=word L (phase t) n∧
 foldPrefix (nextWidth q (width (word L (phase t) n))) (nextColumns q (width (word L (phase t) n)))=outWord R (phase t) n:=by
 let P:=phase t
 obtain ⟨hg,hb,hc,hT,hOut,hC⟩:=all_good t
 have hB:=check_sound _ _ _ _ _ hb
 have hCw:=check_sound _ _ _ _ _ hc
 have hW:Walk (initial P.g) (L++rep P.body n++P.tail) (R++rep P.bodyNext n++P.tailEmit) P.z:=by
   exact (hExt.append (hB.repeat n)).append hCw
 obtain ⟨q,hAd,hFold,hNext⟩:=walk_physical (word L P n) _ P.g P.z hg hW hT
 refine ⟨q,hAd,hFold,?_⟩
 rw [hNext]
 simp only [outWord,word,P,List.append_assoc,hOut,hC]

#print axioms all_good
#print axioms body_link
#print axioms center_link
#print axioms tail_link
#print axioms flat_growth
#print axioms phase_step
end Fusion196.TernaryLowCenter
