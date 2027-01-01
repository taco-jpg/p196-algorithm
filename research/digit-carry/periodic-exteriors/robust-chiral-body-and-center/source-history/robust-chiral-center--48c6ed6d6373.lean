import Recovery962P53Chiral3Center
import RobustChiralRing
namespace Fusion196.RobustChiralCenter
open Agent107.FoldedTransducer Fusion196.MixedAncestorWalk Fusion196.P53Chiral3Center
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

def table : List Phase := [
 ⟨0,[9,10,8],[9,0,18],⟨0,0,1,-1,true⟩,[⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩],[9,10,8,9,10,6],[9,0,18,9,0,13],[⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,none,[9,0,18,9,0,13],none⟩,
 ⟨1,[9,0,18],[8,10,9],⟨1,1,0,8,true⟩,[⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩],[9,0,18,9,0,13],[8,10,9,8,10,4],[⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,1,4,true⟩],⟨1,1,1,4,true⟩,none,[8,10,9,8,10,4],(some 8)⟩,
 ⟨0,[8,10,9],[18,0,9],⟨0,1,0,-1,true⟩,[⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩],[8,10,9,8,10,4],[18,0,9,18,0,9],[⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,(some 8),[18,0,9,18,0,9],(some 16)⟩,
 ⟨1,[18,0,9],[8,9,10],⟨1,0,1,0,true⟩,[⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩],[18,0,9,18,0,9],[8,9,10,8,9,10],[⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩],⟨1,0,1,0,true⟩,(some 16),[8,9,10,8,9,10,6],none⟩,
 ⟨0,[8,9,10],[18,9,0],⟨0,1,0,-1,true⟩,[⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩],[8,9,10,8,9,10,6],[18,9,0,18,9,0,13],[⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,none,[18,9,0,18,9,0,13],none⟩,
 ⟨1,[18,9,0],[9,8,10],⟨1,0,1,1,true⟩,[⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩],[18,9,0,18,9,0,13],[9,8,10,9,8,10,4],[⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,1,4,true⟩],⟨1,1,1,4,true⟩,none,[9,8,10,9,8,10,4],(some 8)⟩,
 ⟨0,[9,8,10],[9,18,0],⟨0,1,0,-1,true⟩,[⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩],[9,8,10,9,8,10,4],[9,18,0,9,18,0,9],[⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,(some 8),[9,18,0,9,18,0,9],(some 16)⟩,
 ⟨1,[9,18,0],[10,8,9],⟨1,0,1,1,true⟩,[⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩],[9,18,0,9,18,0,9],[10,8,9,10,8,9,10],[⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩],⟨1,0,1,0,true⟩,(some 16),[10,8,9,10,8,9,10,6],none⟩,
 ⟨0,[10,8,9],[0,18,9],⟨0,0,1,-1,true⟩,[⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩],[10,8,9,10,8,9,10,6],[0,18,9,0,18,9,0,13],[⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,none,[0,18,9,0,18,9,0,13],none⟩,
 ⟨1,[0,18,9],[10,9,8],⟨1,1,0,9,true⟩,[⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩],[0,18,9,0,18,9,0,13],[10,9,8,10,9,8,10,4],[⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,1,4,true⟩],⟨1,1,1,4,true⟩,none,[10,9,8,10,9,8,10,4],(some 8)⟩,
 ⟨0,[10,9,8],[0,9,18],⟨0,0,1,-1,true⟩,[⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩],[10,9,8,10,9,8,10,4],[0,9,18,0,9,18,0,9],[⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩],⟨0,0,0,-1,true⟩,(some 8),[0,9,18,0,9,18,0,9],(some 16)⟩,
 ⟨1,[0,9,18],[9,10,8],⟨1,1,0,8,true⟩,[⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩],[0,9,18,0,9,18,0,9],[9,10,8,9,10,8,9,10],[⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩],⟨1,0,1,0,true⟩,(some 16),[9,10,8,9,10,8,9,10,6],none⟩,
 ⟨0,[10,8,9],[0,18,9],⟨0,0,1,-1,true⟩,[⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩],[10,8,9,10,8,14],[0,18,9,0,18,9],[⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩],⟨0,1,1,-1,true⟩,(some 10),[0,18,9,0,18,9],(some 2)⟩,
 ⟨1,[0,18,9],[10,9,8],⟨1,1,0,9,true⟩,[⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩],[0,18,9,0,18,9],[10,9,8,10,9,8],[⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩],⟨1,1,0,9,true⟩,(some 2),[10,9,8,10,9,8,12],none⟩,
 ⟨0,[10,9,8],[0,9,18],⟨0,0,1,-1,true⟩,[⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩],[10,9,8,10,9,8,12],[0,9,18,0,9,18,5],[⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩],⟨0,1,1,-1,true⟩,none,[0,9,18,0,9,18,5],none⟩,
 ⟨1,[0,9,18],[9,10,8],⟨1,1,0,8,true⟩,[⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩],[0,9,18,0,9,18,5],[9,10,8,9,10,8,14],[⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,0,5,true⟩],⟨1,0,0,5,true⟩,none,[9,10,8,9,10,8,14],(some 10)⟩,
 ⟨0,[9,10,8],[9,0,18],⟨0,0,1,-1,true⟩,[⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩],[9,10,8,9,10,8,14],[9,0,18,9,0,18,9],[⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩],⟨0,1,1,-1,true⟩,(some 10),[9,0,18,9,0,18,9],(some 2)⟩,
 ⟨1,[9,0,18],[8,10,9],⟨1,1,0,8,true⟩,[⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩],[9,0,18,9,0,18,9],[8,10,9,8,10,9,8],[⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩],⟨1,1,0,9,true⟩,(some 2),[8,10,9,8,10,9,8,12],none⟩,
 ⟨0,[8,10,9],[18,0,9],⟨0,1,0,-1,true⟩,[⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩],[8,10,9,8,10,9,8,12],[18,0,9,18,0,9,18,5],[⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩],⟨0,1,1,-1,true⟩,none,[18,0,9,18,0,9,18,5],none⟩,
 ⟨1,[18,0,9],[8,9,10],⟨1,0,1,0,true⟩,[⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩],[18,0,9,18,0,9,18,5],[8,9,10,8,9,10,8,14],[⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,0,5,true⟩],⟨1,0,0,5,true⟩,none,[8,9,10,8,9,10,8,14],(some 10)⟩,
 ⟨0,[8,9,10],[18,9,0],⟨0,1,0,-1,true⟩,[⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩],[8,9,10,8,9,10,8,14],[18,9,0,18,9,0,18,9],[⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩],⟨0,1,1,-1,true⟩,(some 10),[18,9,0,18,9,0,18,9],(some 2)⟩,
 ⟨1,[18,9,0],[9,8,10],⟨1,0,1,1,true⟩,[⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩],[18,9,0,18,9,0,18,9],[9,8,10,9,8,10,9,8],[⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩],⟨1,1,0,9,true⟩,(some 2),[9,8,10,9,8,10,9,8,12],none⟩,
 ⟨0,[9,8,10],[9,18,0],⟨0,1,0,-1,true⟩,[⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩],[9,8,10,9,8,10,9,8,12],[9,18,0,9,18,0,9,18,5],[⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩],⟨0,1,1,-1,true⟩,none,[9,18,0,9,18,0,9,18,5],none⟩,
 ⟨1,[9,18,0],[10,8,9],⟨1,0,1,1,true⟩,[⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩],[9,18,0,9,18,0,9,18,5],[10,8,9,10,8,9,10,8,14],[⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,0,5,true⟩],⟨1,0,0,5,true⟩,none,[10,8,9,10,8,9,10,8,14],(some 10)⟩
]
def phase (c:Fin 2) (t:Fin 12):Phase:=table[c.val*12+t.val]!
theorem all_good : ∀ (c:Fin 2)(t:Fin 12), Good (phase c t):=by decide

theorem body_link : ∀ (c:Fin 2)(t:Fin 12), (phase c t).bodyNext=(phase c ⟨(t.val+1)%12,by omega⟩).body := by decide

theorem center_link : ∀ (c:Fin 2)(t:Fin 12), (phase c t).cNext=(phase c ⟨(t.val+1)%12,by omega⟩).c := by decide

theorem tail_link : ∀ (c:Fin 2)(t:Fin 12), (phase c t).tailNext=
    (if t.val=11 then (phase c 0).body else [])++(phase c ⟨(t.val+1)%12,by omega⟩).tail := by decide

theorem flat_growth : ∀ (c:Fin 2)(t:Fin 12), (phase c t).g=t.val%2 := by decide

/-- The true terminal is preserved under arbitrary repetitions of the
chiral body. The only unsupplied part is a genuine exterior Walk to
its exact phase-dependent entry port. -/
theorem phase_step (c:Fin 2)(t:Fin 12)(L R:List Nat)(n:Nat)
 (hExt:Walk (initial (phase c t).g) L R (phase c t).p):
 ∃q:Nat→Nat,Admissible (width (word L (phase c t) n)) q∧
 foldPrefix (width (word L (phase c t) n)) q=word L (phase c t) n∧
 foldPrefix (nextWidth q (width (word L (phase c t) n))) (nextColumns q (width (word L (phase c t) n)))=outWord R (phase c t) n:=by
 let P:=phase c t
 obtain ⟨hg,hb,hc,hT,hOut,hC,_,_⟩:=all_good c t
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
end Fusion196.RobustChiralCenter
