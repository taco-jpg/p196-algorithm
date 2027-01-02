import MixedAncestorWalk
import FoldedAliasHitTime
namespace Fusion196.OverlapDebtWidthEdge
open Agent107.FoldedTransducer DecimalDigits FoldedDecimal Lychrel196
open Fusion196.MixedAncestorWalk
open Fusion196.NeutralSwitchCompleteFamily (CompleteStep Realizes complete_numeric_realization complete_numeric_step real_high_head_safe real_odd_not_palindrome)
open Fusion196.FoldedAliasHitTime (same_next)
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 0

theorem aHead : Walk ⟨1,0,1,1,false⟩ [9,18] [10,8] ⟨1,1,1,9,true⟩ :=
  Walk.cons (s:=⟨1,0,1,1,false⟩) (t:=⟨1,0,1,0,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨1,0,1,0,true⟩) (t:=⟨1,1,1,9,true⟩) (x:=18) (by decide +kernel) (Walk.nil ⟨1,1,1,9,true⟩))

theorem aHigh : Walk ⟨1,1,1,9,true⟩ [18] [18] ⟨1,1,1,9,true⟩ :=
  Walk.cons (s:=⟨1,1,1,9,true⟩) (t:=⟨1,1,1,9,true⟩) (x:=18) (by decide +kernel) (Walk.nil ⟨1,1,1,9,true⟩)

theorem aBridge : Walk ⟨1,1,1,9,true⟩ [16,13,14,13,5,4,5,4,5] [16,11,9,9,9,9,9,9,9] ⟨1,0,0,5,true⟩ :=
  Walk.cons (s:=⟨1,1,1,9,true⟩) (t:=⟨1,1,1,7,true⟩) (x:=16) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,7,true⟩) (t:=⟨1,1,1,4,true⟩) (x:=13) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,4,true⟩) (t:=⟨1,1,1,5,true⟩) (x:=14) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,5,true⟩) (t:=⟨1,1,0,3,true⟩) (x:=13) (by decide +kernel) (Walk.cons (s:=⟨1,1,0,3,true⟩) (t:=⟨1,0,0,5,true⟩) (x:=5) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,5,true⟩) (t:=⟨1,0,0,4,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,4,true⟩) (t:=⟨1,0,0,5,true⟩) (x:=5) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,5,true⟩) (t:=⟨1,0,0,4,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,4,true⟩) (t:=⟨1,0,0,5,true⟩) (x:=5) (by decide +kernel) (Walk.nil ⟨1,0,0,5,true⟩)))))))))

theorem aTile : Walk ⟨1,0,0,5,true⟩ [4,5,4,5,13,14,13,14,13,14,13,14,13,14,13,5,4,5] [9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9] ⟨1,0,0,5,true⟩ :=
  Walk.cons (s:=⟨1,0,0,5,true⟩) (t:=⟨1,0,0,4,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,4,true⟩) (t:=⟨1,0,0,5,true⟩) (x:=5) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,5,true⟩) (t:=⟨1,0,0,4,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,4,true⟩) (t:=⟨1,0,1,6,true⟩) (x:=5) (by decide +kernel) (Walk.cons (s:=⟨1,0,1,6,true⟩) (t:=⟨1,1,1,4,true⟩) (x:=13) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,4,true⟩) (t:=⟨1,1,1,5,true⟩) (x:=14) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,5,true⟩) (t:=⟨1,1,1,4,true⟩) (x:=13) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,4,true⟩) (t:=⟨1,1,1,5,true⟩) (x:=14) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,5,true⟩) (t:=⟨1,1,1,4,true⟩) (x:=13) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,4,true⟩) (t:=⟨1,1,1,5,true⟩) (x:=14) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,5,true⟩) (t:=⟨1,1,1,4,true⟩) (x:=13) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,4,true⟩) (t:=⟨1,1,1,5,true⟩) (x:=14) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,5,true⟩) (t:=⟨1,1,1,4,true⟩) (x:=13) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,4,true⟩) (t:=⟨1,1,1,5,true⟩) (x:=14) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,5,true⟩) (t:=⟨1,1,0,3,true⟩) (x:=13) (by decide +kernel) (Walk.cons (s:=⟨1,1,0,3,true⟩) (t:=⟨1,0,0,5,true⟩) (x:=5) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,5,true⟩) (t:=⟨1,0,0,4,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,4,true⟩) (t:=⟨1,0,0,5,true⟩) (x:=5) (by decide +kernel) (Walk.nil ⟨1,0,0,5,true⟩))))))))))))))))))

theorem nHead : Walk ⟨0,0,0,-1,false⟩ [5,4] [10,8] ⟨0,0,0,-1,true⟩ :=
  Walk.cons (s:=⟨0,0,0,-1,false⟩) (t:=⟨0,0,0,-1,true⟩) (x:=5) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=4) (by decide +kernel) (Walk.nil ⟨0,0,0,-1,true⟩))

theorem nLow : Walk ⟨0,0,0,-1,true⟩ [9] [18] ⟨0,0,0,-1,true⟩ :=
  Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=9) (by decide +kernel) (Walk.nil ⟨0,0,0,-1,true⟩)

theorem nBridge : Walk ⟨0,0,0,-1,true⟩ [3,15] [7,11] ⟨0,1,1,-1,true⟩ :=
  Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=3) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,1,1,-1,true⟩) (x:=15) (by decide +kernel) (Walk.nil ⟨0,1,1,-1,true⟩))

theorem nTail : Walk ⟨0,1,1,-1,true⟩ [9] [0] ⟨0,1,1,-1,true⟩ :=
  Walk.cons (s:=⟨0,1,1,-1,true⟩) (t:=⟨0,1,1,-1,true⟩) (x:=9) (by decide +kernel) (Walk.nil ⟨0,1,1,-1,true⟩)

theorem yHead : Walk ⟨1,0,1,1,false⟩ [10,8,18] [1,9,17] ⟨1,1,1,9,true⟩ :=
  Walk.cons (s:=⟨1,0,1,1,false⟩) (t:=⟨1,1,0,0,true⟩) (x:=10) (by decide +kernel) (Walk.cons (s:=⟨1,1,0,0,true⟩) (t:=⟨1,0,1,9,true⟩) (x:=8) (by decide +kernel) (Walk.cons (s:=⟨1,0,1,9,true⟩) (t:=⟨1,1,1,9,true⟩) (x:=18) (by decide +kernel) (Walk.nil ⟨1,1,1,9,true⟩)))

theorem gHighCell : Walk ⟨1,1,1,9,true⟩ [18] [18] ⟨1,1,1,9,true⟩ :=
  Walk.cons (s:=⟨1,1,1,9,true⟩) (t:=⟨1,1,1,9,true⟩) (x:=18) (by decide +kernel) (Walk.nil ⟨1,1,1,9,true⟩)

theorem yExit : Walk ⟨1,1,1,9,true⟩ [18,7,11,0] [18,16,9,2] ⟨1,0,0,0,true⟩ :=
  Walk.cons (s:=⟨1,1,1,9,true⟩) (t:=⟨1,1,0,8,true⟩) (x:=18) (by decide +kernel) (Walk.cons (s:=⟨1,1,0,8,true⟩) (t:=⟨1,0,1,8,true⟩) (x:=7) (by decide +kernel) (Walk.cons (s:=⟨1,0,1,8,true⟩) (t:=⟨1,1,0,1,true⟩) (x:=11) (by decide +kernel) (Walk.cons (s:=⟨1,1,0,1,true⟩) (t:=⟨1,0,0,0,true⟩) (x:=0) (by decide +kernel) (Walk.nil ⟨1,0,0,0,true⟩))))

theorem yTail : Walk ⟨1,0,0,0,true⟩ [0] [0] ⟨1,0,0,0,true⟩ :=
  Walk.cons (s:=⟨1,0,0,0,true⟩) (t:=⟨1,0,0,0,true⟩) (x:=0) (by decide +kernel) (Walk.nil ⟨1,0,0,0,true⟩)

theorem uHead : Walk ⟨1,0,1,1,false⟩ [10,8,18] [1,9,17] ⟨1,1,1,9,true⟩ :=
  Walk.cons (s:=⟨1,0,1,1,false⟩) (t:=⟨1,1,0,0,true⟩) (x:=10) (by decide +kernel) (Walk.cons (s:=⟨1,1,0,0,true⟩) (t:=⟨1,0,1,9,true⟩) (x:=8) (by decide +kernel) (Walk.cons (s:=⟨1,0,1,9,true⟩) (t:=⟨1,1,1,9,true⟩) (x:=18) (by decide +kernel) (Walk.nil ⟨1,1,1,9,true⟩)))

theorem uExit : Walk ⟨1,1,1,9,true⟩ [16,11,9] [16,9,2] ⟨1,1,1,0,true⟩ :=
  Walk.cons (s:=⟨1,1,1,9,true⟩) (t:=⟨1,1,1,7,true⟩) (x:=16) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,7,true⟩) (t:=⟨1,1,1,2,true⟩) (x:=11) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,2,true⟩) (t:=⟨1,1,1,0,true⟩) (x:=9) (by decide +kernel) (Walk.nil ⟨1,1,1,0,true⟩)))

theorem uTail : Walk ⟨1,1,1,0,true⟩ [9] [0] ⟨1,1,1,0,true⟩ :=
  Walk.cons (s:=⟨1,1,1,0,true⟩) (t:=⟨1,1,1,0,true⟩) (x:=9) (by decide +kernel) (Walk.nil ⟨1,1,1,0,true⟩)

theorem repCell {s:State}{x y:Nat}(H:Walk s [x] [y] s)(n:Nat):
 Walk s (List.replicate n x) (List.replicate n y) s:=by
 induction n with
 |zero=>exact Walk.nil s
 |succ n ih=>simpa using H.append ih

def tile:List Nat:=[4,5,4,5,13,14,13,14,13,14,13,14,13,14,13,5,4,5]
def t18 (q j:Nat):List Nat:=rep (List.replicate 18 q) j
def tail (q j:Nat):List Nat:=List.replicate 7 q++t18 q j++[q]
def tailLess (q j:Nat):List Nat:=List.replicate 6 q++t18 q j++[q]

def Aword (s j:Nat):Word:=⟨[9,18]++List.replicate (s+2) 18++[16,13,14,13,5,4,5,4,5]++rep tile j,some 4⟩
def Uword (s j:Nat):Word:=⟨[10,8]++List.replicate (s+2) 18++[16,11]++tail 9 j,none⟩
def Nword (s j:Nat):Word:=⟨[5,4]++List.replicate (s+2) 9++[3,15]++tail 9 j,none⟩
def Yword (s j:Nat):Word:=⟨[10,8]++List.replicate (s+2) 18++[7,11]++tail 0 j,none⟩
def Zword (s j:Nat):Word:=⟨[1,9,17]++List.replicate (s+1) 18++[16,9,2]++tailLess 0 j,some 0⟩
def Aout (s j:Nat):List Nat:=[10,8]++List.replicate (s+2) 18++[16,11]++List.replicate 7 9++t18 9 j

theorem liftWalk {s t:State}{xs ys:List Nat}(h:MixedAncestorWalk.Walk s xs ys t):
  NeutralSwitchCompleteFamily.Walk s t xs ys:=by
  induction h with
  |nil s=>exact NeutralSwitchCompleteFamily.Walk.nil s
  |cons hT hW ih=>exact NeutralSwitchCompleteFamily.Walk.cons hT ih

theorem AWalk (s j:Nat):
 Walk (initial 1) (Aword s j).pairs (Aout s j) ⟨1,0,0,5,true⟩:=by
 simpa [Aword,Aout,tile,t18,List.append_assoc] using (((aHead.append (repCell aHigh (s+2))).append aBridge).append (aTile.repeat j))

theorem NWalk (s j:Nat):
 Walk (initial 0) (Nword s j).pairs (Yword s j).pairs ⟨0,1,1,-1,true⟩:=by
 have ht := ((repCell nTail 7).append ((repCell nTail 18).repeat j)).append nTail
 exact (((nHead.append (repCell nLow (s+2))).append nBridge).append ht)

theorem UWalk (s j:Nat):
 Walk (initial 1) (Uword s j).pairs (Zword s j).pairs ⟨1,1,1,0,true⟩:=by
 have ht := ((repCell uTail 6).append ((repCell uTail 18).repeat j)).append uTail
 have hh := ((uHead.append (repCell gHighCell (s+1))).append uExit).append ht
 simpa [Uword,Zword,tail,tailLess,t18,List.replicate_succ,List.append_assoc] using hh

theorem rep_snoc (n q:Nat)(xs:List Nat):List.replicate n q++q::xs=List.replicate (n+1) q++xs:=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp [List.replicate_succ,ih]

theorem YWalk (s j:Nat):
 Walk (initial 1) (Yword s j).pairs (Zword s j).pairs ⟨1,0,0,0,true⟩:=by
 have ht := ((repCell yTail 6).append ((repCell yTail 18).repeat j)).append yTail
 have hh := ((yHead.append (repCell gHighCell s)).append yExit).append ht
 simpa [Yword,Zword,tail,tailLess,t18,List.append_assoc,rep_snoc,List.replicate_succ] using hh

theorem Acomplete (s j:Nat):CompleteStep (Aword s j) (Uword s j):=by
 refine ⟨1,⟨1,0,0,5,true⟩,Aout s j,by decide,liftWalk (AWalk s j),?_,?_,?_⟩
 · change Terminal ⟨1,0,0,5,true⟩ (some 4)
   decide +kernel
 · simp [Aout,Uword,Aword,tail,t18,terminalExtra,List.append_assoc]
 · change terminalCenter ⟨1,0,0,5,true⟩ (some 4)=none
   decide +kernel

theorem Ncomplete (s j:Nat):CompleteStep (Nword s j) (Yword s j):=by
 refine ⟨0,⟨0,1,1,-1,true⟩,(Yword s j).pairs,by decide,liftWalk (NWalk s j),?_,?_,?_⟩
 · change Terminal ⟨0,1,1,-1,true⟩ none
   decide +kernel
 · simp [terminalExtra,Nword]
 · change terminalCenter ⟨0,1,1,-1,true⟩ none=none
   decide +kernel

theorem Ucomplete (s j:Nat):CompleteStep (Uword s j) (Zword s j):=by
 refine ⟨1,⟨1,1,1,0,true⟩,(Zword s j).pairs,by decide,liftWalk (UWalk s j),?_,?_,?_⟩
 · change Terminal ⟨1,1,1,0,true⟩ none
   decide +kernel
 · simp [terminalExtra,Uword]
 · change terminalCenter ⟨1,1,1,0,true⟩ none=some 0
   decide +kernel

theorem Ycomplete (s j:Nat):CompleteStep (Yword s j) (Zword s j):=by
 refine ⟨1,⟨1,0,0,0,true⟩,(Zword s j).pairs,by decide,liftWalk (YWalk s j),?_,?_,?_⟩
 · change Terminal ⟨1,0,0,0,true⟩ none
   decide +kernel
 · simp [terminalExtra,Yword]
 · change terminalCenter ⟨1,0,0,0,true⟩ none=some 0
   decide +kernel

theorem length_rep (w:List Nat)(j:Nat):(rep w j).length=j*w.length:=by
 induction j with
 |zero=>simp [rep]
 |succ j ih=>
   simp only [rep,List.replicate_succ,List.flatten_cons,List.length_append] at *
   rw [ih,Nat.succ_mul,Nat.add_comm]

theorem words_width (s j:Nat):width (Nword s j)=width (Aword s j)+1:=by
 simp [width,Nword,Aword,tail,t18,length_rep,tile] <;> omega

theorem actual_common {A N:Nat}(s j:Nat)(ha:Realizes A (Aword s j))(hn:Realizes N (Nword s j)):
 step (step (step A))=step (step (step N)) ∧
 ¬Palindrome A ∧ ¬Palindrome N ∧
 ¬Palindrome (step A) ∧ ¬Palindrome (step N) ∧
 ¬Palindrome (step (step A)) ∧ ¬Palindrome (step (step N)) ∧
 ¬Palindrome (step (step (step A))):=by
 have hu:=complete_numeric_step (Acomplete s j) A ha
 have hy:=complete_numeric_step (Ncomplete s j) N hn
 have hv:=complete_numeric_step (Ucomplete s j) (step A) hu
 have hz:=complete_numeric_step (Ycomplete s j) (step N) hy
 refine ⟨same_next hv hz,?_,?_,?_,?_,?_,?_,?_⟩
 · apply real_odd_not_palindrome A _ ha
   exact ⟨9,by simp [Aword],by decide⟩
 · apply real_odd_not_palindrome N _ hn
   exact ⟨5,by simp [Nword],by decide⟩
 · apply real_odd_not_palindrome (step A) _ hu
   exact ⟨11,by simp [Uword],by decide⟩
 · apply real_odd_not_palindrome (step N) _ hy
   exact ⟨7,by simp [Yword],by decide⟩
 · apply real_odd_not_palindrome (step (step A)) _ hv
   exact ⟨1,by simp [Zword],by decide⟩
 · apply real_odd_not_palindrome (step (step N)) _ hz
   exact ⟨1,by simp [Zword],by decide⟩
 · apply real_high_head_safe (step (step A)) _ hv
   · exact ⟨17,by simp [Zword],by decide⟩
   · simp [Zword]

theorem width_fold (L:Nat)(q:Nat→Nat):width (foldPrefix L q)=L:=by
 unfold width foldPrefix inputCenter
 by_cases h:L%2=0 <;> simp [h] <;> omega

theorem numeric_width {N:Nat}{w:Word}(h:Realizes N w):
 DecimalQuantitativeMass.decimalLength N=width w:=by
 obtain ⟨L,d,hcan,hfold⟩:=h
 have hw:L=width w:=(width_fold L (columnSum d L)).symm.trans (congrArg width hfold)
 rw [←hcan.2.2.2]
 exact (DecimalQuantitativeMass.decimalLength_value d L hcan.2.1 (Or.inr hcan.2.2.1)).trans hw

theorem actual_width_edge (s j:Nat):
 ∃A N:Nat,0<A∧0<N∧
 DecimalQuantitativeMass.decimalLength N=DecimalQuantitativeMass.decimalLength A+1 ∧
 Realizes A (Aword s j)∧Realizes N (Nword s j)∧
 step (step (step A))=step (step (step N)) ∧
 ¬Palindrome A∧¬Palindrome N∧
 ¬Palindrome (step A)∧¬Palindrome (step N)∧
 ¬Palindrome (step (step A))∧¬Palindrome (step (step N))∧
 ¬Palindrome (step (step (step A))):=by
 obtain ⟨A,hapos,ha⟩:=complete_numeric_realization (Acomplete s j)
 obtain ⟨N,hnpos,hn⟩:=complete_numeric_realization (Ncomplete s j)
 refine ⟨A,N,hapos,hnpos,?_,ha,hn,actual_common s j ha hn⟩
 rw [numeric_width ha,numeric_width hn,words_width]
#print axioms Acomplete
#print axioms Ncomplete
#print axioms Ucomplete
#print axioms Ycomplete
#print axioms actual_common
#print axioms actual_width_edge
end Fusion196.OverlapDebtWidthEdge
