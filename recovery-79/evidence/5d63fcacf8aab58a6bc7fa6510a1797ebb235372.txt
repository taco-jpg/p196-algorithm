import MixedAncestorWalk
import FoldedAliasHitTime
namespace Fusion196.Pal9Pal5WidthBridge
open Agent107.FoldedTransducer DecimalDigits FoldedDecimal Lychrel196
open Fusion196.MixedAncestorWalk
open Fusion196.NeutralSwitchCompleteFamily (CompleteStep Realizes complete_numeric_realization complete_numeric_step real_high_head_safe real_odd_not_palindrome)
open Fusion196.FoldedAliasHitTime (same_next)
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 0

def gLow:State:=⟨1,0,0,1,true⟩
def fLow:State:=⟨0,0,0,-1,true⟩
def gHigh:State:=⟨1,1,1,9,true⟩
def fHigh:State:=⟨0,1,1,-1,true⟩
def ghead:List Nat:=[9,14,5,1,1,1]
def fhead:List Nat:=[5,2,5,3,1,1]
def hout:List Nat:=[10,4,10,6,2,2]
def gbridge:List Nat:=[1,1,7,11,10,14,18]
def fbridge:List Nat:=[1,1,4,4,11,12,16]
def bout:List Nat:=[2,2,8,9,3,6,14]

theorem Ghead : Walk (initial 1) ghead hout gLow := 
  Walk.cons (s:=⟨1,0,1,1,false⟩) (t:=⟨1,0,1,0,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨1,0,1,0,true⟩) (t:=⟨1,1,0,4,true⟩) (x:=14) (by decide +kernel) (Walk.cons (s:=⟨1,1,0,4,true⟩) (t:=⟨1,0,0,5,true⟩) (x:=5) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,5,true⟩) (t:=⟨1,0,0,1,true⟩) (x:=1) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,1,true⟩) (t:=⟨1,0,0,1,true⟩) (x:=1) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,1,true⟩) (t:=⟨1,0,0,1,true⟩) (x:=1) (by decide +kernel) (Walk.nil ⟨1,0,0,1,true⟩))))))
theorem Fhead : Walk (initial 0) fhead hout fLow :=
  Walk.cons (s:=⟨0,0,0,-1,false⟩) (t:=⟨0,0,0,-1,true⟩) (x:=5) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=2) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=5) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=3) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=1) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=1) (by decide +kernel) (Walk.nil ⟨0,0,0,-1,true⟩))))))
theorem Gbridge : Walk gLow gbridge bout gHigh :=
  Walk.cons (s:=⟨1,0,0,1,true⟩) (t:=⟨1,0,0,1,true⟩) (x:=1) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,1,true⟩) (t:=⟨1,0,0,1,true⟩) (x:=1) (by decide +kernel) (Walk.cons (s:=⟨1,0,0,1,true⟩) (t:=⟨1,0,1,8,true⟩) (x:=7) (by decide +kernel) (Walk.cons (s:=⟨1,0,1,8,true⟩) (t:=⟨1,1,1,2,true⟩) (x:=11) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,2,true⟩) (t:=⟨1,1,1,1,true⟩) (x:=10) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,1,true⟩) (t:=⟨1,1,1,5,true⟩) (x:=14) (by decide +kernel) (Walk.cons (s:=⟨1,1,1,5,true⟩) (t:=⟨1,1,1,9,true⟩) (x:=18) (by decide +kernel) (Walk.nil ⟨1,1,1,9,true⟩)))))))
theorem Fbridge : Walk fLow fbridge bout fHigh :=
  Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=1) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=1) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,1,1,-1,true⟩) (x:=11) (by decide +kernel) (Walk.cons (s:=⟨0,1,1,-1,true⟩) (t:=⟨0,1,1,-1,true⟩) (x:=12) (by decide +kernel) (Walk.cons (s:=⟨0,1,1,-1,true⟩) (t:=⟨0,1,1,-1,true⟩) (x:=16) (by decide +kernel) (Walk.nil ⟨0,1,1,-1,true⟩)))))))

theorem Gcell : Walk gLow [1] [2] gLow:=
  Walk.cons (s:=gLow) (t:=gLow) (x:=1) (by decide +kernel) (Walk.nil gLow)
theorem Fcell : Walk fLow [1] [2] fLow:=
  Walk.cons (s:=fLow) (t:=fLow) (x:=1) (by decide +kernel) (Walk.nil fLow)
theorem Ghcell : Walk gHigh [18] [18] gHigh:=
  Walk.cons (s:=gHigh) (t:=gHigh) (x:=18) (by decide +kernel) (Walk.nil gHigh)
theorem Fhcell : Walk fHigh [18] [18] fHigh:=
  Walk.cons (s:=fHigh) (t:=fHigh) (x:=18) (by decide +kernel) (Walk.nil fHigh)

theorem repCell {s:State}{x y:Nat}(H:Walk s [x] [y] s)(n:Nat):
 Walk s (List.replicate n x) (List.replicate n y) s:=by
 induction n with
 |zero=>exact Walk.nil s
 |succ n ih=>simpa using H.append ih

def extra (odd:Bool):Nat:=if odd then 1 else 0
def shortCenter (odd:Bool):Option Nat:=if odd then some 18 else none
def longCenter (odd:Bool):Option Nat:=if odd then none else some 18
def Aword (k n:Nat)(odd:Bool):Word :=
  ⟨ghead++List.replicate (4*k) 1++gbridge++List.replicate n 18,shortCenter odd⟩
def Bword (k n:Nat)(odd:Bool):Word :=
  ⟨fhead++List.replicate (4*k) 1++fbridge++List.replicate (n+extra odd) 18,longCenter odd⟩
def target (k n:Nat)(odd:Bool):Word :=
  ⟨hout++List.replicate (4*k) 2++bout++List.replicate (n+extra odd) 18,longCenter odd⟩
def Gout (k n:Nat):List Nat:=hout++List.replicate (4*k) 2++bout++List.replicate n 18

theorem Gwalk (k n:Nat)(odd:Bool):
 Walk (initial 1) (Aword k n odd).pairs (Gout k n) gHigh:=by
 exact (((Ghead.append (repCell Gcell (4*k))).append Gbridge).append (repCell Ghcell n))
theorem Fwalk (k n:Nat)(odd:Bool):
 Walk (initial 0) (Bword k n odd).pairs (target k n odd).pairs fHigh:=by
 exact (((Fhead.append (repCell Fcell (4*k))).append Fbridge).append (repCell Fhcell (n+extra odd)))

theorem liftWalk {s t:State}{xs ys:List Nat}(h:MixedAncestorWalk.Walk s xs ys t):
  NeutralSwitchCompleteFamily.Walk s t xs ys:=by
  induction h with
  |nil s=>exact NeutralSwitchCompleteFamily.Walk.nil s
  |cons hT hW ih=>exact NeutralSwitchCompleteFamily.Walk.cons hT ih

theorem rep_append_single (n v:Nat):List.replicate n v++[v]=List.replicate (n+1) v:=by
  induction n with
  |zero=>rfl
  |succ n ih=>simp [List.replicate_succ,ih]

theorem Acomplete (k n:Nat)(odd:Bool):CompleteStep (Aword k n odd) (target k n odd):=by
 refine ⟨1,gHigh,Gout k n,by decide,liftWalk (Gwalk k n odd),?_,?_,?_⟩
 · change Terminal gHigh (shortCenter odd)
   cases odd <;> decide +kernel
 · cases odd <;> simp [Gout,Aword,target,extra,shortCenter,terminalExtra,gHigh,List.append_assoc,rep_append_single]
 · change terminalCenter gHigh (shortCenter odd)=longCenter odd
   cases odd <;> decide +kernel
theorem Bcomplete (k n:Nat)(odd:Bool):CompleteStep (Bword k n odd) (target k n odd):=by
 refine ⟨0,fHigh,(target k n odd).pairs,by decide,liftWalk (Fwalk k n odd),?_,?_,?_⟩
 · change Terminal fHigh (longCenter odd)
   cases odd <;> decide +kernel
 · simp [terminalExtra,fHigh]
 · change terminalCenter fHigh (longCenter odd)=longCenter odd
   cases odd <;> decide +kernel

theorem actual_common {A B:Nat}(k n:Nat)(odd:Bool)
 (hA:Realizes A (Aword k n odd))(hB:Realizes B (Bword k n odd)):
 step (step A)=step (step B) ∧
 ¬Palindrome A ∧ ¬Palindrome B ∧
 ¬Palindrome (step A) ∧ ¬Palindrome (step B) ∧
 ¬Palindrome (step (step A)):=by
 have h1:=complete_numeric_step (Acomplete k n odd) A hA
 have h2:=complete_numeric_step (Bcomplete k n odd) B hB
 refine ⟨same_next h1 h2,?_,?_,?_,?_,?_⟩
 · apply real_odd_not_palindrome A _ hA
   exact ⟨9,by simp [Aword,ghead],by decide⟩
 · apply real_odd_not_palindrome B _ hB
   exact ⟨5,by simp [Bword,fhead],by decide⟩
 · apply real_high_head_safe A _ hA
   · exact ⟨14,by simp [Aword,ghead],by decide⟩
   · simp [Aword,ghead]
 · apply real_high_head_safe B _ hB
   · exact ⟨16,by simp [Bword,fbridge],by decide⟩
   · simp [Bword,fhead]
 · apply real_high_head_safe (step A) _ h1
   · exact ⟨14,by simp [target,bout],by decide⟩
   · simp [target,hout]

theorem words_width (k n:Nat)(odd:Bool):
 width (Bword k n odd)=width (Aword k n odd)+1:=by
 cases odd <;> simp [width,Aword,Bword,extra,shortCenter,longCenter,ghead,fhead,gbridge,fbridge] <;> omega

theorem actual_existence (k n:Nat)(odd:Bool):
 ∃A B:Nat,0<A∧0<B∧Realizes A (Aword k n odd)∧Realizes B (Bword k n odd)∧
 step (step A)=step (step B)∧
 ¬Palindrome A∧¬Palindrome B∧¬Palindrome (step A)∧¬Palindrome (step B)∧¬Palindrome (step (step A)):=by
 obtain ⟨A,hapos,ha⟩:=complete_numeric_realization (Acomplete k n odd)
 obtain ⟨B,hbpos,hb⟩:=complete_numeric_realization (Bcomplete k n odd)
 exact ⟨A,B,hapos,hbpos,ha,hb,actual_common k n odd ha hb⟩

#print axioms Acomplete
#print axioms Bcomplete
#print axioms actual_common
#print axioms words_width
#print axioms actual_existence

theorem width_fold (L:Nat)(q:Nat→Nat):width (foldPrefix L q)=L:=by
 unfold width foldPrefix inputCenter
 by_cases h:L%2=0 <;> simp [h] <;> omega

theorem numeric_width {N:Nat}{w:Word}(h:Realizes N w):
 DecimalQuantitativeMass.decimalLength N=width w:=by
 obtain ⟨L,d,hcan,hfold⟩:=h
 have hw:L=width w:=(width_fold L (columnSum d L)).symm.trans (congrArg width hfold)
 rw [←hcan.2.2.2]
 exact (DecimalQuantitativeMass.decimalLength_value d L hcan.2.1 (Or.inr hcan.2.2.1)).trans hw

theorem actual_width_edge (k n:Nat)(odd:Bool):
 ∃A B:Nat,0<A∧0<B∧
 DecimalQuantitativeMass.decimalLength B=DecimalQuantitativeMass.decimalLength A+1 ∧
 Realizes A (Aword k n odd)∧Realizes B (Bword k n odd)∧
 step (step A)=step (step B)∧
 ¬Palindrome A∧¬Palindrome B∧¬Palindrome (step A)∧¬Palindrome (step B)∧¬Palindrome (step (step A)):=by
 obtain ⟨A,B,hposA,hposB,hA,hB,hrest⟩:=actual_existence k n odd
 refine ⟨A,B,hposA,hposB,?_,hA,hB,hrest⟩
 rw [numeric_width hA,numeric_width hB,words_width]
#print axioms actual_width_edge

end Fusion196.Pal9Pal5WidthBridge
