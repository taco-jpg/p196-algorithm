import NeutralSwitchPhysicalBridge
import GrowthReturnActual
namespace Fusion196.CoalescentFiveTiles
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option Elab.async false

def pre0:List Nat:=[15,4]
def tile0 (x:Bool):List Nat:=if x then [5,1,3,6,4] else [0,6,3,6,4]
def body0 (w:List Bool):List Nat:=(w.map tile0).flatten
def row0 (w:List Bool):Word:=⟨pre0++body0 w++[],none⟩
def pre1:List Nat:=[6,10]
def tile1 (x:Bool):List Nat:=if x then [9,6,4,9,10] else [4,6,9,9,10]
def body1 (w:List Bool):List Nat:=(w.map tile1).flatten
def row1 (w:List Bool):Word:=⟨pre1++body1 w++[],some 8⟩
def pre2:List Nat:=[13,0]
def tile2 (x:Bool):List Nat:=if x then [9,13,9,9,0] else [9,13,9,9,0]
def body2 (w:List Bool):List Nat:=(w.map tile2).flatten
def row2 (w:List Bool):Word:=⟨pre2++body2 w++[],some 18⟩
def pre3:List Nat:=[4,4]
def tile3 (x:Bool):List Nat:=if x then [10,3,3,9,10] else [10,3,3,9,10]
def body3 (w:List Bool):List Nat:=(w.map tile3).flatten
def row3 (w:List Bool):Word:=⟨pre3++body3 w++[9],none⟩

theorem preWalk0:Walk (initial 1) (⟨1,0,0,4,true⟩:State) pre0 pre1:=(Walk.cons (s:=(⟨1,0,1,1,false⟩:State)) (t:=(⟨1,1,0,5,true⟩:State)) (x:=15) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,5,true⟩:State)) (t:=(⟨1,0,0,4,true⟩:State)) (x:=4) (by decide +kernel) (Walk.nil (⟨1,0,0,4,true⟩:State))))
theorem tileWalk0 (x:Bool):Walk (⟨1,0,0,4,true⟩:State) (⟨1,0,0,4,true⟩:State) (tile0 x) (tile1 x):=by
  cases x
  · exact (Walk.cons (s:=(⟨1,0,0,4,true⟩:State)) (t:=(⟨1,0,0,0,true⟩:State)) (x:=0) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,0,true⟩:State)) (t:=(⟨1,0,0,6,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,6,true⟩:State)) (t:=(⟨1,0,0,3,true⟩:State)) (x:=3) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,3,true⟩:State)) (t:=(⟨1,0,0,6,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,6,true⟩:State)) (t:=(⟨1,0,0,4,true⟩:State)) (x:=4) (by decide +kernel) (Walk.nil (⟨1,0,0,4,true⟩:State)))))))
  · exact (Walk.cons (s:=(⟨1,0,0,4,true⟩:State)) (t:=(⟨1,0,0,5,true⟩:State)) (x:=5) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,5,true⟩:State)) (t:=(⟨1,0,0,1,true⟩:State)) (x:=1) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,1,true⟩:State)) (t:=(⟨1,0,0,3,true⟩:State)) (x:=3) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,3,true⟩:State)) (t:=(⟨1,0,0,6,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨1,0,0,6,true⟩:State)) (t:=(⟨1,0,0,4,true⟩:State)) (x:=4) (by decide +kernel) (Walk.nil (⟨1,0,0,4,true⟩:State)))))))
theorem bodyWalk0 (w:List Bool):Walk (⟨1,0,0,4,true⟩:State) (⟨1,0,0,4,true⟩:State) (body0 w) (body1 w):=by
  induction w with
  |nil=>exact Walk.nil _
  |cons x w ih=>exact appendWalk (tileWalk0 x) ih
theorem step0 (w:List Bool):CompleteStep (row0 w) (row1 w):=by
  refine ⟨1,(⟨1,0,0,4,true⟩:State),pre1++body1 w,by decide,?_,?_,?_,?_⟩
  · simpa only [row0,List.append_nil] using appendWalk preWalk0 (bodyWalk0 w)
  · change Terminal (⟨1,0,0,4,true⟩:State) (none)
    decide
  · simp only [row0,row1,terminalExtra,List.append_assoc]
    rfl
  · change terminalCenter (⟨1,0,0,4,true⟩:State) (none)=(some 8)
    decide

theorem preWalk1:Walk (initial 0) (⟨0,1,0,-1,true⟩:State) pre1 pre2:=(Walk.cons (s:=(⟨0,0,0,-1,false⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=10) (by decide +kernel) (Walk.nil (⟨0,1,0,-1,true⟩:State))))
theorem tileWalk1 (x:Bool):Walk (⟨0,1,0,-1,true⟩:State) (⟨0,1,0,-1,true⟩:State) (tile1 x) (tile2 x):=by
  cases x
  · exact (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=4) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=10) (by decide +kernel) (Walk.nil (⟨0,1,0,-1,true⟩:State)))))))
  · exact (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=6) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=4) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=10) (by decide +kernel) (Walk.nil (⟨0,1,0,-1,true⟩:State)))))))
theorem bodyWalk1 (w:List Bool):Walk (⟨0,1,0,-1,true⟩:State) (⟨0,1,0,-1,true⟩:State) (body1 w) (body2 w):=by
  induction w with
  |nil=>exact Walk.nil _
  |cons x w ih=>exact appendWalk (tileWalk1 x) ih
theorem step1 (w:List Bool):CompleteStep (row1 w) (row2 w):=by
  refine ⟨0,(⟨0,1,0,-1,true⟩:State),pre2++body2 w,by decide,?_,?_,?_,?_⟩
  · simpa only [row1,List.append_nil] using appendWalk preWalk1 (bodyWalk1 w)
  · change Terminal (⟨0,1,0,-1,true⟩:State) (some 8)
    decide
  · simp only [row1,row2,terminalExtra,List.append_assoc]
    rfl
  · change terminalCenter (⟨0,1,0,-1,true⟩:State) (some 8)=(some 18)
    decide

theorem preWalk2:Walk (initial 1) (⟨1,0,1,1,true⟩:State) pre2 pre3:=(Walk.cons (s:=(⟨1,0,1,1,false⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,0,1,1,true⟩:State)) (x:=0) (by decide +kernel) (Walk.nil (⟨1,0,1,1,true⟩:State))))
theorem tileWalk2 (x:Bool):Walk (⟨1,0,1,1,true⟩:State) (⟨1,0,1,1,true⟩:State) (tile2 x) (tile3 x):=by
  cases x
  · exact (Walk.cons (s:=(⟨1,0,1,1,true⟩:State)) (t:=(⟨1,0,1,0,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,0,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,1,0,9,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,9,true⟩:State)) (t:=(⟨1,1,0,9,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,9,true⟩:State)) (t:=(⟨1,0,1,1,true⟩:State)) (x:=0) (by decide +kernel) (Walk.nil (⟨1,0,1,1,true⟩:State)))))))
  · exact (Walk.cons (s:=(⟨1,0,1,1,true⟩:State)) (t:=(⟨1,0,1,0,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,0,1,0,true⟩:State)) (t:=(⟨1,1,0,3,true⟩:State)) (x:=13) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,3,true⟩:State)) (t:=(⟨1,1,0,9,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,9,true⟩:State)) (t:=(⟨1,1,0,9,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨1,1,0,9,true⟩:State)) (t:=(⟨1,0,1,1,true⟩:State)) (x:=0) (by decide +kernel) (Walk.nil (⟨1,0,1,1,true⟩:State)))))))
theorem bodyWalk2 (w:List Bool):Walk (⟨1,0,1,1,true⟩:State) (⟨1,0,1,1,true⟩:State) (body2 w) (body3 w):=by
  induction w with
  |nil=>exact Walk.nil _
  |cons x w ih=>exact appendWalk (tileWalk2 x) ih
theorem step2 (w:List Bool):CompleteStep (row2 w) (row3 w):=by
  refine ⟨1,(⟨1,0,1,1,true⟩:State),pre3++body3 w,by decide,?_,?_,?_,?_⟩
  · simpa only [row2,List.append_nil] using appendWalk preWalk2 (bodyWalk2 w)
  · change Terminal (⟨1,0,1,1,true⟩:State) (some 18)
    decide
  · simp only [row2,row3,terminalExtra,List.append_assoc]
    rfl
  · change terminalCenter (⟨1,0,1,1,true⟩:State) (some 18)=(none)
    decide

def SafeWord (w:Word):Prop:=∃q,q∈w.pairs∧9<q∧q≠11
theorem safe0 (w:List Bool):SafeWord (row0 w):=by exact ⟨15,by simp [row0,pre0],by decide,by decide⟩
theorem safe1 (w:List Bool):SafeWord (row1 w):=by exact ⟨10,by simp [row1,pre1],by decide,by decide⟩
theorem safe2 (w:List Bool):SafeWord (row2 w):=by exact ⟨13,by simp [row2,pre2],by decide,by decide⟩
theorem safe3 (w:List Bool)(hne:w≠[]):SafeWord (row3 w):=by
  cases w with
  |nil=>contradiction
  |cons x xs=>
    refine ⟨10,?_,by decide,by decide⟩
    cases x <;> simp [row3,body3,tile3]
theorem coalesces (w:List Bool):body2 w=copies [9,13,9,9,0] w.length:=by
  induction w with
  |nil=>rfl
  |cons x xs ih=>
    cases x <;> simp [body2,tile2,copies] at * <;> exact ih

theorem same_future (v w:List Bool)(h:v.length=w.length):row2 v=row2 w:=by
  unfold row2
  rw [coalesces,coalesces,h]

theorem exact_payload (w:List Bool)(hne:w≠[]):CompleteStep (row0 w) (row1 w)∧
    CompleteStep (row1 w) (row2 w)∧CompleteStep (row2 w) (row3 w)∧
    SafeWord (row0 w)∧SafeWord (row1 w)∧SafeWord (row2 w)∧SafeWord (row3 w):=
  ⟨step0 w,step1 w,step2 w,safe0 w,safe1 w,safe2 w,safe3 w hne⟩


theorem body3_copies (w:List Bool):body3 w=copies [10,3,3,9,10] w.length:=by
  induction w with
  |nil=>rfl
  |cons x xs ih=>cases x <;> simp [body3,tile3,copies] at * <;> exact ih

def lowRow (m:Nat):Word:=⟨[8,9,0,7,7,9,1]++copies [1,7,7,9,1] m++[0],none⟩

theorem low_walk_first:Walk (initial 0) (⟨0,1,1,-1,true⟩:State) [4,4,10,3,3,9,10] [8,9,0,7,7,9,1]:=
  (Walk.cons (s:=(⟨0,0,0,-1,false⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=4) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=4) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=10) (by decide +kernel) (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=3) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=3) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,1,-1,true⟩:State)) (x:=10) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State)))))))))
theorem low_walk_loop:Walk (⟨0,1,1,-1,true⟩:State) (⟨0,1,1,-1,true⟩:State) [10,3,3,9,10] [1,7,7,9,1]:=
  (Walk.cons (s:=(⟨0,1,1,-1,true⟩:State)) (t:=(⟨0,1,0,-1,true⟩:State)) (x:=10) (by decide +kernel) (Walk.cons (s:=(⟨0,1,0,-1,true⟩:State)) (t:=(⟨0,0,0,-1,true⟩:State)) (x:=3) (by decide +kernel) (Walk.cons (s:=(⟨0,0,0,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=3) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,0,1,-1,true⟩:State)) (x:=9) (by decide +kernel) (Walk.cons (s:=(⟨0,0,1,-1,true⟩:State)) (t:=(⟨0,1,1,-1,true⟩:State)) (x:=10) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State)))))))
theorem low_walk_last:Walk (⟨0,1,1,-1,true⟩:State) (⟨0,1,1,-1,true⟩:State) [9] [0]:=
  (Walk.cons (s:=(⟨0,1,1,-1,true⟩:State)) (t:=(⟨0,1,1,-1,true⟩:State)) (x:=9) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State)))

theorem step3 (x:Bool)(xs:List Bool):CompleteStep (row3 (x::xs)) (lowRow xs.length):=by
  refine ⟨0,(⟨0,1,1,-1,true⟩:State),(lowRow xs.length).pairs,by decide,?_,?_,?_,?_⟩
  · unfold row3 lowRow pre3
    rw [body3_copies]
    change Walk (initial 0) (⟨0,1,1,-1,true⟩:State)
      ([4,4]++copies [10,3,3,9,10] (xs.length+1)++[9]) ([8,9,0,7,7,9,1]++copies [1,7,7,9,1] xs.length++[0])
    rw [copies]
    simpa only [List.append_assoc] using
      appendWalk (appendWalk low_walk_first (repeatWalk low_walk_loop xs.length)) low_walk_last
  · change Terminal (⟨0,1,1,-1,true⟩:State) none
    decide
  · simp [row3,lowRow,terminalExtra]
  · change terminalCenter (⟨0,1,1,-1,true⟩:State) none=none
    decide

theorem copies_low (m:Nat):∀q∈copies [1,7,7,9,1] m,q≤9:=by
  induction m with
  |zero=>simp [copies]
  |succ m ih=>
    intro q hq
    rw [copies,List.mem_append] at hq
    rcases hq with hh|hh
    · simp at hh
      omega
    · exact ih q hh

theorem lowRow_all (m:Nat):∀q∈(lowRow m).pairs,q≤9:=by
  intro q hq
  change q∈[8,9,0,7,7,9,1]++copies [1,7,7,9,1] m++[0] at hq
  simp only [List.append_assoc,List.mem_append] at hq
  rcases hq with hh|hh|hh
  · simp at hh
    omega
  · exact copies_low m q hh
  · simp at hh
    omega

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Fusion196.GrowthReturnActual

theorem actual_palindrome (n L:Nat)(d q:Nat→Nat)(x:Bool)(xs:List Bool)
    (hc:Canonical n d L)(hr:∀i,i<L→columnSum d L i=q i)
    (hf:foldPrefix L q=row0 (x::xs)):Lychrel196.Palindrome (Lychrel196.orbit n 5):=by
  have had:=NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hc) hr
  have ha:∀k,Admissible (iterPairs q L k).1 (iterPairs q L k).2:=by
    intro k
    induction k with
    |zero=>exact had
    |succ k ih=>exact NormalizationBridge.admissible_next _ _ ih
  have h0:foldPrefix (iterPairs q L 0).1 (iterPairs q L 0).2=row0 (x::xs):=hf
  have h1:foldPrefix (iterPairs q L 1).1 (iterPairs q L 1).2=row1 (x::xs):=
    complete_physical (step0 _) _ _ (ha 0) h0
  have h2:foldPrefix (iterPairs q L 2).1 (iterPairs q L 2).2=row2 (x::xs):=
    complete_physical (step1 _) _ _ (ha 1) h1
  have h3:foldPrefix (iterPairs q L 3).1 (iterPairs q L 3).2=row3 (x::xs):=
    complete_physical (step2 _) _ _ (ha 2) h2
  have h4:foldPrefix (iterPairs q L 4).1 (iterPairs q L 4).2=lowRow xs.length:=
    complete_physical (step3 x xs) _ _ (ha 3) h3
  have hlow:∀i,i<(iterPairs q L 4).1→(iterPairs q L 4).2 i≤9:=by
    apply (fold_all _ _ (ha 4) (fun z=>z≤9)).mp
    rw [h4]
    simpa only [whole,lowRow,Option.toList_none,List.append_nil] using lowRow_all xs.length
  exact iterPairs_low_palindrome n d q L 4 hc hr hlow

#print axioms step3
#print axioms lowRow_all
#print axioms actual_palindrome

#print axioms same_future
#print axioms exact_payload
end Fusion196.CoalescentFiveTiles
