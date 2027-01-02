import MixedAncestorWalk
import FoldedAliasHitTime
namespace Fusion196.MixedDisplacementAlias
open Agent107.FoldedTransducer DecimalDigits FoldedDecimal
open Fusion196.MixedAncestorWalk
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 0
def quiet : State := ⟨0,0,0,-1,true⟩
def inward : State := ⟨0,0,1,-1,true⟩
def high : State := ⟨0,1,1,-1,true⟩
def s1 : List Nat := [9,10,9,4,7,9,2,9,9,4,9,9,9,14]
def s2 : List Nat := [14,9,14,4,7,9,2,9,9,4,9,9,9,14]
def sout : List Nat := [9,0,9,9,14,18,4,18,18,9,9,9,9,9]

theorem quiet_edge (x:Nat) (hx:x≤8) : Transition quiet x quiet := by
  simp [Transition,quiet,nextState, Nat.div_eq_of_lt (show x<10 by omega)]
  omega

theorem quiet_emit (x:Nat) (hx:x≤8) : emit quiet x 0=2*x := by
  simp [emit,quiet, Nat.mod_eq_of_lt (show x<10 by omega)]
  omega

theorem low_walk (xs:List Nat) (h:∀x∈xs,x≤8):
    Walk quiet xs (xs.map fun x=>2*x) quiet := by
  induction xs with
  | nil => exact Walk.nil quiet
  | cons x xs ih =>
    have hx:x≤8:=h x (by simp)
    have ht:∀y∈xs,y≤8:=by intro y hy; exact h y (by simp [hy])
    have hw := Walk.cons (quiet_edge x hx) (ih ht)
    have he : emit quiet x quiet.high = 2*x := quiet_emit x hx
    rw [he] at hw
    simpa only [List.map_cons] using hw

theorem head_edge (x:Nat) (hx:0<x) (h8:x≤8) :
    Transition (initial 0) x quiet := by
  simp [Transition,initial,quiet,nextState, Nat.div_eq_of_lt (show x<10 by omega)]
  omega

theorem head_emit (x:Nat) (hx:x≤8) : emit (initial 0) x 0=2*x := by
  simp [emit,initial, Nat.mod_eq_of_lt (show x<10 by omega)]
  omega

theorem head_walk (x:Nat) (hx:0<x) (h8:x≤8) :
    Walk (initial 0) [x] [2*x] quiet := by
  have hw := Walk.cons (head_edge x hx h8) (Walk.nil quiet)
  have he : emit (initial 0) x quiet.high = 2*x := head_emit x h8
  rw [he] at hw
  exact hw

theorem last_low : Walk quiet [7] [15] inward := by
  exact Walk.cons (s:=quiet) (t:=inward) (x:=7) (by decide +kernel) (Walk.nil inward)

theorem packet1 : Walk inward s1 sout high := 
  Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,1,0,-1,true⟩) (x:=10) (by decide +kernel) (Walk.cons (s:=⟨0,1,0,-1,true⟩) (t:=⟨0,1,0,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,1,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=7) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=2) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,1,1,-1,true⟩) (x:=14) (by decide +kernel) (Walk.nil ⟨0,1,1,-1,true⟩))))))))))))))
theorem packet2 : Walk inward s2 sout high := 
  Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,1,1,-1,true⟩) (x:=14) (by decide +kernel) (Walk.cons (s:=⟨0,1,1,-1,true⟩) (t:=⟨0,1,1,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,1,1,-1,true⟩) (t:=⟨0,1,0,-1,true⟩) (x:=14) (by decide +kernel) (Walk.cons (s:=⟨0,1,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=7) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=2) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,0,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,0,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=4) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,0,1,-1,true⟩) (x:=9) (by decide +kernel) (Walk.cons (s:=⟨0,0,1,-1,true⟩) (t:=⟨0,1,1,-1,true⟩) (x:=14) (by decide +kernel) (Walk.nil ⟨0,1,1,-1,true⟩))))))))))))))

theorem stock_cell : Walk high [18] [18] high :=
  Walk.cons (s:=high) (t:=high) (x:=18) (by decide +kernel) (Walk.nil high)

theorem stock_walk (n:Nat) :
    Walk high (List.replicate n 18) (List.replicate n 18) high := by
  induction n with
  | zero => exact Walk.nil high
  | succ n ih => simpa using stock_cell.append ih

def center (odd:Bool):Option Nat:=if odd then some 18 else none
def row (which:Bool) (x:Nat)(xs:List Nat)(n:Nat)(odd:Bool):Word :=
 ⟨[x]++xs++[7]++(if which then s1 else s2)++List.replicate n 18,center odd⟩
def target (x:Nat)(xs:List Nat)(n:Nat)(odd:Bool):Word :=
 ⟨[2*x]++(xs.map fun a=>2*a)++[15]++sout++List.replicate n 18,center odd⟩

theorem original_walk (which:Bool)(x:Nat)(xs:List Nat)(n:Nat)(odd:Bool)
 (hx:0<x)(h8:x≤8)(hl:∀a∈xs,a≤8):
 Walk (initial 0) (row which x xs n odd).pairs (target x xs n odd).pairs high := by
 cases which <;> simp only [row,target,Bool.false_eq_true,if_false,if_true]
 · simpa only [List.append_assoc] using
     ((((head_walk x hx h8).append (low_walk xs hl)).append last_low).append
       (packet2.append (stock_walk n)))
 · simpa only [List.append_assoc] using
     ((((head_walk x hx h8).append (low_walk xs hl)).append last_low).append
       (packet1.append (stock_walk n)))

theorem physical (which:Bool)(x:Nat)(xs:List Nat)(n:Nat)(odd:Bool)
 (hx:0<x)(h8:x≤8)(hl:∀a∈xs,a≤8):
 ∃q:Nat→Nat,Admissible (width (row which x xs n odd)) q∧
 foldPrefix (width (row which x xs n odd)) q=row which x xs n odd∧
 foldPrefix (nextWidth q (width (row which x xs n odd)))
  (nextColumns q (width (row which x xs n odd)))=target x xs n odd:=by
 have ht:Terminal high (center odd):=by cases odd <;> decide +kernel
 have h:=walk_physical (row which x xs n odd) (target x xs n odd).pairs 0 high
   (by decide) (original_walk which x xs n odd hx h8 hl) ht
 cases odd <;> simpa [row,target,center,terminalExtra,terminalCenter,high] using h
#print axioms original_walk
#print axioms physical

open Fusion196.NeutralSwitchCompleteFamily (CompleteStep Realizes complete_numeric_realization complete_numeric_step real_high_head_safe real_odd_not_palindrome)
open Fusion196.FoldedAliasHitTime (same_next)
open Lychrel196

theorem liftWalk {s t:State}{xs ys:List Nat}(h:MixedAncestorWalk.Walk s xs ys t):
  NeutralSwitchCompleteFamily.Walk s t xs ys:=by
  induction h with
  |nil s=>exact NeutralSwitchCompleteFamily.Walk.nil s
  |cons hT hW ih=>exact NeutralSwitchCompleteFamily.Walk.cons hT ih

theorem complete (which:Bool)(x:Nat)(xs:List Nat)(n:Nat)(odd:Bool)
 (hx:0<x)(h8:x≤8)(hl:∀a∈xs,a≤8):
 CompleteStep (row which x xs n odd) (target x xs n odd):=by
 refine ⟨0,high,(target x xs n odd).pairs,by decide,liftWalk (original_walk which x xs n odd hx h8 hl),?_,?_,?_⟩
 · change Terminal high (center odd)
   cases odd <;> decide +kernel
 · cases odd <;> simp [row,target,center,terminalExtra,high]
 · change terminalCenter high (center odd) = center odd
   cases odd <;> decide +kernel

theorem sourceOdd (which:Bool)(x:Nat)(xs:List Nat)(n:Nat)(odd:Bool):
 ∃q∈(row which x xs n odd).pairs,q%2=1:=by
 refine ⟨9,?_,by decide⟩
 cases which <;> simp [row,s1,s2]

theorem sourceHigh (which:Bool)(x:Nat)(xs:List Nat)(n:Nat)(odd:Bool):
 ∃q∈(row which x xs n odd).pairs,9<q:=by
 refine ⟨14,?_,by decide⟩
 cases which <;> simp [row,s1,s2]

theorem targetHigh (x:Nat)(xs:List Nat)(n:Nat)(odd:Bool):
 ∃q∈(target x xs n odd).pairs,9<q:=by
 exact ⟨18,by simp [target,sout],by decide⟩

theorem sourceHead (which:Bool)(x:Nat)(xs:List Nat)(n:Nat)(odd:Bool)(h8:x≤8):
 (row which x xs n odd).pairs.head?≠some 11:=by
 simp [row]
 omega

theorem targetHead (x:Nat)(xs:List Nat)(n:Nat)(odd:Bool):
 (target x xs n odd).pairs.head?≠some 11:=by
 simp [target]
 omega

theorem actual_common {N M:Nat}(x:Nat)(xs:List Nat)(n:Nat)(odd:Bool)
 (hx:0<x)(h8:x≤8)(hl:∀a∈xs,a≤8)
 (hN:Realizes N (row true x xs n odd))(hM:Realizes M (row false x xs n odd)):
 step (step N)=step (step M) ∧
 ¬Palindrome N ∧ ¬Palindrome M ∧
 ¬Palindrome (step N) ∧ ¬Palindrome (step M) ∧
 ¬Palindrome (step (step N)):=by
 have h1:=complete_numeric_step (complete true x xs n odd hx h8 hl) N hN
 have h2:=complete_numeric_step (complete false x xs n odd hx h8 hl) M hM
 exact ⟨same_next h1 h2,
  real_odd_not_palindrome N _ hN (sourceOdd true x xs n odd),
  real_odd_not_palindrome M _ hM (sourceOdd false x xs n odd),
  real_high_head_safe N _ hN (sourceHigh true x xs n odd) (sourceHead true x xs n odd h8),
  real_high_head_safe M _ hM (sourceHigh false x xs n odd) (sourceHead false x xs n odd h8),
  real_high_head_safe (step N) _ h1 (targetHigh x xs n odd) (targetHead x xs n odd)⟩

theorem actual_existence (x:Nat)(xs:List Nat)(n:Nat)(odd:Bool)
 (hx:0<x)(h8:x≤8)(hl:∀a∈xs,a≤8):
 ∃N M:Nat,0<N∧0<M∧Realizes N (row true x xs n odd)∧Realizes M (row false x xs n odd)∧
 step (step N)=step (step M) ∧
 ¬Palindrome N ∧ ¬Palindrome M ∧
 ¬Palindrome (step N) ∧ ¬Palindrome (step M) ∧
 ¬Palindrome (step (step N)):=by
 obtain ⟨N,hNpos,hN⟩:=complete_numeric_realization (complete true x xs n odd hx h8 hl)
 obtain ⟨M,hMpos,hM⟩:=complete_numeric_realization (complete false x xs n odd hx h8 hl)
 exact ⟨N,M,hNpos,hMpos,hN,hM,actual_common x xs n odd hx h8 hl hN hM⟩

#print axioms complete
#print axioms actual_common
#print axioms actual_existence

end Fusion196.MixedDisplacementAlias
