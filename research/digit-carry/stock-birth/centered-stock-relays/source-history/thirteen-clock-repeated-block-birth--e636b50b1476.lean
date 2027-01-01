import ThirteenClockEightStockBirth

namespace Fusion196.ThirteenClockRepeatedBlockBirth
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase check_sound repeat_column)
open Fusion196.MultiwallCutMacro Fusion196.ThirteenClockEightStockBirth Fusion196.FoldedAliasHitTime Lychrel196
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def pre (t a:Nat):List Nat:=
  segment (phase t) 0 53++List.replicate a (qAt (phase t) 53)++segment (phase t) 53 110

def block (t:Nat)(x:Quad):List Nat:=
  List.replicate x.a (qAt (phase t) 110)++segment (phase t) 110 170++
  List.replicate x.b (qAt (phase t) 170)++segment (phase t) 170 225++
  List.replicate x.c (qAt (phase t) 225)++segment (phase t) 225 285++
  List.replicate x.d (qAt (phase t) 285)++segment (phase t) 285 340

def middle (t:Nat)(xs:List Quad):List Nat:=(xs.map (block t)).flatten

def tail (t b c d:Nat):List Nat:=
  List.replicate b (qAt (phase t) 340)++segment (phase t) 340 400++
  List.replicate c (qAt (phase t) 400)++segment (phase t) 400 455++
  List.replicate d (qAt (phase t) 455)++(raw (phase t)).drop 455

def tailOut (t b c d:Nat):List Nat:=
  List.replicate b (qAt (phase (t+1)) 340)++segment (phase (t+1)) 340 400++
  List.replicate c (qAt (phase (t+1)) 400)++segment (phase (t+1)) 400 455++
  List.replicate d (qAt (phase (t+1)) 455)++
  ((raw (phase (t+1))).take (raw (phase t)).length).drop 455

def row (t a:Nat)(xs:List Quad)(b c d:Nat):Word:=
  ⟨pre t a++middle t xs++tail t b c d,(phase t).center⟩

theorem full_join_finite : ∀ t:Fin 13, state (phase t) 110=state (phase t) 340:=by decide +kernel

theorem full_join (t:Nat)(ht:t<13):state (phase t) 110=state (phase t) 340:=
  full_join_finite ⟨t,ht⟩

theorem phase_valid (t:Nat)(ht:t<13):Valid (phase t) (phase (t+1)) cuts:=by
  have hh:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8∨t=9∨t=10∨t=11∨t=12:=by omega
  rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12
  · rw [h0];exact valid0
  · rw [h1];exact valid1
  · rw [h2];exact valid2
  · rw [h3];exact valid3
  · rw [h4];exact valid4
  · rw [h5];exact valid5
  · rw [h6];exact valid6
  · rw [h7];exact valid7
  · rw [h8];exact valid8
  · rw [h9];exact valid9
  · rw [h10];exact valid10
  · rw [h11];exact valid11
  · rw [h12];exact valid12

theorem physical_parts (t a b c d:Nat)(x:Quad)(ht:t<13):
    Walk (initial (phase t).g) (state (phase t) 110) (pre t a) (pre (t+1) a) ∧
    Walk (state (phase t) 110) (state (phase t) 340) (block t x) (block (t+1) x) ∧
    Walk (state (phase t) 340) (endState (phase t)) (tail t b c d) (tailOut t b c d) ∧
    tailOut t b c d++extra (phase t)=tail (t+1) b c d:=by
  obtain ⟨_,hK,_,_⟩:=phase_valid t ht
  simp only [cuts,CutCheck] at hK
  obtain ⟨h0,l0,e0,hK⟩:=hK
  obtain ⟨h1,l1,e1,hK⟩:=hK
  obtain ⟨h2,l2,e2,hK⟩:=hK
  obtain ⟨h3,l3,e3,hK⟩:=hK
  obtain ⟨h4,l4,e4,hK⟩:=hK
  obtain ⟨h5,l5,e5,hK⟩:=hK
  obtain ⟨h6,l6,e6,hK⟩:=hK
  obtain ⟨h7,l7,e7,hK⟩:=hK
  obtain ⟨h8,hEnd⟩:=hK
  have w0:=check_sound _ _ _ _ _ h0
  have w1:=check_sound _ _ _ _ _ h1
  have w2:=check_sound _ _ _ _ _ h2
  have w3:=check_sound _ _ _ _ _ h3
  have w4:=check_sound _ _ _ _ _ h4
  have w5:=check_sound _ _ _ _ _ h5
  have w6:=check_sound _ _ _ _ _ h6
  have w7:=check_sound _ _ _ _ _ h7
  have w8:=check_sound _ _ _ _ _ h8
  have k0:=repeat_column _ _ _ a l0 e0
  have k1:=repeat_column _ _ _ x.a l1 e1
  have k2:=repeat_column _ _ _ x.b l2 e2
  have k3:=repeat_column _ _ _ x.c l3 e3
  have k4:=repeat_column _ _ _ x.d l4 e4
  have k5:=repeat_column _ _ _ b l5 e5
  have k6:=repeat_column _ _ _ c l6 e6
  have k7:=repeat_column _ _ _ d l7 e7
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [pre,List.append_assoc] using appendWalk (appendWalk w0 k0) w1
  · simpa only [block,List.append_assoc] using appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk k1 w2) k2) w3) k3) w4) k4) w5
  · simpa only [tail,tailOut,List.append_assoc] using appendWalk (appendWalk (appendWalk (appendWalk (appendWalk k5 w6) k6) w7) k7) w8
  · simp only [tail,tailOut,List.append_assoc,hEnd]

theorem middleWalk (t:Nat)(xs:List Quad)(ht:t<13):
    Walk (state (phase t) 110) (state (phase t) 110) (middle t xs) (middle (t+1) xs):=by
  induction xs with
  | nil=>exact Walk.nil _
  | cons x xs ih=>
    have h:Walk (state (phase t) 110) (state (phase t) 340) (block t x) (block (t+1) x):=(physical_parts t 0 0 0 0 x ht).2.1
    rw [←full_join t ht] at h
    simpa [middle] using appendWalk h ih

theorem all_steps (t a:Nat)(xs:List Quad)(b c d:Nat)(ht:t<13):
    CompleteStep (row t a xs b c d) (row (t+1) a xs b c d):=by
  obtain ⟨hg,_,hT,hC⟩:=phase_valid t ht
  obtain ⟨hP,_,hS,hEnd⟩:=physical_parts t a b c d ⟨0,0,0,0⟩ ht
  rw [←full_join t ht] at hS
  have hM:=middleWalk t xs ht
  refine ⟨(phase t).g,endState (phase t),_,hg,appendWalk (appendWalk hP hM) hS,hT,?_,hC⟩
  unfold extra at hEnd
  simp only [row,List.append_assoc,hEnd]

theorem target_pre (a:Nat):
    pre 13 a=Fusion196.NestedIndependentTimer.A++List.replicate (4+a) 9++Fusion196.NestedIndependentTimer.W:=by
  have h0:segment (phase 13) 0 53=Fusion196.NestedIndependentTimer.A:=by decide +kernel
  have h1:segment (phase 13) 53 110=List.replicate 4 9++Fusion196.NestedIndependentTimer.W:=by decide +kernel
  have hx:qAt (phase 13) 53=9:=by decide +kernel
  rw [pre,h0,h1,hx]
  simp only [List.append_assoc,Fusion196.SingletonRelay.repJoin]
  rw [show a+4=4+a by omega]

theorem target_block (x:Quad):
    block 13 x=List.replicate (7+x.a) 18++Fusion196.NestedIndependentTimer.R++
      List.replicate (2+x.b) 9++Fusion196.NestedIndependentTimer.C++
      List.replicate (7+x.c) 0++Fusion196.NestedIndependentTimer.A++
      List.replicate (2+x.d) 9++Fusion196.NestedIndependentTimer.W:=by
  have h0:segment (phase 13) 110 170=List.replicate 7 18++Fusion196.NestedIndependentTimer.R:=by decide +kernel
  have h1:segment (phase 13) 170 225=List.replicate 2 9++Fusion196.NestedIndependentTimer.C:=by decide +kernel
  have h2:segment (phase 13) 225 285=List.replicate 7 0++Fusion196.NestedIndependentTimer.A:=by decide +kernel
  have h3:segment (phase 13) 285 340=List.replicate 2 9++Fusion196.NestedIndependentTimer.W:=by decide +kernel
  have hx0:qAt (phase 13) 110=18:=by decide +kernel
  have hx1:qAt (phase 13) 170=9:=by decide +kernel
  have hx2:qAt (phase 13) 225=0:=by decide +kernel
  have hx3:qAt (phase 13) 285=9:=by decide +kernel
  rw [block,h0,h1,h2,h3,hx0,hx1,hx2,hx3]
  simp only [List.append_assoc,Fusion196.SingletonRelay.repJoin]
  rw [show x.a+7=7+x.a by omega,show x.b+2=2+x.b by omega,
      show x.c+7=7+x.c by omega,show x.d+2=2+x.d by omega]

theorem target_tail (b c d:Nat):
    tail 13 b c d=List.replicate (7+b) 18++Fusion196.NestedIndependentTimer.R++
      List.replicate (2+c) 9++Fusion196.NestedIndependentTimer.C++List.replicate (4+d) 0:=by
  have h0:segment (phase 13) 340 400=List.replicate 7 18++Fusion196.NestedIndependentTimer.R:=by decide +kernel
  have h1:segment (phase 13) 400 455=List.replicate 2 9++Fusion196.NestedIndependentTimer.C:=by decide +kernel
  have h2:(raw (phase 13)).drop 455=List.replicate 4 0:=by decide +kernel
  have hx0:qAt (phase 13) 340=18:=by decide +kernel
  have hx1:qAt (phase 13) 400=9:=by decide +kernel
  have hx2:qAt (phase 13) 455=0:=by decide +kernel
  rw [tail,h0,h1,h2,hx0,hx1,hx2]
  simp only [List.append_assoc,Fusion196.SingletonRelay.repJoin]
  rw [←Fusion196.MultiwallRecharge.repSum,show b+7=7+b by omega,show c+2=2+c by omega,show d+4=4+d by omega]

private theorem preLen (a:Nat):(pre 0 a).length=(pre 13 a).length:=by
  unfold pre
  simp only [List.length_append,List.length_replicate]
  have h0:(segment (phase 0) 0 53).length=(segment (phase 13) 0 53).length:=by decide +kernel
  have h1:(segment (phase 0) 53 110).length=(segment (phase 13) 53 110).length:=by decide +kernel
  rw [h0,h1]

private theorem blockLen (x:Quad):(block 0 x).length=(block 13 x).length:=by
  unfold block
  simp only [List.length_append,List.length_replicate]
  have h0:(segment (phase 0) 110 170).length=(segment (phase 13) 110 170).length:=by decide +kernel
  have h1:(segment (phase 0) 170 225).length=(segment (phase 13) 170 225).length:=by decide +kernel
  have h2:(segment (phase 0) 225 285).length=(segment (phase 13) 225 285).length:=by decide +kernel
  have h3:(segment (phase 0) 285 340).length=(segment (phase 13) 285 340).length:=by decide +kernel
  rw [h0,h1,h2,h3]

private theorem middleLen (xs:List Quad):(middle 0 xs).length=(middle 13 xs).length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change (block 0 x++middle 0 xs).length=(block 13 x++middle 13 xs).length
    simp only [List.length_append,blockLen,ih]

private theorem tailLen (b c d:Nat):(tail 0 b c d).length+2=(tail 13 b c d).length:=by
  unfold tail
  simp only [List.length_append,List.length_replicate]
  have h0:(segment (phase 0) 340 400).length=(segment (phase 13) 340 400).length:=by decide +kernel
  have h1:(segment (phase 0) 400 455).length=(segment (phase 13) 400 455).length:=by decide +kernel
  have h2:((raw (phase 0)).drop 455).length+2=((raw (phase 13)).drop 455).length:=by decide +kernel
  omega

theorem width_delta (a:Nat)(xs:List Quad)(b c d:Nat):
    width (row 0 a xs b c d)+4=width (row 13 a xs b c d):=by
  unfold width
  simp only [row,List.length_append]
  have hC:(phase 0).center.toList.length=(phase 13).center.toList.length:=by decide +kernel
  rw [hC,preLen,middleLen]
  have h:=tailLen b c d
  omega

private theorem odd_prefix_finite : ∀ t:Fin 14, (segment (phase t) 0 53).any (fun x=>x%2==1)=true:=by decide +kernel

theorem odd_row (t a:Nat)(xs:List Quad)(b c d:Nat)(ht:t≤13):
    ∃x∈(row t a xs b c d).pairs,x%2=1:=by
  have h:=odd_prefix_finite ⟨t,by omega⟩
  obtain ⟨x,hx,hodd⟩:=List.any_eq_true.mp h
  refine ⟨x,?_,of_decide_eq_true hodd⟩
  unfold row pre
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
    (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx)))))))

theorem sourceReal (a:Nat)(xs:List Quad)(b c d n:Nat)(h0:Realizes n (row 0 a xs b c d)):
    ∀t,t≤13→Realizes (orbit n t) (row t a xs b c d):=by
  intro t
  induction t with
  | zero=>intro _;exact h0
  | succ t ih=>intro ht;exact complete_numeric_step (all_steps t a xs b c d (by omega)) _ (ih (by omega))

theorem earlier_birth (a:Nat)(xs:List Quad)(b c d m:Nat)(hm:Realizes m (row 13 a xs b c d)):
    ∃n,0<n ∧ Realizes n (row 0 a xs b c d) ∧
      width (row 0 a xs b c d)+4=width (row 13 a xs b c d) ∧
      orbit n 14=orbit m 1 ∧ ∀j,FirstHit m j→FirstHit n (j+13):=by
  obtain ⟨n,hn,h0⟩:=complete_numeric_realization (all_steps 0 a xs b c d (by decide))
  have hS:=sourceReal a xs b c d n h0
  have hEq:orbit n 14=orbit m 1:=Fusion196.FoldedAliasHitTime.same_next (hS 13 (by decide)) hm
  refine ⟨n,hn,h0,width_delta _ _ _ _ _,hEq,?_⟩
  intro j hh
  have hb:1≤j:=by
    by_cases hlt:j<1
    · have hz:j=0:=by omega
      subst j
      have hp:=real_odd_not_palindrome _ _ hm (odd_row 13 a xs b c d (by decide))
      exact False.elim (hp hh.1)
    · omega
  have hN:∀i,i<14→¬Palindrome (orbit n i):=fun i hi=>real_odd_not_palindrome _ _ (hS i (by omega)) (odd_row i a xs b c d (by omega))
  have hK:=Fusion196.FoldedAliasHitTime.common_future_hit hEq hN hh hb
  rw [show 14+(j-1)=j+13 by omega] at hK
  exact hK

#print axioms target_pre
#print axioms target_block
#print axioms target_tail
#print axioms width_delta
#print axioms earlier_birth
#print axioms full_join
#print axioms physical_parts
#print axioms all_steps
end Fusion196.ThirteenClockRepeatedBlockBirth
