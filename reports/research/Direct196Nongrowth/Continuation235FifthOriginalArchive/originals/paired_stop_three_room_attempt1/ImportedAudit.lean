import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedStopThreeRoom

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedStopThreeRoom
set_option autoImplicit false

example
    (e u : Nat → Nat) (E L k selected pairCount : Nat)
    (hu : Admissible L u) (hL : 3≤L)
    (hU0 : carry u L=0) (hEL : L=E+1)
    (hZero : u 0=1) (hOne : u 1=7) (hTwo : u 2=15)
    (hStop : (let audit_MirroredPairedStop_previous := (k)+2*(pairCount)
  let audit_MirroredPairedStop_stop := audit_MirroredPairedStop_previous+1
  (((e)) (audit_MirroredPairedStop_previous)=8+9*carry ((e)) (((E))-(audit_MirroredPairedStop_previous)) ∧ carry ((e)) ((audit_MirroredPairedStop_previous)+1)=carry ((e)) (((E))-(audit_MirroredPairedStop_previous)) ∧
  carry ((u)) ((audit_MirroredPairedStop_previous)+1)=0 ∧ carry ((u)) (((L))-((audit_MirroredPairedStop_previous)+1))=1 ∧
  carry (nextColumns ((u)) ((L))) ((audit_MirroredPairedStop_previous)+1)=1 ∧
  carry (nextColumns ((u)) ((L))) (((L))-((audit_MirroredPairedStop_previous)+1))=0 ∧
  carry (nextColumns (nextColumns ((u)) ((L))) ((L))) ((audit_MirroredPairedStop_previous)+1)=0 ∧
  carry (nextColumns (nextColumns ((u)) ((L))) ((L))) (((L))-((audit_MirroredPairedStop_previous)+1))=1) ∧
  audit_MirroredPairedStop_stop≤(selected) ∧ audit_MirroredPairedStop_stop+1<(E) ∧ (u) audit_MirroredPairedStop_stop≠9 ∧
  (∀ audit_MirroredPairedStop_r, audit_MirroredPairedStop_r<(pairCount) → (((((e))) ((((k)+2*audit_MirroredPairedStop_r)))=8+9*carry (((e))) ((((E)))-((((k)+2*audit_MirroredPairedStop_r)))) ∧ carry (((e))) (((((k)+2*audit_MirroredPairedStop_r)))+1)=carry (((e))) ((((E)))-((((k)+2*audit_MirroredPairedStop_r)))) ∧
  carry (((u))) (((((k)+2*audit_MirroredPairedStop_r)))+1)=0 ∧ carry (((u))) ((((L)))-(((((k)+2*audit_MirroredPairedStop_r)))+1))=1 ∧
  carry (nextColumns (((u))) (((L)))) (((((k)+2*audit_MirroredPairedStop_r)))+1)=1 ∧
  carry (nextColumns (((u))) (((L)))) ((((L)))-(((((k)+2*audit_MirroredPairedStop_r)))+1))=0 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) (((((k)+2*audit_MirroredPairedStop_r)))+1)=0 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) ((((L)))-(((((k)+2*audit_MirroredPairedStop_r)))+1))=1) ∧ (((k)+2*audit_MirroredPairedStop_r))+2<((E)) ∧ (((k)+2*audit_MirroredPairedStop_r))+2<((selected)) ∧
  (let audit_MirroredPairProfile_p := ((((k)+2*audit_MirroredPairedStop_r)))+1
    let audit_MirroredPairProfile_q := audit_MirroredPairProfile_p+1
    (    let audit_MirroredPairProfile_T := nextColumns (((u))) (((L)))
    let audit_MirroredPairProfile_R := nextColumns audit_MirroredPairProfile_T (((L)))
    let audit_MirroredPairProfile_Q := nextColumns audit_MirroredPairProfile_R (((L)))
    (((u))) audit_MirroredPairProfile_p=9 ∧ audit_MirroredPairProfile_T audit_MirroredPairProfile_p=9 ∧ audit_MirroredPairProfile_R audit_MirroredPairProfile_p=9 ∧ audit_MirroredPairProfile_Q audit_MirroredPairProfile_p=9 ∧
    carry (((u))) ((((L)))-(audit_MirroredPairProfile_p+1))=1 ∧ carry audit_MirroredPairProfile_T ((((L)))-(audit_MirroredPairProfile_p+1))=0 ∧ carry audit_MirroredPairProfile_R ((((L)))-(audit_MirroredPairProfile_p+1))=1 ∧
    carry (((u))) (audit_MirroredPairProfile_p+1)=0 ∧ carry audit_MirroredPairProfile_T (audit_MirroredPairProfile_p+1)=1 ∧ carry audit_MirroredPairProfile_R (audit_MirroredPairProfile_p+1)=0) ∧
    (    carry (((e))) ((((E)))-((((k)+2*audit_MirroredPairedStop_r))))≤1 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_p)≤1 ∧
    carry (((e))) ((((E)))-(audit_MirroredPairProfile_p+1))≤1 ∧ carry (((e))) (audit_MirroredPairProfile_p+1)≤1 ∧
    (((e))) audit_MirroredPairProfile_p+carry (((e))) ((((E)))-audit_MirroredPairProfile_p)=1+10*carry (((e))) (audit_MirroredPairProfile_p+1) ∧
    (((e))) audit_MirroredPairProfile_p=1+9*carry (((e))) ((((E)))-audit_MirroredPairProfile_p) ∧ carry (((e))) (audit_MirroredPairProfile_p+1)=carry (((e))) ((((E)))-audit_MirroredPairProfile_p) ∧
    (((((e))) audit_MirroredPairProfile_p=1 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_p)=0 ∧ carry (((e))) (audit_MirroredPairProfile_p+1)=0) ∨
      ((((e))) audit_MirroredPairProfile_p=10 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_p)=1 ∧ carry (((e))) (audit_MirroredPairProfile_p+1)=1))) ∧
    (    (    let audit_MirroredPairProfile_T := nextColumns (((u))) (((L)))
    let audit_MirroredPairProfile_R := nextColumns audit_MirroredPairProfile_T (((L)))
    let audit_MirroredPairProfile_Q := nextColumns audit_MirroredPairProfile_R (((L)))
    (((u))) audit_MirroredPairProfile_q=9 ∧ audit_MirroredPairProfile_T audit_MirroredPairProfile_q=9 ∧ audit_MirroredPairProfile_R audit_MirroredPairProfile_q=9 ∧ audit_MirroredPairProfile_Q audit_MirroredPairProfile_q=9 ∧
    carry (((u))) ((((L)))-(audit_MirroredPairProfile_q+1))=1 ∧ carry audit_MirroredPairProfile_T ((((L)))-(audit_MirroredPairProfile_q+1))=0 ∧ carry audit_MirroredPairProfile_R ((((L)))-(audit_MirroredPairProfile_q+1))=1 ∧
    carry (((u))) (audit_MirroredPairProfile_q+1)=0 ∧ carry audit_MirroredPairProfile_T (audit_MirroredPairProfile_q+1)=1 ∧ carry audit_MirroredPairProfile_R (audit_MirroredPairProfile_q+1)=0) ∧
    carry (((e))) ((((E)))-(audit_MirroredPairProfile_q-1))≤1 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_q)≤1 ∧
    carry (((e))) ((((E)))-(audit_MirroredPairProfile_q+1))≤1 ∧ carry (((e))) (audit_MirroredPairProfile_q+1)≤1 ∧
    (((u))) audit_MirroredPairProfile_q+carry (((e))) ((((E)))-(audit_MirroredPairProfile_q-1))=output (((e))) audit_MirroredPairProfile_q+1+carry (((e))) ((((E)))-audit_MirroredPairProfile_q) ∧
    (((e))) audit_MirroredPairProfile_q+carry (((e))) ((((E)))-audit_MirroredPairProfile_q)=8+10*carry (((e))) (audit_MirroredPairProfile_q+1) ∧
    (((e))) audit_MirroredPairProfile_q=8+9*carry (((e))) ((((E)))-audit_MirroredPairProfile_q) ∧ carry (((e))) (audit_MirroredPairProfile_q+1)=carry (((e))) ((((E)))-audit_MirroredPairProfile_q) ∧
    (((((e))) audit_MirroredPairProfile_q=8 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_q)=0 ∧ carry (((e))) (audit_MirroredPairProfile_q+1)=0) ∨
      ((((e))) audit_MirroredPairProfile_q=17 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_q)=1 ∧ carry (((e))) (audit_MirroredPairProfile_q+1)=1)))))) ∧
  (∀ audit_MirroredPairedStop_j, (k)<audit_MirroredPairedStop_j → audit_MirroredPairedStop_j<audit_MirroredPairedStop_stop → (let audit_MirroredNinePoint_T := nextColumns ((u)) ((L))
  let audit_MirroredNinePoint_R := nextColumns audit_MirroredNinePoint_T ((L))
  let audit_MirroredNinePoint_Q := nextColumns audit_MirroredNinePoint_R ((L))
  ((u)) (audit_MirroredPairedStop_j)=9 ∧ audit_MirroredNinePoint_T (audit_MirroredPairedStop_j)=9 ∧ audit_MirroredNinePoint_R (audit_MirroredPairedStop_j)=9 ∧ audit_MirroredNinePoint_Q (audit_MirroredPairedStop_j)=9 ∧
  carry ((u)) (((L))-((audit_MirroredPairedStop_j)+1))=1 ∧ carry audit_MirroredNinePoint_T (((L))-((audit_MirroredPairedStop_j)+1))=0 ∧
  carry audit_MirroredNinePoint_R (((L))-((audit_MirroredPairedStop_j)+1))=1 ∧
  carry ((u)) ((audit_MirroredPairedStop_j)+1)=0 ∧ carry audit_MirroredNinePoint_T ((audit_MirroredPairedStop_j)+1)=1 ∧ carry audit_MirroredNinePoint_R ((audit_MirroredPairedStop_j)+1)=0)) ∧
  ((audit_MirroredPairedStop_stop<(selected) ∧ MirroredThirdRow (u) (L) audit_MirroredPairedStop_stop=9) ∨
    (audit_MirroredPairedStop_stop=(selected) ∧
      (MirroredThirdRow (u) (L) audit_MirroredPairedStop_stop=10 ∨
       MirroredThirdRow (u) (L) audit_MirroredPairedStop_stop=11 ∨ MirroredThirdRow (u) (L) audit_MirroredPairedStop_stop=14))))) :
    (let audit_MirroredPairedStop_previous := (k)+2*(pairCount)
  let audit_MirroredPairedStop_stop := audit_MirroredPairedStop_previous+1
  (((e)) (audit_MirroredPairedStop_previous)=8+9*carry ((e)) (((E))-(audit_MirroredPairedStop_previous)) ∧ carry ((e)) ((audit_MirroredPairedStop_previous)+1)=carry ((e)) (((E))-(audit_MirroredPairedStop_previous)) ∧
  carry ((u)) ((audit_MirroredPairedStop_previous)+1)=0 ∧ carry ((u)) (((L))-((audit_MirroredPairedStop_previous)+1))=1 ∧
  carry (nextColumns ((u)) ((L))) ((audit_MirroredPairedStop_previous)+1)=1 ∧
  carry (nextColumns ((u)) ((L))) (((L))-((audit_MirroredPairedStop_previous)+1))=0 ∧
  carry (nextColumns (nextColumns ((u)) ((L))) ((L))) ((audit_MirroredPairedStop_previous)+1)=0 ∧
  carry (nextColumns (nextColumns ((u)) ((L))) ((L))) (((L))-((audit_MirroredPairedStop_previous)+1))=1) ∧
  audit_MirroredPairedStop_stop≤(selected) ∧ audit_MirroredPairedStop_stop+1<(E) ∧ (u) audit_MirroredPairedStop_stop≠9 ∧
  (∀ audit_MirroredPairedStop_r, audit_MirroredPairedStop_r<(pairCount) → (((((e))) ((((k)+2*audit_MirroredPairedStop_r)))=8+9*carry (((e))) ((((E)))-((((k)+2*audit_MirroredPairedStop_r)))) ∧ carry (((e))) (((((k)+2*audit_MirroredPairedStop_r)))+1)=carry (((e))) ((((E)))-((((k)+2*audit_MirroredPairedStop_r)))) ∧
  carry (((u))) (((((k)+2*audit_MirroredPairedStop_r)))+1)=0 ∧ carry (((u))) ((((L)))-(((((k)+2*audit_MirroredPairedStop_r)))+1))=1 ∧
  carry (nextColumns (((u))) (((L)))) (((((k)+2*audit_MirroredPairedStop_r)))+1)=1 ∧
  carry (nextColumns (((u))) (((L)))) ((((L)))-(((((k)+2*audit_MirroredPairedStop_r)))+1))=0 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) (((((k)+2*audit_MirroredPairedStop_r)))+1)=0 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) ((((L)))-(((((k)+2*audit_MirroredPairedStop_r)))+1))=1) ∧ (((k)+2*audit_MirroredPairedStop_r))+2<((E)) ∧ (((k)+2*audit_MirroredPairedStop_r))+2<((selected)) ∧
  (let audit_MirroredPairProfile_p := ((((k)+2*audit_MirroredPairedStop_r)))+1
    let audit_MirroredPairProfile_q := audit_MirroredPairProfile_p+1
    (    let audit_MirroredPairProfile_T := nextColumns (((u))) (((L)))
    let audit_MirroredPairProfile_R := nextColumns audit_MirroredPairProfile_T (((L)))
    let audit_MirroredPairProfile_Q := nextColumns audit_MirroredPairProfile_R (((L)))
    (((u))) audit_MirroredPairProfile_p=9 ∧ audit_MirroredPairProfile_T audit_MirroredPairProfile_p=9 ∧ audit_MirroredPairProfile_R audit_MirroredPairProfile_p=9 ∧ audit_MirroredPairProfile_Q audit_MirroredPairProfile_p=9 ∧
    carry (((u))) ((((L)))-(audit_MirroredPairProfile_p+1))=1 ∧ carry audit_MirroredPairProfile_T ((((L)))-(audit_MirroredPairProfile_p+1))=0 ∧ carry audit_MirroredPairProfile_R ((((L)))-(audit_MirroredPairProfile_p+1))=1 ∧
    carry (((u))) (audit_MirroredPairProfile_p+1)=0 ∧ carry audit_MirroredPairProfile_T (audit_MirroredPairProfile_p+1)=1 ∧ carry audit_MirroredPairProfile_R (audit_MirroredPairProfile_p+1)=0) ∧
    (    carry (((e))) ((((E)))-((((k)+2*audit_MirroredPairedStop_r))))≤1 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_p)≤1 ∧
    carry (((e))) ((((E)))-(audit_MirroredPairProfile_p+1))≤1 ∧ carry (((e))) (audit_MirroredPairProfile_p+1)≤1 ∧
    (((e))) audit_MirroredPairProfile_p+carry (((e))) ((((E)))-audit_MirroredPairProfile_p)=1+10*carry (((e))) (audit_MirroredPairProfile_p+1) ∧
    (((e))) audit_MirroredPairProfile_p=1+9*carry (((e))) ((((E)))-audit_MirroredPairProfile_p) ∧ carry (((e))) (audit_MirroredPairProfile_p+1)=carry (((e))) ((((E)))-audit_MirroredPairProfile_p) ∧
    (((((e))) audit_MirroredPairProfile_p=1 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_p)=0 ∧ carry (((e))) (audit_MirroredPairProfile_p+1)=0) ∨
      ((((e))) audit_MirroredPairProfile_p=10 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_p)=1 ∧ carry (((e))) (audit_MirroredPairProfile_p+1)=1))) ∧
    (    (    let audit_MirroredPairProfile_T := nextColumns (((u))) (((L)))
    let audit_MirroredPairProfile_R := nextColumns audit_MirroredPairProfile_T (((L)))
    let audit_MirroredPairProfile_Q := nextColumns audit_MirroredPairProfile_R (((L)))
    (((u))) audit_MirroredPairProfile_q=9 ∧ audit_MirroredPairProfile_T audit_MirroredPairProfile_q=9 ∧ audit_MirroredPairProfile_R audit_MirroredPairProfile_q=9 ∧ audit_MirroredPairProfile_Q audit_MirroredPairProfile_q=9 ∧
    carry (((u))) ((((L)))-(audit_MirroredPairProfile_q+1))=1 ∧ carry audit_MirroredPairProfile_T ((((L)))-(audit_MirroredPairProfile_q+1))=0 ∧ carry audit_MirroredPairProfile_R ((((L)))-(audit_MirroredPairProfile_q+1))=1 ∧
    carry (((u))) (audit_MirroredPairProfile_q+1)=0 ∧ carry audit_MirroredPairProfile_T (audit_MirroredPairProfile_q+1)=1 ∧ carry audit_MirroredPairProfile_R (audit_MirroredPairProfile_q+1)=0) ∧
    carry (((e))) ((((E)))-(audit_MirroredPairProfile_q-1))≤1 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_q)≤1 ∧
    carry (((e))) ((((E)))-(audit_MirroredPairProfile_q+1))≤1 ∧ carry (((e))) (audit_MirroredPairProfile_q+1)≤1 ∧
    (((u))) audit_MirroredPairProfile_q+carry (((e))) ((((E)))-(audit_MirroredPairProfile_q-1))=output (((e))) audit_MirroredPairProfile_q+1+carry (((e))) ((((E)))-audit_MirroredPairProfile_q) ∧
    (((e))) audit_MirroredPairProfile_q+carry (((e))) ((((E)))-audit_MirroredPairProfile_q)=8+10*carry (((e))) (audit_MirroredPairProfile_q+1) ∧
    (((e))) audit_MirroredPairProfile_q=8+9*carry (((e))) ((((E)))-audit_MirroredPairProfile_q) ∧ carry (((e))) (audit_MirroredPairProfile_q+1)=carry (((e))) ((((E)))-audit_MirroredPairProfile_q) ∧
    (((((e))) audit_MirroredPairProfile_q=8 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_q)=0 ∧ carry (((e))) (audit_MirroredPairProfile_q+1)=0) ∨
      ((((e))) audit_MirroredPairProfile_q=17 ∧ carry (((e))) ((((E)))-audit_MirroredPairProfile_q)=1 ∧ carry (((e))) (audit_MirroredPairProfile_q+1)=1)))))) ∧
  (∀ audit_MirroredPairedStop_j, (k)<audit_MirroredPairedStop_j → audit_MirroredPairedStop_j<audit_MirroredPairedStop_stop → (let audit_MirroredNinePoint_T := nextColumns ((u)) ((L))
  let audit_MirroredNinePoint_R := nextColumns audit_MirroredNinePoint_T ((L))
  let audit_MirroredNinePoint_Q := nextColumns audit_MirroredNinePoint_R ((L))
  ((u)) (audit_MirroredPairedStop_j)=9 ∧ audit_MirroredNinePoint_T (audit_MirroredPairedStop_j)=9 ∧ audit_MirroredNinePoint_R (audit_MirroredPairedStop_j)=9 ∧ audit_MirroredNinePoint_Q (audit_MirroredPairedStop_j)=9 ∧
  carry ((u)) (((L))-((audit_MirroredPairedStop_j)+1))=1 ∧ carry audit_MirroredNinePoint_T (((L))-((audit_MirroredPairedStop_j)+1))=0 ∧
  carry audit_MirroredNinePoint_R (((L))-((audit_MirroredPairedStop_j)+1))=1 ∧
  carry ((u)) ((audit_MirroredPairedStop_j)+1)=0 ∧ carry audit_MirroredNinePoint_T ((audit_MirroredPairedStop_j)+1)=1 ∧ carry audit_MirroredNinePoint_R ((audit_MirroredPairedStop_j)+1)=0)) ∧
  ((audit_MirroredPairedStop_stop<(selected) ∧ MirroredThirdRow (u) (L) audit_MirroredPairedStop_stop=9) ∨
    (audit_MirroredPairedStop_stop=(selected) ∧
      (MirroredThirdRow (u) (L) audit_MirroredPairedStop_stop=10 ∨
       MirroredThirdRow (u) (L) audit_MirroredPairedStop_stop=11 ∨ MirroredThirdRow (u) (L) audit_MirroredPairedStop_stop=14)))) ∧
    (k+2*pairCount+1)+2<E := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedStopThreeRoom.paired_stop_two_successors_below_ancestor e u E L k selected pairCount hu hL hU0 hEL hZero hOne hTwo hStop

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedStopThreeRoom.paired_stop_two_successors_below_ancestor
