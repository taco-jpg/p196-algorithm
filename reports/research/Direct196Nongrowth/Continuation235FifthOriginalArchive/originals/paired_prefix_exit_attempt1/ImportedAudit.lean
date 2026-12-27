import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedPrefixExit

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedPrefixExit
set_option autoImplicit false

example
    (e u : Nat → Nat) (E L start k selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hFrame : ((e) (k)=8+9*carry (e) ((E)-(k)) ∧ carry (e) ((k)+1)=carry (e) ((E)-(k)) ∧
  carry (u) ((k)+1)=0 ∧ carry (u) ((L)-((k)+1))=1 ∧
  carry (nextColumns (u) (L)) ((k)+1)=1 ∧
  carry (nextColumns (u) (L)) ((L)-((k)+1))=0 ∧
  carry (nextColumns (nextColumns (u) (L)) (L)) ((k)+1)=0 ∧
  carry (nextColumns (nextColumns (u) (L)) (L)) ((L)-((k)+1))=1))
    (hStart : start≤k+1) (hBefore : k+1≤selected)
    (hSelected : ((start)≤(selected) ∧ (selected)<(L) ∧
  (MirroredThirdRow (u) (L) (selected)=10 ∨
    MirroredThirdRow (u) (L) (selected)=11 ∨ MirroredThirdRow (u) (L) (selected)=14) ∧
  (∀ audit_MirroredSelectedPrefix_j, (start)≤audit_MirroredSelectedPrefix_j → audit_MirroredSelectedPrefix_j<(selected) → MirroredThirdRow (u) (L) audit_MirroredSelectedPrefix_j=9))) :
    ((start)≤(selected) ∧ (selected)<(L) ∧
  (MirroredThirdRow (u) (L) (selected)=10 ∨
    MirroredThirdRow (u) (L) (selected)=11 ∨ MirroredThirdRow (u) (L) (selected)=14) ∧
  (∀ audit_MirroredSelectedPrefix_j, (start)≤audit_MirroredSelectedPrefix_j → audit_MirroredSelectedPrefix_j<(selected) → MirroredThirdRow (u) (L) audit_MirroredSelectedPrefix_j=9)) ∧
    ∃ n, (let audit_MirroredPairedStop_previous := (k)+2*(n)
  let audit_MirroredPairedStop_stop := audit_MirroredPairedStop_previous+1
  (((e)) (audit_MirroredPairedStop_previous)=8+9*carry ((e)) (((E))-(audit_MirroredPairedStop_previous)) ∧ carry ((e)) ((audit_MirroredPairedStop_previous)+1)=carry ((e)) (((E))-(audit_MirroredPairedStop_previous)) ∧
  carry ((u)) ((audit_MirroredPairedStop_previous)+1)=0 ∧ carry ((u)) (((L))-((audit_MirroredPairedStop_previous)+1))=1 ∧
  carry (nextColumns ((u)) ((L))) ((audit_MirroredPairedStop_previous)+1)=1 ∧
  carry (nextColumns ((u)) ((L))) (((L))-((audit_MirroredPairedStop_previous)+1))=0 ∧
  carry (nextColumns (nextColumns ((u)) ((L))) ((L))) ((audit_MirroredPairedStop_previous)+1)=0 ∧
  carry (nextColumns (nextColumns ((u)) ((L))) ((L))) (((L))-((audit_MirroredPairedStop_previous)+1))=1) ∧
  audit_MirroredPairedStop_stop≤(selected) ∧ audit_MirroredPairedStop_stop+1<(E) ∧ (u) audit_MirroredPairedStop_stop≠9 ∧
  (∀ audit_MirroredPairedStop_r, audit_MirroredPairedStop_r<(n) → (((((e))) ((((k)+2*audit_MirroredPairedStop_r)))=8+9*carry (((e))) ((((E)))-((((k)+2*audit_MirroredPairedStop_r)))) ∧ carry (((e))) (((((k)+2*audit_MirroredPairedStop_r)))+1)=carry (((e))) ((((E)))-((((k)+2*audit_MirroredPairedStop_r)))) ∧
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
       MirroredThirdRow (u) (L) audit_MirroredPairedStop_stop=11 ∨ MirroredThirdRow (u) (L) audit_MirroredPairedStop_stop=14)))) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedPrefixExit.mirrored_paired_first_non_nine_from_prefix e u E L start k selected he hu hLE heg heu hU0 hT0 hR0 hTTwo hFrame hStart hBefore hSelected

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedPrefixExit.mirrored_paired_first_non_nine_from_prefix
