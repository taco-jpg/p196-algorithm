private theorem nine_fourteen_two_eighteens_impossible
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L+1) (nextColumns q L))
    (room : i+3<L) (hg : carry q L=1)
    (hcB : carry (nextColumns q L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ s,s<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) s≤9)
    (qNine : q i=9) (qLow : carry q i=1)
    (qFourteen : q (i+1)=14)
    (qEighteen : q (i+2)=18) (qAgain : q (i+3)=18) : False := by
  let j := i+1
  let k := i+2
  let z := i+3
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hcB
  change carry C (L+1)=0 at hcC
  change (∀ s,s<L+1 → nextColumns C (L+1) s≤9) at hsmall
  change q j=14 at qFourteen
  change q k=18 at qEighteen
  change q z=18 at qAgain
  have jk : j+1=k := by omega
  have kz : k+1=z := by omega
  have jL : j<L := by omega
  have kL : k<L := by omega
  have zL : z<L := by omega
  have lowJ : carry q j=1 := by
    have step := row_low q i
    change carry q j=(q i+carry q i)/10 at step
    simpa only [qNine,qLow,Nat.reduceAdd,Nat.reduceDiv] using step
  have lowK : carry q k=1 := by
    have step := row_low q j
    rw [jk] at step
    simpa only [qFourteen,lowJ,Nat.reduceAdd,Nat.reduceDiv] using step
  have lowZ : carry q z=1 := by
    have step := row_low q k
    rw [kz] at step
    simpa only [qEighteen,lowK,Nat.reduceAdd,Nat.reduceDiv] using step
  have backJ : carry q (L-j)=1 := by
    have step := row_high q L j hq jL
    have bit := row_bit q L (L-(j+1)) hq (Nat.sub_le _ _)
    rw [qFourteen] at step
    omega
  have backK : carry q (L-k)=1 := by
    have step := row_high q L k hq kL
    have bit := row_bit q L (L-(k+1)) hq (Nat.sub_le _ _)
    rw [qEighteen] at step
    omega
  have backZ : carry q (L-z)=1 := by
    have step := row_high q L z hq zL
    have bit := row_bit q L (L-(z+1)) hq (Nat.sub_le _ _)
    rw [qAgain] at step
    omega
  have bJ : B j=5 := by
    have step := row_grow q L i hq jL hg
    change B j=(q j+carry q j)%10+(q i+carry q (L-j))%10 at step
    simpa only [qFourteen,lowJ,qNine,backJ,Nat.reduceAdd,Nat.reduceMod] using step
  have bK : B k=14 := by
    have step := row_grow q L j hq (by omega) hg
    rw [jk] at step
    change B k=(q k+carry q k)%10+(q j+carry q (L-k))%10 at step
    simpa only [qEighteen,lowK,qFourteen,backK,Nat.reduceAdd,Nat.reduceMod] using step
  have bZ : B z=18 := by
    have step := row_grow q L k hq (by omega) hg
    rw [kz] at step
    change B z=(q z+carry q z)%10+(q k+carry q (L-z))%10 at step
    simpa only [qAgain,lowZ,qEighteen,backZ,Nat.reduceAdd,Nat.reduceMod] using step
  have bLowK : carry B k=0 := by
    have bit := row_bit B (L+1) j hB (by omega)
    have small : B j+carry B j<10 := by omega
    have step := row_low B j
    rw [jk,Nat.div_eq_of_lt small] at step
    exact step
  have bLowZ : carry B z=1 := by
    have step := row_low B k
    rw [kz] at step
    simpa only [bK,bLowK,Nat.reduceAdd,Nat.reduceDiv] using step
  let e := carry B ((L+1)-(z+1))
  have eBit : e≤1 := row_bit B (L+1) ((L+1)-(z+1)) hB (Nat.sub_le _ _)
  have eMod : (18+e)%10=8+e := by omega
  have cZ : C z=17+e := by
    have step := row_ng B (L+1) z hB (by omega) hcB
    change C z=(B z+carry B z)%10+(B z+e)%10 at step
    simpa only [bZ,bLowZ,Nat.reduceAdd,Nat.reduceMod,eMod,Nat.add_assoc] using step
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hcB,if_true] using
      NormalizationBridge.admissible_next B (L+1) hB
  have lowBit := row_bit C (L+1) z hC (by omega)
  have backBit := row_bit C (L+1) ((L+1)-(z+1)) hC (Nat.sub_le _ _)
  have lowDiv : (C z+carry C z)/10=1 := by omega
  have backDiv : (C z+carry C ((L+1)-(z+1)))/10=1 := by omega
  have lowMod := Nat.mod_add_div (C z+carry C z) 10
  have backMod := Nat.mod_add_div (C z+carry C ((L+1)-(z+1))) 10
  rw [lowDiv] at lowMod
  rw [backDiv] at backMod
  have emitted := row_ng C (L+1) z hC (by omega) hcC
  have small := hsmall z (by omega)
  omega
