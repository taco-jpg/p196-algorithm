import OneEightLow111LowerReturn

namespace P196.Research.OneEightLow111FifteenFourteenBoundedReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   SAME matched-six U15/T11/R4 with current Q9 and next Q14 reaches
   a positive matched base1,2,or5 within two columns after its Upper/U16 row.
   All reflected bits remain actual. The base5 modulo-wrap case is retained.
   Only the accepted LowerReturn import cone is used; no 207/209 native
   admission is assumed by this generic core. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem room_after_nonhead (P : Nat → Nat) (W j : Nat)
    (hP : Admissible W P) (hj : j<W) (hhead : P 0=10) (hne : P j≠10) :
    j+1<W := by
  by_cases room : j+1<W
  · exact room
  · have terminal : W=j+1 := by omega
    have reflection := hP.2.2.2.1 j hj
    have index : W-1-j=0 := by omega
    rw [index,hhead] at reflection
    exact False.elim (hne reflection)

private theorem fourteen_scalar (u t r a b c : Nat)
    (_uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=0)
    (tEmission : t=(u+1)%10+(u+a)%10)
    (rEmission : r=(t+1)%10+(t+b)%10)
    (qFourteen : r%10+(r+c)%10=14) :
    u=16 ∧ t=13 ∧ r=7 ∧ a=0 ∧ b=0 ∧ c=0 := by
  have uLower : 9≤u := by omega
  have tLower : 9≤t := by omega
  have notNine : u≠9 := by
    intro nine
    have aOne : a=1 := by omega
    have tZero : t=0 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using tEmission
    omega
  have uAtLeastTen : 10≤u := by omega
  have uLowDiv : (u+1)/10=1 := by omega
  have leftU := Nat.mod_add_div (u+1) 10
  have rightU := Nat.mod_add_div (u+a) 10
  rw [uLowDiv] at leftU
  rw [uHigh] at rightU
  have tBalance : t+20=2*u+1+a := by omega
  have tBound : t≤18 := by omega
  have tLowDiv : (t+1)/10=1 := by omega
  have leftT := Nat.mod_add_div (t+1) 10
  have rightT := Nat.mod_add_div (t+b) 10
  rw [tLowDiv] at leftT
  rw [tHigh] at rightT
  have rBalance : r+20=2*t+1+b := by omega
  have rSmall : r<10 := by omega
  have rSumSmall : r+c<10 := by omega
  rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rSumSmall] at qFourteen
  omega

private theorem low110_high000_scalar (u t r a b c : Nat)
    (uBound : u≤9) (aBit : a≤1) (_bBit : b≤1) (_cBit : c≤1)
    (uHigh : (u+a)/10=0) (tHigh : (t+b)/10=0)
    (rHigh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) :
    u≤1 ∨ ((u=4 ∨ u=9) ∧ t=9 ∧ r=9 ∧ a=0 ∧ b=0 ∧ c=0) := by
  by_cases nine : u=9
  · have aZero : a=0 := by omega
    have tNine : t=9 := by
      simpa only [nine,aZero,Nat.reduceAdd,Nat.reduceMod] using et
    have bZero : b=0 := by omega
    have rNine : r=9 := by
      simpa only [tNine,bZero,Nat.reduceAdd,Nat.reduceMod] using er
    have cZero : c=0 := by omega
    exact Or.inr ⟨Or.inr nine,tNine,rNine,aZero,bZero,cZero⟩
  · have uSmall : u+1<10 := by omega
    have uaSmall : u+a<10 := by omega
    have tValue : t=2*u+1+a := by
      rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt uaSmall] at et
      omega
    by_cases tNine : t=9
    · have uFour : u=4 := by omega
      have aZero : a=0 := by omega
      have bZero : b=0 := by omega
      have rNine : r=9 := by
        simpa only [tNine,bZero,Nat.reduceAdd,Nat.reduceMod] using er
      have cZero : c=0 := by omega
      exact Or.inr ⟨Or.inl uFour,tNine,rNine,aZero,bZero,cZero⟩
    · have tSmall : t+1<10 := by omega
      have tbSmall : t+b<10 := by omega
      rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at er
      have rValue : r=2*t+1+b := by omega
      exact Or.inl (by omega)

def FifteenNineInlet (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 6 ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0

def UpperZeroNextFrame (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ UpperMismatch P W i ∧
    carry U (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 ∧
    carry U (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧
    carry R (L-(i+1))=0

def UpperZeroMatchedPorts (U : Nat → Nat) (L j base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=0 ∧ carry R (L-j)=0 ∧
    T j=(U j+1)%10+(U j+carry U (L-(j+1)))%10 ∧
    R j=(T j+1)%10+(T j+carry T (L-(j+1)))%10 ∧
    Q j=R j%10+(R j+carry R (L-(j+1)))%10 ∧
    (base=5 → T j=9 ∧ R j=9 ∧ Q j=18 ∧
      carry U (L-(j+1))=0 ∧ carry T (L-(j+1))=0 ∧
      carry R (L-(j+1))=0)

def FifteenFourteenBoundedReturn (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  UpperZeroNextFrame P U W L (i+1) ∧
    U (i+1)=16 ∧ T (i+1)=13 ∧ R (i+1)=7 ∧ Q (i+1)=14 ∧
    ∃ returnIndex returnBase,
      (returnIndex=i+2 ∨ returnIndex=i+3) ∧ returnIndex<W ∧
      (returnBase=1 ∨ returnBase=2 ∨ returnBase=5) ∧
      Matched P W returnIndex returnBase ∧ U returnIndex+1=returnBase ∧
      UpperZeroMatchedPorts U L returnIndex returnBase ∧
      (∀ s,i+1≤s → s<returnIndex → UpperZeroNextFrame P U W L s) ∧
      (returnIndex=i+3 → U (i+2)=9 ∧ T (i+2)=9 ∧
        R (i+2)=9 ∧ Q (i+2)=18)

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
    simp only [bZ,bLowZ,Nat.reduceAdd,Nat.reduceMod,eMod] at step
    omega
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

private theorem fifteen_fourteen_upper
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenNineInlet P U W L i)
    (qFourteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=14) :
    UpperZeroNextFrame P U W L (i+1) ∧
      U (i+1)=16 ∧ nextColumns U L (i+1)=13 ∧
      nextColumns (nextColumns U L) L (i+1)=7 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=14 := by
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change Q j=14 at qFourteen
  change i<W ∧ Matched P W i 6 ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0 at entry
  obtain ⟨inside,matched,u15,t11,r4,ul,tl,rl,uh,th,rh⟩ := entry
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P i≠10 := by omega
  have jInside : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have jlU : carry U j=1 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [u15,ul,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlT : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [t11,tl,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlR : carry R j=0 := by
    have step := row_low R i
    change carry R j=(R i+carry R i)/10 at step
    simpa only [r4,rl,Nat.reduceAdd,Nat.reduceDiv] using step
  have uHigh : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    change carry U (L-(i+1))=(U j+a)/10 at step
    rw [uh] at step
    exact step.symm
  have tHigh : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    change carry T (L-(i+1))=(T j+b)/10 at step
    rw [th] at step
    exact step.symm
  have rHigh : (R j+c)/10=0 := by
    have step := row_high R L j hR jL
    change carry R (L-(i+1))=(R j+c)/10 at step
    rw [rh] at step
    exact step.symm
  have et : T j=(U j+1)%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [jlU] using step
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [jlT] using step
  have eq : R j%10+(R j+c)%10=14 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    rw [qFourteen,jlR,Nat.add_zero] at step
    exact step.symm
  obtain ⟨uj,tj,rj,aa,bb,cc⟩ := fourteen_scalar (U j) (T j) (R j) a b c
    (hU.2.2.1 j jL)
    (row_bit U L (L-(j+1)) hU (Nat.sub_le _ _))
    (row_bit T L (L-(j+1)) hT (Nat.sub_le _ _))
    (row_bit R L (L-(j+1)) hR (Nat.sub_le _ _))
    uHigh tHigh rHigh et er eq
  have phase := (same_matched_ancestor_phase_step P U W i 6 hP jInside
    hGrowP hPU (by decide) matched).2
  change (∃ base,base≤9 ∧ Matched P W j base ∧ U j=6+base) ∨
    (LowerMismatch P W j ∧ U j+1=6) ∨
    (UpperMismatch P W j ∧ U j=6+10) at phase
  have upper : UpperMismatch P W j := by
    rcases phase with ⟨base,bounded,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨atUpper,_emission⟩
    · omega
    · omega
    · exact atUpper
  have afterU : carry U (j+1)=1 := by
    have step := row_low U j
    simpa only [uj,jlU,Nat.reduceAdd,Nat.reduceDiv] using step
  have afterT : carry T (j+1)=1 := by
    have step := row_low T j
    simpa only [tj,jlT,Nat.reduceAdd,Nat.reduceDiv] using step
  have afterR : carry R (j+1)=0 := by
    have step := row_low R j
    simpa only [rj,jlR,Nat.reduceAdd,Nat.reduceDiv] using step
  exact ⟨⟨jInside,upper,afterU,afterT,afterR,aa,bb,cc⟩,uj,tj,rj,qFourteen⟩

private theorem upper_zero_next_step
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : UpperZeroNextFrame P U W L i) :
    i+1<W ∧
      ((∃ base,(base=1 ∨ base=2 ∨ base=5) ∧ Matched P W (i+1) base ∧
        U (i+1)+1=base ∧ UpperZeroMatchedPorts U L (i+1) base) ∨
       (UpperZeroNextFrame P U W L (i+1) ∧ U (i+1)=9 ∧
        nextColumns U L (i+1)=9 ∧ nextColumns (nextColumns U L) L (i+1)=9 ∧
        nextColumns (nextColumns (nextColumns U L) L) L (i+1)=18)) := by
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change i<W ∧ UpperMismatch P W i ∧
    carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=0 ∧ carry R (L-j)=0 at frame
  obtain ⟨inside,upper,ul,tl,rl,uh,th,rh⟩ := frame
  have pNine := upper.1
  have different : P i≠10 := by omega
  have jInside : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have phase := (same_upper_ancestor_phase_step P U W i hP jInside hGrowP hPU upper).2
  change (∃ base,1≤base ∧ base≤9 ∧ Matched P W j base ∧ U j+1=base) ∨
    (UpperMismatch P W j ∧ U j=9 ∧ carry P (W-(j+1))=1) at phase
  have uBound : U j≤9 := by
    rcases phase with ⟨base,_positive,bounded,_matched,emission⟩ | ⟨_upper,nine,_⟩
    · omega
    · omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have uHigh : (U j+a)/10=0 := by
    have step := row_high U L j hU jL
    rw [uh] at step
    exact step.symm
  have tHigh : (T j+b)/10=0 := by
    have step := row_high T L j hT jL
    rw [th] at step
    exact step.symm
  have rHigh : (R j+c)/10=0 := by
    have step := row_high R L j hR jL
    rw [rh] at step
    exact step.symm
  have et : T j=(U j+1)%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [ul] using step
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [tl] using step
  have eq : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [rl,Nat.add_zero] using step
  have scalar := low110_high000_scalar (U j) (T j) (R j) a b c
    uBound aBit bBit cBit uHigh tHigh rHigh et er
  refine ⟨jInside,?_⟩
  rcases phase with ⟨base,positive,bounded,matched,emission⟩ | ⟨nextUpper,uNine,_pBack⟩
  · have bases : base=1 ∨ base=2 ∨ base=5 := by
      rcases scalar with small | ⟨uCases,_⟩
      · omega
      · rcases uCases with four | nine
        · omega
        · omega
    have fivePorts : base=5 → T j=9 ∧ R j=9 ∧ Q j=18 ∧ a=0 ∧ b=0 ∧ c=0 := by
      intro five
      rcases scalar with small | ⟨_uCases,tNine,rNine,aZero,bZero,cZero⟩
      · omega
      · have qEighteen : Q j=18 := by
          simpa only [rNine,cZero,Nat.reduceAdd,Nat.reduceMod] using eq
        exact ⟨tNine,rNine,qEighteen,aZero,bZero,cZero⟩
    exact Or.inl ⟨base,bases,matched,emission,
      ⟨ul,tl,rl,uh,th,rh,et,er,eq,fivePorts⟩⟩
  · rcases scalar with small | ⟨_uCases,tNine,rNine,aZero,bZero,cZero⟩
    · omega
    · have qEighteen : Q j=18 := by
        simpa only [rNine,cZero,Nat.reduceAdd,Nat.reduceMod] using eq
      have afterU : carry U (j+1)=1 := by
        simpa only [uNine,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U j
      have afterT : carry T (j+1)=1 := by
        simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
      have afterR : carry R (j+1)=0 := by
        simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
      exact Or.inr ⟨⟨jInside,nextUpper,afterU,afterT,afterR,aZero,bZero,cZero⟩,
        uNine,tNine,rNine,qEighteen⟩

theorem same_fifteen_nine_next_fourteen_small_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ s,s<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) s≤9)
    (entry : FifteenNineInlet P U W L i)
    (qNine : nextColumns (nextColumns (nextColumns U L) L) L i=9)
    (qLow : carry (nextColumns (nextColumns (nextColumns U L) L) L) i=1)
    (qFourteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=14) :
    FifteenFourteenBoundedReturn P U W L i := by
  let j := i+1
  let k := i+2
  let z := i+3
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  have jk : j+1=k := by omega
  have kz : k+1=z := by omega
  have initial := fifteen_fourteen_upper
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qFourteen
  obtain ⟨frame,uSixteen,tThirteen,rSeven,qAtFourteen⟩ := initial
  change UpperZeroNextFrame P U W L j at frame
  change U j=16 at uSixteen
  change T j=13 at tThirteen
  change R j=7 at rSeven
  change Q j=14 at qAtFourteen
  refine ⟨frame,uSixteen,tThirteen,rSeven,qAtFourteen,?_⟩
  have first := upper_zero_next_step
    P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frame
  rw [jk] at first
  obtain ⟨kInside,firstCase⟩ := first
  rcases firstCase with ⟨base,bases,matched,emission,ports⟩ |
    ⟨frameK,uNine,tNine,rNine,qEighteen⟩
  · refine ⟨k,base,Or.inl rfl,kInside,bases,matched,emission,ports,?_,?_⟩
    · intro s after before
      have atJ : s=j := by omega
      rw [atJ]
      exact frame
    · intro delayed
      change k=i+3 at delayed
      omega
  · have second := upper_zero_next_step
      P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frameK
    rw [kz] at second
    obtain ⟨zInside,secondCase⟩ := second
    rcases secondCase with ⟨base,bases,matched,emission,ports⟩ |
      ⟨_frameZ,_uAgain,_tAgain,_rAgain,qAgain⟩
    · refine ⟨z,base,Or.inr rfl,zInside,bases,matched,emission,ports,?_,?_⟩
      · intro s after before
        have locations : s=j ∨ s=k := by omega
        rcases locations with atJ | atK
        · rw [atJ]
          exact frame
        · rw [atK]
          exact frameK
      · intro _delayed
        exact ⟨uNine,tNine,rNine,qEighteen⟩
    · exact False.elim (nine_fourteen_two_eighteens_impossible
        Q L i hQ hB (by omega) hcQ hcB hcC hsmall
        qNine qLow qFourteen qEighteen qAgain)

#check same_fifteen_nine_next_fourteen_small_return
#print axioms same_fifteen_nine_next_fourteen_small_return

end P196.Research.OneEightLow111FifteenFourteenBoundedReturn
