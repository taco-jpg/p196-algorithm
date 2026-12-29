import OneEightLow111SeventeenMatchedSuccessor

namespace P196.Research.OneEightLow111SeventeenLowerPositiveReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111LowerReturn
open P196.Research.OneEightLow111SeventeenMatchedSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED. The existing finite lower-return witness is retained.
   Only an additional physical carry cut is transported along its supplied run.
   The imported SeventeenMatchedSuccessor remains source-only pending native verification. -/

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

private theorem teen_residue (x : Nat) (lower : 10≤x) (upper : x<20) :
    x%10=x-10 := by
  have small : x-10<10 := by omega
  calc
    x%10=(10+(x-10))%10 := by congr 1 <;> omega
    _=(x-10)%10 := by
      simp only [Nat.add_mod,Nat.reduceMod,Nat.zero_add,Nat.mod_mod]
    _=x-10 := Nat.mod_eq_of_lt small

def LowerSixCarryEntry (P U : Nat → Nat) (W L j : Nat) : Prop :=
  LowerMismatch P W j ∧ U j=6 ∧ carry U j=1 ∧
  carry (nextColumns U L) j=1 ∧
  carry (nextColumns (nextColumns U L) L) j=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-j)=1

def LowerPositiveCut (U : Nat → Nat) (L n : Nat) : Prop :=
  carry U n=0 ∧ carry (nextColumns U L) n=1 ∧
  (carry (nextColumns U L) (L-n)=1 ∨
    (carry (nextColumns U L) (L-n)=0 ∧
     carry (nextColumns (nextColumns U L) L) n=0 ∧
     carry (nextColumns (nextColumns U L) L) (L-n)=1))

def LowerSixPositiveReturn (P U : Nat → Nat) (W L j : Nat) : Prop :=
  ∃ finish base,
    (j<finish ∧ finish<W ∧ base≤8 ∧
      Matched P W finish base ∧ U finish=base+10 ∧
      (∀ s, j≤s → s<finish →
        LowerMismatch P W s ∧ (j<s → U s=9))) ∧
    2≤base ∧ finish+1<W ∧
    (∀ n, j+1≤n → n≤finish → LowerPositiveCut U L n)

private theorem lower_six_initial_cut
    (P U : Nat → Nat) (W L j : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hj : j<W) (entry : LowerSixCarryEntry P U W L j) :
    LowerPositiveCut U L (j+1) := by
  let T := nextColumns U L
  let R := nextColumns T L
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  obtain ⟨lower,uSix,ul,tl,rl,rh⟩ := entry
  change carry T j=1 at tl
  change carry R j=0 at rl
  change carry R (L-j)=1 at rh
  have inside : j<L := by omega
  have uAfter : carry U (L-(j+1))=1 :=
    P196.Research.HeadTenTransientReflectedCarries.same_head_ten_lower_reflected_one
      P U W L j hP hU hLW hGrowP hPU hP0 hj lower
  have emitT := row_ng U L j hU inside hcU
  change T j=(U j+carry U j)%10+
    (U j+carry U (L-(j+1)))%10 at emitT
  have tFourteen : T j=14 := by
    simpa only [uSix,ul,uAfter,Nat.reduceAdd,Nat.reduceMod] using emitT
  have nextUl : carry U (j+1)=0 := by
    simpa only [uSix,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U j
  have nextTl : carry T (j+1)=1 := by
    simpa only [tFourteen,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
  have tBit := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  change carry U (j+1)=0 ∧ carry T (j+1)=1 ∧
    (carry T (L-(j+1))=1 ∨
      (carry T (L-(j+1))=0 ∧ carry R (j+1)=0 ∧ carry R (L-(j+1))=1))
  refine ⟨nextUl,nextTl,?_⟩
  by_cases tOne : carry T (L-(j+1))=1
  · exact Or.inl tOne
  · have tZero : carry T (L-(j+1))=0 := by omega
    have emitR := row_ng T L j hT inside hcT
    change R j=(T j+carry T j)%10+
      (T j+carry T (L-(j+1)))%10 at emitR
    have rNine : R j=9 := by
      simpa only [tFourteen,tl,tZero,Nat.reduceAdd,Nat.reduceMod] using emitR
    have nextRl : carry R (j+1)=0 := by
      simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
    have rBit := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
    have highR := row_high R L j hR inside
    have nextRh : carry R (L-(j+1))=1 := by
      rw [rh,rNine] at highR
      omega
    exact Or.inr ⟨tZero,nextRl,nextRh⟩

private theorem lower_nine_cut_step
    (P U : Nat → Nat) (W L n : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hn : n<W) (lower : LowerMismatch P W n)
    (nine : U n=9) (cut : LowerPositiveCut U L n) :
    LowerPositiveCut U L (n+1) := by
  let T := nextColumns U L
  let R := nextColumns T L
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  obtain ⟨ul,tl,ports⟩ := cut
  change carry T n=1 at tl
  change carry T (L-n)=1 ∨
    (carry T (L-n)=0 ∧ carry R n=0 ∧ carry R (L-n)=1) at ports
  have inside : n<L := by omega
  have uAfter : carry U (L-(n+1))=1 :=
    P196.Research.HeadTenTransientReflectedCarries.same_head_ten_lower_reflected_one
      P U W L n hP hU hLW hGrowP hPU hP0 hn lower
  have emitT := row_ng U L n hU inside hcU
  change T n=(U n+carry U n)%10+
    (U n+carry U (L-(n+1)))%10 at emitT
  have tNine : T n=9 := by
    simpa only [nine,ul,uAfter,Nat.reduceAdd,Nat.reduceMod] using emitT
  have nextUl : carry U (n+1)=0 := by
    simpa only [nine,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U n
  have nextTl : carry T (n+1)=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T n
  have highT := row_high T L n hT inside
  have tBit := row_bit T L (L-(n+1)) hT (Nat.sub_le _ _)
  rw [tNine] at highT
  have sameT : carry T (L-n)=carry T (L-(n+1)) := by omega
  change carry U (n+1)=0 ∧ carry T (n+1)=1 ∧
    (carry T (L-(n+1))=1 ∨
      (carry T (L-(n+1))=0 ∧ carry R (n+1)=0 ∧ carry R (L-(n+1))=1))
  refine ⟨nextUl,nextTl,?_⟩
  rcases ports with tOne | ⟨tZero,rl,rh⟩
  · exact Or.inl (sameT.symm.trans tOne)
  · have nextTZero : carry T (L-(n+1))=0 := sameT.symm.trans tZero
    have emitR := row_ng T L n hT inside hcT
    change R n=(T n+carry T n)%10+
      (T n+carry T (L-(n+1)))%10 at emitR
    have rNine : R n=9 := by
      simpa only [tNine,tl,nextTZero,Nat.reduceAdd,Nat.reduceMod] using emitR
    have nextRl : carry R (n+1)=0 := by
      simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R n
    have rBit := row_bit R L (L-(n+1)) hR (Nat.sub_le _ _)
    have highR := row_high R L n hR inside
    rw [rh,rNine] at highR
    have nextRh : carry R (L-(n+1))=1 := by omega
    exact Or.inr ⟨nextTZero,nextRl,nextRh⟩

private theorem lower_cut_excludes_ten_eleven
    (U : Nat → Nat) (L n : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hn : n<L) (cut : LowerPositiveCut U L n)
    (lower : 10≤U n) (upper : U n≤11) : False := by
  let T := nextColumns U L
  let R := nextColumns T L
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  obtain ⟨ul,tl,ports⟩ := cut
  change carry T n=1 at tl
  change carry T (L-n)=1 ∨
    (carry T (L-n)=0 ∧ carry R n=0 ∧ carry R (L-n)=1) at ports
  have uBit := row_bit U L (L-(n+1)) hU (Nat.sub_le _ _)
  have emitT := row_ng U L n hU hn hcU
  change T n=(U n+carry U n)%10+
    (U n+carry U (L-(n+1)))%10 at emitT
  simp only [ul,Nat.add_zero] at emitT
  rw [teen_residue (U n) lower (by omega),
    teen_residue (U n+carry U (L-(n+1))) (by omega) (by omega)] at emitT
  have tBound : T n≤3 := by omega
  have tBit := row_bit T L (L-(n+1)) hT (Nat.sub_le _ _)
  have highT := row_high T L n hT hn
  have tBackZero : carry T (L-n)=0 :=
    highT.trans (Nat.div_eq_of_lt (by omega))
  have emitR := row_ng T L n hT hn hcT
  change R n=(T n+carry T n)%10+
    (T n+carry T (L-(n+1)))%10 at emitR
  rw [tl,Nat.mod_eq_of_lt (show T n+1<10 by omega),
    Nat.mod_eq_of_lt (show T n+carry T (L-(n+1))<10 by omega)] at emitR
  have rBound : R n≤8 := by omega
  have rBit := row_bit R L (L-(n+1)) hR (Nat.sub_le _ _)
  have highR := row_high R L n hR hn
  have rBackZero : carry R (L-n)=0 :=
    highR.trans (Nat.div_eq_of_lt (by omega))
  rcases ports with tOne | ⟨_tZero,_rl,rOne⟩
  · omega
  · omega

theorem same_lower_six_return_refinement
    (P U : Nat → Nat) (W L j : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (entry : LowerSixCarryEntry P U W L j)
    (returned : LowerHeadTenReturn P U W j) :
    LowerSixPositiveReturn P U W L j := by
  obtain ⟨finish,base,after,before,bound,matched,emission,run⟩ := returned
  have startCut := lower_six_initial_cut P U W L j
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT (by omega) entry
  have propagation : ∀ d, j+1+d≤finish →
      LowerPositiveCut U L (j+1+d) := by
    intro d
    induction d with
    | zero =>
      intro _end
      simpa only [Nat.add_zero] using startCut
    | succ d ih =>
      intro ending
      have prior := ih (by omega)
      have states := run (j+1+d) (by omega) (by omega)
      have next := lower_nine_cut_step P U W L (j+1+d)
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT (by omega)
        states.1 (states.2 (by omega)) prior
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using next
  have cuts : ∀ n, j+1≤n → n≤finish → LowerPositiveCut U L n := by
    intro n fromStart toFinish
    have index : j+1+(n-(j+1))=n := by omega
    have kept := propagation (n-(j+1)) (by omega)
    rw [index] at kept
    exact kept
  have positive : 2≤base := by
    by_cases good : 2≤base
    · exact good
    · have small : base≤1 := by omega
      exact False.elim (lower_cut_excludes_ten_eleven U L finish
        hU hT hR hcU hcT (by omega) (cuts finish (by omega) (Nat.le_refl finish))
        (by omega) (by omega))
  have pValue := matched.1
  have pBit := row_bit P W (W-finish) hP (Nat.sub_le _ _)
  have nonhead : P finish≠10 := by omega
  have room := room_after_nonhead P W finish hP before hP0 nonhead
  exact ⟨finish,base,⟨after,before,bound,matched,emission,run⟩,positive,room,cuts⟩

def SeventeenLowerPositiveSuccessor (P U : Nat → Nat) (W L k : Nat) : Prop :=
  SeventeenZeroSuccessor P U W L k ∧
  (LowerMismatch P W (k+1) → LowerSixPositiveReturn P U W L (k+1))

theorem same_seventeen_lower_positive_successor
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hk : k<W) (entry : SeventeenZeroEntry P U W L k) :
    SeventeenLowerPositiveSuccessor P U W L k := by
  have previous := same_seventeen_filtered_successor
    P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hk entry
  refine ⟨previous,?_⟩
  intro lower
  have alternatives := previous.2.2
  rcases alternatives with ⟨_nextBase,_bound,matched,_emission⟩ | data
  · have balance := matched.2
    rw [lower.2.1,lower.2.2] at balance
    omega
  · let T := nextColumns U L
    let R := nextColumns T L
    change Admissible L T at hT
    change Admissible L R at hR
    obtain ⟨_matched,u17,ul,tl,rl,rHigh,_notAll⟩ := entry
    change carry T k=0 at tl
    change carry R k=0 at rl
    change carry R (L-k)=1 at rHigh
    have t14 : T k=14 := data.1
    have r9 : R k=9 := data.2.1
    have u6 : U (k+1)=6 := data.2.2.2.2.1
    have returned : LowerHeadTenReturn P U W (k+1) := data.2.2.2.2.2
    have nextUl : carry U (k+1)=1 := by
      simpa only [u17,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U k
    have nextTl : carry T (k+1)=1 := by
      simpa only [t14,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T k
    have nextRl : carry R (k+1)=0 := by
      simpa only [r9,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R k
    have highR := row_high R L k hR (by omega)
    have rBit := row_bit R L (L-(k+1)) hR (Nat.sub_le _ _)
    have nextRh : carry R (L-(k+1))=1 := by
      rw [rHigh,r9] at highR
      omega
    exact same_lower_six_return_refinement P U W L (k+1)
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT
      ⟨lower,u6,nextUl,nextTl,nextRl,nextRh⟩ returned

#check same_lower_six_return_refinement
#print axioms same_lower_six_return_refinement
#check same_seventeen_lower_positive_successor
#print axioms same_seventeen_lower_positive_successor
end P196.Research.OneEightLow111SeventeenLowerPositiveReturn
