import OneEightLow111BaseOneFifteenNextPortsCore
import OneEightLow111GlobalSmallFourImmediateExitCore
import HeadTenTransientReflectedCarries

namespace P196.Research.OneEightLow111BaseOneSevenBranchContraction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111FourLowerFiniteExit
open P196.Research.OneEightLow111GlobalSmallModFive
open P196.Research.OneEightLow111BaseOneElevenNineContinuation
open P196.Research.OneEightLow111BaseOneMatchedOneNextPorts
open P196.Research.OneEightLow111BaseOneFifteenNextPorts
open P196.Research.OneEightLow111GlobalSmallFourImmediateExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Retain the entire Source264 result and the SAME original22 inputs.
   Its actual Matched7/Q17 branch is impossible. Q18 contracts to the
   next Lower/U6/T13 row with R7/Q14-or15 or R8/Q16.
   The actual Q15 -> Q18 growing row gives B=15, not11.
   The accepted adjacent18 and HeadTen lower-reflected-one suppliers
   are consumed without any new public room or carry hypothesis.
   Local scalar compatibility is not an admissible-history claim. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 := carry_bounded X N hX.2.2.1 i hi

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

private theorem room_after_nonhead (P : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (inside : i<W) (head : P 0=10) (other : P i≠10) :
    i+1<W := by
  by_cases room : i+1<W
  · exact room
  · have terminal : W=i+1 := by omega
    have reflection := hP.2.2.2.1 i inside
    have index : W-1-i=0 := by omega
    rw [index,head] at reflection
    exact False.elim (other reflection)

private theorem inside_extended (W L k : Nat) (width : L=W+1)
    (inside : k<W) : k<L := by omega

private theorem residue_one_reflected_zero (q e f : Nat)
    (qOne : q=1) (eOne : e=1) (fBit : f≤1)
    (support : TwoStepSmallResidues q (1+e) (1+f)) : f=0 := by
  unfold TwoStepSmallResidues at support
  omega

private theorem seven_not_four (u : Nat) (_seven : u=7) (_four : u=4) :
    False := by omega

private theorem seven_current_bits (q x y z : Nat) (_zBit : z≤1)
    (_balance : q+40=56+4*x+2*y+z) (_choices : q=17 ∨ q=18) :
    x=0 ∧ ((q=17 ∧ y=0 ∧ z=1) ∨ (q=18 ∧ y=1 ∧ z=0)) := by
  omega

private theorem seven_normal_floor (u base : Nat) (_emission : u=7+base) :
    6≤u := by omega

private theorem seven_lower_value (u : Nat) (_emission : u+1=7) :
    u=6 := by omega

private theorem seven_upper_floor (u : Nat) (_emission : u=7+10) :
    6≤u := by omega

private theorem low010_high001_impossible (u t a b : Nat)
    (_lower : 6≤u) (_uh : (u+a)/10=0) (_th : (t+b)/10=0)
    (_tRow : t=u%10+(u+a)%10) : False := by
  have uBound : u<10 := by omega
  have uaBound : u+a<10 := by omega
  rw [Nat.mod_eq_of_lt uBound,Nat.mod_eq_of_lt uaBound] at _tRow
  omega

private theorem low010_high010_support (u t r q a b c : Nat)
    (_lower : 6≤u) (_aBit : a≤1) (_bBit : b≤1) (_cBit : c≤1)
    (_uh : (u+a)/10=0) (_th : (t+b)/10=1) (_rh : (r+c)/10=0)
    (_tRow : t=u%10+(u+a)%10)
    (_rRow : r=(t+1)%10+(t+b)%10)
    (_qRow : q=r%10+(r+c)%10) : u=6 ∨ q=18 := by
  have uBound : u<10 := by omega
  have uaBound : u+a<10 := by omega
  have tForm : t=2*u+a := by
    rw [Nat.mod_eq_of_lt uBound,Nat.mod_eq_of_lt uaBound] at _tRow
    omega
  have tLower : 12≤t := by omega
  have tUpper : t≤18 := by omega
  have rBalance : r+20=2*t+1+b := by omega
  have rUpper : r≤9 := by omega
  have uUpper : u≤7 := by omega
  have choices : u=6 ∨ u=7 := by omega
  rcases choices with six | seven
  · exact Or.inl six
  · apply Or.inr
    omega

private theorem seven_normal_not_six (u base : Nat)
    (_emission : u=7+base) (_six : u=6) : False := by omega

private theorem seven_upper_not_six (u : Nat)
    (_emission : u=7+10) (_six : u=6) : False := by omega

private theorem thirteen_actual_rows (r q b c : Nat)
    (_bBit : b≤1) (_cBit : c≤1)
    (_rRow : r=(13+1)%10+(13+b)%10)
    (_qRow : q=r%10+(r+c)%10) :
    r=7+b ∧ q=14+2*b+c ∧ 14≤q ∧ q≤17 ∧ r≤8 := by
  have modB : (13+b)%10=3+b := by omega
  rw [modB] at _rRow
  have rForm : r=7+b := by omega
  omega

private theorem eighteen_after_fifteen_output (v e : Nat) (_eBit : e≤1)
    (_row : v=(18+1)%10+(15+(18+e)/10)%10) : v=15 := by
  have div : (18+e)/10=1 := by omega
  simpa only [div,Nat.reduceAdd,Nat.reduceMod] using _row

private theorem growing_eighteen_identity (q d : Nat)
    (_lower : 14≤q) (_upper : q≤17) (_dBit : d≤1) :
    (q+1)%10+(18+(q+d)/10)%10=q := by omega

private theorem small_fourteen_to_sixteen (q : Nat)
    (_lower : 14≤q) (_upper : q≤17)
    (_residue : q%5=0 ∨ q%5=1 ∨ q%5=4) :
    q=14 ∨ q=15 ∨ q=16 := by omega

private theorem current_b_reflected_one (q e : Nat)
    (_choices : q=14 ∨ q=15 ∨ q=16) (_eBit : e≤1) :
    (q+e)/10=1 := by omega

private theorem below_nine_div_zero (r : Nat) (_upper : r≤8) :
    r/10=0 := by omega

private theorem next_correlated_cases (r q b c : Nat)
    (_bBit : b≤1) (_cBit : c≤1)
    (_rForm : r=7+b) (_qForm : q=14+2*b+c)
    (_choices : q=14 ∨ q=15 ∨ q=16) :
    (r=7 ∧ b=0 ∧ ((q=14 ∧ c=0) ∨ (q=15 ∧ c=1))) ∨
      (r=8 ∧ b=1 ∧ q=16 ∧ c=0) := by omega

def BaseOneSevenLowerContraction (P U : Nat → Nat) (W L finish : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let N := L+1
  let B := nextColumns Q L
  let C := nextColumns B N
  let D := nextColumns C N
  let m := (((finish+1)+1)+1)+1
  let n := m+1
  let k := n+1
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  let d := carry Q (L-(k+1))
  let e := carry B (N-(k+1))
  let f := carry C (N-(k+1))
  (Q n=18 ∧ T n=14 ∧ R n=9) ∧
    (carry U (L-k)=0 ∧ carry T (L-k)=1 ∧ carry R (L-k)=0) ∧
    (k+1<W ∧ LowerMismatch P W k ∧ U k=6 ∧ T k=13) ∧
    (carry U k=0 ∧ carry T k=1 ∧ carry R k=0) ∧
    (a=1 ∧ b≤1 ∧ c≤1 ∧ d≤1 ∧ e≤1 ∧ f≤1) ∧
    (R k=7+b ∧ Q k=14+2*b+c ∧ (Q k=14 ∨ Q k=15 ∨ Q k=16)) ∧
    (carry U (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0) ∧
    (B n=15 ∧ C n=12 ∧ carry Q k=1 ∧ carry B k=1 ∧
      carry C k=1 ∧ B k=Q k) ∧
    (C k=(B k+1)%10+(B k+e)%10 ∧
      D k=(C k+1)%10+(C k+f)%10 ∧ D k≤9) ∧
    (B k%5=0 ∨ B k%5=1 ∨ B k%5=4) ∧
    (Q k=16 → e=1 → f=0) ∧
    ((R k=7 ∧ b=0 ∧ ((Q k=14 ∧ c=0) ∨ (Q k=15 ∧ c=1))) ∨
      (R k=8 ∧ b=1 ∧ Q k=16 ∧ c=0))

theorem same_selected_base_one_seven_branch_contraction
    (P U : Nat → Nat) (W L finish : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L)
        (L+1)) (L+1)=0)
    (hsmall : ∀ s,s<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L)
          (L+1)) (L+1) s≤9)
    (atExit : LowerFourMatchedExit P U W L finish)  :
    (((LowerFourMatchedExit P U W L finish ∧
      (P (finish+1)=1 →
        nextColumns (nextColumns (nextColumns U L) L) L (finish+1)=11 →
        U ((finish+1)+1)=9 →
        BaseOneElevenNineContinuation P U W L finish)) ∧
      (P (finish+1)=1 →
        nextColumns (nextColumns (nextColumns U L) L) L (finish+1)=11 →
        U ((finish+1)+1)=9 →
        BaseOneMatchedOneNextPorts P U W L finish)) ∧
      (P (finish+1)=1 →
        nextColumns (nextColumns (nextColumns U L) L) L (finish+1)=11 →
        U ((finish+1)+1)=9 →
        nextColumns (nextColumns (nextColumns U L) L) L
          ((((finish+1)+1)+1)+1)=15 →
        BaseOneFifteenNextPorts P U W L finish)) ∧
      (P (finish+1)=1 →
        nextColumns (nextColumns (nextColumns U L) L) L (finish+1)=11 →
        U ((finish+1)+1)=9 →
        nextColumns (nextColumns (nextColumns U L) L) L
          ((((finish+1)+1)+1)+1)=15 →
        U (((((finish+1)+1)+1)+1)+1)=7 →
        BaseOneSevenLowerContraction P U W L finish) := by
  have parent := same_selected_base_one_fifteen_next_ports
    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0
    hcU hcT hcR hcQ hcB hcC hsmall atExit
  refine ⟨parent,?_⟩
  intro pOne qEleven uNine qFifteen uSeven
  have state := parent.2 pOne qEleven uNine qFifteen
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let N := L+1
  let B := nextColumns Q L
  let C := nextColumns B N
  let D := nextColumns C N
  let m := (((finish+1)+1)+1)+1
  let n := m+1
  let k := n+1
  let x := carry U (L-(n+1))
  let y := carry T (L-(n+1))
  let z := carry R (L-(n+1))
  let eN := carry Q (L-(n+1))
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  let d := carry Q (L-(k+1))
  let e := carry B (N-(k+1))
  let f := carry C (N-(k+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change Admissible L Q at hQ
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change carry Q L=1 at hcQ
  change carry B N=0 at hcB
  change carry C N=0 at hcC
  change ∀ s,s<N → D s≤9 at hsmall
  change U n=7 at uSeven
  obtain ⟨_oldFrame,⟨kRoom,matchedN,_uLower,_uUpper⟩,
    ⟨_uLowN,_tLowN,_rLowN,_uBeforeN,_tBeforeN,_rBeforeN⟩,
    ⟨_xBit,_yBit,zBit,eNBit⟩,⟨uLow,rLow⟩,
    ⟨_bM,_cM,qLowN,bLowN,cLowN⟩,
    ⟨bNFormula,_residueN,_reflectedN⟩,branches⟩ := state
  change k<W at kRoom
  change Matched P W n (U n) at matchedN
  change z≤1 at zBit
  change eN≤1 at eNBit
  change carry U k=0 at uLow
  change carry R k=0 at rLow
  change carry Q n=1 at qLowN
  change carry B n=1 at bLowN
  change carry C n=1 at cLowN
  change B n=(Q n+1)%10+(15+(Q n+eN)/10)%10 at bNFormula
  rcases branches with four | large
  · exact False.elim (seven_not_four (U n) uSeven four.1)
  · obtain ⟨_five,tCurrent,rCurrent,qCurrent,tLow,_fiveCase,_sixCase,sevenCase⟩ := large
    change T n=2*U n+x at tCurrent
    change R n+20=4*U n+2*x+y at rCurrent
    change Q n+40=8*U n+4*x+2*y+z at qCurrent
    change carry T k=1 at tLow
    have qBalance : Q n+40=56+4*x+2*y+z := by
      simpa only [uSeven,Nat.reduceMul] using qCurrent
    have qChoices : Q n=17 ∨ Q n=18 := sevenCase uSeven
    obtain ⟨xZero,qBranches⟩ :=
      seven_current_bits (Q n) x y z zBit qBalance qChoices
    have tFourteen : T n=14 := by
      simpa only [uSeven,xZero,Nat.reduceMul,Nat.add_zero] using tCurrent
    have matchedSeven : Matched P W n 7 := by
      simpa only [uSeven] using matchedN
    have phase := same_matched_ancestor_phase_step P U W n 7
      hP kRoom hGrowP hPU (by decide) matchedSeven
    have floor : 6≤U k := by
      rcases phase.2 with normal | lower | upper
      · obtain ⟨base,_baseBound,_matched,emission⟩ := normal
        exact seven_normal_floor (U k) base emission
      · have six := seven_lower_value (U k) lower.2
        simpa only [six] using (Nat.le_refl 6)
      · exact seven_upper_floor (U k) upper.2
    have kL : k<L := inside_extended W L k hLW kRoom
    have nL : n<L := Nat.lt_trans (Nat.lt_succ_self n) kL
    have nN : n<N := Nat.lt_trans nL (Nat.lt_succ_self L)
    have kN : k<N := Nat.lt_trans kL (Nat.lt_succ_self L)
    have aBit : a≤1 := row_bit U L (L-(k+1)) hU (Nat.sub_le _ _)
    have bBit : b≤1 := row_bit T L (L-(k+1)) hT (Nat.sub_le _ _)
    have cBit : c≤1 := row_bit R L (L-(k+1)) hR (Nat.sub_le _ _)
    have dBit : d≤1 := row_bit Q L (L-(k+1)) hQ (Nat.sub_le _ _)
    have uBefore : carry U (L-k)=0 := xZero
    have uHigh : (U k+a)/10=0 :=
      (row_high U L k hU kL).symm.trans uBefore
    have tNext : T k=U k%10+(U k+a)%10 := by
      simpa only [uLow,Nat.add_zero] using row_ng U L k hU kL hcU
    rcases qBranches with seventeen | eighteen
    · obtain ⟨_qSeventeen,yZero,_zOne⟩ := seventeen
      have tBefore : carry T (L-k)=0 := yZero
      have tHigh : (T k+b)/10=0 :=
        (row_high T L k hT kL).symm.trans tBefore
      exact False.elim (low010_high001_impossible (U k) (T k) a b
        floor uHigh tHigh tNext)
    · obtain ⟨qEighteen,yOne,zZero⟩ := eighteen
      have rSum : R n+20=9+20 := by
        simpa only [uSeven,xZero,yOne,Nat.reduceMul,Nat.add_zero,Nat.reduceAdd]
          using rCurrent
      have rNine : R n=9 := Nat.add_right_cancel rSum
      have tBefore : carry T (L-k)=1 := yOne
      have rBefore : carry R (L-k)=0 := zZero
      have tHigh : (T k+b)/10=1 :=
        (row_high T L k hT kL).symm.trans tBefore
      have rHigh : (R k+c)/10=0 :=
        (row_high R L k hR kL).symm.trans rBefore
      have rNext : R k=(T k+1)%10+(T k+b)%10 := by
        simpa only [tLow] using row_ng T L k hT kL hcT
      have qNext : Q k=R k%10+(R k+c)%10 := by
        simpa only [rLow,Nat.add_zero] using row_ng R L k hR kL hcR
      have possible := low010_high010_support (U k) (T k) (R k) (Q k) a b c
        floor aBit bBit cBit uHigh tHigh rHigh tNext rNext qNext
      have noAdjacent : Q k≠18 :=
        same_growing_future_no_adjacent_eighteen Q L n hQ kL hcQ hcB hcC
          hsmall qEighteen
      have uSix : U k=6 := by
        rcases possible with six | nextEighteen
        · exact six
        · exact False.elim (noAdjacent nextEighteen)
      have lower : LowerMismatch P W k := by
        rcases phase.2 with normal | lower | upper
        · obtain ⟨base,_baseBound,_matched,emission⟩ := normal
          exact False.elim (seven_normal_not_six (U k) base emission uSix)
        · exact lower.1
        · exact False.elim (seven_upper_not_six (U k) upper.2 uSix)
      have pNotHead : P k≠10 := by
        simpa only [lower.1] using (show (9:Nat)≠10 by decide)
      have furtherRoom : k+1<W :=
        room_after_nonhead P W k hP kRoom hP0 pNotHead
      have aOne : a=1 :=
        P196.Research.HeadTenTransientReflectedCarries.same_head_ten_lower_reflected_one
          P U W L k hP hU hLW hGrowP hPU hP0 kRoom lower
      have tThirteen : T k=13 := by
        simpa only [uSix,aOne,Nat.reduceAdd,Nat.reduceMod] using tNext
      have rThirteen : R k=(13+1)%10+(13+b)%10 := by
        simpa only [tThirteen] using rNext
      obtain ⟨rForm,qForm,qLower,qUpper,rUpper⟩ :=
        thirteen_actual_rows (R k) (Q k) b c bBit cBit rThirteen qNext
      have hB : Admissible N B := by
        have next := NormalizationBridge.admissible_next Q L hQ
        simpa only [nextWidth,hcQ,Nat.one_ne_zero,if_false] using next
      have hC : Admissible N C := by
        have next := NormalizationBridge.admissible_next B N hB
        simpa only [nextWidth,hcB,if_pos rfl] using next
      have eBit : e≤1 := row_bit B N (N-(k+1)) hB (Nat.sub_le _ _)
      have fBit : f≤1 := row_bit C N (N-(k+1)) hC (Nat.sub_le _ _)
      have currentBRow : B n=(18+1)%10+(15+(18+eN)/10)%10 := by
        simpa only [qEighteen] using bNFormula
      have bFifteen : B n=15 :=
        eighteen_after_fifteen_output (B n) eN eNBit currentBRow
      have qLow : carry Q k=1 := by
        have row := row_low Q n
        simpa only [qEighteen,qLowN,Nat.reduceAdd,Nat.reduceDiv] using row
      have bLow : carry B k=1 := by
        have row := row_low B n
        simpa only [bFifteen,bLowN,Nat.reduceAdd,Nat.reduceDiv] using row
      have qHigh : carry Q (L-k)=(Q k+d)/10 := row_high Q L k hQ kL
      have bNext : B k=(Q k+1)%10+(18+(Q k+d)/10)%10 := by
        have row := row_grow Q L n hQ kL hcQ
        change B k=(Q k+carry Q k)%10+(Q n+carry Q (L-k))%10 at row
        simpa only [qLow,qEighteen,qHigh] using row
      have bSame : B k=Q k :=
        bNext.trans (growing_eighteen_identity (Q k) d qLower qUpper dBit)
      have ports := same_two_nongrowing_small_ports B N k hB kN hcB hcC
        (hsmall k kN)
      have residueB : B k%5=0 ∨ B k%5=1 ∨ B k%5=4 := ports.2.2 bLow
      have residueQ : Q k%5=0 ∨ Q k%5=1 ∨ Q k%5=4 := by
        simpa only [bSame] using residueB
      have nextChoices : Q k=14 ∨ Q k=15 ∨ Q k=16 :=
        small_fourteen_to_sixteen (Q k) qLower qUpper residueQ
      have bDiv : (B k+e)/10=1 := by
        simpa only [bSame] using current_b_reflected_one (Q k) e nextChoices eBit
      have bReflected : carry B (N-k)=1 :=
        (row_high B N k hB kN).trans bDiv
      have cTwelve : C n=12 := by
        have row := row_ng B N n hB nN hcB
        change C n=(B n+carry B n)%10+(B n+carry B (N-k))%10 at row
        simpa only [bFifteen,bLowN,bReflected,Nat.reduceAdd,Nat.reduceMod]
          using row
      have cLow : carry C k=1 := by
        have row := row_low C n
        simpa only [cTwelve,cLowN,Nat.reduceAdd,Nat.reduceDiv] using row
      have cNext : C k=(B k+1)%10+(B k+e)%10 := by
        simpa only [bLow] using row_ng B N k hB kN hcB
      have dNext : D k=(C k+1)%10+(C k+f)%10 := by
        simpa only [cLow] using row_ng C N k hC kN hcC
      have exactSmall :=
        (same_two_nongrowing_local_small_iff B N k hB kN hcB hcC).mp
          (hsmall k kN)
      change TwoStepSmallResidues (B k%5)
        (carry B k+e) (carry C k+f) at exactSmall
      rw [bLow,cLow] at exactSmall
      have reflected : Q k=16 → e=1 → f=0 := by
        intro qSixteen eOne
        have modOne : B k%5=1 := by
          simpa only [bSame,qSixteen] using (show (16:Nat)%5=1 by decide)
        exact residue_one_reflected_zero (B k%5) e f modOne eOne fBit exactSmall
      have uAfter : carry U (k+1)=0 := by
        simpa only [uSix,uLow,Nat.reduceAdd,Nat.reduceDiv] using row_low U k
      have tAfter : carry T (k+1)=1 := by
        simpa only [tThirteen,tLow,Nat.reduceAdd,Nat.reduceDiv] using row_low T k
      have rAfter : carry R (k+1)=0 := by
        have div := below_nine_div_zero (R k) rUpper
        simpa only [rLow,Nat.add_zero,div] using row_low R k
      have correlated := next_correlated_cases (R k) (Q k) b c
        bBit cBit rForm qForm nextChoices
      exact ⟨⟨qEighteen,tFourteen,rNine⟩,
        ⟨uBefore,tBefore,rBefore⟩,
        ⟨furtherRoom,lower,uSix,tThirteen⟩,
        ⟨uLow,tLow,rLow⟩,⟨aOne,bBit,cBit,dBit,eBit,fBit⟩,
        ⟨rForm,qForm,nextChoices⟩,⟨uAfter,tAfter,rAfter⟩,
        ⟨bFifteen,cTwelve,qLow,bLow,cLow,bSame⟩,
        ⟨cNext,dNext,hsmall k kN⟩,residueB,reflected,correlated⟩

#check same_selected_base_one_seven_branch_contraction
#print axioms same_selected_base_one_seven_branch_contraction

end P196.Research.OneEightLow111BaseOneSevenBranchContraction
