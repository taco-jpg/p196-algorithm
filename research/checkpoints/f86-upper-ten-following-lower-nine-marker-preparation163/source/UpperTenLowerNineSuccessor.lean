import UpperTenLowerReturnInterior
#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "after import"
namespace P196.Research.UpperTenLowerNineSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.UniformOneBoundary P196.Research.NormalOneFourteenExit
open P196.Research.NormalOneFourteenCompletePorts P196.Research.FrameHighExitNext
open P196.Research.NormalOneFourteenFiltered
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalOneFourteenNextAncestor

open P196.Research.NormalOneFourteenWrapFilter

open P196.Research.UpperTenSuccessor
open P196.Research.UpperTenRefinements P196.Research.ActualAncestorPhaseClosure

open P196.Research.UpperTenElevenAncestorFilter
open P196.Research.UpperTenNextAncestor P196.Research.UpperTenNineReduction P196.Research.UpperTenElevenReduction P196.Research.UpperTenElevenProfile

open P196.Research.UpperTenElevenNextProfiles

open P196.Research.UpperTenElevenColumn34Restrictions
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut

open P196.Research.UpperTenElevenZeroOneRefinement

open P196.Research.UpperTenElevenZeroSuccessor
open P196.Actual196NongrowthAdjacency

open P196.Research.UpperTenElevenZeroSmallReturn

open P196.Research.UpperTenSmallPhaseSuccessor

open P196.Research.UpperTenLowerReturnInterior

#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 39 private theorem row_bit (X : Nat \u2192 Nat) (N i : Nat)"
private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi



#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 45 private theorem row_high (X : Nat \u2192 Nat) (N i : Nat)"
private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2



#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 53 private theorem row_low (X : Nat \u2192 Nat) (i : Nat) :"
private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl



#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 58 private theorem row_ng (X : Nat \u2192 Nat) (N i : Nat)"
private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc



#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 67 private theorem row_grow (X : Nat \u2192 Nat) (N i : Nat)"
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




#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 83 private theorem ten_eleven_next_zero_ports"
private theorem ten_eleven_next_zero_ports
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (room : i + 1 < L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (uCases : U i = 10 ∨ U i = 11) (uZero : U (i + 1) = 0)
    (lowU : carry U i = 1) (lowT : carry (T U L) i = 0)
    (lowR : carry (R U L) i = 0) :
    carry U (L - i) = 1 ∧ carry (T U L) (L - i) = 0 ∧
    carry (R U L) (L - i) = 0 ∧
    ((U i = 10 ∧ Q U L i = 4) ∨ (U i = 11 ∧ Q U L i = 12)) := by
  have aBit := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have bBit := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have cBit := row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)
  have huNext := row_high U L (i + 1) hU room
  simp only [Nat.add_assoc,Nat.reduceAdd,uZero,Nat.zero_add] at huNext
  have highUNext : carry U (L - (i + 1)) = 0 := by omega
  have tEquation : T U L i + 19 = 2 * U i := by
    have he := row_ng U L i hU (by omega) hcU
    change T U L i = _ at he
    rcases uCases with h | h
    · simp only [h,lowU,highUNext,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he
      omega
    · simp only [h,lowU,highUNext,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he
      omega
  have tBounds : 1 ≤ T U L i ∧ T U L i ≤ 3 := by omega
  have lowUNext : carry U (i + 1) = 1 := by
    have he := row_low U i
    rw [lowU] at he
    omega
  have tNext : T U L (i + 1) = 1 + carry U (L - (i + 2)) := by
    have he := row_ng U L (i + 1) hU room hcU
    change T U L (i + 1) = _ at he
    have small : carry U (L - (i + 2)) < 10 := by omega
    simpa only [Nat.add_assoc,Nat.reduceAdd,uZero,lowUNext,Nat.zero_add,
      Nat.reduceMod,Nat.mod_eq_of_lt small] using he
  have htNext := row_high (T U L) L (i + 1) hT room
  simp only [Nat.add_assoc,Nat.reduceAdd] at htNext
  have highTNext : carry (T U L) (L - (i + 1)) = 0 := by omega
  have rEquation : R U L i = 2 * T U L i := by
    have he := row_ng (T U L) L i hT (by omega) hcT
    change R U L i = _ at he
    have small : T U L i < 10 := by omega
    simp only [lowT,highTNext,Nat.add_zero,Nat.mod_eq_of_lt small] at he
    omega
  have rBounds : 2 ≤ R U L i ∧ R U L i ≤ 6 := by omega
  have lowTNext : carry (T U L) (i + 1) = 0 := by
    have he := row_low (T U L) i
    rw [lowT] at he
    omega
  have rNext : R U L (i + 1) = 2 * T U L (i + 1) +
      carry (T U L) (L - (i + 2)) := by
    have he := row_ng (T U L) L (i + 1) hT room hcT
    change R U L (i + 1) = _ at he
    have small : T U L (i + 1) < 10 := by omega
    have sumSmall : T U L (i + 1) + carry (T U L) (L - (i + 2)) < 10 := by omega
    simp only [Nat.add_assoc,Nat.reduceAdd,lowTNext,Nat.add_zero,
      Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt sumSmall] at he
    omega
  have hrNext := row_high (R U L) L (i + 1) hR room
  simp only [Nat.add_assoc,Nat.reduceAdd] at hrNext
  have highRNext : carry (R U L) (L - (i + 1)) = 0 := by omega
  have qEquation : Q U L i = 2 * R U L i := by
    have he := row_ng (R U L) L i hR (by omega) hcR
    change Q U L i = _ at he
    have small : R U L i < 10 := by omega
    simp only [lowR,highRNext,Nat.add_zero,Nat.mod_eq_of_lt small] at he
    omega
  have hu := row_high U L i hU (by omega)
  have ht := row_high (T U L) L i hT (by omega)
  have hr := row_high (R U L) L i hR (by omega)
  rw [highUNext] at hu
  rw [highTNext] at ht
  rw [highRNext] at hr
  refine ⟨by omega,by omega,by omega,?_⟩
  rcases uCases with h | h
  · exact Or.inl ⟨h,by omega⟩
  · exact Or.inr ⟨h,by omega⟩

#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 163 private theorem future_sixteen_thirteen_four_twelve_impossible"
private theorem future_sixteen_thirteen_four_twelve_impossible
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L)) (room : i + 2 < L)
    (grow : carry q L = 1) (ngB : carry (nextColumns q L) (L + 1) = 0)
    (ngC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (smallD : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (qSixteen : q i = 16) (qThirteen : q (i + 1) = 13)
    (qLast : q (i + 2) = 4 ∨ q (i + 2) = 12) : False := by
  have initialBit := row_bit q L i hq (by omega)
  have nextLow := row_low q i
  rw [qSixteen] at nextLow
  have lowOne : carry q (i + 1) = 1 := by omega
  have secondLow := row_low q (i + 1)
  simp only [Nat.add_assoc,Nat.reduceAdd,qThirteen,lowOne] at secondLow
  have lowTwo : carry q (i + 2) = 1 := by omega
  have secondBit := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
  have nextHigh := row_high q L (i + 1) hq (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd,qThirteen] at nextHigh
  have highOne : carry q (L - (i + 1)) = 1 := by omega
  have emitFirst := row_grow q L i hq (by omega) grow
  have bEleven : nextColumns q L (i + 1) = 11 := by
    simpa only [qThirteen,qSixteen,lowOne,highOne,Nat.reduceAdd,Nat.reduceMod] using emitFirst
  have afterBit := row_bit q L (L - (i + 3)) hq (Nat.sub_le _ _)
  have secondHigh := row_high q L (i + 2) hq room
  simp only [Nat.add_assoc,Nat.reduceAdd] at secondHigh
  have emitSecond := row_grow q L (i + 1) hq (by omega) grow
  simp only [Nat.add_assoc,Nat.reduceAdd,qThirteen,lowTwo] at emitSecond
  have compatible := two_nongrowth_profile_adjacent (nextColumns q L) (L + 1)
    hB.2.2.1 hB.2.2.2.1 ngB ngC smallD (i + 1) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd,bEleven] at compatible
  rcases qLast with last | last
  · rw [last] at secondHigh
    have highZero : carry q (L - (i + 2)) = 0 := by omega
    have bEight : nextColumns q L (i + 2) = 8 := by
      simpa only [last,highZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using emitSecond
    rw [bEight] at compatible
    exact (by decide : ¬ Compatible 11 8) compatible
  · rw [last] at secondHigh
    have highTwo : carry q (L - (i + 2)) = 1 := by omega
    have bSeven : nextColumns q L (i + 2) = 7 := by
      simpa only [last,highTwo,Nat.reduceAdd,Nat.reduceMod] using emitSecond
    rw [bSeven] at compatible
    exact (by decide : ¬ Compatible 11 7) compatible

#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 208 private theorem same_eleven_lower_following_zero_impossible"
private theorem same_eleven_lower_following_zero_impossible
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (room : i + 3 < L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (smallD : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (qSixteen : Q U L i = 16) (uEleven : U (i + 1) = 11)
    (uNext : U (i + 2) = 10 ∨ U (i + 2) = 11)
    (lowU : carry U (i + 1) = 0)
    (lowT : carry (T U L) (i + 1) = 0)
    (lowR : carry (R U L) (i + 1) = 1) : U (i + 3) ≠ 0 := by
  intro uZero
  have aBit := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have bBit := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have emitT := row_ng U L (i + 1) hU (by omega) hcU
  change T U L (i + 1) = _ at emitT
  simp only [Nat.add_assoc,Nat.reduceAdd,uEleven,lowU,Nat.add_zero,Nat.reduceMod] at emitT
  have tBounds : 2 ≤ T U L (i + 1) ∧ T U L (i + 1) ≤ 3 := by omega
  have emitR := row_ng (T U L) L (i + 1) hT (by omega) hcT
  change R U L (i + 1) = _ at emitR
  have tSmall : T U L (i + 1) < 10 := by omega
  have tSumSmall : T U L (i + 1) + carry (T U L) (L - (i + 2)) < 10 := by omega
  simp only [Nat.add_assoc,Nat.reduceAdd,lowT,Nat.add_zero,
    Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tSumSmall] at emitR
  have rBounds : 4 ≤ R U L (i + 1) ∧ R U L (i + 1) ≤ 7 := by omega
  have lowUNext : carry U (i + 2) = 1 := by
    have he := row_low U (i + 1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,uEleven,lowU,Nat.add_zero,Nat.reduceDiv] using he
  have lowTNext : carry (T U L) (i + 2) = 0 := by
    have he := row_low (T U L) (i + 1)
    simp only [Nat.add_assoc,Nat.reduceAdd,lowT,Nat.add_zero] at he
    omega
  have lowRNext : carry (R U L) (i + 2) = 0 := by
    have he := row_low (R U L) (i + 1)
    simp only [Nat.add_assoc,Nat.reduceAdd,lowR] at he
    omega
  obtain ⟨highU,highT,highR,last⟩ := ten_eleven_next_zero_ports U L (i + 2)
    hU hT hR (by omega) hcU hcT hcR uNext
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using uZero)
    lowUNext lowTNext lowRNext
  have tThree : T U L (i + 1) = 3 := by
    rw [highU] at emitT
    exact emitT
  have rSix : R U L (i + 1) = 6 := by
    rw [tThree,highT] at emitR
    exact emitR
  have qThirteen : Q U L (i + 1) = 13 := by
    have he := row_ng (R U L) L (i + 1) hR (by omega) hcR
    change Q U L (i + 1) = _ at he
    simpa only [Nat.add_assoc,Nat.reduceAdd,rSix,lowR,highR,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using he
  have qLast : Q U L (i + 2) = 4 ∨ Q U L (i + 2) = 12 := by
    rcases last with left | right
    · exact Or.inl left.2
    · exact Or.inr right.2
  exact future_sixteen_thirteen_four_twelve_impossible (Q U L) L i hQ hB
    (by omega) hcQ hcB hcC smallD qSixteen qThirteen qLast

#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 272 private theorem lower_nine_normal_output (base p k e u : Nat)"
private theorem lower_nine_normal_output (base p k e u : Nat)
    (hBase : base ≤ 8) (heBit : e ≤ 1) (hp : p = base + 10)
    (hBack : k = (p + e) / 10) (hEmit : u = p % 10 + (9 + k) % 10) :
    k = 1 ∧ u = base := by
  have kOne : k = 1 := by omega
  have pm : p % 10 = base := by omega
  rw [pm,kOne] at hEmit
  exact ⟨kOne,by omega⟩

#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 281 private theorem lower_nine_nine_output (k u : Nat) (hk : k \u2264 1)"
private theorem lower_nine_nine_output (k u : Nat) (hk : k ≤ 1)
    (hEmit : u = 9 % 10 + (9 + k) % 10) :
    ((u = 9 ∧ k = 1) ∨ (u = 18 ∧ k = 0)) := by
  have cases : k = 0 ∨ k = 1 := by omega
  rcases cases with zero | one
  · rw [zero] at hEmit
    exact Or.inr ⟨hEmit,zero⟩
  · rw [one] at hEmit
    exact Or.inl ⟨hEmit,one⟩

#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 291 theorem same_lower_nine_low_zero_successor"
theorem same_lower_nine_low_zero_successor
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hA0 : A 0 = 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hCurrent : P i = 9) (hLow : carry P (i + 1) = 0)
    (hLower : LowerMismatch A V i) :
    ((i + 1 = V ∧ P (i + 1) = 10 ∧ U (i + 1) = 0 ∧
      carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1) ∨
     (i + 1 < V ∧ ∃ base, base ≤ 8 ∧ Matched A V (i + 1) base ∧
      P (i + 1) = base + 10 ∧ U (i + 1) = base ∧
      carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1 ∧ i + 2 < V ∧ i + 4 < L) ∨
     (i + 1 < V ∧ LowerMismatch A V (i + 1) ∧ P (i + 1) = 9 ∧
      ((U (i + 1) = 9 ∧ carry P (W - (i + 1)) = 1) ∨
       (U (i + 1) = 18 ∧ carry P (W - (i + 1)) = 0)) ∧
      carry P (i + 2) = 0 ∧ carry A (V - (i + 2)) = 0)) := by
  have emitU : U (i + 1) = P (i + 1) % 10 + (9 + carry P (W - (i + 1))) % 10 := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega),hLow,Nat.add_zero,hCurrent] at he
    exact he
  have lowP : carry P (i + 2) = P (i + 1) / 10 := by
    have he := row_low P (i + 1)
    simpa only [Nat.add_assoc,hLow,Nat.add_zero] using he
  by_cases terminal : i + 1 = V
  · have lowA1 : carry A 1 = 0 := by
      change (A 0 + 0) / 10 = 0
      rw [hA0]
    have outer := next_column_overflow_outer A V hA.1 hGrowA
    rw [hAP 0 (by omega),lowA1,hA0] at outer
    have pHead : P 0 = 10 := by omega
    have symmetry := hP.2.2.2.1 (i + 1) (by omega)
    have reflected : W - 1 - (i + 1) = 0 := by omega
    rw [reflected,pHead] at symmetry
    have firstP : carry P 1 = 1 := by
      change (P 0 + 0) / 10 = 1
      rw [pHead]
    have index : W - (i + 1) = 1 := by omega
    have backOne : carry P (W - (i + 1)) = 1 := by rw [index,firstP]
    rw [symmetry,backOne] at emitU
    rw [symmetry] at lowP
    exact Or.inl ⟨terminal,symmetry,emitU,backOne,lowP⟩
  · have room : i + 1 < V := by omega
    have phase := (same_lower_ancestor_phase_step A P V i hA room hGrowA hAP hLower).2
    rcases phase with ⟨base,bound,matched,sum⟩ | ⟨lower,pNine,backA⟩
    · have eBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      have backP : carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
        simpa only [Nat.add_assoc] using row_high P W (i + 1) hP (by omega)
      obtain ⟨kOne,uValue⟩ := lower_nine_normal_output base (P (i + 1))
        (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
        bound eBit sum backP emitU
      have plOne : carry P (i + 2) = 1 := by rw [sum] at lowP; omega
      have nextRoom := matched_terminal_room A V (i + 1) base room
        (Nat.le_of_eq hA0) hGrowA matched
      exact Or.inr (Or.inl ⟨room,base,bound,matched,sum,uValue,kOne,plOne,by omega,by omega⟩)
    · have kBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
      rw [pNine] at emitU
      have out := lower_nine_nine_output (carry P (W - (i + 1))) (U (i + 1)) kBit emitU
      rw [pNine] at lowP
      exact Or.inr (Or.inr ⟨room,lower,pNine,out,lowP,backA⟩)

#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 353 theorem same_u26_nine_one_fourteen_upper_ten_lower_nine_successor"
theorem same_u26_nine_one_fourteen_upper_ten_lower_nine_successor
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hFourteen : U 29 = 14) :
    ((((((((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
    carry U 30 = 1 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    FourteenNextValues (Q U L 29) (U 30) ∧
    ((32 ≤ V ∧ 34 ≤ L ∧ P 30 ≤ 7 ∧ U 30 = P 30 + 4 ∧
      carry P (W - 30) = 0 ∧ Matched A V 30 (P 30)) ∨
     (Q U L 29 = 14 ∧ P 30 = 10 ∧ U 30 = 5 ∧ A 30 = 9 ∧
      carry A (V - 29) = 0 ∧ carry A (V - 30) = 1 ∧ carry A (V - 31) = 1 ∧
      carry A 31 = 0 ∧ carry P (W - 30) = 1))) ∧
    32 ≤ V ∧ 34 ≤ L ∧ FourteenAncestorRows (Q U L 29) (P 30)) ∧
    ¬ HighExitBad (Q U L 29) (Q U L 30)) ∧
    FourteenFilteredRows (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31)) ∧
    (P 30 = 10 → 33 ≤ V ∧ 35 ≤ L)) ∧
    (P 30 ≤ 7 → P 30 ≤ P (30 + 1) + 1 ∧ P (30 + 1) ≤ P 30 + 10 ∧
    P 30 ≤ U (30 + 1) ∧ U (30 + 1) ≤ P 30 + 10 ∧
    ((P 30 ≤ P (30 + 1) ∧ P (30 + 1) ≤ P 30 + 9 ∧
      Matched A V (30 + 1) (P (30 + 1) - P 30) ∧ 30 + 2 < V ∧ 30 + 4 < L) ∨
     (0 < P 30 ∧ P (30 + 1) + 1 = P 30 ∧ U (30 + 1) + 1 = 2 * P 30 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 1 ∧ carry A (V - (30 + 1)) = 0 ∧
      carry A (V - (30 + 2)) = 0 ∧ carry A (30 + 2) = 1 ∧
      carry P (W - (30 + 1)) = 0) ∨
     (P (30 + 1) = P 30 + 10 ∧ U (30 + 1) = 2 * P 30 + 1 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 0 ∧ carry A (V - (30 + 1)) = 1 ∧
      carry A (V - (30 + 2)) = 1 ∧ carry A (30 + 2) = 0 ∧
      carry P (W - (30 + 1)) = 1 ∧ 30 + 4 ≤ V ∧ 30 + 6 ≤ L)))) ∧
    (P 30 ≤ 7 →
      (P 31 = P 30 + 10 → FourteenWrapRows 7 (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31))) ∧
      (P 31 + 1 = P 30 → FourteenWrapRows 9 (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31))))) ∧
    (P 30 = 10 →
    9 ≤ A 31 ∧ P 31 ≤ 9 ∧ U 31 ≤ 9 ∧
    ((A 31 = 9 ∧ P 31 = 9 ∧ U 31 ≤ 1 ∧
      carry A (V - 32) = 1 ∧ carry A 32 = 0 ∧
      carry P (W - 31) = U 31 ∧ carry P 32 = 1 ∧
      34 ≤ V ∧ 36 ≤ L) ∨
     (10 ≤ A 31 ∧ P 31 + 10 = A 31 ∧
      U 31 + 9 = A 31 ∧ carry P (W - 31) = 0 ∧
      Matched A V 31 (A 31 - 9) ∧ carry P 32 = 0 ∧
      32 < V ∧ 34 < L)))) ∧
    (P 30 = 10 → Q U L 29 = 14 ∧ U 30 = 5 ∧
    UpperFiveRows (T U L 30) (R U L 30) (Q U L 30)
      (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31)) ∧
    carry U 31 = 0 ∧ carry (T U L) 31 = 1 ∧ carry (R U L) 31 = 0 ∧
    (A 31 = 9 → U 31 ≤ 1 ∧ T U L 30 = 11 ∧ R U L 30 = 2 ∧ Q U L 30 = 5 ∧
      carry U (L - 31) = 0 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 0) ∧
    (9 ≤ Q U L 30 → U 31 = 9 ∧ A 31 = 18 ∧ P 31 = 8 ∧
      Matched A V 31 9 ∧ carry P 32 = 0 ∧ carry U (L - 32) = 1 ∧
      UpperFiveHighProfiles (Q U L 30) (T U L 31) (R U L 31) (Q U L 31)
        (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32))))) ∧
    (P 30 = 10 → 9 ≤ Q U L 30 →
    8 ≤ P 32 ∧ P 32 ≤ 18 ∧ 9 ≤ U 32 ∧ U 32 ≤ 18 ∧
    carry U 32 = 0 ∧ carry (T U L) 32 = 1 ∧ carry (R U L) 32 = 0 ∧
    EightMatchedPorts A P U V W L 31 ∧ UpperTenNextValues (Q U L 30) (Q U L 31) (U 32) ∧
    ((Q U L 30 = 9 ∨ Q U L 30 = 10) →
      P 32 = U 32 + 1 ∧ Matched A V 32 (U 32 - 8) ∧
      carry P (W - 32) = 1 ∧ carry P 33 = 1 ∧ 34 ≤ V ∧ 36 ≤ L) ∧
    (P 32 = 8 → Q U L 30 = 11 ∧ Q U L 31 = 0))) ∧
    (P 30 = 10 → Q U L 30 = 9 →
    Q U L 32 ≠ 4 ∧ Q U L 32 ≠ 13 ∧ Q U L 32 ≠ 18 ∧
    ((U 32 = 10 ∧ P 32 = 11 ∧ Matched A V 32 2) ∨
     (U 32 = 11 ∧ P 32 = 12 ∧ Matched A V 32 3)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    Q U L 31 = 0 ∧ U 32 ≠ 17 ∧ U 32 ≠ 18 ∧
    Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 9 ∧
    Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧ Q U L 32 ≠ 18 ∧
    ((U 32 = 9 ∧ P 32 = 10 ∧ Matched A V 32 1 ∧ carry P 33 = 1) ∨
     (U 32 = 14 ∧ P 32 = 15 ∧ Matched A V 32 6 ∧ carry P 33 = 1) ∨
     (U 32 = 15 ∧ P 32 = 16 ∧ Matched A V 32 7 ∧ carry P 33 = 1) ∨
     (U 32 = 16 ∧ P 32 = 8 ∧ LowerMismatch A V 32 ∧
       carry P (W - 32) = 0 ∧ carry P 33 = 0) ∨
     (U 32 = 16 ∧ P 32 = 17 ∧ Matched A V 32 8 ∧ carry P 33 = 1)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    nextColumns (Q U L) L 32 ≤ 2 ∧
    carry (nextColumns (Q U L) L) 32 = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 = 0 ∧
    carry (nextColumns (Q U L) L) ((L + 1) - 32) = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 32) = 0 ∧
    (Q U L 32 = 0 ∨ Q U L 32 = 1 ∨ Q U L 32 = 2 ∨ Q U L 32 = 10 ∨ Q U L 32 = 11) ∧
    ElevenZeroProfiles (U 32) (T U L 32) (R U L 32) (Q U L 32)
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    U 32 ≠ 15 ∧ Q U L 32 ≠ 2 ∧ (U 32 = 9 → Q U L 32 = 0) ∧
    ((U 32 = 9 ∧ Q U L 32 = 0) ∨
     (U 32 = 14 ∧ (Q U L 32 = 0 ∨ Q U L 32 = 1)) ∨
     (U 32 = 16 ∧ (Q U L 32 = 10 ∨ Q U L 32 = 11))))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    Q U L 32 ≠ 1 ∧
    (U 32 = 9 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 0 ∧
      (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧ P 33 = 8 ∧ Matched A V 33 7 ∧ carry P 34 = 0 ∧
      carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∧
    (U 32 = 14 → Q U L 32 = 0 ∧ U 33 = 14 ∧ P 33 = 8 ∧ Matched A V 33 2 ∧ carry P 34 = 0 ∧
      Q U L 33 ≠ 3 ∧
      ((T U L 33 = 9 ∧ R U L 33 = 0 ∧ (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧
        carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∨
       (T U L 33 = 10 ∧ R U L 33 = 1 ∧ Q U L 33 = 2 ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 0) ∨
       (T U L 33 = 10 ∧ R U L 33 = 2 ∧ (Q U L 33 = 4 ∨ Q U L 33 = 5) ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) + 4 = Q U L 33))) ∧
    (U 32 = 16 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 9 ∧ P 33 = 10 ∧ carry P 34 = 1 ∧
      carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧
      carry (R U L) (L - 34) = Q U L 32 - 10 ∧
      (Q U L 32 = 10 → Q U L 33 = 18) ∧ (Q U L 32 = 11 → Q U L 33 = 9) ∧
      (P 32 = 17 → 33 < V ∧ Matched A V 33 2) ∧
      (P 32 = 8 → ((33 < V ∧ Matched A V 33 0) ∨ 33 = V))))) ∧
    ((P 30 = 10 → Q U L 30 = 11 →
  (U 32 = 9 → Q U L 33 = 1 →
    34 < V ∧ (U 34 = 17 ∨ U 34 = 18) ∧ P 34 = 9 ∧ Matched A V 34 2 ∧ carry P 35 = 0) ∧
  (U 32 = 14 → Q U L 33 ≠ 1 ∧
    (Q U L 33 = 0 →
      U 34 = 9 ∧ T U L 34 = 9 ∧ R U L 34 = 0 ∧ (Q U L 34 = 0 ∨ Q U L 34 = 1) ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧
      carry (R U L) (L - 35) = Q U L 34 ∧
      ((P 34 = 1 ∧ LowerMismatch A V 34 ∧ carry P 35 = 0) ∨
       (P 34 = 10 ∧ Matched A V 34 8 ∧ carry P 35 = 1)))) ∧
  (U 32 = 16 → U 34 ≤ 9 ∧
    (33 = V → U 34 = 1) ∧
    (Q U L 32 = 10 → U 34 = 0 ∨ U 34 = 1) ∧
    (Q U L 32 = 11 → U 34 = 1 ∨ U 34 = 2 ∨ U 34 = 3 ∨ U 34 = 4 ∨ U 34 = 9))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 →
  Q U L 33 = 18 ∧
  Q U L 34 ≠ 4 ∧ Q U L 34 ≠ 8 ∧ Q U L 34 ≠ 12 ∧
  Q U L 34 ≠ 13 ∧ Q U L 34 ≠ 17 ∧ Q U L 34 ≠ 18 ∧
  (((U 34 = 0 ∧ T U L 34 = 2 ∧ R U L 34 = 5 ∧ Q U L 34 = 10 ∧
      carry U (L - 35) = 1 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 0) ∨
    (U 34 = 0 ∧ T U L 34 = 2 ∧ R U L 34 = 5 ∧ Q U L 34 = 11 ∧
      carry U (L - 35) = 1 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 1) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 7 ∧ Q U L 34 = 14 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 0) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 7 ∧ Q U L 34 = 15 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 1) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 8 ∧ Q U L 34 = 16 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧ carry (R U L) (L - 35) = 0)) ∧
   (U 34 = 0 → 35 < V ∧ P 34 = 9 ∧ carry P 35 = 1 ∧
     carry P (W - 34) = 0 ∧ carry P (W - 35) = 0 ∧
     (Matched A V 34 7 ∨ Matched A V 34 9))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 →
  Q U L 34 ≠ 10 ∧
  (Q U L 34 = 11 ∨ Q U L 34 = 14 ∨ Q U L 34 = 15 ∨ Q U L 34 = 16) ∧
  (U 34 = 0 → Q U L 34 = 11 ∧ 36 < V ∧
    P 35 = 9 ∧ U 35 = 9 ∧ T U L 35 = 9 ∧ R U L 35 = 18 ∧
    (Q U L 35 = 16 ∨ Q U L 35 = 17) ∧
    carry U 35 = 0 ∧ carry (T U L) 35 = 0 ∧ carry (R U L) 35 = 0 ∧
    carry P 36 = 1 ∧ carry P (W - 36) = 0 ∧
    carry U (L - 36) = 1 ∧ carry (T U L) (L - 36) = 0 ∧
    carry (R U L) (L - 35) = 1 ∧
    (Matched A V 35 2 ∨ Matched A V 35 0)))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
  U 36 ≠ 9 ∧ 10 ≤ U 36 ∧ U 36 ≤ 14 ∧ P 36 + 10 = U 36 ∧ P 36 ≤ 4 ∧ carry P 37 = 0 ∧
  (Q U L 35 = 16 → U 36 ≤ 12) ∧ (Q U L 35 = 17 → 12 ≤ U 36) ∧
  ((37 < V ∧ ∃ base, base ≤ 4 ∧ Matched A V 36 base ∧ (P 36 = base ∨ P 36 = base + 2)) ∨
    (Q U L 35 = 16 ∧ U 36 = 11 ∧ P 36 = 1 ∧ LowerMismatch A V 36)))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
    ((37 < V ∧ Matched A V 36 (P 36) ∧
    (P 36 ≤ P (36 + 1) + 1 ∧ P (36 + 1) ≤ P 36 + 10 ∧
    P 36 ≤ U (36 + 1) ∧ U (36 + 1) ≤ P 36 + 10 ∧
    ((P 36 ≤ P (36 + 1) ∧ P (36 + 1) ≤ P 36 + 9 ∧
      Matched A V (36 + 1) (P (36 + 1) - P 36) ∧ 36 + 2 < V ∧ 36 + 4 < L) ∨
     (0 < P 36 ∧ P (36 + 1) + 1 = P 36 ∧ U (36 + 1) + 1 = 2 * P 36 ∧
      A (36 + 1) = 9 ∧ carry A (V - 36) = 1 ∧ carry A (V - (36 + 1)) = 0 ∧
      carry A (V - (36 + 2)) = 0 ∧ carry A (36 + 2) = 1 ∧
      carry P (W - (36 + 1)) = 0) ∨
     (P (36 + 1) = P 36 + 10 ∧ U (36 + 1) = 2 * P 36 + 1 ∧
      A (36 + 1) = 9 ∧ carry A (V - 36) = 0 ∧ carry A (V - (36 + 1)) = 1 ∧
      carry A (V - (36 + 2)) = 1 ∧ carry A (36 + 2) = 0 ∧
      carry P (W - (36 + 1)) = 1 ∧ 36 + 4 ≤ V ∧ 36 + 6 ≤ L)))) ∨
    (37 < V ∧ ∃ base, base ≤ 2 ∧ P 36 = base + 2 ∧ Matched A V 36 base ∧
    (base ≤ P (36 + 1) + 1 ∧ P (36 + 1) ≤ base + 10 ∧
    base + 2 ≤ U (36 + 1) ∧ U (36 + 1) ≤ base + 12 ∧
    ((base ≤ P (36 + 1) ∧ P (36 + 1) ≤ base + 9 ∧
      Matched A V (36 + 1) (P (36 + 1) - base) ∧ 36 + 2 < V ∧ 36 + 4 < L ∧
      ((P (36 + 1) ≤ 8 ∧ U (36 + 1) = P (36 + 1) + base + 2 ∧ carry P (W - (36 + 1)) = 0) ∨
       (P (36 + 1) = 9 ∧ U (36 + 1) = base + 11 + carry P (W - (36 + 1))) ∨
       (10 ≤ P (36 + 1) ∧ U (36 + 1) + 7 = P (36 + 1) + base ∧ carry P (W - (36 + 1)) = 1))) ∨
     (0 < base ∧ P (36 + 1) + 1 = base ∧ U (36 + 1) = 2 * base + 1 ∧
      LowerMismatch A V (36 + 1) ∧ carry P (W - (36 + 1)) = 0) ∨
     (P (36 + 1) = base + 10 ∧ U (36 + 1) = 2 * base + 3 ∧
      UpperMismatch A V (36 + 1) ∧ carry P (W - (36 + 1)) = 1 ∧ 36 + 4 ≤ V ∧ 36 + 6 ≤ L)))) ∨
    (Q U L 35 = 16 ∧ U 36 = 11 ∧ P 36 = 1 ∧ LowerMismatch A V 36 ∧
    (((36 + 1 = V ∧ P (36 + 1) = 10 ∧ U (36 + 1) = 2 ∧
      carry P (W - (36 + 1)) = 1 ∧ carry P (36 + 2) = 1) ∨
     (36 + 1 < V ∧ ∃ base, base ≤ 8 ∧ Matched A V (36 + 1) base ∧
      P (36 + 1) = base + 10 ∧ U (36 + 1) = base + 2 ∧
      carry P (W - (36 + 1)) = 1 ∧ carry P (36 + 2) = 1 ∧ 36 + 2 < V ∧ 36 + 4 < L) ∨
     (36 + 1 < V ∧ LowerMismatch A V (36 + 1) ∧ P (36 + 1) = 9 ∧
      (U (36 + 1) = 10 ∨ U (36 + 1) = 11) ∧
      carry P (36 + 2) = 0 ∧ carry A (V - (36 + 2)) = 0))))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
  37 < V ∧
  (Q U L 35 = 16 → U 36 = 11 → U 37 ≠ 2) ∧
  (LowerMismatch A V 36 →
    ((∃ base, 1 ≤ base ∧ base ≤ 8 ∧ Matched A V 37 base ∧
      P 37 = base + 10 ∧ U 37 = base + 2 ∧
      carry P (W - 37) = 1 ∧ carry P 38 = 1 ∧ 38 < V ∧ 40 < L) ∨
     (LowerMismatch A V 37 ∧ P 37 = 9 ∧ (U 37 = 10 ∨ U 37 = 11) ∧
      carry P 38 = 0 ∧ carry A (V - 38) = 0))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
  LowerMismatch A V 36 →
  38 < V ∧
  (LowerMismatch A V 37 → U 38 ≠ 0 ∧
    ((∃ base, 1 ≤ base ∧ base ≤ 8 ∧ Matched A V 38 base ∧
      P 38 = base + 10 ∧ U 38 = base ∧
      carry P (W - 38) = 1 ∧ carry P 39 = 1 ∧ 39 < V ∧ 41 < L) ∨
     (LowerMismatch A V 38 ∧ P 38 = 9 ∧
      ((U 38 = 9 ∧ carry P (W - 38) = 1) ∨
       (U 38 = 18 ∧ carry P (W - 38) = 0)) ∧
      carry P 39 = 0 ∧ carry A (V - 39) = 0)))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_lower_return_interior A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qEleven uSixteen qTen zero lower36
  have current := previous.2 pTen qEleven uSixteen qTen zero
  have room37 : 37 < V := current.1
  have currentPort := current.2.2 lower36
  have phase := previous.1.2 pTen qEleven uSixteen qTen zero
  have qAndU : Q U L 35 = 16 ∧ U 36 = 11 := by
    clear previous current currentPort
    rcases phase with ⟨_room,matched,_port⟩ | ⟨_room,base,_bound,_sum,matched,_port⟩ |
        ⟨qSixteen,uEleven,_pOne,_lower,_port⟩
    · have equality := matched.2
      clear _port
      have one := lower36.2.1
      have zero := lower36.2.2
      omega
    · have equality := matched.2
      clear _port
      have one := lower36.2.1
      have zero := lower36.2.2
      omega
    · exact ⟨qSixteen,uEleven⟩
  obtain ⟨qSixteen,uEleven⟩ := qAndU
  obtain ⟨_q34,_room,_p35,u35,t35,r35,_q35,ul35,tl35,rl35,
      _pl36,_ph36,_uh36,_th36,_rh35,_am35⟩ :=
    (previous.1.1.1.2 pTen qEleven uSixteen qTen).2.2 zero
  clear previous current phase _q34 _room _p35 _q35 _pl36 _ph36 _uh36 _th36 _rh35 _am35
  clear hV hA24 hAl25 hP25 hPl25 hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24
    hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
    pTen qEleven uSixteen qTen zero
  have lowU36 : carry U 36 = 0 := by
    have he := row_low U 35
    simpa only [u35,ul35,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using he
  have lowT36 : carry (T U L) 36 = 0 := by
    have he := row_low (T U L) 35
    simpa only [t35,tl35,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using he
  have lowR36 : carry (R U L) 36 = 1 := by
    have he := row_low (R U L) 35
    simpa only [r35,rl35,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using he
  have noZero : (U 37 = 10 ∨ U 37 = 11) → U 38 ≠ 0 := by
    clear currentPort
    intro uCases
    have result := same_eleven_lower_following_zero_impossible U L 35 hU hT hR hQ hB
      (by omega) hcU hcT hcR hcQ hcB hcC hsmall qSixteen uEleven uCases
      lowU36 lowT36 lowR36
    simpa only [Nat.reduceAdd] using result
  rcases currentPort with ⟨base,_positive,_bound,matched,_pNext,_uNext,_back,_low,afterRoom,_wordRoom⟩ |
      ⟨lower37,pNine,uCases,lowP38,_backA⟩
  · refine ⟨afterRoom,?_⟩
    intro lower37
    have equality := matched.2
    have one := lower37.2.1
    have zero := lower37.2.2
    omega
  · have notZero := noZero uCases
    have successor := same_lower_nine_low_zero_successor A P U V W L 37 hA hP hWV hLW
      room37 hA0 hGrowA hGrowP hAP hPU pNine lowP38 lower37
    rcases successor with ⟨_terminal,_pTen,uZero,_back,_low⟩ |
        ⟨nextRoom,base,bound,matched,pNext,uNext,back,low,afterRoom,wordRoom⟩ |
        ⟨nextRoom,nextLower,nextPNine,outputs,low,backA⟩
    · exact False.elim (notZero (by simpa only [Nat.reduceAdd] using uZero))
    · have positive : 1 ≤ base := by
        have eq : U 38 = base := by simpa only [Nat.reduceAdd] using uNext
        omega
      refine ⟨by simpa only [Nat.reduceAdd] using nextRoom,?_⟩
      intro _sameLower37
      exact ⟨notZero,Or.inl ⟨base,positive,bound,
        by simpa only [Nat.reduceAdd] using matched,
        by simpa only [Nat.reduceAdd] using pNext,
        by simpa only [Nat.reduceAdd] using uNext,
        by simpa only [Nat.reduceAdd] using back,
        by simpa only [Nat.reduceAdd] using low,
        by simpa only [Nat.reduceAdd] using afterRoom,
        by simpa only [Nat.reduceAdd] using wordRoom⟩⟩
    · refine ⟨by simpa only [Nat.reduceAdd] using nextRoom,?_⟩
      intro _sameLower37
      exact ⟨notZero,Or.inr ⟨by simpa only [Nat.reduceAdd] using nextLower,
        by simpa only [Nat.reduceAdd] using nextPNine,
        by simpa only [Nat.reduceAdd] using outputs,
        by simpa only [Nat.reduceAdd] using low,
        by simpa only [Nat.reduceAdd] using backA⟩⟩

#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 666 #print axioms same_lower_nine_low_zero_successor"
#print axioms same_lower_nine_low_zero_successor
#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "before original line 667 #print axioms same_u26_nine_one_fourteen_upper_ten_lower_nine_successor"
#print axioms same_u26_nine_one_fourteen_upper_ten_lower_nine_successor
end P196.Research.UpperTenLowerNineSuccessor
#eval IO.FS.writeFile "FOLLOWING_LOWER_COMPILE_PROGRESS_0002.txt" "complete"
