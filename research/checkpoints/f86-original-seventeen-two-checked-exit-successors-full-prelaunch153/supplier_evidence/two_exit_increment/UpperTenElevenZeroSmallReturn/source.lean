import UpperTenElevenZeroSuccessor
namespace P196.Research.UpperTenElevenZeroSmallReturn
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



private theorem offset_value (p offset base : Nat) (sum : p = offset + base) :
    base = p - offset := by omega



private theorem matched_next_from_numeric_value (A P : Nat → Nat) (V i base value : Nat)
    (hA : Admissible V A) (room : i + 1 < V) (grow : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 9) (matched : Matched A V i base)
    (hp : P (i + 1) = value) (notLower : value + 1 ≠ base) (notUpper : value ≠ base + 10) :
    Matched A V (i + 1) (value - base) := by
  have phase := (same_matched_ancestor_phase_step A P V i base hA room grow hAP hBase matched).2
  rcases phase with ⟨next,_bound,nextMatched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩
  · have val := offset_value value base next (hp.symm.trans sum)
    simpa only [val] using nextMatched
  · exact False.elim (notLower (by simpa only [hp] using sum))
  · exact False.elim (notUpper (hp.symm.trans sum))



private theorem matched_next_lower (A P : Nat → Nat) (V i base : Nat)
    (hA : Admissible V A) (room : i + 1 < V) (grow : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 9) (matched : Matched A V i base) :
    base ≤ P (i + 1) + 1 := by
  have phase := (same_matched_ancestor_phase_step A P V i base hA room grow hAP hBase matched).2
  rcases phase with ⟨next,_bound,_matched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩ <;> omega


private theorem zero_nine_small_successor (p u t a : Nat)
    (lower : 6 ≤ p) (upper : p ≤ 9) (aBit : a ≤ 1) (tSmall : t ≤ 9)
    (emitU : u = (p + 1) % 10 + 9)
    (emitT : t = u % 10 + (u + a) % 10) :
    p = 9 ∧ u = 9 ∧ t = 9 ∧ a = 1 := by
  by_cases pNine : p = 9
  · have uNine : u = 9 := by simpa only [pNine,Nat.reduceAdd,Nat.reduceMod] using emitU
    have aCases : a = 0 ∨ a = 1 := by omega
    rcases aCases with aZero | aOne
    · have tEighteen : t = 18 := by
        simpa only [uNine,aZero,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using emitT
      omega
    · have tNine : t = 9 := by
        simpa only [uNine,aOne,Nat.reduceAdd,Nat.reduceMod] using emitT
      exact ⟨pNine,uNine,tNine,aOne⟩
  · have pSmall : p + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt pSmall] at emitU
    have uHigh : 10 ≤ u := by omega
    have uLow : u - 10 < 10 := by omega
    have uaHigh : 10 ≤ u + a := by omega
    have uaLow : u + a - 10 < 10 := by omega
    rw [Nat.mod_eq_sub_mod uHigh,Nat.mod_eq_of_lt uLow,
      Nat.mod_eq_sub_mod uaHigh,Nat.mod_eq_of_lt uaLow] at emitT
    omega



private theorem zero_return_numeric_bounds (p u t r z a b c : Nat)
    (pBound : p ≤ 9) (aBit : a ≤ 1) (bBit : b ≤ 1) (cBit : c ≤ 1)
    (emitU : u = (p + 1) % 10 + 9)
    (highU : 1 = (u + a) / 10) (highT : 0 = (t + b) / 10)
    (highR : z - 16 = (r + c) / 10)
    (emitT : t = u % 10 + (u + a) % 10)
    (emitR : r = t % 10 + (t + b) % 10) :
    (z = 16 → 10 ≤ u ∧ u ≤ 12) ∧
    (z = 17 → u = 9 ∨ (12 ≤ u ∧ u ≤ 14)) ∧
    (u = 9 → p = 9 ∧ t = 9 ∧ r = 18 ∧ a = 1 ∧ b = 0) ∧
    (10 ≤ u → p + 10 = u) := by
  have pCases : (p = 9 ∧ u = 9) ∨ (p + 10 = u ∧ 10 ≤ u ∧ u ≤ 18) := by
    by_cases nine : p = 9
    · exact Or.inl ⟨nine,by simpa only [nine,Nat.reduceAdd,Nat.reduceMod] using emitU⟩
    · have small : p + 1 < 10 := by omega
      rw [Nat.mod_eq_of_lt small] at emitU
      exact Or.inr ⟨by omega,by omega,by omega⟩
  have tSmall : t < 10 := by omega
  have tbSmall : t + b < 10 := by omega
  rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at emitR
  have atNine : u = 9 → p = 9 ∧ t = 9 ∧ r = 18 ∧ a = 1 ∧ b = 0 := by
    intro nine
    have pNine : p = 9 := by rcases pCases with h | h <;> omega
    have aOne : a = 1 := by rw [nine] at highU; omega
    have tNine : t = 9 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using emitT
    have bZero : b = 0 := by omega
    exact ⟨pNine,tNine,by omega,aOne,bZero⟩
  have highRange : 10 ≤ u → u ≤ 14 ∧ t = 2 * (u - 10) + a := by
    intro lower
    have upper : u ≤ 18 := by rcases pCases with h | h <;> omega
    have remSmall : u - 10 < 10 := by omega
    have sumLower : 10 ≤ u + a := by omega
    have sumSmall : u + a - 10 < 10 := by omega
    rw [Nat.mod_eq_sub_mod lower,Nat.mod_eq_of_lt remSmall,
      Nat.mod_eq_sub_mod sumLower,Nat.mod_eq_of_lt sumSmall] at emitT
    exact ⟨by omega,by omega⟩
  refine ⟨?_,?_,atNine,?_⟩
  · intro sixteen
    rcases pCases with nine | normal
    · have fields := atNine nine.2
      rw [sixteen,fields.2.2.1] at highR
      omega
    · have range := highRange normal.2.1
      rw [sixteen] at highR
      exact ⟨normal.2.1,by omega⟩
  · intro seventeen
    rcases pCases with nine | normal
    · exact Or.inl nine.2
    · have range := highRange normal.2.1
      rw [seventeen] at highR
      exact Or.inr ⟨by omega,range.1⟩
  · intro lower
    rcases pCases with nine | normal
    · omega
    · exact normal.1

private theorem eighteen_low_zero_back_identity (q c : Nat) (bit : c ≤ 1)
    (emit : q = 18 % 10 + (18 + c) % 10) : c = q - 16 := by
  have cases : c = 0 ∨ c = 1 := by omega
  rcases cases with zero | one
  · have q16 : q = 16 := by
      simpa only [zero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using emit
    omega
  · have q17 : q = 17 := by
      simpa only [one,Nat.reduceAdd,Nat.reduceMod] using emit
    omega

private theorem eighteen_low_one_emission (q c : Nat) (bit : c ≤ 1)
    (emit : q = (18 + 1) % 10 + (18 + c) % 10) :
    (q = 17 ∨ q = 18) ∧ (q ≠ 18 → c = 0) := by
  have cases : c = 0 ∨ c = 1 := by omega
  rcases cases with zero | one
  · have q17 : q = 17 := by
      simpa only [zero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using emit
    exact ⟨Or.inl q17,fun _ => zero⟩
  · have q18 : q = 18 := by
      simpa only [one,Nat.reduceAdd,Nat.reduceMod] using emit
    exact ⟨Or.inr q18,fun h => False.elim (h q18)⟩

private theorem future_seventeen_ten_not_eighteen
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L)) (room : i + 1 < L)
    (grow : carry q L = 1) (ngB : carry (nextColumns q L) (L + 1) = 0)
    (ngC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (smallD : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (qSeventeen : q i = 17) (bTen : nextColumns q L i = 10) :
    q (i + 1) ≠ 18 := by
  intro nextEighteen
  have lowBit := row_bit q L i hq (by omega)
  have low := row_low q i
  rw [qSeventeen] at low
  have lowOne : carry q (i + 1) = 1 := by omega
  have afterBit := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
  have high := row_high q L (i + 1) hq room
  simp only [Nat.add_assoc,Nat.reduceAdd,nextEighteen] at high
  have highOne : carry q (L - (i + 1)) = 1 := by omega
  have emit := row_grow q L i hq room grow
  have nextB : nextColumns q L (i + 1) = 17 := by
    simpa only [nextEighteen,qSeventeen,lowOne,highOne,Nat.reduceAdd,Nat.reduceMod] using emit
  have compatible := two_nongrowth_profile_adjacent (nextColumns q L) (L + 1)
    hB.2.2.1 hB.2.2.2.1 ngB ngC smallD i (by omega)
  rw [bTen,nextB] at compatible
  exact (by decide : ¬ Compatible 10 17) compatible

private theorem low_matched_two_zero_next (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (room : i + 1 < V) (grow : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (matched : Matched A V i 2 ∨ Matched A V i 0)
    (bound : P (i + 1) ≤ 4) :
    (∃ base, base ≤ 4 ∧ Matched A V (i + 1) base ∧
      (P (i + 1) = base ∨ P (i + 1) = base + 2)) ∨
    (P (i + 1) = 1 ∧ LowerMismatch A V (i + 1)) := by
  rcases matched with two | zero
  · have phase := (same_matched_ancestor_phase_step A P V i 2 hA room grow hAP (by decide) two).2
    rcases phase with ⟨base,_upper,next,sum⟩ | ⟨lower,sum⟩ | ⟨_upper,sum⟩
    · exact Or.inl ⟨base,by omega,next,Or.inr (by omega)⟩
    · exact Or.inr ⟨by omega,lower⟩
    · omega
  · have phase := (same_matched_ancestor_phase_step A P V i 0 hA room grow hAP (by decide) zero).2
    rcases phase with ⟨base,_upper,next,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩
    · exact Or.inl ⟨base,by omega,next,Or.inl (by omega)⟩
    · omega
    · omega

theorem same_high_matched_nine_excludes_zero_reflected_r
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (room : i + 1 < V) (matched : Matched A V i 7 ∨ Matched A V i 9)
    (pNine : P i = 9) (pLow : carry P (i + 1) = 1)
    (pBack : carry P (W - (i + 1)) = 0)
    (lowU : carry U (i + 1) = 0) (lowT : carry (T U L) (i + 1) = 0)
    (tBack : carry (T U L) (L - (i + 1)) = 0)
    (rBack : carry (R U L) (L - (i + 1)) = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) : False := by
  have pRoom : i + 1 < W := by omega
  have uRoom : i + 1 < L := by omega
  have pLower : 6 ≤ P (i + 1) := by
    rcases matched with seven | nine
    · have bound := matched_next_lower A P V i 7 hA room hGrowA hAP (by decide) seven
      omega
    · have bound := matched_next_lower A P V i 9 hA room hGrowA hAP (by decide) nine
      omega
  have pHigh := row_high P W (i + 1) hP pRoom
  simp only [Nat.add_assoc,Nat.reduceAdd,pBack] at pHigh
  have pUpper : P (i + 1) ≤ 9 := by omega
  have aBit := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have bBit := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have cBit := row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)
  have tHigh := row_high (T U L) L (i + 1) hT uRoom
  simp only [Nat.add_assoc,Nat.reduceAdd,tBack] at tHigh
  have tSmall : T U L (i + 1) ≤ 9 := by omega
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 9 := by
    have he := row_grow P W i hP pRoom hGrowP
    simpa only [hPU (i + 1) (by omega),pNine,pLow,pBack,Nat.add_zero,Nat.reduceMod] using he
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    have he := row_ng U L (i + 1) hU uRoom hcU
    change T U L (i + 1) = _ at he
    simpa only [Nat.add_assoc,Nat.reduceAdd,lowU,Nat.add_zero] using he
  obtain ⟨_pNext,_uNext,tNext,_aOne⟩ := zero_nine_small_successor
    (P (i + 1)) (U (i + 1)) (T U L (i + 1)) (carry U (L - (i + 2)))
    pLower pUpper aBit tSmall emitU emitT
  have bZero : carry (T U L) (L - (i + 2)) = 0 := by rw [tNext] at tHigh; omega
  have rNext : R U L (i + 1) = 18 := by
    have he := row_ng (T U L) L (i + 1) hT uRoom hcT
    change R U L (i + 1) = _ at he
    simpa only [Nat.add_assoc,Nat.reduceAdd,tNext,lowT,bZero,Nat.add_zero,Nat.reduceMod] using he
  have high := row_high (R U L) L (i + 1) hR uRoom
  simp only [Nat.add_assoc,Nat.reduceAdd,rNext,rBack] at high
  omega

theorem same_u26_nine_one_fourteen_upper_ten_eleven_zero_small_return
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
    (((((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
    (Q U L 35 = 16 ∧ U 36 = 11 ∧ P 36 = 1 ∧ LowerMismatch A V 36))) := by
  have previous := same_u26_nine_one_fourteen_upper_ten_eleven_zero_successor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pTen qEleven uSixteen qTen zero
  obtain ⟨q34,room,p35,u35,t35,r35,q35Values,lowU35,lowT35,lowR35,
    lowP36,backP36,backU36,backT36,_backR35,matched35⟩ :=
    ((previous.2 pTen qEleven uSixteen qTen).2.2 zero)
  clear previous _backR35
  clear hV hA24 hAl25 hP25 hPl25 hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24
    hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen pTen qEleven uSixteen qTen zero
  have pRoom : 36 < W := by omega
  have uRoom : 36 < L := by omega
  have pHigh36 := row_high P W 36 hP pRoom
  simp only [Nat.reduceAdd,backP36] at pHigh36
  have pBound : P 36 ≤ 9 := by omega
  have lowU36 : carry U 36 = 0 := by rw [row_low U 35,u35,lowU35]
  have lowT36 : carry (T U L) 36 = 0 := by rw [row_low (T U L) 35,t35,lowT35]
  have lowR36 : carry (R U L) 36 = 1 := by rw [row_low (R U L) 35,r35,lowR35]
  have aBit := row_bit U L (L - 37) hU (Nat.sub_le _ _)
  have bBit := row_bit (T U L) L (L - 37) hT (Nat.sub_le _ _)
  have cBit := row_bit (R U L) L (L - 37) hR (Nat.sub_le _ _)
  have c36Bit := row_bit (R U L) L (L - 36) hR (Nat.sub_le _ _)
  have q35Emit : Q U L 35 = 18 % 10 + (18 + carry (R U L) (L - 36)) % 10 := by
    have he := row_ng (R U L) L 35 hR (by omega) hcR
    change Q U L 35 = _ at he
    simpa only [Nat.reduceAdd,r35,lowR35,Nat.add_zero] using he
  have backR36 := eighteen_low_zero_back_identity (Q U L 35) (carry (R U L) (L - 36)) c36Bit q35Emit
  have highU := row_high U L 36 hU uRoom
  have highT := row_high (T U L) L 36 hT uRoom
  have highR := row_high (R U L) L 36 hR uRoom
  simp only [Nat.reduceAdd,backU36] at highU
  simp only [Nat.reduceAdd,backT36] at highT
  simp only [Nat.reduceAdd,backR36] at highR
  have emitU : U 36 = (P 36 + 1) % 10 + 9 := by
    have he := row_grow P W 35 hP pRoom hGrowP
    simpa only [Nat.reduceAdd,hPU 36 (by omega),p35,lowP36,backP36,Nat.add_zero,Nat.reduceMod] using he
  have emitT : T U L 36 = U 36 % 10 + (U 36 + carry U (L - 37)) % 10 := by
    have he := row_ng U L 36 hU uRoom hcU
    change T U L 36 = _ at he
    simpa only [Nat.reduceAdd,lowU36,Nat.add_zero] using he
  have emitR : R U L 36 = T U L 36 % 10 + (T U L 36 + carry (T U L) (L - 37)) % 10 := by
    have he := row_ng (T U L) L 36 hT uRoom hcT
    change R U L 36 = _ at he
    simpa only [Nat.reduceAdd,lowT36,Nat.add_zero] using he
  obtain ⟨range16,range17,atNine,pRelation⟩ := zero_return_numeric_bounds
    (P 36) (U 36) (T U L 36) (R U L 36) (Q U L 35)
    (carry U (L - 37)) (carry (T U L) (L - 37)) (carry (R U L) (L - 37))
    pBound aBit bBit cBit emitU highU highT highR emitT emitR
  have notNine : U 36 ≠ 9 := by
    intro nine
    obtain ⟨pNine,tNine,rEighteen,_aOne,bZero⟩ := atNine nine
    have qSeventeen : Q U L 35 = 17 := by
      rcases q35Values with sixteen | seventeen
      · have lower := (range16 sixteen).1
        omega
      · exact seventeen
    have qLow34 := row_bit (Q U L) L 34 hQ (by omega)
    have qLow35 := row_low (Q U L) 34
    rw [q34] at qLow35
    have qLowOne : carry (Q U L) 35 = 1 := by
      apply qLow35.trans
      have cases : carry (Q U L) 34 = 0 ∨ carry (Q U L) 34 = 1 := by omega
      rcases cases with zero | one
      · simp only [zero,Nat.reduceAdd,Nat.reduceDiv]
      · simp only [one,Nat.reduceAdd,Nat.reduceDiv]
    have qAfterBit := row_bit (Q U L) L (L - 36) hQ (Nat.sub_le _ _)
    have qHigh35 := row_high (Q U L) L 35 hQ (by omega)
    simp only [Nat.reduceAdd,qSeventeen] at qHigh35
    have qHighOne : carry (Q U L) (L - 35) = 1 := by omega
    have bTen : nextColumns (Q U L) L 35 = 10 := by
      have he := row_grow (Q U L) L 34 hQ (by omega) hcQ
      simpa only [Nat.reduceAdd,q34,qSeventeen,qLowOne,qHighOne,Nat.reduceMod] using he
    have notEighteen := future_seventeen_ten_not_eighteen (Q U L) L 35 hQ hB uRoom
      hcQ hcB hcC hsmall qSeventeen bTen
    have emitQ : Q U L 36 = (18 + 1) % 10 + (18 + carry (R U L) (L - 37)) % 10 := by
      have he := row_ng (R U L) L 36 hR uRoom hcR
      change Q U L 36 = _ at he
      simpa only [Nat.reduceAdd,rEighteen,lowR36] using he
    have cZero := (eighteen_low_one_emission (Q U L 36) (carry (R U L) (L - 37)) cBit emitQ).2 notEighteen
    have nextMatched : Matched A V 36 7 ∨ Matched A V 36 9 := by
      rcases matched35 with two | zero
      · have matchSeven := matched_next_from_numeric_value A P V 35 2 9 hA room hGrowA hAP
          (by decide) two pNine (by decide) (by decide)
        exact Or.inl (by simpa only [Nat.reduceAdd,Nat.reduceSub] using matchSeven)
      · have matchNine := matched_next_from_numeric_value A P V 35 0 9 hA room hGrowA hAP
          (by decide) zero pNine (by decide) (by decide)
        exact Or.inr (by simpa only [Nat.reduceAdd,Nat.reduceSub] using matchNine)
    have nextRoom : 37 < V := by
      rcases nextMatched with seven | nineMatch
      · exact matched_terminal_room A V 36 7 room (Nat.le_of_eq hA0) hGrowA seven
      · exact matched_terminal_room A V 36 9 room (Nat.le_of_eq hA0) hGrowA nineMatch
    have lowP37 : carry P 37 = 1 := by rw [row_low P 36,pNine,lowP36]
    have backP37 : carry P (W - 37) = 0 := by rw [pNine] at pHigh36; omega
    have lowU37 : carry U 37 = 0 := by rw [row_low U 36,nine,lowU36]
    have lowT37 : carry (T U L) 37 = 0 := by rw [row_low (T U L) 36,tNine,lowT36]
    exact same_high_matched_nine_excludes_zero_reflected_r A P U V W L 36 hA hP hU hT hR
      hWV hLW hGrowA hGrowP hAP hPU nextRoom nextMatched pNine lowP37 backP37
      lowU37 lowT37 bZero cZero hcU hcT
  have uBounds : 10 ≤ U 36 ∧ U 36 ≤ 14 := by
    rcases q35Values with sixteen | seventeen
    · have range := range16 sixteen
      omega
    · rcases range17 seventeen with nine | range
      · exact False.elim (notNine nine)
      · omega
  have pValue := pRelation uBounds.1
  have pSmall : P 36 ≤ 4 := by omega
  have pLow37 : carry P 37 = 0 := by
    have he := row_low P 36
    rw [lowP36] at he
    have small : P 36 + 1 < 10 :=
      Nat.lt_of_le_of_lt (Nat.succ_le_succ pSmall) (by decide : 5 < 10)
    exact he.trans (Nat.div_eq_of_lt small)
  have secondRange : Q U L 35 = 17 → 12 ≤ U 36 := by
    intro seventeen
    rcases range17 seventeen with nine | range
    · exact False.elim (notNine nine)
    · exact range.1
  have phase := low_matched_two_zero_next A P V 35 hA room hGrowA hAP matched35 pSmall
  refine ⟨notNine,uBounds.1,uBounds.2,pValue,pSmall,pLow37,fun h => (range16 h).2,secondRange,?_⟩
  rcases phase with ⟨base,bound,matched,sum⟩ | ⟨pOne,lower⟩
  · have nextRoom := matched_terminal_room A V 36 base room (Nat.le_of_eq hA0) hGrowA matched
    exact Or.inl ⟨nextRoom,base,bound,matched,sum⟩
  · change P 36 = 1 at pOne
    have uEleven : U 36 = 11 := pValue.symm.trans (congrArg (fun n : Nat => n + 10) pOne)
    have qSixteen : Q U L 35 = 16 := by
      rcases q35Values with sixteen | seventeen
      · exact sixteen
      · have lower := secondRange seventeen
        omega
    exact Or.inr ⟨qSixteen,uEleven,pOne,lower⟩

#print axioms same_high_matched_nine_excludes_zero_reflected_r
#print axioms same_u26_nine_one_fourteen_upper_ten_eleven_zero_small_return
end P196.Research.UpperTenElevenZeroSmallReturn
