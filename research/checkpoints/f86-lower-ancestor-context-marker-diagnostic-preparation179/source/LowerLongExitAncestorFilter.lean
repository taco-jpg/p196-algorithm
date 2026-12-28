import LowerLongExitCarryPorts
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "000 after import"
namespace P196.Research.LowerLongExitAncestorFilter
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

open P196.Research.UpperTenLowerNineSuccessor

open P196.Research.LowerNineReflectedZeroExclusion

open P196.Research.LowerNineFiniteMatchedExit

open P196.Research.LowerFirstExitCarryPorts

open P196.Research.LowerLongExitCarryPorts

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "001 before row_bit"
private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "002 after row_bit"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "003 before row_low"
private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "004 after row_low"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "005 before row_high"
private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have index : N - 1 - i = N - (i + 1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "006 after row_high"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "007 before row_ng"
private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have index : N - 1 - i = N - (i + 1) := by omega
  simpa only [index] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "008 after row_ng"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "009 before row_grow"
private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have index : N - 1 - i = N - (i + 1) := by omega
  have reflected : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [index] using folded_delay_update X N i hi0 hX.2.2.2.1
  have emission := folded_emission_overflow X N (i + 1) hi hc
  rw [reflected] at emission
  exact emission

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "010 after row_grow"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "011 before high_triple_scalar"
private theorem high_triple_scalar
    (u t r e f g : Nat) (ub : u ≤ 18)
    (eb : e ≤ 1) (fb : f ≤ 1) (gb : g ≤ 1)
    (uh : 1 = (u + e) / 10)
    (tv : t = u % 10 + (u + e) % 10)
    (th : 1 = (t + f) / 10)
    (rv : r = (t + 1) % 10 + (t + f) % 10)
    (rh : 1 = (r + g) / 10) : 17 ≤ u := by
  by_cases uSmall : u < 10
  · have uNine : u = 9 := by omega
    have eOne : e = 1 := by omega
    rw [uNine,eOne] at tv
    have tNine : t = 9 := by omega
    have fOne : f = 1 := by omega
    rw [tNine,fOne] at rv
    omega
  · have uMod : u % 10 = u - 10 := by
      rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ u)]
      exact Nat.mod_eq_of_lt (by omega)
    have ueMod : (u + e) % 10 = u + e - 10 := by
      rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ u + e)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [uMod,ueMod] at tv
    by_cases tSmall : t < 10
    · have tNine : t = 9 := by omega
      have fOne : f = 1 := by omega
      rw [tNine,fOne] at rv
      omega
    · by_cases uLow : u < 17
      · have tUpper : t ≤ 13 := by omega
        have tOneMod : (t + 1) % 10 = t + 1 - 10 := by
          rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ t + 1)]
          exact Nat.mod_eq_of_lt (by omega)
        have tfMod : (t + f) % 10 = t + f - 10 := by
          rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ t + f)]
          exact Nat.mod_eq_of_lt (by omega)
        rw [tOneMod,tfMod] at rv
        omega
      · omega

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "012 after high_triple_scalar"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "013 before matched_high_next_upper_scalar"
private theorem matched_high_next_upper_scalar
    (base p b e u : Nat) (baseBound : base ≤ 7) (pBound : p ≤ base + 10)
    (bb : b ≤ 1) (eb : e ≤ 1) (back : b = (p + e) / 10)
    (emit : u = (p + 1) % 10 + (base + 10 + b) % 10) :
    u ≤ 16 := by
  have delayed : (base + 10 + b) % 10 = base + b := by
    have reordered : base + 10 + b = (base + b) + 10 := by omega
    rw [reordered,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  rw [delayed] at emit
  by_cases low : p ≤ 8
  · have bZero : b = 0 := by omega
    have pMod : (p + 1) % 10 = p + 1 := Nat.mod_eq_of_lt (by omega)
    rw [pMod,bZero] at emit
    omega
  · by_cases nine : p = 9
    · rw [nine] at emit
      omega
    · have bOne : b = 1 := by omega
      have pMod : (p + 1) % 10 = p + 1 - 10 := by
        rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ p + 1)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [pMod,bOne] at emit
      omega

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "014 after matched_high_next_upper_scalar"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "015 before four_next_values_scalar"
private theorem four_next_values_scalar
    (u t r e f g : Nat) (eb : e ≤ 1) (fb : f ≤ 1) (gb : g ≤ 1)
    (uh : 0 = (u + e) / 10)
    (tv : t = u % 10 + (u + e) % 10)
    (th : 1 = (t + f) / 10)
    (rv : r = t % 10 + (t + f) % 10)
    (rh : 1 = (r + g) / 10) :
    u = 4 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by
  have uSmall : u < 10 := by omega
  have ueSmall : u + e < 10 := by omega
  rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt ueSmall] at tv
  by_cases tSmall : t < 10
  · have tNine : t = 9 := by omega
    exact Or.inl (by omega)
  · have tMod : t % 10 = t - 10 := by
      rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ t)]
      exact Nat.mod_eq_of_lt (by omega)
    have tfMod : (t + f) % 10 = t + f - 10 := by
      rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ t + f)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [tMod,tfMod] at rv
    omega

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "016 after four_next_values_scalar"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "017 before four_predecessor_pairs_scalar"
private theorem four_predecessor_pairs_scalar
    (p b e u : Nat) (pLow : 3 ≤ p) (pHigh : p ≤ 14)
    (bb : b ≤ 1) (eb : e ≤ 1) (back : b = (p + e) / 10)
    (emit : u = (p + 1) % 10 + (14 + b) % 10)
    (values : u = 4 ∨ u = 7 ∨ u = 8 ∨ u = 9) :
    (u = 9 ∧ p = 4) ∨ (u = 4 ∧ p = 9) ∨
    (u = 7 ∧ p = 11) ∨ (u = 8 ∧ p = 12) ∨
    (u = 9 ∧ p = 13) ∨ (u = 8 ∧ p = 3) := by
  have delayed : (14 + b) % 10 = 4 + b := by
    clear pLow pHigh eb back emit values
    have reordered : 14 + b = (4 + b) + 10 := by omega
    rw [reordered,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  rw [delayed] at emit
  by_cases low : p ≤ 8
  · have bZero : b = 0 := by
      clear pLow pHigh bb emit values delayed
      omega
    have pMod : (p + 1) % 10 = p + 1 := Nat.mod_eq_of_lt (by
      clear pLow pHigh bb eb back emit values delayed bZero
      omega)
    rw [pMod,bZero] at emit
    rcases values with four | seven | eight | nineValue
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨eight,by omega⟩)))))
    · exact Or.inl ⟨nineValue,by omega⟩
  · by_cases nine : p = 9
    · rw [nine] at emit
      rcases values with four | seven | eight | nineValue
      · exact Or.inr (Or.inl ⟨four,nine⟩)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
    · have bOne : b = 1 := by
        clear pLow bb emit values delayed
        omega
      have pMod : (p + 1) % 10 = p + 1 - 10 := by
        clear pLow bb eb back emit values delayed bOne
        rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ p + 1)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [pMod,bOne] at emit
      rcases values with four | seven | eight | nineValue
      · exact False.elim (by omega)
      · exact Or.inr (Or.inr (Or.inl ⟨seven,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eight,by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nineValue,by omega⟩))))

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "018 after four_predecessor_pairs_scalar"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "019 before same_high_triple_next_lower"
private theorem same_high_triple_next_lower
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (room : i + 1 < L)
    (ul : carry U (i + 1) = 0) (tl : carry (T U L) (i + 1) = 1)
    (uh : carry U (L - (i + 1)) = 1)
    (th : carry (T U L) (L - (i + 1)) = 1)
    (rh : carry (R U L) (L - (i + 1)) = 1) :
    17 ≤ U (i + 1) := by
  have ub := hU.2.2.1 (i + 1) room
  have eb := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have fb := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have gb := row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)
  have uHigh := row_high U L (i + 1) hU room
  have tHigh := row_high (T U L) L (i + 1) hT room
  have rHigh := row_high (R U L) L (i + 1) hR room
  simp only [Nat.add_assoc,Nat.reduceAdd,uh] at uHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,th] at tHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,rh] at rHigh
  have emitT := row_ng U L (i + 1) hU room hcU
  have emitR := row_ng (T U L) L (i + 1) hT room hcT
  change T U L (i + 1) = _ at emitT
  change R U L (i + 1) = _ at emitR
  simp only [Nat.add_assoc,Nat.reduceAdd,ul,Nat.add_zero] at emitT
  simp only [Nat.add_assoc,Nat.reduceAdd,tl] at emitR
  exact high_triple_scalar (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2)))
    (carry (R U L) (L - (i + 2))) ub eb fb gb uHigh emitT tHigh emitR rHigh

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "020 after same_high_triple_next_lower"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "021 before same_matched_lower_high_triple_impossible"
theorem same_matched_lower_high_triple_impossible
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (room : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ k, k < V + 1 → nextColumns A V k = P k)
    (hPU : ∀ k, k < W + 1 → nextColumns P W k = U k)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (baseBound : base ≤ 7) (matched : Matched A V i base)
    (pValue : P i = base + 10) (pLow : carry P (i + 1) = 1)
    (uSmall : U i ≤ 8) (tLarge : 10 ≤ T U L i)
    (uHigh : carry U (L - (i + 1)) = 1)
    (tHigh : carry (T U L) (L - (i + 1)) = 1)
    (rHigh : carry (R U L) (L - (i + 1)) = 1) : False := by
  have phase := (same_matched_ancestor_phase_step A P V i base hA room hGrowA hAP
    (by omega) matched).2
  have pBound : P (i + 1) ≤ base + 10 := by
    rcases phase with ⟨nextBase,bound,_match,total⟩ | ⟨_lower,total⟩ | ⟨_upper,total⟩
    · omega
    · omega
    · omega
  have pBackBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have pAfterBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have pHighEquation := row_high P W (i + 1) hP (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at pHighEquation
  have emitU := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega),pValue,pLow] at emitU
  have nextSmall : U (i + 1) ≤ 16 :=
    matched_high_next_upper_scalar base (P (i + 1))
      (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
      baseBound pBound pBackBit pAfterBit pHighEquation emitU
  have uBit := row_bit U L i hU (by omega)
  have tBit := row_bit (T U L) L i hT (by omega)
  have tBound := hT.2.2.1 i (by omega)
  have uLowEquation := row_low U i
  have tLowEquation := row_low (T U L) i
  have nextUl : carry U (i + 1) = 0 := by omega
  have nextTl : carry (T U L) (i + 1) = 1 := by omega
  have nextLarge := same_high_triple_next_lower U L i hU hT hR hcU hcT
    (by omega) nextUl nextTl uHigh tHigh rHigh
  omega

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "022 after same_matched_lower_high_triple_impossible"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "023 before same_eight_lower_high_exit_next_ports"
theorem same_eight_lower_high_exit_next_ports
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (room : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ k, k < V + 1 → nextColumns A V k = P k)
    (hPU : ∀ k, k < W + 1 → nextColumns P W k = U k)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hHead : A 0 ≤ 9) (matched : Matched A V i 8)
    (pValue : P i = 18) (pLow : carry P (i + 1) = 1)
    (uSmall : U i ≤ 8) (tLarge : 10 ≤ T U L i)
    (uHigh : carry U (L - (i + 1)) = 1)
    (tHigh : carry (T U L) (L - (i + 1)) = 1)
    (rHigh : carry (R U L) (L - (i + 1)) = 1) :
    i + 2 < V ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧
    ((U (i + 1) = 17 ∧ P (i + 1) = 8 ∧ Matched A V (i + 1) 0 ∧
       carry P (W - (i + 1)) = 0 ∧ carry P (i + 2) = 0) ∨
     (U (i + 1) = 17 ∧ P (i + 1) = 17 ∧ Matched A V (i + 1) 9 ∧
       carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1) ∨
     (U (i + 1) = 18 ∧ P (i + 1) = 18 ∧ UpperMismatch A V (i + 1) ∧
       carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1)) := by
  have phase := (same_matched_ancestor_phase_step A P V i 8 hA room hGrowA hAP
    (by decide) matched).2
  have pBound : P (i + 1) ≤ 18 := by
    rcases phase with ⟨nextBase,bound,_match,total⟩ | ⟨_lower,total⟩ | ⟨_upper,total⟩
    · omega
    · omega
    · omega
  have pBackBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have pAfterBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have pHighEquation := row_high P W (i + 1) hP (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at pHighEquation
  have pLowEquation := row_low P (i + 1)
  simp only [Nat.add_assoc,Nat.reduceAdd,pLow] at pLowEquation
  have emitU := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega),pValue,pLow] at emitU
  have uBit := row_bit U L i hU (by omega)
  have tBit := row_bit (T U L) L i hT (by omega)
  have tBound := hT.2.2.1 i (by omega)
  have uLowEquation := row_low U i
  have tLowEquation := row_low (T U L) i
  have nextUl : carry U (i + 1) = 0 := by omega
  have nextTl : carry (T U L) (i + 1) = 1 := by omega
  have nextLarge := same_high_triple_next_lower U L i hU hT hR hcU hcT
    (by omega) nextUl nextTl uHigh tHigh rHigh
  have ports :
      (U (i + 1) = 17 ∧ P (i + 1) = 8 ∧ carry P (W - (i + 1)) = 0) ∨
      (U (i + 1) = 17 ∧ P (i + 1) = 17 ∧ carry P (W - (i + 1)) = 1) ∨
      (U (i + 1) = 18 ∧ P (i + 1) = 18 ∧ carry P (W - (i + 1)) = 1) := by omega
  rcases ports with first | second | third
  · obtain ⟨u17,p8,back0⟩ := first
    have nextMatch : Matched A V (i + 1) 0 := by
      rcases phase with ⟨nextBase,bound,nextMatch,total⟩ | ⟨_lower,total⟩ | ⟨_upper,total⟩
      · have baseZero : nextBase = 0 := by omega
        simpa only [baseZero] using nextMatch
      · omega
      · omega
    have nextRoom := matched_terminal_room A V (i + 1) 0 room hHead hGrowA nextMatch
    refine ⟨by omega,nextUl,nextTl,Or.inl ⟨u17,p8,nextMatch,back0,?_⟩⟩
    omega
  · obtain ⟨u17,p17,back1⟩ := second
    have nextMatch : Matched A V (i + 1) 9 := by
      rcases phase with ⟨nextBase,bound,nextMatch,total⟩ | ⟨_lower,total⟩ | ⟨_upper,total⟩
      · have baseNine : nextBase = 9 := by omega
        simpa only [baseNine] using nextMatch
      · omega
      · omega
    have nextRoom := matched_terminal_room A V (i + 1) 9 room hHead hGrowA nextMatch
    refine ⟨by omega,nextUl,nextTl,Or.inr (Or.inl ⟨u17,p17,nextMatch,back1,?_⟩)⟩
    omega
  · obtain ⟨u18,p18,back1⟩ := third
    have nextUpper : UpperMismatch A V (i + 1) := by
      rcases phase with ⟨nextBase,bound,_match,total⟩ | ⟨_lower,total⟩ | ⟨nextUpper,_total⟩
      · omega
      · omega
      · exact nextUpper
    have nextRoom : i + 2 < V := by
      have zero := nextUpper.2.1
      simp only [Nat.add_assoc,Nat.reduceAdd] at zero
      by_cases terminal : i + 2 = V
      · rw [terminal,hGrowA] at zero
        omega
      · omega
    refine ⟨nextRoom,nextUl,nextTl,Or.inr (Or.inr ⟨u18,p18,nextUpper,back1,?_⟩)⟩
    omega

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "024 after same_eight_lower_high_exit_next_ports"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "025 before same_four_lower_exit_next_ports"
theorem same_four_lower_exit_next_ports
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (room : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ k, k < V + 1 → nextColumns A V k = P k)
    (hPU : ∀ k, k < W + 1 → nextColumns P W k = U k)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (matched : Matched A V i 4) (pValue : P i = 14)
    (pLow : carry P (i + 1) = 1)
    (uFour : U i = 4) (tNine : T U L i = 9) (rNine : R U L i = 9)
    (tl : carry (T U L) i = 0) (rl : carry (R U L) i = 0)
    (uh : carry U (L - (i + 1)) = 0)
    (th : carry (T U L) (L - (i + 1)) = 1)
    (rh : carry (R U L) (L - (i + 1)) = 1) :
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧
    carry (R U L) (i + 1) = 0 ∧
    ((U (i + 1) = 9 ∧ P (i + 1) = 4 ∧ Matched A V (i + 1) 0 ∧
       carry P (W - (i + 1)) = 0 ∧ carry P (i + 2) = 0) ∨
     (U (i + 1) = 4 ∧ P (i + 1) = 9 ∧ Matched A V (i + 1) 5 ∧
       carry P (W - (i + 1)) = 0 ∧ carry P (i + 2) = 1) ∨
     (U (i + 1) = 7 ∧ P (i + 1) = 11 ∧ Matched A V (i + 1) 7 ∧
       carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1) ∨
     (U (i + 1) = 8 ∧ P (i + 1) = 12 ∧ Matched A V (i + 1) 8 ∧
       carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1) ∨
     (U (i + 1) = 9 ∧ P (i + 1) = 13 ∧ Matched A V (i + 1) 9 ∧
       carry P (W - (i + 1)) = 1 ∧ carry P (i + 2) = 1) ∨
     (U (i + 1) = 8 ∧ P (i + 1) = 3 ∧ LowerMismatch A V (i + 1) ∧
       carry P (W - (i + 1)) = 0 ∧ carry P (i + 2) = 0)) := by
  have phase := (same_matched_ancestor_phase_step A P V i 4 hA room hGrowA hAP
    (by decide) matched).2
  have pBounds : 3 ≤ P (i + 1) ∧ P (i + 1) ≤ 14 := by
    rcases phase with ⟨nextBase,bound,_match,total⟩ | ⟨_lower,total⟩ | ⟨_upper,total⟩
    · omega
    · omega
    · omega
  have uBit := row_bit U L i hU (by omega)
  have uLowEquation := row_low U i
  have tLowEquation := row_low (T U L) i
  have rLowEquation := row_low (R U L) i
  rw [uFour] at uLowEquation
  rw [tNine,tl] at tLowEquation
  rw [rNine,rl] at rLowEquation
  have nextUl : carry U (i + 1) = 0 := by omega
  have nextTl : carry (T U L) (i + 1) = 0 := by omega
  have nextRl : carry (R U L) (i + 1) = 0 := by omega
  have eb := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have fb := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have gb := row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)
  have uHigh := row_high U L (i + 1) hU (by omega)
  have tHigh := row_high (T U L) L (i + 1) hT (by omega)
  have rHigh := row_high (R U L) L (i + 1) hR (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd,uh] at uHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,th] at tHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,rh] at rHigh
  have emitT := row_ng U L (i + 1) hU (by omega) hcU
  have emitR := row_ng (T U L) L (i + 1) hT (by omega) hcT
  change T U L (i + 1) = _ at emitT
  change R U L (i + 1) = _ at emitR
  simp only [Nat.add_assoc,Nat.reduceAdd,nextUl,Nat.add_zero] at emitT
  simp only [Nat.add_assoc,Nat.reduceAdd,nextTl,Nat.add_zero] at emitR
  have nextValues : U (i + 1) = 4 ∨ U (i + 1) = 7 ∨ U (i + 1) = 8 ∨ U (i + 1) = 9 :=
    four_next_values_scalar (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2)))
      (carry (R U L) (L - (i + 2))) eb fb gb uHigh emitT tHigh emitR rHigh
  have pBackBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have pAfterBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have pHighEquation := row_high P W (i + 1) hP (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at pHighEquation
  have pLowEquation := row_low P (i + 1)
  simp only [Nat.add_assoc,Nat.reduceAdd,pLow] at pLowEquation
  have emitU := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega),pValue,pLow] at emitU
  have values :
      (U (i + 1) = 9 ∧ P (i + 1) = 4) ∨
      (U (i + 1) = 4 ∧ P (i + 1) = 9) ∨
      (U (i + 1) = 7 ∧ P (i + 1) = 11) ∨
      (U (i + 1) = 8 ∧ P (i + 1) = 12) ∨
      (U (i + 1) = 9 ∧ P (i + 1) = 13) ∨
      (U (i + 1) = 8 ∧ P (i + 1) = 3) :=
    four_predecessor_pairs_scalar (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1))
      pBounds.1 pBounds.2 pBackBit pAfterBit pHighEquation emitU nextValues
  have normalMatch : 4 ≤ P (i + 1) → P (i + 1) ≤ 13 →
      Matched A V (i + 1) (P (i + 1) - 4) := by
    intro low high
    rcases phase with ⟨nextBase,bound,nextMatch,total⟩ | ⟨_lower,total⟩ | ⟨_upper,total⟩
    · have eq : nextBase = P (i + 1) - 4 := by omega
      simpa only [eq] using nextMatch
    · omega
    · omega
  refine ⟨nextUl,nextTl,nextRl,?_⟩
  rcases values with first | second | third | fourth | fifth | sixth
  · obtain ⟨u9,p4⟩ := first
    have m := normalMatch (by omega) (by omega)
    have m0 : Matched A V (i + 1) 0 := by simpa only [p4,Nat.reduceSub] using m
    exact Or.inl ⟨u9,p4,m0,by omega,by omega⟩
  · obtain ⟨u4,p9⟩ := second
    have m := normalMatch (by omega) (by omega)
    have m5 : Matched A V (i + 1) 5 := by simpa only [p9,Nat.reduceSub] using m
    exact Or.inr (Or.inl ⟨u4,p9,m5,by omega,by omega⟩)
  · obtain ⟨u7,p11⟩ := third
    have m := normalMatch (by omega) (by omega)
    have m7 : Matched A V (i + 1) 7 := by simpa only [p11,Nat.reduceSub] using m
    exact Or.inr (Or.inr (Or.inl ⟨u7,p11,m7,by omega,by omega⟩))
  · obtain ⟨u8,p12⟩ := fourth
    have m := normalMatch (by omega) (by omega)
    have m8 : Matched A V (i + 1) 8 := by simpa only [p12,Nat.reduceSub] using m
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u8,p12,m8,by omega,by omega⟩)))
  · obtain ⟨u9,p13⟩ := fifth
    have m := normalMatch (by omega) (by omega)
    have m9 : Matched A V (i + 1) 9 := by simpa only [p13,Nat.reduceSub] using m
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u9,p13,m9,by omega,by omega⟩))))
  · obtain ⟨u8,p3⟩ := sixth
    have lower : LowerMismatch A V (i + 1) := by
      rcases phase with ⟨nextBase,bound,_match,total⟩ | ⟨lower,_total⟩ | ⟨_upper,total⟩
      · omega
      · exact lower
      · omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u8,p3,lower,by omega,by omega⟩))))


#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "026 after same_four_lower_exit_next_ports"
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "027 before same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter"
theorem same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter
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
    (((((((((((((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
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
      carry P 39 = 0 ∧ carry A (V - 39) = 0))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 → U 38 ≠ 18)) ∧
    (Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9))) ∧
    (Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9) ∧
        (carry U j = 1 ∧ carry U (j + 1) = 0 ∧ carry U (L - j) = 0 ∧
    carry (T U L) j = 0 ∧
    T U L j = 2 * base + 1 + carry U (L - (j + 1)) ∧
    T U L 37 ≤ 3 ∧ carry (T U L) (37 + 1) = 0 ∧
    (∀ k, 37 < k → k < j → T U L k = 9)) ∧
        (base = 0 → 38 < j ∧ j ≤ 41 ∧
          (carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 1 ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 0 ∧
    carry (R U L) (L - j) = 0 ∧
    T U L j = 1 + carry U (L - (j + 1)) ∧
    R U L j = 2 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
    Q U L j = 5 + 4 * carry U (L - (j + 1)) +
      2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1)) ∧
    (∀ k, 37 < k → k < j → R U L k = 18)) ∧
          (U (j + 1) ≤ 9 ∧ Q U L j ≠ 9 ∧
    (9 ≤ Q U L j →
      (Q U L j = 10 ∨ Q U L j = 11 ∨ Q U L j = 12) ∧
      P (j + 1) = 8 ∧ Matched A V (j + 1) 8 ∧ carry P (j + 2) = 0 ∧
      U (j + 1) = 9 ∧ T U L (j + 1) = 9 ∧ carry U (L - (j + 2)) = 1 ∧
      (Q U L j = 10 → R U L (j + 1) = 18 ∧
        Q U L (j + 1) = 16 + carry (R U L) (L - (j + 2)) ∧
        (Q U L (j + 1) = 16 ∨ Q U L (j + 1) = 17) ∧
        carry (T U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 11 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 18 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 12 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 1)))))) ∧
    (Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9) ∧
        (carry U j = 1 ∧ carry U (j + 1) = 0 ∧ carry U (L - j) = 0 ∧
    carry (T U L) j = 0 ∧
    T U L j = 2 * base + 1 + carry U (L - (j + 1)) ∧
    T U L 37 ≤ 3 ∧ carry (T U L) (37 + 1) = 0 ∧
    (∀ k, 37 < k → k < j → T U L k = 9)) ∧
        (base = 0 → 38 < j ∧ j ≤ 41 ∧
          (carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 1 ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 0 ∧
    carry (R U L) (L - j) = 0 ∧
    T U L j = 1 + carry U (L - (j + 1)) ∧
    R U L j = 2 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
    Q U L j = 5 + 4 * carry U (L - (j + 1)) +
      2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1)) ∧
    (∀ k, 37 < k → k < j → R U L k = 18)) ∧
          (U (j + 1) ≤ 9 ∧ Q U L j ≠ 9 ∧
    (9 ≤ Q U L j →
      (Q U L j = 10 ∨ Q U L j = 11 ∨ Q U L j = 12) ∧
      P (j + 1) = 8 ∧ Matched A V (j + 1) 8 ∧ carry P (j + 2) = 0 ∧
      U (j + 1) = 9 ∧ T U L (j + 1) = 9 ∧ carry U (L - (j + 2)) = 1 ∧
      (Q U L j = 10 → R U L (j + 1) = 18 ∧
        Q U L (j + 1) = 16 + carry (R U L) (L - (j + 2)) ∧
        (Q U L (j + 1) = 16 ∨ Q U L (j + 1) = 17) ∧
        carry (T U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 11 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 18 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 12 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 1)))) ∧
        (41 < j → carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 0 ∧
    carry U (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 1 ∧
    carry (R U L) (L - j) = 1 ∧
    (∀ k, 37 < k → k < j → T U L k = 9) ∧
    (∀ k, 37 < k → k < j → R U L k = 9) ∧
    (∀ k, 37 < k → k < j → Q U L k = 9) ∧
    ((base = 4 ∧ carry U (L - (j + 1)) = 0 ∧
        carry (T U L) (L - (j + 1)) = 1 ∧ carry (R U L) (L - (j + 1)) = 1 ∧
        T U L j = 9 ∧ R U L j = 9 ∧ Q U L j = 9) ∨
     (base = 6 ∧ carry U (L - (j + 1)) = 1 ∧
        carry (T U L) (L - (j + 1)) = 1 ∧ carry (R U L) (L - (j + 1)) = 1 ∧
        T U L j = 14 ∧ R U L j = 9 ∧ Q U L j = 9) ∨
     (base = 7 ∧ T U L j = 15 + carry U (L - (j + 1)) ∧
        R U L j = 10 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))) ∨
     (base = 8 ∧ T U L j = 17 + carry U (L - (j + 1)) ∧
        R U L j = 14 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 8 + 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))))) ∧
        ((base ≤ 3 ∨ base = 5) → j ≤ 41))) ∧
    (Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9) ∧
        (carry U j = 1 ∧ carry U (j + 1) = 0 ∧ carry U (L - j) = 0 ∧
    carry (T U L) j = 0 ∧
    T U L j = 2 * base + 1 + carry U (L - (j + 1)) ∧
    T U L 37 ≤ 3 ∧ carry (T U L) (37 + 1) = 0 ∧
    (∀ k, 37 < k → k < j → T U L k = 9)) ∧
        (base = 0 → 38 < j ∧ j ≤ 41 ∧
          (carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 1 ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 0 ∧
    carry (R U L) (L - j) = 0 ∧
    T U L j = 1 + carry U (L - (j + 1)) ∧
    R U L j = 2 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
    Q U L j = 5 + 4 * carry U (L - (j + 1)) +
      2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1)) ∧
    (∀ k, 37 < k → k < j → R U L k = 18)) ∧
          (U (j + 1) ≤ 9 ∧ Q U L j ≠ 9 ∧
    (9 ≤ Q U L j →
      (Q U L j = 10 ∨ Q U L j = 11 ∨ Q U L j = 12) ∧
      P (j + 1) = 8 ∧ Matched A V (j + 1) 8 ∧ carry P (j + 2) = 0 ∧
      U (j + 1) = 9 ∧ T U L (j + 1) = 9 ∧ carry U (L - (j + 2)) = 1 ∧
      (Q U L j = 10 → R U L (j + 1) = 18 ∧
        Q U L (j + 1) = 16 + carry (R U L) (L - (j + 2)) ∧
        (Q U L (j + 1) = 16 ∨ Q U L (j + 1) = 17) ∧
        carry (T U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 11 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 18 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 0) ∧
      (Q U L j = 12 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9 ∧
        carry (T U L) (L - (j + 2)) = 1 ∧ carry (R U L) (L - (j + 2)) = 1)))) ∧
        (41 < j → carry U j = 1 ∧ carry (T U L) j = 0 ∧ carry (R U L) j = 0 ∧
    carry U (j + 1) = 0 ∧
    carry U (L - j) = 0 ∧ carry (T U L) (L - j) = 1 ∧
    carry (R U L) (L - j) = 1 ∧
    (∀ k, 37 < k → k < j → T U L k = 9) ∧
    (∀ k, 37 < k → k < j → R U L k = 9) ∧
    (∀ k, 37 < k → k < j → Q U L k = 9) ∧
    ((base = 4 ∧ carry U (L - (j + 1)) = 0 ∧
        carry (T U L) (L - (j + 1)) = 1 ∧ carry (R U L) (L - (j + 1)) = 1 ∧
        T U L j = 9 ∧ R U L j = 9 ∧ Q U L j = 9) ∨
     (base = 6 ∧ carry U (L - (j + 1)) = 1 ∧
        carry (T U L) (L - (j + 1)) = 1 ∧ carry (R U L) (L - (j + 1)) = 1 ∧
        T U L j = 14 ∧ R U L j = 9 ∧ Q U L j = 9) ∨
     (base = 7 ∧ T U L j = 15 + carry U (L - (j + 1)) ∧
        R U L j = 10 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))) ∨
     (base = 8 ∧ T U L j = 17 + carry U (L - (j + 1)) ∧
        R U L j = 14 + 2 * carry U (L - (j + 1)) + carry (T U L) (L - (j + 1)) ∧
        Q U L j = 8 + 4 * carry U (L - (j + 1)) +
          2 * carry (T U L) (L - (j + 1)) + carry (R U L) (L - (j + 1))))) ∧
        ((base ≤ 3 ∨ base = 5) → j ≤ 41) ∧
        (base = 6 → j ≤ 41) ∧
        (41 < j → base = 4 ∨ base = 7 ∨ base = 8) ∧
        (41 < j → base = 7 → Q U L j ≠ 7) ∧
        (41 < j → base = 8 → Q U L j = 15 → j + 2 < V ∧
    carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 1 ∧
    ((U (j + 1) = 17 ∧ P (j + 1) = 8 ∧ Matched A V (j + 1) 0 ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 0) ∨
     (U (j + 1) = 17 ∧ P (j + 1) = 17 ∧ Matched A V (j + 1) 9 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 18 ∧ P (j + 1) = 18 ∧ UpperMismatch A V (j + 1) ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1))) ∧
        (41 < j → base = 4 → carry U (j + 1) = 0 ∧ carry (T U L) (j + 1) = 0 ∧
    carry (R U L) (j + 1) = 0 ∧
    ((U (j + 1) = 9 ∧ P (j + 1) = 4 ∧ Matched A V (j + 1) 0 ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 0) ∨
     (U (j + 1) = 4 ∧ P (j + 1) = 9 ∧ Matched A V (j + 1) 5 ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 7 ∧ P (j + 1) = 11 ∧ Matched A V (j + 1) 7 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 8 ∧ P (j + 1) = 12 ∧ Matched A V (j + 1) 8 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 9 ∧ P (j + 1) = 13 ∧ Matched A V (j + 1) 9 ∧
       carry P (W - (j + 1)) = 1 ∧ carry P (j + 2) = 1) ∨
     (U (j + 1) = 8 ∧ P (j + 1) = 3 ∧ LowerMismatch A V (j + 1) ∧
       carry P (W - (j + 1)) = 0 ∧ carry P (j + 2) = 0)))) := by
  have previous := P196.Research.LowerLongExitCarryPorts.same_u26_nine_one_fourteen_lower_long_exit_carry_ports A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  obtain ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,
    carries,zeroCase,longResult,shortCases⟩ :=
    previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  have ue := row_bit U L (L - (j + 1)) hU (Nat.sub_le _ _)
  have te := row_bit (T U L) L (L - (j + 1)) hT (Nat.sub_le _ _)
  have re := row_bit (R U L) L (L - (j + 1)) hR (Nat.sub_le _ _)
  have forbidHigh : base ≤ 7 → 10 ≤ T U L j →
      carry U (L - (j + 1)) = 1 →
      carry (T U L) (L - (j + 1)) = 1 →
      carry (R U L) (L - (j + 1)) = 1 → False := by
    intro smallBase largeT uh th rh
    exact same_matched_lower_high_triple_impossible A P U V W L j base
      hA hP hU hT hR hWV hLW inner hGrowA hGrowP hAP hPU hcU hcT
      smallBase matchAt pBase lowAfter (by omega) largeT uh th rh
  have sixShort : base = 6 → j ≤ 41 := by
    intro six
    by_cases short : j ≤ 41
    · exact short
    · have longState := longResult (by omega)
      obtain ⟨_ul,_tl,_rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longState
      rcases rows with four | sixRow | seven | eight
      · have eq := four.1
        omega
      · obtain ⟨_base,uh,th,rh,tn,_rn,_qn⟩ := sixRow
        exact False.elim (forbidHigh (by omega) (by omega) uh th rh)
      · have eq := seven.1
        omega
      · have eq := eight.1
        omega
  have remainingBases : 41 < j → base = 4 ∨ base = 7 ∨ base = 8 := by
    intro long
    have longState := longResult long
    obtain ⟨_ul,_tl,_rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longState
    rcases rows with four | six | seven | eight
    · exact Or.inl four.1
    · have short := sixShort six.1
      omega
    · exact Or.inr (Or.inl seven.1)
    · exact Or.inr (Or.inr eight.1)
  have sevenQ : 41 < j → base = 7 → Q U L j ≠ 7 := by
    intro long seven qSeven
    have longState := longResult long
    obtain ⟨_ul,_tl,_rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longState
    rcases rows with four | six | sevenRow | eight
    · have eq := four.1
      omega
    · have eq := six.1
      omega
    · obtain ⟨_base,tValue,_rValue,qValue⟩ := sevenRow
      have uh : carry U (L - (j + 1)) = 1 := by omega
      have th : carry (T U L) (L - (j + 1)) = 1 := by omega
      have rh : carry (R U L) (L - (j + 1)) = 1 := by omega
      exact forbidHigh (by omega) (by omega) uh th rh
    · have eq := eight.1
      omega
  refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,
    carries,zeroCase,longResult,shortCases,sixShort,remainingBases,sevenQ,?_,?_⟩
  · intro long eight qFifteen
    have longState := longResult long
    obtain ⟨_ul,_tl,_rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longState
    rcases rows with four | six | seven | eightRow
    · have eq := four.1
      omega
    · have eq := six.1
      omega
    · have eq := seven.1
      omega
    · obtain ⟨_base,tValue,_rValue,qValue⟩ := eightRow
      have uh : carry U (L - (j + 1)) = 1 := by omega
      have th : carry (T U L) (L - (j + 1)) = 1 := by omega
      have rh : carry (R U L) (L - (j + 1)) = 1 := by omega
      have matchEight : Matched A V j 8 := by simpa only [eight] using matchAt
      exact same_eight_lower_high_exit_next_ports A P U V W L j
        hA hP hU hT hR hWV hLW inner hGrowA hGrowP hAP hPU hcU hcT
        (by omega) matchEight (by omega) lowAfter (by omega) (by omega) uh th rh
  · intro long four
    have longState := longResult long
    obtain ⟨_ul,tl,rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longState
    rcases rows with fourRow | six | seven | eight
    · obtain ⟨_base,uh,th,rh,tNine,rNine,_qNine⟩ := fourRow
      have matchFour : Matched A V j 4 := by simpa only [four] using matchAt
      exact same_four_lower_exit_next_ports A P U V W L j
        hA hP hU hT hR hWV hLW inner hGrowA hGrowP hAP hPU hcU hcT
        matchFour (by omega) lowAfter (by omega) tNine rNine tl rl uh th rh
    · have eq := six.1
      omega
    · have eq := seven.1
      omega
    · have eq := eight.1
      omega

#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "028 after same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter"
#print axioms same_matched_lower_high_triple_impossible
#print axioms same_eight_lower_high_exit_next_ports
#print axioms same_four_lower_exit_next_ports
#print axioms same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter
#eval IO.FS.writeFile "ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS_179.txt" "029 after all original queries"
end P196.Research.LowerLongExitAncestorFilter
