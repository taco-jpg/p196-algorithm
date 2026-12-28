import NormalSixteenUpperNineAncestorRun

namespace P196.Research.NormalSixteenUpperNineMatchedReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor P196.Research.UniformOneBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalSixteenExit

open P196.Research.NormalSixteenZeroCutExclusion

open P196.Research.NormalSixteenLowerWrapSuccessor
open P196.Research.ComplementaryFutureNineStep
open P196.Research.NormalSixteenComplementaryEntry

open P196.Research.NormalSixteenEighteenFilter

open P196.Research.NormalSixteenTerminalRoom

open P196.Research.NormalSixteenNineFilter

open P196.Research.NormalSixteenNextAncestor

open P196.Research.NormalSixteenNineReturn
open P196.Research.ComplementaryFutureNineEighteenNine

open P196.Research.NormalSixteenEighteenNineExclusion

open P196.Research.NormalSixteenEighteenAncestors

open P196.Research.NormalSixteenEighteenFutureSupport

open P196.Research.NormalSixteenEighteenFiveExclusion

open P196.Research.NormalSixteenTwelveMatchedReturn

open P196.Research.NormalSixteenZeroFutureReturn

open P196.Research.NormalSixteenZeroReturnRecurrence

open P196.Research.NormalSixteenZeroSuccessorAncestors

open P196.Research.NormalSixteenZeroNextNineExclusion

open P196.Research.NormalSixteenEighteenReturnSuccessor

open P196.Research.NormalSixteenEighteenFiveReturn

open P196.Research.NormalSixteenFiveNextPorts

open P196.Research.NormalSixteenFiveUpperFour

open P196.Research.NormalSixteenUpperFourSuccessor

open P196.Research.NormalSixteenUpperFourTenExclusion

open P196.Research.NormalSixteenUpperFourSixteenExclusion

open P196.Research.NormalSixteenSixRowsFutureCut

open P196.Research.NormalSixteenSixRowsLowCarryPersistence
open P196.Research.ActualAncestorPhaseClosure

open P196.Research.NormalSixteenSixRowsAncestorTransition

open P196.Research.NormalSixteenUpperNineAncestorRun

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




private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega



private theorem nine_digit_carry (b : Nat) (hb : b ≤ 1) :
    (9 + b) / 10 = b := by
  rcases bit_cases b hb with h | h <;> subst b <;> decide


private theorem upper_four_next_scalar (u t r q a b c : Nat)
    (hlo : 9 ≤ u) (hhi : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (u + a) / 10 = 1) (hT : (t + b) / 10 = 0) (hR : (r + c) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10)
    (values : q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    UpperFourNextRows u t r q a b c ∧
    (u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 14) := by
  have choices : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨
      u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by
    clear ha hb hc hU hT hR et er eq values
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> subst q <;>
    simp [UpperFourNextRows] at hU hT hR values ⊢


private theorem ten_row_cuts (u t r q a b c : Nat)
    (rows : UpperFourNextRows u t r q a b c) (hu : u = 10) : a = 1 ∧ b = 1 := by
  rcases rows with h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨urow,trow,rrow,qrow,arow,brow,crow⟩ := h
  all_goals first | omega | exact ⟨arow,brow⟩


private theorem remove_ten_rows (u t r q a b c : Nat)
    (rows : UpperFourNextRows u t r q a b c) (hne : u ≠ 10) :
    UpperFourSevenRows u t r q a b c ∧
    (u = 9 ∨ u = 11 ∨ u = 12 ∨ u = 14) ∧ q ≠ 10 := by
  rcases rows with h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  all_goals
    first
    | exact False.elim (hne rfl)
    | unfold UpperFourSevenRows
      decide


private theorem sixteen_row_cuts (u t r q a b c : Nat)
    (rows : UpperFourSevenRows u t r q a b c) (hq : q = 16) :
    u = 11 ∧ t = 3 ∧ r = 7 ∧ a = 1 ∧ b = 0 ∧ c = 1 := by
  rcases rows with h | h | h | h | h | h | h
  all_goals obtain ⟨urow,trow,rrow,qrow,arow,brow,crow⟩ := h
  all_goals first | omega | exact ⟨urow,trow,rrow,arow,brow,crow⟩


private theorem remove_sixteen_rows (u t r q a b c : Nat)
    (rows : UpperFourSevenRows u t r q a b c) (hne : q ≠ 16) :
    UpperFourSixRows u t r q a b c ∧ (q = 9 ∨ q = 11 ∨ q = 14 ∨ q = 15) := by
  rcases rows with h | h | h | h | h | h | h
  all_goals obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  all_goals
    first
    | exact False.elim (hne rfl)
    | unfold UpperFourSixRows
      decide


def MatchedArrival (A P U : Nat → Nat) (V L i base : Nat) : Prop :=
  1 ≤ base ∧ base ≤ 9 ∧ Matched A V i base ∧
  P i + 1 = base ∧ U i = base + 9 ∧ carry P (i + 1) = 0 ∧
  carry A (V - i) = 1 ∧
  carry U i = 0 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 1 ∧
  carry U (L - i) = 1 ∧ carry (T U L) (L - i) = 0 ∧
  carry (R U L) (L - i) = 0 ∧ FutureEntry (Q U L) L i

def MatchedReturn (A P U : Nat → Nat) (V L i base : Nat) : Prop :=
  Matched A V i base ∧ (base = 2 ∨ base = 3 ∨ base = 5) ∧
  P i + 1 = base ∧ U i = base + 9 ∧ A i = U i ∧
  carry A (i + 1) = 1 ∧ carry A (V - i) = 1 ∧ carry P (i + 1) = 0 ∧
  carry U i = 0 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 1 ∧
  carry U (L - i) = 1 ∧ carry (T U L) (L - i) = 0 ∧
  carry (R U L) (L - i) = 0 ∧
  UpperFourSixRows (U i) (T U L i) (R U L i) (Q U L i)
    (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1)))
    (carry (R U L) (L - (i + 1))) ∧
  U i ≠ 9 ∧ FutureEntry (Q U L) L i ∧ i + 2 < V ∧
  (∃ nextBase, nextBase ≤ 9 ∧ Matched A V (i + 1) nextBase ∧
    P (i + 1) = base + nextBase) ∧
  (Q U L i = 9 → FutureEntry (Q U L) L (i + 1))

private theorem exit_value_bounds (base u : Nat)
    (positive : 1 ≤ base) (bounded : base ≤ 9) (value : u = base + 9) :
    10 ≤ u ∧ u ≤ 18 := by
  omega

private theorem six_matched_bases (u t r q a b c base : Nat)
    (rows : UpperFourSixRows u t r q a b c)
    (positive : 1 ≤ base) (value : u = base + 9) :
    base = 2 ∨ base = 3 ∨ base = 5 := by
  rcases rows with h | h | h | h | h | h
  all_goals obtain ⟨hu,ht,hr,hq,ha,hb,hc⟩ := h
  all_goals omega

theorem future_entry_nine_successor (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (entry : FutureEntry q L i) (nine : q i = 9) :
    FutureEntry q L (i + 1) := by
  obtain ⟨ql,qh,bi,bl,cl,_bh,_values⟩ := entry
  have bi9 : nextColumns q L i = 9 := by
    simpa only [nine,Nat.reduceMod] using bi
  have frame : P196.Research.NormalSixteenSixRowsFutureCut.Frame q L i :=
    ⟨nine,ql,qh,bi9,bl⟩
  have room := P196.Research.NormalSixteenSixRowsFutureCut.frame_terminal_room
    q L i hi hg frame
  have cuts := P196.Research.NormalSixteenSixRowsFutureCut.frame_future_cuts
    q L i hq hB hi hg hB0 hC0 hsmall frame
  have support := P196.Research.NormalSixteenFiveUpperFour.nine_with_next_carry_one_support
    q L i hq hB room hg hB0 hC0 hsmall nine ql qh bi9 bl cl
  have qlNext : carry q (i + 1) = 0 := by
    simpa only [nine,ql,Nat.reduceAdd,Nat.reduceDiv] using row_low q i
  have qhNext : carry q (L - (i + 1)) = 1 := by
    have equation := row_high q L i hq hi
    rw [qh,nine,nine_digit_carry _ (row_bit q L (L - (i + 1)) hq (Nat.sub_le _ _))] at equation
    exact equation.symm
  have bNext : nextColumns q L (i + 1) = q (i + 1) % 10 := by
    simpa only [nine,qlNext,qhNext,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using
      row_grow q L i hq room hg
  exact ⟨qlNext,qhNext,bNext,cuts.2.2.1,cuts.2.2.2.1.trans cl,cuts.1,support.1⟩

theorem same_upper_matched_arrival_returns
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hi : i + 1 < V) (hHead : A 0 ≤ 9)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (arrival : MatchedArrival A P U V L i base) :
    MatchedReturn A P U V L i base := by
  obtain ⟨positive,bounded,matched,pbase,uExit,pl,aBack,ul,tl,rl,uh,th,rh,ports⟩ := arrival
  have roomL : i < L := by omega
  have roomP : i + 1 < W := by omega
  obtain ⟨uLower,uUpper⟩ := exit_value_bounds base (U i) positive bounded uExit
  have nonNine : U i ≠ 9 := by omega
  have pten : P i + 10 = U i := by
    calc
      P i + 10 = (P i + 1) + 9 := by omega
      _ = base + 9 := congrArg (fun n : Nat => n + 9) pbase
      _ = U i := uExit.symm
  have aCurrent : A i = U i := by
    calc
      A i = base + 9 * carry A (V - i) := matched.1
      _ = base + 9 := by simp only [aBack,Nat.mul_one]
      _ = U i := uExit.symm
  have aLow : carry A (i + 1) = 1 := matched.2.trans aBack
  have highU : (U i + carry U (L - (i + 1))) / 10 = 1 :=
    (row_high U L i hU roomL).symm.trans uh
  have highT : (T U L i + carry (T U L) (L - (i + 1))) / 10 = 0 :=
    (row_high (T U L) L i hT roomL).symm.trans th
  have highR : (R U L i + carry (R U L) (L - (i + 1))) / 10 = 0 :=
    (row_high (R U L) L i hR roomL).symm.trans rh
  have eqT : T U L i = U i % 10 + (U i + carry U (L - (i + 1))) % 10 := by
    simpa only [ul,Nat.add_zero] using row_ng U L i hU roomL hcU
  have eqR : R U L i = (T U L i + 1) % 10 +
      (T U L i + carry (T U L) (L - (i + 1))) % 10 := by
    simpa only [tl] using row_ng (T U L) L i hT roomL hcT
  have eqQ : Q U L i = (R U L i + 1) % 10 +
      (R U L i + carry (R U L) (L - (i + 1))) % 10 := by
    simpa only [rl] using row_ng (R U L) L i hR roomL hcR
  obtain ⟨rows,_uValues⟩ := upper_four_next_scalar _ _ _ _ _ _ _
    (Nat.le_trans (by decide : 9 ≤ 10) uLower) uUpper
    (row_bit U L (L - (i + 1)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 1)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 1)) hR (Nat.sub_le _ _))
    highU highT highR eqT eqR eqQ ports.2.2.2.2.2.2
  have notTen : U i ≠ 10 := by
    intro ten
    obtain ⟨uh1,th1⟩ := ten_row_cuts _ _ _ _ _ _ _ rows ten
    have pzero : P i = 0 := by
      have sum : P i + 10 = 10 := pten.trans ten
      omega
    have ulNext : carry U (i + 1) = 1 := by
      simpa only [ten,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
    exact same_zero_predecessor_double_high_impossible P U W L i
      hP hU hT hLW roomP hGrowP hPU hcU pzero pl ulNext uh1 th1
  obtain ⟨seven,_sevenU,_qNotTen⟩ := remove_ten_rows _ _ _ _ _ _ _ rows notTen
  have notSixteen : Q U L i ≠ 16 := by
    intro sixteen
    obtain ⟨u11,t3,_r7,uh1,th0,rh1⟩ := sixteen_row_cuts _ _ _ _ _ _ _ seven sixteen
    have pone : P i = 1 := by
      have sum : P i + 10 = 11 := pten.trans u11
      omega
    have ulNext : carry U (i + 1) = 1 := by
      simpa only [u11,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
    have tlNext : carry (T U L) (i + 1) = 0 := by
      simpa only [t3,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low (T U L) i
    exact same_one_predecessor_reflected_one_zero_one_impossible P U W L i
      hP hU hT hR hLW (by omega) hGrowP hPU hcU hcT
      pone pl ulNext tlNext uh1 th0 rh1
  obtain ⟨six,_qValues⟩ := remove_sixteen_rows _ _ _ _ _ _ _ seven notSixteen
  have bases := six_matched_bases _ _ _ _ _ _ _ base six positive uExit
  have noLower := same_six_rows_exclude_next_lower A P U V W L i
    hA hP hU hT hR hWV hLW hi hGrowA hGrowP hAP hPU hcU hcT ul tl six
    (fun nine => False.elim (nonNine nine)) (fun _ => ⟨aCurrent,pten,pl⟩)
  have noUpper : ¬ UpperMismatch A V (i + 1) := by
    intro upper
    have nextLow : carry A ((i + 1) + 1) = 1 := by
      simpa only [upper.1,aLow,Nat.reduceAdd,Nat.reduceDiv] using row_low A (i + 1)
    exact (by decide : (0 : Nat) ≠ 1) (upper.2.1.symm.trans nextLow)
  have phase := same_matched_ancestor_phase_step A P V i base hA hi hGrowA hAP bounded matched
  have nextMatched : ∃ nextBase, nextBase ≤ 9 ∧ Matched A V (i + 1) nextBase ∧
      P (i + 1) = base + nextBase := by
    rcases phase.2 with normal | ⟨lower,_p⟩ | ⟨upper,_p⟩
    · exact normal
    · exact False.elim (noLower lower)
    · exact False.elim (noUpper upper)
  obtain ⟨nextBase,nextBound,nextMatch,nextP⟩ := nextMatched
  have moreRoom : i + 2 < V := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      matched_terminal_room A V (i + 1) nextBase hi hHead hGrowA nextMatch
  refine ⟨matched,bases,pbase,uExit,aCurrent,aLow,aBack,pl,ul,tl,rl,uh,th,rh,
    six,nonNine,ports,moreRoom,⟨nextBase,nextBound,nextMatch,nextP⟩,?_⟩
  intro nine
  exact future_entry_nine_successor (Q U L) L i
    hQ hB roomL hcQ hcB hcC hsmall ports nine

theorem same_upper_run_exit_returns
    (A P U : Nat → Nat) (V W L i j base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hi : j + 1 < V) (hHead : A 0 ≤ 9)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (after : i < j) (positive : 1 ≤ base) (bounded : base ≤ 9)
    (matched : Matched A V j base) (pbase : P j + 1 = base)
    (uExit : U j = base + 9) (pl : carry P (j + 1) = 0)
    (ports : FutureEntry (Q U L) L j)
    (run : ∀ k, i ≤ k → k < j → UpperNineState A P U V W L k) :
    MatchedReturn A P U V L j base := by
  have prevPlus : (j - 1) + 1 = j := by omega
  obtain ⟨upper,_pi,_pl,_ph,ui,ti,ri,_qi,ul,tl,rl,uh,th,rh,_frame,_cl⟩ :=
    run (j - 1) (by omega) (by omega)
  have aBack : carry A (V - j) = 1 := by
    have equation := row_high A V (j - 1) hA (by omega)
    rw [upper.2.2,upper.1,
      nine_digit_carry _ (row_bit A V (V - ((j - 1) + 1)) hA (Nat.sub_le _ _))] at equation
    simpa only [prevPlus] using equation.symm
  have ulCurrent : carry U j = 0 := by
    simpa only [prevPlus,ui,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U (j - 1)
  have tlCurrent : carry (T U L) j = 1 := by
    simpa only [prevPlus,ti,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low (T U L) (j - 1)
  have rlCurrent : carry (R U L) j = 1 := by
    simpa only [prevPlus,ri,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low (R U L) (j - 1)
  have uhCurrent : carry U (L - j) = 1 := by simpa only [prevPlus] using uh
  have thCurrent : carry (T U L) (L - j) = 0 := by simpa only [prevPlus] using th
  have rhCurrent : carry (R U L) (L - j) = 0 := by simpa only [prevPlus] using rh
  have arrival : MatchedArrival A P U V L j base :=
    ⟨positive,bounded,matched,pbase,uExit,pl,aBack,ulCurrent,tlCurrent,rlCurrent,
      uhCurrent,thCurrent,rhCurrent,ports⟩
  exact same_upper_matched_arrival_returns A P U V W L j base
    hA hP hU hT hR hQ hB hWV hLW hi hHead hGrowA hGrowP hAP hPU
    hcU hcT hcR hcQ hcB hcC hsmall arrival

theorem same_u26_nine_one_nine_upper_matched_returns
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (    (((
  (
  (
  (
    ((((((((((((((
    (
    (
    (
    (
    (
    (
    (
    (
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    Matched A V 29 3 ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    SixteenExitRows (R U L 30) (Q U L 30)
      (carry (T U L) (L - 31)) (carry (R U L) (L - 31))) ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 18 ∧
       carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧
       carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))) ∧
    (3 ≤ U 31 ∧ U 31 ≤ 9 ∧ carry P 31 = 0 ∧
     (Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9) ∧
     (Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9) ∧
     ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
      (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
        Matched A V 31 (A 31))) ∧
     (Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L))) ∧
    (Q U L 30 = 9 → Q U L 31 = 9 →
      carry (Q U L) 31 = 1 ∧
      nextColumns (Q U L) L 31 = (9 + carry (Q U L) (L - 31)) % 10 ∧
      carry (nextColumns (Q U L) L) 31 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 31 = 1 ∧
      Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧
      (Q U L 32 = 9 →
        carry (Q U L) 32 = 1 ∧
        carry (Q U L) (L - 32) = carry (Q U L) (L - 31) ∧
        nextColumns (Q U L) L 32 = (9 + carry (Q U L) (L - 31)) % 10 ∧
        carry (nextColumns (Q U L) L) 32 = 0 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 =
          1 - carry (Q U L) (L - 31)))) ∧
    (Q U L 30 = 18 → EighteenNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
      Matched A V 31 (A 31))) ∧
    (Q U L 30 = 9 → NineNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (Q U L 30 = 9 →
      1 ≤ A 31 ∧ A 31 ≤ 6 ∧ A 31 ≤ P 32 ∧ P 32 ≤ A 31 + 10 ∧
      A 31 ≤ U 32 ∧ U 32 ≤ A 31 + 9 ∧
      (Matched A V 32 (P 32 - A 31) ∨
       (A 32 = 9 ∧ P 32 = A 31 + 10 ∧ U 32 = 2 * A 31 + 2 ∧
        carry A (V - 32) = 1 ∧ carry A (V - 33) = 1 ∧ carry A 33 = 0)) ∧
      ((carry U (L - 32) = 1 ∨ U 31 = 9) →
        Matched A V 32 (P 32 - A 31) ∧ 34 ≤ V ∧ 36 ≤ L))) ∧
    (Q U L 30 = 9 → U 31 = 9 →
      A 31 = 6 ∧ P 31 = 16 ∧ 34 ≤ V ∧ 36 ≤ L ∧ carry (Q U L) 32 = 1 ∧
      NineReturnRows (U 32) (T U L 32) (R U L 32) (Q U L 32)
        (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) ∧
      (U 32 = 6 → P 32 = 9 ∧ Matched A V 32 3 ∧ carry P (W - 32) = 0) ∧
      (U 32 = 9 → P 32 = 11 ∧ Matched A V 32 5 ∧ carry P (W - 32) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      12 ≤ U 33 ∧ U 33 ≤ 14 ∧ U 33 = P 33 + 10 ∧
      carry P 33 = 1 ∧ carry P (W - 33) = 0 ∧
      ((U 33 = 12 ∧ P 33 = 2 ∧ A 33 = 9 ∧
          carry A (V - 32) = 1 ∧ carry A (V - 33) = 0 ∧
          carry A (V - 34) = 0 ∧ carry A 34 = 1) ∨
       (U 33 = 13 ∧ P 33 = 3 ∧ A 33 = 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L) ∨
       (U 33 = 14 ∧ P 33 = 4 ∧ A 33 = 1 + 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      carry (nextColumns (Q U L) L) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (Q U L) L) 33 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 33 = 0 ∧
      (Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
        (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17)) ∧
      EighteenFutureRows (U 33) (T U L 33) (R U L 33) (Q U L 33)
        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      Q U L 33 ≠ 5 ∧ 35 ≤ V ∧ 37 ≤ L ∧
      (U 33 = 12 → Q U L 33 = 0 ∧ P 33 = 2 ∧ carry P 34 = 0 ∧
        U 34 = P 34 % 10 + 2 + carry P (W - 34) ∧ U 34 ≤ 12))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (U 34 = 4 ∨ U 34 = 5 ∨ U 34 = 6 ∨ U 34 = 9) ∧
      A 34 + 3 = U 34 ∧ P 34 = A 34 + 10 ∧ Matched A V 34 (A 34) ∧
      36 ≤ V ∧ 38 ≤ L ∧ carry U 34 = 1 ∧ carry (T U L) 34 = 0 ∧
      carry (R U L) 34 = 1 ∧ carry P (W - 34) = 1 ∧ carry A 35 = 0 ∧ carry P 35 = 1)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (Q U L 34 = 9 ∨ Q U L 34 = 18) ∧ carry (Q U L) 34 = 0 ∧
      nextColumns (Q U L) L 34 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 34 = 9 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (Q U L) L) 34 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
      ZeroFutureReturnRows (U 34) (T U L 34) (R U L 34) (Q U L 34)
        (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35)) ∧
      (Q U L 34 = 9 → carry (Q U L) (L - 34) = 0 ∧ carry (Q U L) (L - 35) = 0) ∧
      (Q U L 34 = 18 → carry (Q U L) (L - 34) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      ZeroReturnFrame (Q U L) L 34 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 34 ∧
      (Q U L 34 = 9 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 8)) ∧
      (Q U L 34 = 18 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 9) ∨
        (14 ≤ Q U L 35 ∧ Q U L 35 ≤ 17)) ∧
      (Q U L 35 = 0 → ZeroReturnFrame (Q U L) L 36 ∧
        (Q U L 36 = 9 ∨ Q U L 36 = 18)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      AncestorReturnPorts (U 34) (Q U L 34) (U 35) (P 35) (A 34) ∧
      Matched A V 35 (P 35 - A 34) ∧
      37 ≤ V ∧ 39 ≤ L ∧ carry P 36 = 0 ∧ carry P (W - 35) = 0 ∧
      (Q U L 35 = 0 →
        (Q U L 36 = 9 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 8)) ∧
        (Q U L 36 = 18 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 9) ∨
          (14 ≤ Q U L 37 ∧ Q U L 37 ≤ 17)) ∧
        (Q U L 37 = 0 → ZeroReturnFrame (Q U L) L 38)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 35 ≠ 9 ∧ U 35 ≠ 9 ∧
      (Q U L 34 = 18 → U 35 = 12 ∧ P 35 = 8 ∧ Matched A V 35 5 ∧
        EighteenReturnNextRows (T U L 35) (R U L 35) (Q U L 35)
          (carry U (L - 36)) (carry (T U L) (L - 36)) (carry (R U L) (L - 36))))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 → Q U L 34 = 18 →
      4 ≤ P 36 ∧ P 36 ≤ 15 ∧ 9 ≤ U 36 ∧ U 36 ≤ 18 ∧
      (Q U L 35 = 0 →
        U 36 = 9 ∧ T U L 36 = 9 ∧ R U L 36 = 9 ∧ Q U L 36 = 9 ∧
        P 36 = 10 ∧ Matched A V 36 5 ∧ 38 ≤ V ∧ 40 ≤ L ∧
        carry P 37 = 1 ∧ carry P (W - 36) = 1 ∧
        carry U 37 = 1 ∧ carry (T U L) 37 = 0 ∧ carry (R U L) 37 = 1 ∧
        carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 1 ∧
        carry (R U L) (L - 37) = 0) ∧
      (Q U L 35 = 5 → 14 ≤ U 36))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      U 36 = 18 ∧ T U L 36 = 17 ∧ R U L 36 = 14 ∧ Q U L 36 = 9 ∧
      P 36 = 9 ∧ Matched A V 36 4 ∧ 38 ≤ V ∧ 40 ≤ L ∧
      carry P 37 = 0 ∧ carry P (W - 36) = 1 ∧ carry P (W - 37) = 1 ∧
      carry U 37 = 1 ∧ carry (T U L) 37 = 1 ∧ carry (R U L) 37 = 1 ∧
      carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 0 ∧ carry (R U L) (L - 37) = 0 ∧
      carry (Q U L) 36 = 0 ∧ carry (Q U L) 37 = 0 ∧
      nextColumns (Q U L) L 36 = 14 + carry (Q U L) (L - 36) ∧
      carry (nextColumns (Q U L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 36) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 36) = 1 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 36)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      FiveNextRows (U 37) (T U L 37) (R U L 37) (Q U L 37)
        (carry U (L - 38)) (carry (T U L) (L - 38)) (carry (R U L) (L - 38)) ∧
      (U 37 = 0 ∨ U 37 = 1 ∨ U 37 = 4 ∨ U 37 = 9) ∧
      (P 37 = 9 ∨ P 37 = 10 ∨ P 37 = 11 ∨ P 37 = 14) ∧
      (P 37 ≤ 11 → Matched A V 37 (P 37 - 4)) ∧
      (P 37 = 14 → A 37 = 9 ∧ carry A 38 = 0 ∧
        carry A (V - 36) = 0 ∧ carry A (V - 37) = 1 ∧ carry A (V - 38) = 1) ∧
      39 ≤ V ∧ 41 ≤ L ∧ carry P 38 = P 37 / 10 ∧
      carry (nextColumns (Q U L) L) 37 = 1 ∧
      (Q U L 37 = 9 → carry (Q U L) (L - 37) = 1 ∧
        nextColumns (Q U L) L 37 = 9 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 1) ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 37)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      (Q U L 37 = 9 →
        (Q U L 38 = 9 ∨ Q U L 38 = 10 ∨ Q U L 38 = 11 ∨
          Q U L 38 = 14 ∨ Q U L 38 = 15 ∨ Q U L 38 = 16) ∧
        carry (nextColumns (Q U L) L) 38 = 1 ∧
        (Q U L 38 = 9 → carry (Q U L) (L - 38) = 1 ∧
          nextColumns (Q U L) L 38 = 9 ∧
          carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 =
            1 - carry (nextColumns (Q U L) L) ((L + 1) - 39) ∧
          (carry (nextColumns (Q U L) L) ((L + 1) - 39) = 1 →
            P196.Research.FutureNineFrame.Frame (Q U L) L 38))) ∧
      (U 37 = 4 →
        P 37 = 14 ∧ U 38 = 4 ∧ T U L 38 = 9 ∧ R U L 38 = 9 ∧ Q U L 38 = 9 ∧
        carry U 38 = 0 ∧ carry (T U L) 38 = 1 ∧ carry (R U L) 38 = 1 ∧
        carry U (L - 39) = 1 ∧ carry (T U L) (L - 39) = 0 ∧
        carry (R U L) (L - 39) = 0 ∧ P 38 = 9 ∧ A 38 = 9 ∧ carry A 39 = 0 ∧
        carry A (V - 38) = 1 ∧ carry A (V - 39) = 1 ∧ carry P 39 = 1 ∧
        carry P (W - 38) = 0 ∧ carry P (W - 39) = 0 ∧ 40 ≤ V ∧ 42 ≤ L ∧
        U 39 = (P 39 + 1) % 10 + 9 ∧ 9 ≤ U 39))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      UpperFourNextRows (U 39) (T U L 39) (R U L 39) (Q U L 39)
        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40)) ∧
      (U 39 = 9 ∨ U 39 = 10 ∨ U 39 = 11 ∨ U 39 = 12 ∨ U 39 = 14) ∧
      (P 39 = 9 ∨ P 39 = 0 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4) ∧
      carry U 39 = 0 ∧ carry (T U L) 39 = 1 ∧ carry (R U L) 39 = 1 ∧
      (U 39 = 9 → A 39 = 9 ∧ P 39 = 9 ∧ carry A 40 = 0 ∧
        carry A (V - 40) = 1 ∧ carry P 40 = 1 ∧ carry P (W - 40) = 0) ∧
      (U 39 ≠ 9 → A 39 = U 39 ∧ P 39 + 10 = U 39 ∧
        Matched A V 39 (U 39 - 9) ∧ carry P 40 = 0) ∧
      41 ≤ V ∧ 43 ≤ L ∧ carry (nextColumns (Q U L) L) 39 = 1 ∧
      (Q U L 39 = 9 → carry (Q U L) (L - 39) = 1 ∧
        nextColumns (Q U L) L 39 = 9 ∧
        (carry (nextColumns (Q U L) L) ((L + 1) - 40) = 1 →
          P196.Research.FutureNineFrame.Frame (Q U L) L 39))) 
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      U 39 ≠ 10 ∧ P 39 ≠ 0 ∧ Q U L 39 ≠ 10 ∧
      (U 39 = 9 ∨ U 39 = 11 ∨ U 39 = 12 ∨ U 39 = 14) ∧
      (P 39 = 9 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4) ∧
      UpperFourSevenRows (U 39) (T U L 39) (R U L 39) (Q U L 39)
        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40))) 
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      Q U L 39 ≠ 16 ∧
      (Q U L 39 = 9 ∨ Q U L 39 = 11 ∨ Q U L 39 = 14 ∨ Q U L 39 = 15) ∧
      UpperFourSixRows (U 39) (T U L 39) (R U L 39) (Q U L 39)
        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40))) 
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → Q U L 39 = 9 →
      carry (nextColumns (Q U L) L) ((L + 1) - 40) = 0 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 39 = 9 ∧
      carry (nextColumns (Q U L) L) 40 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 40 =
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 ∧
      (carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 = 0 →
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 40) = 1)) 
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      carry (nextColumns (Q U L) L) ((L + 1) - 38) = 0 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 39) = 0 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 37 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 38 = 9 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 = 1 ∧
      (Q U L 39 = 9 →
        carry (nextColumns (Q U L) L) ((L + 1) - 40) = 0 ∧
        nextColumns (nextColumns (Q U L) L) (L + 1) 39 = 9 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 40 = 1))
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      42 ≤ V ∧ 44 ≤ L ∧ ¬ LowerMismatch A V 40 ∧
      (U 39 ≠ 9 →
        ∃ base, base ≤ 9 ∧ Matched A V 40 base ∧ P 40 = (U 39 - 9) + base) ∧
      (U 39 = 9 →
        (∃ base, 1 ≤ base ∧ base ≤ 9 ∧ Matched A V 40 base ∧ P 40 + 1 = base) ∨
        (UpperMismatch A V 40 ∧ P 40 = 9 ∧ carry A (V - 41) = 1)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ j + 1 < V ∧ 1 ≤ base ∧ base ≤ 9 ∧
        Matched A V j base ∧ P j + 1 = base ∧ U j = base + 9 ∧
        carry P (j + 1) = 0 ∧ FutureEntry (Q U L) L j ∧
        (∀ k, 39 ≤ k → k < j → UpperNineState A P U V W L k) ∧
        (UpperMismatch A V 40 → 40 < j))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ MatchedReturn A P U V L j base ∧
        (∀ k, 39 ≤ k → k < j → UpperNineState A P U V W L k) ∧
        (UpperMismatch A V 40 → 40 < j)) := by
  have current := same_u26_nine_one_nine_upper_has_finite_matched_exit
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve q3418 q355 u374 u39nine
  obtain ⟨j,base,after,room,positive,bounded,matched,pbase,uExit,pl,ports,run,later⟩ :=
    current.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374 u39nine
  clear current
  have head : A 0 ≤ 9 := by simpa only [hA0] using Nat.le_refl 9
  have returns := same_upper_run_exit_returns A P U V W L 39 j base
    hA hP hU hT hR hQ hB hWV hLW room head hGrowA hGrowP hAP hPU
    hcU hcT hcR hcQ hcB hcC hsmall after positive bounded matched pbase uExit pl ports run
  exact ⟨j,base,after,returns,run,later⟩

#print axioms future_entry_nine_successor
#print axioms same_upper_matched_arrival_returns
#print axioms same_upper_run_exit_returns
#print axioms same_u26_nine_one_nine_upper_matched_returns
end P196.Research.NormalSixteenUpperNineMatchedReturn
