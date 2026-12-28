import NormalSixteenSixRowsAncestorTransition

namespace P196.Research.NormalSixteenUpperNineAncestorRun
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


def FutureEntry (q : Nat → Nat) (L i : Nat) : Prop :=
  carry q i = 0 ∧ carry q (L - i) = 1 ∧
  nextColumns q L i = q i % 10 ∧ carry (nextColumns q L) i = 1 ∧
  carry (nextColumns (nextColumns q L) (L + 1)) i = 1 ∧
  carry (nextColumns q L) ((L + 1) - i) = 0 ∧
  (q i = 9 ∨ q i = 10 ∨ q i = 11 ∨ q i = 14 ∨ q i = 15 ∨ q i = 16)

def UpperNineState (A P U : Nat → Nat) (V W L i : Nat) : Prop :=
  UpperMismatch A V i ∧ P i = 9 ∧ carry P (i + 1) = 1 ∧
  carry P (W - (i + 1)) = 0 ∧
  U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧ Q U L i = 9 ∧
  carry U i = 0 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 1 ∧
  carry U (L - (i + 1)) = 1 ∧
  carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 0 ∧
  P196.Research.NormalSixteenSixRowsFutureCut.Frame (Q U L) L i ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 1

private theorem nine_digit_carry (b : Nat) (hb : b ≤ 1) :
    (9 + b) / 10 = b := by
  rcases bit_cases b hb with h | h <;> subst b <;> decide

private theorem upper_phase_room
    (A : Nat → Nat) (V i : Nat) (hi : i < V)
    (hGrow : carry A V = 1) (upper : UpperMismatch A V i) :
    i + 1 < V := by
  by_cases room : i + 1 < V
  · exact room
  · have last : i + 1 = V := by omega
    have low := upper.2.1
    rw [last, hGrow] at low
    exact False.elim ((by decide : (1 : Nat) ≠ 0) low)

private theorem six_rows_at_nine (u t r q a b c : Nat)
    (rows : UpperFourSixRows u t r q a b c) (u9 : u = 9) :
    t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0 := by
  rcases rows with h | h | h | h | h | h
  all_goals obtain ⟨hu,ht,hr,hq,ha,hb,hc⟩ := h
  · exact ⟨ht,hr,hq,ha,hb,hc⟩
  all_goals omega

theorem same_upper_nine_successor
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hi : i + 1 < V) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (state : UpperNineState A P U V W L i) :
    (∃ base, 1 ≤ base ∧ base ≤ 9 ∧ Matched A V (i + 1) base ∧
      P (i + 1) + 1 = base ∧ U (i + 1) = base + 9 ∧ carry P (i + 2) = 0 ∧
      FutureEntry (Q U L) L (i + 1)) ∨
    UpperNineState A P U V W L (i + 1) := by
  obtain ⟨upper,pi,pl,ph,ui,ti,ri,_qi,ul,tl,rl,uh,th,rh,frame,cl⟩ := state
  have roomP : i + 1 < W := by omega
  have roomU : i + 1 < L := by omega
  have qi := frame.1
  have ql := frame.2.1
  have qh := frame.2.2.1
  have bi := frame.2.2.2.1
  have bl := frame.2.2.2.2
  have cuts := P196.Research.NormalSixteenSixRowsFutureCut.frame_future_cuts
    (Q U L) L i hQ hB (by omega) hcQ hcB hcC hsmall frame
  have support := P196.Research.NormalSixteenFiveUpperFour.nine_with_next_carry_one_support
    (Q U L) L i hQ hB roomU hcQ hcB hcC hsmall qi ql qh bi bl cl
  have qlNext : carry (Q U L) (i + 1) = 0 := by
    simpa only [qi,ql,Nat.reduceAdd,Nat.reduceDiv] using row_low (Q U L) i
  have qhNext : carry (Q U L) (L - (i + 1)) = 1 := by
    have he := row_high (Q U L) L i hQ (by omega)
    rw [qh,qi,nine_digit_carry _ (row_bit (Q U L) L (L - (i + 1)) hQ (Nat.sub_le _ _))] at he
    exact he.symm
  have bNext : nextColumns (Q U L) L (i + 1) = Q U L (i + 1) % 10 := by
    have he := row_grow (Q U L) L i hQ roomU hcQ
    simpa only [qi,qlNext,qhNext,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he
  have blNext : carry (nextColumns (Q U L) L) (i + 1) = 1 := cuts.2.2.1
  have clNext : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 1 :=
    cuts.2.2.2.1.trans cl
  have futureNext : FutureEntry (Q U L) L (i + 1) :=
    ⟨qlNext,qhNext,bNext,blNext,clNext,cuts.1,support.1⟩
  have emit : U (i + 1) = (P (i + 1) + 1) % 10 + 9 := by
    have he := row_grow P W i hP roomP hGrowP
    rw [hPU (i + 1) (by omega), pl, pi, ph] at he
    simpa only [Nat.add_zero, Nat.reduceMod] using he
  have step := same_upper_ancestor_phase_step A P V i hA hi hGrowA hAP upper
  rcases step.2 with ⟨base,positive,bounded,matched,pbase⟩ | ⟨upperNext,p9,_aBack⟩
  · have baseSmall : base < 10 := Nat.lt_of_le_of_lt bounded (by decide)
    have uNext : U (i + 1) = base + 9 := by
      rw [pbase, Nat.mod_eq_of_lt baseSmall] at emit
      exact emit
    have plNext : carry P (i + 2) = 0 := by
      have he : carry P (i + 2) =
          (P (i + 1) + carry P (i + 1)) / 10 := by
        simpa only [Nat.add_assoc, Nat.reduceAdd] using row_low P (i + 1)
      rw [pl, pbase, Nat.div_eq_of_lt baseSmall] at he
      exact he
    exact Or.inl ⟨base,positive,bounded,matched,pbase,uNext,plNext,futureNext⟩
  · have plNext : carry P (i + 2) = 1 := by
      have he := row_low P (i + 1)
      simpa only [Nat.add_assoc, Nat.reduceAdd, p9, pl, Nat.reduceDiv] using he
    have phNext : carry P (W - (i + 2)) = 0 := by
      have he : carry P (W - (i + 1)) =
          (P (i + 1) + carry P (W - (i + 2))) / 10 := by
        simpa only [Nat.add_assoc, Nat.reduceAdd] using row_high P W (i + 1) hP roomP
      rw [ph, p9, nine_digit_carry _ (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _))] at he
      exact he.symm
    have uNext : U (i + 1) = 9 := by
      rw [p9] at emit
      exact emit
    have ulNext : carry U (i + 1) = 0 := by
      simpa only [ui, ul, Nat.reduceAdd, Nat.reduceDiv] using row_low U i
    have tlNext : carry (T U L) (i + 1) = 1 := by
      simpa only [ti, tl, Nat.reduceAdd, Nat.reduceDiv] using row_low (T U L) i
    have rlNext : carry (R U L) (i + 1) = 1 := by
      simpa only [ri, rl, Nat.reduceAdd, Nat.reduceDiv] using row_low (R U L) i
    have uhNext : carry U (L - (i + 2)) = 1 := by
      have he : carry U (L - (i + 1)) =
          (U (i + 1) + carry U (L - (i + 2))) / 10 := by
        simpa only [Nat.add_assoc, Nat.reduceAdd] using row_high U L (i + 1) hU roomU
      rw [uh, uNext, nine_digit_carry _ (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))] at he
      exact he.symm
    have tNext : T U L (i + 1) = 9 := by
      change nextColumns U L (i + 1) = 9
      have he := row_ng U L (i + 1) hU roomU hcU
      simpa only [Nat.add_assoc, Nat.reduceAdd, uNext, ulNext, uhNext, Nat.reduceMod] using he
    have thNext : carry (T U L) (L - (i + 2)) = 0 := by
      have he : carry (T U L) (L - (i + 1)) =
          (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 := by
        simpa only [Nat.add_assoc, Nat.reduceAdd] using row_high (T U L) L (i + 1) hT roomU
      rw [th, tNext, nine_digit_carry _ (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))] at he
      exact he.symm
    have rNext : R U L (i + 1) = 9 := by
      change nextColumns (T U L) L (i + 1) = 9
      have he := row_ng (T U L) L (i + 1) hT roomU hcT
      simpa only [Nat.add_assoc, Nat.reduceAdd, tNext, tlNext, thNext, Nat.reduceMod] using he
    have rhNext : carry (R U L) (L - (i + 2)) = 0 := by
      have he : carry (R U L) (L - (i + 1)) =
          (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 := by
        simpa only [Nat.add_assoc, Nat.reduceAdd] using row_high (R U L) L (i + 1) hR roomU
      rw [rh, rNext, nine_digit_carry _ (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _))] at he
      exact he.symm
    have qNext : Q U L (i + 1) = 9 := by
      change nextColumns (R U L) L (i + 1) = 9
      have he := row_ng (R U L) L (i + 1) hR roomU hcR
      simpa only [Nat.add_assoc, Nat.reduceAdd, rNext, rlNext, rhNext, Nat.reduceMod] using he
    have nextFrame : P196.Research.NormalSixteenSixRowsFutureCut.Frame (Q U L) L (i + 1) :=
      ⟨qNext,qlNext,qhNext,(support.2.2 qNext).2.1,blNext⟩
    exact Or.inr ⟨upperNext,p9,plNext,phNext,uNext,tNext,rNext,qNext,
      ulNext,tlNext,rlNext,uhNext,thNext,rhNext,nextFrame,clNext⟩

theorem same_upper_nine_preserves_on_upper
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hi : i + 1 < V) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (state : UpperNineState A P U V W L i)
    (upperNext : UpperMismatch A V (i + 1)) :
    UpperNineState A P U V W L (i + 1) := by
  have next := same_upper_nine_successor A P U V W L i
    hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hcU hcT hcR hcQ hcB hcC hsmall state
  rcases next with ⟨_base,_positive,_bounded,matched,_p,_u,_pl,_ports⟩ | nextState
  · have bad : (0 : Nat) = 1 :=
      upperNext.2.1.symm.trans (matched.2.trans upperNext.2.2)
    exact False.elim ((by decide : (0 : Nat) ≠ 1) bad)
  · exact nextState

theorem same_upper_nine_has_finite_matched_exit
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hi : i < V) (hHead : A 0 ≤ 9)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (state : UpperNineState A P U V W L i) :
    ∃ j base, i < j ∧ j + 1 < V ∧ 1 ≤ base ∧ base ≤ 9 ∧
      Matched A V j base ∧ P j + 1 = base ∧ U j = base + 9 ∧
      carry P (j + 1) = 0 ∧ FutureEntry (Q U L) L j ∧
      (∀ k, i ≤ k → k < j → UpperNineState A P U V W L k) := by
  have loop : ∀ n, ∀ k, V - k = n → k < V → UpperNineState A P U V W L k →
      ∃ j base, k < j ∧ j + 1 < V ∧ 1 ≤ base ∧ base ≤ 9 ∧
        Matched A V j base ∧ P j + 1 = base ∧ U j = base + 9 ∧
        carry P (j + 1) = 0 ∧ FutureEntry (Q U L) L j ∧
        (∀ r, k ≤ r → r < j → UpperNineState A P U V W L r) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k distance hk current
      have room := upper_phase_room A V k hk hGrowA current.1
      have next := same_upper_nine_successor A P U V W L k
        hA hP hU hT hR hQ hB hWV hLW room hGrowA hGrowP hAP hPU hcU hcT hcR hcQ hcB hcC hsmall current
      rcases next with ⟨base,positive,bounded,matched,pbase,uNext,plNext,ports⟩ | nextState
      · have exitRoom := matched_terminal_room A V (k + 1) base room hHead hGrowA matched
        refine ⟨k + 1,base,by omega,exitRoom,positive,bounded,matched,pbase,uNext,plNext,ports,?_⟩
        intro r hkr hrNext
        have eq : r = k := by omega
        simpa only [eq] using current
      · have smaller : V - (k + 1) < n := by omega
        obtain ⟨j,base,after,exitRoom,positive,bounded,matched,pbase,uExit,plExit,ports,run⟩ :=
          ih (V - (k + 1)) smaller (k + 1) rfl room nextState
        refine ⟨j,base,by omega,exitRoom,positive,bounded,matched,pbase,uExit,plExit,ports,?_⟩
        intro r hkr hrj
        by_cases first : r = k
        · simpa only [first] using current
        · exact run r (by omega) hrj
  exact loop (V - i) i rfl hi state

theorem same_u26_nine_one_nine_upper_has_finite_matched_exit
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (((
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
        (UpperMismatch A V 40 → 40 < j)) := by
  have current := same_u26_nine_one_nine_six_rows_ancestor_transition
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve q3418 q355 u374 u39nine
  have v42 := (current.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374).1
  have lowCarry := current.1
  obtain ⟨_bh38,_bh39,_c37,_c38,_cl37,_cl38,cl391,_future40⟩ :=
    lowCarry.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374
  have six := lowCarry.1.1
  have ten := six.1
  have previous := ten.1
  have earlier := previous.1
  have q389 : Q U L 38 = 9 :=
    ((earlier.2 q30nine u31nine q32eighteen u33twelve q3418 q355).2 u374).2.2.2.2.1
  have rows := (six.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374).2.2
  obtain ⟨_oldRows,_oldU,_oldP,ul390,tl391,rl391,nine,_other,_v41,_l43,bl391,future39⟩ :=
    previous.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374
  clear current lowCarry six ten previous earlier _oldRows _oldU _oldP _future40 _other
  obtain ⟨t9,r9,q9,uh1,th0,rh0⟩ := six_rows_at_nine _ _ _ _ _ _ _ rows u39nine
  obtain ⟨qh391,b399,_conditionalOldFrame⟩ := future39 q9
  obtain ⟨a9,p9,al0,ah1,pl1,ph0⟩ := nine u39nine
  have room39 : 39 < V := Nat.lt_of_lt_of_le (by decide : 39 < 42) v42
  have roomL39 : 39 < L := by omega
  have aBack39 : carry A (V - 39) = 1 := by
    simpa only [a9,ah1,Nat.reduceAdd,Nat.reduceDiv] using row_high A V 39 hA room39
  have ql390 : carry (Q U L) 39 = 0 := by
    have he : nextColumns (Q U L) L 39 =
        (Q U L 39 + carry (Q U L) 39) % 10 +
        (Q U L 38 + carry (Q U L) (L - 39)) % 10 := by
      simpa only [Nat.reduceAdd] using row_grow (Q U L) L 38 hQ roomL39 hcQ
    rw [b399,q9,q389,qh391] at he
    rcases bit_cases _ (row_bit (Q U L) L 39 hQ (Nat.le_of_lt roomL39)) with zero | one
    · exact zero
    · have bad : (9 : Nat) = 0 := by
        simpa only [one,Nat.reduceAdd,Nat.reduceMod] using he
      exact False.elim ((by decide : (9 : Nat) ≠ 0) bad)
  have frame39 : P196.Research.NormalSixteenSixRowsFutureCut.Frame (Q U L) L 39 :=
    ⟨q9,ql390,qh391,b399,bl391⟩
  have initial : UpperNineState A P U V W L 39 :=
    ⟨⟨a9,al0,aBack39⟩,p9,pl1,ph0,u39nine,t9,r9,q9,ul390,tl391,rl391,
      uh1,th0,rh0,frame39,cl391⟩
  have head : A 0 ≤ 9 := by simpa only [hA0] using Nat.le_refl 9
  obtain ⟨j,base,after,room,positive,bounded,matched,pbase,uExit,plExit,ports,run⟩ :=
    same_upper_nine_has_finite_matched_exit A P U V W L 39
      hA hP hU hT hR hQ hB hWV hLW room39 head hGrowA hGrowP hAP hPU
      hcU hcT hcR hcQ hcB hcC hsmall initial
  refine ⟨j,base,after,room,positive,bounded,matched,pbase,uExit,plExit,ports,run,?_⟩
  intro upper40
  by_cases later : 40 < j
  · exact later
  · have eq : j = 40 := by omega
    have matched40 : Matched A V 40 base := by simpa only [eq] using matched
    have bad : (0 : Nat) = 1 :=
      upper40.2.1.symm.trans (matched40.2.trans upper40.2.2)
    exact False.elim ((by decide : (0 : Nat) ≠ 1) bad)

#print axioms same_upper_nine_successor
#print axioms same_upper_nine_preserves_on_upper
#print axioms same_upper_nine_has_finite_matched_exit
#print axioms same_u26_nine_one_nine_upper_has_finite_matched_exit
end P196.Research.NormalSixteenUpperNineAncestorRun
