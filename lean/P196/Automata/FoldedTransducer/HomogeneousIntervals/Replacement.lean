import P196.Automata.FoldedTransducer.HomogeneousIntervals.AllLabelStockPump

/-!
Replacement of an actual positive homogeneous interval, including deletion.
The two cut positions belong to the SAME original row and SAME DFA. Their
literal prefix states and full original transducer states are explicit
premises. The original exterior, true center and terminal remain unchanged.
No occurrence of an edited word on the actual trajectory is asserted.
-/
namespace P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
open P196.OriginalArithmeticGuard.OriginalScalarInterior
open P196.OriginalArithmeticGuard.AcceptedStockCut
open P196.OriginalArithmeticGuard.AllLabelStockPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Replace exactly [cut, cut + period), retaining the literal outer words.
The final argument is the number of copies of that entire interval. -/
def replacementInput (digit L : Nat) (q : Nat → Nat)
    (cut period copies : Nat) : Agent107.FoldedTransducer.Word :=
  blockWord digit (inputWindow q 0 cut)
    (inputWindow q (cut + period) (L / 2 - (cut + period)))
    (inputCenter L q) (copies * period)

/-- The original successor exterior and original final state are retained. -/
def replacementOutput (digit L : Nat) (q : Nat → Nat)
    (cut period copies : Nat) : Agent107.FoldedTransducer.Word :=
  blockWord digit (outputWindow L q 0 cut)
    (outputWindow L q (cut + period) (L / 2 - (cut + period)) ++
      (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList)
    (terminalCenter (actualState L q (L / 2)) (inputCenter L q))
    (copies * period)

/-- This zero is deletion of the selected original interval, not zero insertion. -/
theorem replacementInput_zero (digit L : Nat) (q : Nat → Nat)
    (cut period : Nat) :
    replacementInput digit L q cut period 0 =
      ⟨inputWindow q 0 cut ++
        inputWindow q (cut + period) (L / 2 - (cut + period)),
        inputCenter L q⟩ := by
  simp only [replacementInput, blockWord, Nat.zero_mul,
    List.replicate_zero, List.append_nil]

theorem replacementOutput_zero (digit L : Nat) (q : Nat → Nat)
    (cut period : Nat) :
    replacementOutput digit L q cut period 0 =
      ⟨outputWindow L q 0 cut ++
        (outputWindow L q (cut + period) (L / 2 - (cut + period)) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList),
        terminalCenter (actualState L q (L / 2)) (inputCenter L q)⟩ := by
  simp only [replacementOutput, blockWord, Nat.zero_mul,
    List.replicate_zero, List.append_nil]

/- These three finite-list helpers retain the literal proofs from the
existing AcceptedStockCut source; no path or update semantics is reproved. -/
private theorem inputWindow_split (q : Nat → Nat) (start a b : Nat) :
    inputWindow q start (a + b) =
      inputWindow q start a ++ inputWindow q (start + a) b := by
  apply List.ext_getElem
  · simp only [inputWindow, List.length_ofFn, List.length_append]
  intro j hj hk
  by_cases hja : j < a
  · have hleft : j < (inputWindow q start a).length := by
      simpa only [inputWindow, List.length_ofFn] using hja
    rw [List.getElem_append_left hleft]
    simp only [inputWindow, List.getElem_ofFn]
  · have haj : a ≤ j := by omega
    have hright : (inputWindow q start a).length ≤ j := by
      simpa only [inputWindow, List.length_ofFn] using haj
    rw [List.getElem_append_right hright]
    simp only [inputWindow, List.length_ofFn, List.getElem_ofFn]
    congr 1
    omega

private theorem inputWindow_constant (q : Nat → Nat) (start n digit : Nat)
    (hstock : ∀ j : Nat, j < n → q (start + j) = digit) :
    inputWindow q start n = List.replicate n digit := by
  apply List.ext_getElem
  · simp only [inputWindow, List.length_ofFn, List.length_replicate]
  · intro j hj hk
    have hjn : j < n := by
      simpa only [inputWindow, List.length_ofFn] using hj
    simpa only [inputWindow, List.getElem_ofFn, List.getElem_replicate]
      using hstock j hjn

private theorem foldPrefix_window_split (L : Nat) (q : Nat → Nat)
    (cut : Nat) (hcut : cut ≤ L / 2) :
    foldPrefix L q =
      ⟨inputWindow q 0 cut ++ inputWindow q cut (L / 2 - cut),
        inputCenter L q⟩ := by
  have hsum : cut + (L / 2 - cut) = L / 2 := by omega
  have h := inputWindow_split q 0 cut (L / 2 - cut)
  rw [hsum] at h
  have hlist : List.ofFn (fun j : Fin (L / 2) => q j.val) =
      inputWindow q 0 cut ++ inputWindow q cut (L / 2 - cut) := by
    simpa only [inputWindow, Nat.zero_add] using h
  exact congrArg
    (fun xs : List Nat =>
      (⟨xs, inputCenter L q⟩ : Agent107.FoldedTransducer.Word)) hlist

/-- One copy reconstructs the actual original folded input. -/
theorem replacementInput_one (digit L : Nat) (q : Nat → Nat)
    (cut period : Nat) (hbound : cut + period ≤ L / 2)
    (hstock : ∀ j : Nat, j < period → q (cut + j) = digit) :
    replacementInput digit L q cut period 1 = foldPrefix L q := by
  rw [foldPrefix_window_split L q (cut + period) hbound]
  rw [inputWindow_split q 0 cut period]
  simp only [Nat.zero_add]
  rw [inputWindow_constant q cut period digit hstock]
  simp only [replacementInput, blockWord, Nat.one_mul]

private theorem run_loop_copies {N : Nat} (M : DFA N)
    (s : Fin N) (digit period : Nat)
    (hloop : M.run s (List.replicate period digit) = s) (copies : Nat) :
    M.run s (List.replicate (copies * period) digit) = s := by
  induction copies with
  | zero =>
      simp only [Nat.zero_mul, List.replicate_zero, DFA.run_nil]
  | succ copies ih =>
      rw [Nat.succ_mul, ← List.replicate_append_replicate,
        M.run_append, ih, hloop]

/-- Both states are literal prefixes of this one actual row in this one DFA.
No prescribed-cut recurrence or actual occurrence of edited words is assumed. -/
theorem replacementInput_accepted {N : Nat} (M : DFA N)
    (digit L : Nat) (q : Nat → Nat) (cut period copies : Nat)
    (hbound : cut + period ≤ L / 2)
    (hstock : ∀ j : Nat, j < period → q (cut + j) = digit)
    (hrepeat : M.run M.start (inputWindow q 0 (cut + period)) =
      M.run M.start (inputWindow q 0 cut))
    (haccept : M.accepts (foldPrefix L q)) :
    M.accepts (replacementInput digit L q cut period copies) := by
  have hloop := cut_loop_of_actual_repeat M digit L q cut period hstock hrepeat
  have hcopies := run_loop_copies M
    (M.run M.start (inputWindow q 0 cut)) digit period hloop copies
  have hbase := haccept
  rw [foldPrefix_window_split L q (cut + period) hbound] at hbase
  change M.final
    (M.run M.start (inputWindow q 0 (cut + period) ++
      inputWindow q (cut + period) (L / 2 - (cut + period))))
    (inputCenter L q) = true at hbase
  change M.final
    (M.run M.start ((inputWindow q 0 cut ++
      List.replicate (copies * period) digit) ++
      inputWindow q (cut + period) (L / 2 - (cut + period))))
    (inputCenter L q) = true
  rw [M.run_append, M.run_append, hcopies, ← hrepeat]
  rw [M.run_append] at hbase
  exact hbase


private theorem actual_paths_at_repeated_cut (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (cut period : Nat)
    (hbound : cut + period ≤ L / 2)
    (hstate : actualState L q (cut + period) = actualState L q cut) :
    PairPath (initial (carry q L))
        (inputWindow q 0 cut) (outputWindow L q 0 cut)
        (actualState L q cut) ∧
      PairPath (actualState L q cut)
        (inputWindow q (cut + period) (L / 2 - (cut + period)))
        (outputWindow L q (cut + period) (L / 2 - (cut + period)))
        (actualState L q (L / 2)) := by
  constructor
  · have h := PairPath.ofFn cut q (actualState L q)
      (fun j hj => actual_transition L q ha j (by omega))
    rw [actual_initial L q ha] at h
    simpa only [inputWindow, outputWindow, Nat.zero_add] using h
  · have h := PairPath.ofFn (L / 2 - (cut + period))
      (fun j => q (cut + period + j))
      (fun j => actualState L q (cut + period + j))
      (fun j hj => actual_transition L q ha (cut + period + j) (by omega))
    have hend : cut + period + (L / 2 - (cut + period)) = L / 2 := by omega
    simp only [Nat.add_zero, hend, hstate] at h
    simpa only [inputWindow, outputWindow, Nat.add_assoc] using h

/-- A common actual transducer state allows arbitrary replacement length.
The interval begins after its retained left anchor. Scalar, nine and eighteen
cases use only their existing original transfer theorems. -/
theorem actual_replacement_semantics
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (i period digit copies : Nat) (hperiod : 0 < period)
    (hbound : i + 1 + period ≤ L / 2) (hfirst : q i = digit)
    (hstock : ∀ j : Nat, j < period → q (i + 1 + j) = digit)
    (hstate : actualState L q (i + 1 + period) =
      actualState L q (i + 1)) :
    Ready (replacementInput digit L q (i + 1) period copies) ∧
      stepWord (replacementInput digit L q (i + 1) period copies) =
        replacementOutput (pumpOutputDigit digit L q i)
          L q (i + 1) period copies := by
  have hb : carry q L ≤ 1 :=
    carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hsecond : q (i + 1) = digit := by
    simpa only [Nat.add_zero] using hstock 0 hperiod
  have hd : digit ≤ 18 := by
    rw [← hfirst]
    exact ha.2.2.1 i (by omega)
  obtain ⟨hp, hq⟩ :=
    actual_paths_at_repeated_cut L q ha (i + 1) period hbound hstate
  by_cases h9 : digit = 9
  · rcases h9 with rfl
    have hl : (actualState L q i).low ≤ 1 :=
      carry_bounded q L ha.2.2.1 i (by omega)
    have he := actual_transition L q ha i (by omega)
    rw [hfirst] at he
    have hh : (actualState L q i).high ≤ 1 := by
      have ht := he.2.2.1
      have hc := he.2.2.2.1
      omega
    have hs := actual_nine_state L q ha i (by omega) hfirst
    rw [hs] at hp hq
    have h := nine_transfer (carry q L)
      (actualState L q i).low (actualState L q i).high (copies * period)
      hb hl hh
      (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1 + period) (L / 2 - (i + 1 + period)))
      (outputWindow L q 0 (i + 1))
      (outputWindow L q (i + 1 + period) (L / 2 - (i + 1 + period)))
      (inputCenter L q) (actualState L q (L / 2))
      hp hq (actual_terminal L q ha)
    simpa only [replacementInput, replacementOutput, pumpOutputDigit,
      if_pos (show (9 : Nat) = 9 from rfl)] using h
  · by_cases h18 : digit = 18
    · rcases h18 with rfl
      have hs := actual_two_eighteen L q ha i (by omega) hfirst hsecond
      rw [hs] at hp hq
      have hp0 : PairPath (initial (carry q L))
          (inputWindow q 0 (i + 1) ++ List.replicate 0 18)
          (outputWindow L q 0 (i + 1)) (stockState (carry q L)) := by
        simpa only [List.replicate_zero, List.append_nil] using hp
      have h := stock_transfer (carry q L) 0 (copies * period) hb
        (inputWindow q 0 (i + 1))
        (inputWindow q (i + 1 + period) (L / 2 - (i + 1 + period)))
        (outputWindow L q 0 (i + 1))
        (outputWindow L q (i + 1 + period) (L / 2 - (i + 1 + period)))
        (inputCenter L q) (actualState L q (L / 2))
        hp0 hq (actual_terminal L q ha)
      simpa only [replacementInput, replacementOutput, pumpOutputDigit,
        if_neg h9, if_pos (show (18 : Nat) = 18 from rfl),
        Nat.zero_add, blockWord, stockWord] using h
    · have hscalar : ScalarLabel digit := by
        unfold ScalarLabel
        omega
      have hs := actual_two_scalar L q ha digit hscalar i
        (by omega) hfirst hsecond
      rw [hs] at hp hq
      have h := scalar_transfer (carry q L) digit (copies * period) hb hscalar
        (inputWindow q 0 (i + 1))
        (inputWindow q (i + 1 + period) (L / 2 - (i + 1 + period)))
        (outputWindow L q 0 (i + 1))
        (outputWindow L q (i + 1 + period) (L / 2 - (i + 1 + period)))
        (inputCenter L q) (actualState L q (L / 2))
        hp hq (actual_terminal L q ha)
      simpa only [replacementInput, replacementOutput, pumpOutputDigit,
        if_neg h9, if_neg h18] using h

/-- The SAME closed DFA accepts the edited input and its exact original step.
At copies = 0 the positive old interval is deleted; at copies = 1 the old
input is recovered. Neither statement asserts actual trajectory occurrence. -/
theorem actual_replacement_closed {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q))
    (i period digit copies : Nat) (hperiod : 0 < period)
    (hbound : i + 1 + period ≤ L / 2) (hfirst : q i = digit)
    (hstock : ∀ j : Nat, j < period → q (i + 1 + j) = digit)
    (hstate : actualState L q (i + 1 + period) =
      actualState L q (i + 1))
    (hrepeat : M.run M.start (inputWindow q 0 (i + 1 + period)) =
      M.run M.start (inputWindow q 0 (i + 1))) :
    Ready (replacementInput digit L q (i + 1) period copies) ∧
      M.accepts (replacementInput digit L q (i + 1) period copies) ∧
      stepWord (replacementInput digit L q (i + 1) period copies) =
        replacementOutput (pumpOutputDigit digit L q i)
          L q (i + 1) period copies ∧
      M.accepts (replacementOutput (pumpOutputDigit digit L q i)
        L q (i + 1) period copies) := by
  have h := actual_replacement_semantics L q ha i period digit copies
    hperiod hbound hfirst hstock hstate
  have hm := replacementInput_accepted M digit L q (i + 1) period copies
    hbound hstock hrepeat haccept
  have hout := ready_step_accepted M hc h.1 hm
  rw [h.2] at hout
  exact ⟨h.1, hm, h.2, hout⟩

/-- Exact stock accounting, including the zero-copy deletion boundary. -/
theorem replacement_pair_count (digit L : Nat) (q : Nat → Nat)
    (cut period copies : Nat) (hbound : cut + period ≤ L / 2) :
    (replacementInput digit L q cut period copies).pairs.length + period =
      L / 2 + copies * period := by
  simp only [replacementInput, blockWord, inputWindow, List.length_append,
    List.length_ofFn, List.length_replicate]
  omega

theorem deletion_strictly_shorter (digit L : Nat) (q : Nat → Nat)
    (cut period : Nat) (hbound : cut + period ≤ L / 2)
    (hperiod : 0 < period) :
    (replacementInput digit L q cut period 0).pairs.length < L / 2 := by
  have h := replacement_pair_count digit L q cut period 0 hbound
  simp only [Nat.zero_mul, Nat.add_zero] at h
  omega

/-- Literal deletion endpoint, with the true original center and final state. -/
theorem actual_deletion_closed {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q))
    (i period digit : Nat) (hperiod : 0 < period)
    (hbound : i + 1 + period ≤ L / 2) (hfirst : q i = digit)
    (hstock : ∀ j : Nat, j < period → q (i + 1 + j) = digit)
    (hstate : actualState L q (i + 1 + period) =
      actualState L q (i + 1))
    (hrepeat : M.run M.start (inputWindow q 0 (i + 1 + period)) =
      M.run M.start (inputWindow q 0 (i + 1))) :
    let w : Agent107.FoldedTransducer.Word :=
      ⟨inputWindow q 0 (i + 1) ++
        inputWindow q (i + 1 + period) (L / 2 - (i + 1 + period)),
        inputCenter L q⟩;
    let v : Agent107.FoldedTransducer.Word :=
      ⟨outputWindow L q 0 (i + 1) ++
        (outputWindow L q (i + 1 + period) (L / 2 - (i + 1 + period)) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList),
        terminalCenter (actualState L q (L / 2)) (inputCenter L q)⟩;
    Ready w ∧ M.accepts w ∧ stepWord w = v ∧ M.accepts v := by
  dsimp only
  simpa only [replacementInput_zero, replacementOutput_zero] using
    actual_replacement_closed M hc L q ha haccept i period digit 0
      hperiod hbound hfirst hstock hstate hrepeat


/-- Every actual nine edge after the retained anchor preserves the full
normalized cut state, including both carries and the original delay. -/
theorem actual_nine_interval_state (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i period : Nat)
    (hbound : i + 1 + period ≤ L / 2) (hfirst : q i = 9)
    (hstock : ∀ j : Nat, j < period → q (i + 1 + j) = 9) :
    actualState L q (i + 1 + period) = actualState L q (i + 1) := by
  have hs := actual_nine_state L q ha i (by omega) hfirst
  have hall : ∀ j : Nat, j ≤ period →
      actualState L q (i + 1 + j) =
        nineState (carry q L) (actualState L q i).low
          (actualState L q i).high := by
    intro j
    induction j with
    | zero =>
        intro _
        simpa only [Nat.add_zero] using hs
    | succ j ih =>
        intro hj
        have hjp : j < period := by omega
        have he := actual_transition L q ha (i + 1 + j) (by omega)
        rw [hstock j hjp] at he
        have hl : (actualState L q (i + 1 + j)).low ≤ 1 :=
          carry_bounded q L ha.2.2.1 (i + 1 + j) (by omega)
        have hn := nine_edge_state hl he
        rw [ih (by omega)] at hn
        simpa only [nineState, Nat.add_assoc] using hn
  exact (hall period (Nat.le_refl period)).trans hs.symm

/-- The actual anchor on each side of an interior interval fixes the full
scalar/eighteen state. Nines instead retain the original two carry bits. -/
theorem actual_constant_interval_state (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i period digit : Nat)
    (hbound : i + 1 + period < L / 2)
    (hstock : ∀ j : Nat, j < period + 2 → q (i + j) = digit) :
    actualState L q (i + 1 + period) = actualState L q (i + 1) := by
  have hfirst : q i = digit := by
    simpa only [Nat.add_zero] using hstock 0 (by omega)
  have hsecond : q (i + 1) = digit := hstock 1 (by omega)
  have hlast : q (i + period) = digit := hstock period (by omega)
  have hafter : q (i + period + 1) = digit := by
    simpa only [Nat.add_assoc] using hstock (period + 1) (by omega)
  have hd : digit ≤ 18 := by
    rw [← hfirst]
    exact ha.2.2.1 i (by omega)
  have hindex : i + period + 1 = i + 1 + period := by omega
  by_cases h9 : digit = 9
  · rcases h9 with rfl
    apply actual_nine_interval_state L q ha i period (by omega) hfirst
    intro j hj
    simpa only [Nat.add_assoc] using hstock (1 + j) (by omega)
  · by_cases h18 : digit = 18
    · rcases h18 with rfl
      have hl := actual_two_eighteen L q ha i (by omega) hfirst hsecond
      have hr := actual_two_eighteen L q ha (i + period) (by omega) hlast hafter
      rw [hindex] at hr
      exact hr.trans hl.symm
    · have hscalar : ScalarLabel digit := by
        unfold ScalarLabel
        omega
      have hl := actual_two_scalar L q ha digit hscalar i
        (by omega) hfirst hsecond
      have hr := actual_two_scalar L q ha digit hscalar (i + period)
        (by omega) hlast hafter
      rw [hindex] at hr
      exact hr.trans hl.symm


/-- The original N+2 reserve is sufficient: the existing DFA collision is
internal, and both selected actual cut states coincide. The same selected
positive interval can be replaced by every number of copies, including zero. -/
theorem actual_constant_replacement {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a digit : Nat)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = digit) :
    ∃ i period : Nat,
      a ≤ i ∧ i < a + N ∧ 0 < period ∧ period ≤ N ∧
      i + 1 + period < L / 2 ∧
      actualState L q (i + 1 + period) = actualState L q (i + 1) ∧
      M.run M.start (inputWindow q 0 (i + 1 + period)) =
        M.run M.start (inputWindow q 0 (i + 1)) ∧
      replacementInput digit L q (i + 1) period 1 = foldPrefix L q ∧
      ∀ copies : Nat,
        Ready (replacementInput digit L q (i + 1) period copies) ∧
        M.accepts (replacementInput digit L q (i + 1) period copies) ∧
        stepWord (replacementInput digit L q (i + 1) period copies) =
          replacementOutput (pumpOutputDigit digit L q i)
            L q (i + 1) period copies ∧
        M.accepts (replacementOutput (pumpOutputDigit digit L q i)
          L q (i + 1) period copies) := by
  obtain ⟨b, period, hb, hp, hbp, hloops⟩ :=
    P196.OriginalArithmeticGuard.ActualStockPump.actual_constant_cut_period
      M digit L q a hstock
  have hlocal : ∀ j : Nat, j < period + 2 → q (a + b + j) = digit := by
    intro j hj
    simpa only [Nat.add_assoc] using hstock (b + j) (by omega)
  have hfirst : q (a + b) = digit := by
    simpa only [Nat.add_zero] using hlocal 0 (by omega)
  have hsegment : ∀ j : Nat, j < period → q (a + b + 1 + j) = digit := by
    intro j hj
    simpa only [Nat.add_assoc] using hlocal (1 + j) (by omega)
  have hend : a + b + 1 + period < L / 2 := by omega
  have hstate := actual_constant_interval_state L q ha (a + b) period digit
    hend hlocal
  have hloop : CutLoop M digit L q (a + b + 1) period := by
    simpa only [Nat.one_mul] using hloops 1
  have hrepeat : M.run M.start (inputWindow q 0 (a + b + 1 + period)) =
      M.run M.start (inputWindow q 0 (a + b + 1)) := by
    rw [inputWindow_split q 0 (a + b + 1) period]
    simp only [Nat.zero_add]
    rw [inputWindow_constant q (a + b + 1) period digit hsegment,
      M.run_append]
    exact hloop
  refine ⟨a + b, period, by omega, by omega, hp, by omega, hend,
    hstate, hrepeat, ?_, ?_⟩
  · exact replacementInput_one digit L q (a + b + 1) period
      (by omega) hsegment
  · intro copies
    exact actual_replacement_closed M hc L q ha haccept
      (a + b) period digit copies hp (by omega) hfirst hsegment hstate hrepeat

/-- A sufficiently long SAME actual homogeneous run therefore yields a
strictly shorter accepted Ready word and its exact accepted original step.
The edited word is not asserted to occur on the actual trajectory. -/
theorem actual_constant_deletion {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a digit : Nat)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = digit) :
    ∃ i period : Nat,
      a ≤ i ∧ i < a + N ∧ 0 < period ∧ period ≤ N ∧
      (replacementInput digit L q (i + 1) period 0).pairs.length < L / 2 ∧
      Ready (replacementInput digit L q (i + 1) period 0) ∧
      M.accepts (replacementInput digit L q (i + 1) period 0) ∧
      stepWord (replacementInput digit L q (i + 1) period 0) =
        replacementOutput (pumpOutputDigit digit L q i)
          L q (i + 1) period 0 ∧
      M.accepts (replacementOutput (pumpOutputDigit digit L q i)
        L q (i + 1) period 0) := by
  obtain ⟨i, period, hi, hiN, hp, hpN, hend, hstate, hrepeat, hone, hall⟩ :=
    actual_constant_replacement M hc L q ha haccept a digit hreserve hstock
  have hzero := hall 0
  exact ⟨i, period, hi, hiN, hp, hpN,
    deletion_strictly_shorter digit L q (i + 1) period (by omega) hp,
    hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2⟩

#print axioms replacementInput_zero
#print axioms replacementOutput_zero
#print axioms replacementInput_one
#print axioms replacementInput_accepted
#print axioms actual_replacement_semantics
#print axioms actual_replacement_closed
#print axioms replacement_pair_count
#print axioms deletion_strictly_shorter
#print axioms actual_deletion_closed

#print axioms actual_nine_interval_state
#print axioms actual_constant_interval_state

#print axioms actual_constant_replacement
#print axioms actual_constant_deletion

end P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement
