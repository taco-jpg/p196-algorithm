import P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion
import P196.Direct196Overflow.AZeroThirteenthIncomingCore

/-!
SOURCE_ONLY_UNCOMPILED.
One genuine predecessor is selected for the SAME retained nongrowing
TwelfthFront. The explicit age guard 107 <= s permits the existing
time-100 invariant at s-7. No age bound is inferred from TwelfthFront.

The three absent keys are reductions in the already accepted fixed tree,
not a new invariant or closure. Present profiles are necessary alternatives;
their presence does not assert actual occurrence. No accepted object is rebuilt.
-/
namespace Direct196Overflow.AZeroThirteenthIncomingActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open SevenColumn.Certificate Agent124.CodeCert Agent124.Forward
open Direct196Nongrowth.KOneEighteenPredecessor
open Direct196Overflow.AZeroTenthLateAncestry
open Direct196Overflow.AZeroTwelfthIncomingActual
open Direct196Overflow.AZeroTwelfthGrowingRayExclusion
open Direct196Overflow.AZeroThirteenthIncomingCore

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_age (s : Nat) (hAge : 107 ≤ s) :
    2 ≤ s - 5 ∧ 100 ≤ s - 7 ∧ 6 ≤ s := by
  omega

private theorem scalar_target_room (W : Nat) (hW : 3 ≤ W) :
    0 < W ∧ 1 < W ∧ 2 < W := by
  omega

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- Three explicit keys of the unchanged 4194-key invariant. -/
theorem thirteenth_excluded_prefixes :
    lookupC Agent124.FwdW3.fset (wordCode [1,3,13]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [11,14,2]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [11,14,11]) = none := by
  constructor
  · decide +kernel
  · constructor <;> decide +kernel

private theorem absent_prefix_contradiction (q : Nat → Nat) (x y z : Nat)
    (hm : Mem Agent124.FwdW3.fset (wordPrefix q 3))
    (h0 : q 0 = x) (h1 : q 1 = y) (h2 : q 2 = z)
    (hAbsent : lookupC Agent124.FwdW3.fset (wordCode [x,y,z]) = none) :
    False := by
  have hp : wordPrefix q 3 = [x,y,z] := by
    simp only [prefix_three,h0,h1,h2]
  unfold Agent124.Forward.Mem at hm
  rw [hp,hAbsent] at hm
  exact Bool.false_ne_true hm

/-- Exact correlation with the SAME eleventh and twelfth witnesses.
The nongrowing arm is [1,2,8]; the growing arm is [11,5,2] or [11,5,11].
The third reflected carry in the growing arm remains unconstrained. -/
def ThirteenthModes (V W K : Nat) (a b c : Nat → Nat) : Prop :=
  (columnSum a V 1 = 9 ∧
    columnSum b W 0 = 2 ∧ columnSum b W 1 = 4 ∧ columnSum b W 2 = 17 ∧
    carry (columnSum c K) K = 0 ∧ K = W ∧
    (∀ i, i < W → output (columnSum c K) i = b i) ∧
    columnSum c K 0 = 1 ∧ columnSum c K 1 = 2 ∧ columnSum c K 2 = 8 ∧
    carry (columnSum c K) 1 = 0 ∧ carry (columnSum c K) 2 = 0 ∧
    carry (columnSum c K) 3 = 0 ∧
    carry (columnSum c K) (K - 1) = 0 ∧
    carry (columnSum c K) (K - 2) = 0 ∧
    carry (columnSum c K) (K - 3) = 1) ∨
  (columnSum a V 1 = 14 ∧
    columnSum b W 0 = 2 ∧ columnSum b W 1 = 7 ∧ columnSum b W 2 = 7 ∧
    carry (columnSum c K) K = 1 ∧ K + 1 = W ∧
    (∀ i, i < W → extended (columnSum c K) K i = b i) ∧
    columnSum c K 0 = 11 ∧ columnSum c K 1 = 5 ∧
    carry (columnSum c K) 1 = 1 ∧ carry (columnSum c K) 2 = 0 ∧
    carry (columnSum c K) (K - 1) = 0 ∧
    ((columnSum c K 2 = 2 ∧ carry (columnSum c K) 3 = 0 ∧
        carry (columnSum c K) (K - 2) = 0) ∨
      (columnSum c K 2 = 11 ∧ carry (columnSum c K) 3 = 1 ∧
        carry (columnSum c K) (K - 2) = 1)))

structure ThirteenthFront (s J : Nat)
    (v p r z u a b c : Nat → Nat) (U V W K : Nat) : Prop where
  twelfth : TwelfthFront s J v p r z u a b U V W
  late_age : 107 ≤ s
  twelfth_nongrowing : carry (columnSum b W) W = 0
  twelfth_same_width : W = V
  thirteenth : Canonical (orbit 196 (s - 7)) c K
  thirteenth_min_width : 3 ≤ K
  thirteenth_width : nextWidth (columnSum c K) K = W
  thirteenth_columns : ∀ i, i < W →
    nextColumns (columnSum c K) K i = columnSum b W i
  thirteenth_prefix_mem :
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum c K) 3)
  thirteenth_modes : ThirteenthModes V W K a b c
  unique_thirteenth : ∀ (d : Nat → Nat) (L : Nat),
    Canonical (orbit 196 (s - 7)) d L → L = K ∧ ∀ i, i < L → d i = c i

/-- The age guard is explicit. Every old witness is retained, and the
single selected predecessor supplies all width, digit, column and carry joins. -/
theorem late_actual_thirteenth_from_twelfth
    (s J : Nat) (v p r z u a b : Nat → Nat) (U V W : Nat)
    (hAge : 107 ≤ s) (hT : TwelfthFront s J v p r z u a b U V W) :
    ∃ (c : Nat → Nat) (K : Nat),
      ThirteenthFront s J v p r z u a b c U V W K := by
  have hN := twelfth_front_nongrowing s J v p r z u a b U V W hT
  obtain ⟨hSelect,hLate,_hSix⟩ := scalar_age s hAge
  obtain ⟨hw0,hw1,hw2⟩ := scalar_target_room W hT.twelfth_min_width
  have hTarget : Canonical (orbit 196 ((s - 5) - 1)) b W := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hT.twelfth
  obtain ⟨c,K,_,hc,hCW,hCC,hCM⟩ :=
    actual_previous_rows (s - 5) W b hSelect hTarget
  have hCanonical : Canonical (orbit 196 (s - 7)) c K := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hc
  obtain ⟨hK,hMem⟩ :=
    Direct196Overflow.ForwardPrefix.late_prefix_mem
      (s - 7) K c hCanonical hLate
  have hNoJoin (hZero : carry (columnSum c K) K = 0) :
      K = W ∧ ∀ i, i < W → output (columnSum c K) i = b i := by
    rcases hCM with hNo | hYes
    · exact hNo.2
    · exact False.elim (Nat.zero_ne_one (hZero.symm.trans hYes.1))
  have hYesJoin (hOne : carry (columnSum c K) K = 1) :
      K + 1 = W ∧ ∀ i, i < W → extended (columnSum c K) K i = b i := by
    rcases hCM with hNo | hYes
    · exact False.elim (Nat.zero_ne_one (hNo.1.symm.trans hOne))
    · exact hYes.2
  have hModes : ThirteenthModes V W K a b c := by
    rcases hT.twelfth_modes with hNo | hGrow | hOther
    · obtain ⟨ha1,_hbNG,_hSame,_hDigits,hb0,hb1,hb2,_hPorts⟩ := hNo
      obtain ⟨hEnd,h0,h1,h2,hLow1,hLow2,hLow3,hBack1,hBack2,hBack3⟩ :=
        incoming_two_four_seventeen (columnSum c K) K
          (columnSum_bounded c K hCanonical.2.1) (columnSum_symmetric c K) hK
          ((hCC 0 hw0).trans hb0) ((hCC 1 hw1).trans hb1)
          ((hCC 2 hw2).trans hb2)
      exact Or.inl
        ⟨ha1,hb0,hb1,hb2,hEnd,(hNoJoin hEnd).1,(hNoJoin hEnd).2,
          h0,h1,h2,hLow1,hLow2,hLow3,hBack1,hBack2,hBack3⟩
    · exact False.elim (Nat.zero_ne_one (hN.2.1.symm.trans hGrow.2.1))
    · obtain ⟨ha1,_hbNG,_hSame,_hDigits,hb0,hb1,hb2,_hPorts⟩ := hOther
      have hRaw :=
        incoming_two_seven_seven (columnSum c K) K
          (columnSum_bounded c K hCanonical.2.1) (columnSum_symmetric c K) hK
          ((hCC 0 hw0).trans hb0) ((hCC 1 hw1).trans hb1)
          ((hCC 2 hw2).trans hb2)
      rcases hRaw with hNo | hYes
      · obtain ⟨_hEnd,h0,h1,h2,_hPorts⟩ := hNo
        exact False.elim
          (absent_prefix_contradiction (columnSum c K) 1 3 13 hMem h0 h1 h2
            thirteenth_excluded_prefixes.1)
      · obtain ⟨hEnd,h0,hLow1,hSecond,hThird⟩ := hYes
        rcases hSecond with hFive | hFourteen
        · exact Or.inr
            ⟨ha1,hb0,hb1,hb2,hEnd,(hYesJoin hEnd).1,(hYesJoin hEnd).2,
              h0,hFive.1,hLow1,hFive.2.1,hFive.2.2,hThird⟩
        · rcases hThird with hTwo | hEleven
          · exact False.elim
              (absent_prefix_contradiction (columnSum c K) 11 14 2
                hMem h0 hFourteen.1 hTwo.1 thirteenth_excluded_prefixes.2.1)
          · exact False.elim
              (absent_prefix_contradiction (columnSum c K) 11 14 11
                hMem h0 hFourteen.1 hEleven.1 thirteenth_excluded_prefixes.2.2)
  refine ⟨c,K,hT,hAge,hN.2.1,hN.2.2,hCanonical,hK,hCW,hCC,hMem,hModes,?_⟩
  intro d L hd
  exact SevenColumnKernel.PalindromeBridge.canonical_unique hd hCanonical

/-- The accepted SAME-eleventh producer is used once; the new actual
thirteenth reduction preserves its selected b and W without reselection. -/
theorem late_actual_thirteenth_from_eleventh
    (s J : Nat) (v p r z u a : Nat → Nat) (U V : Nat)
    (hAge : 107 ≤ s) (hE : EleventhFront s J v p r z u a U V) :
    ∃ (b : Nat → Nat) (W : Nat) (c : Nat → Nat) (K : Nat),
      ThirteenthFront s J v p r z u a b c U V W K := by
  have hSix : 6 ≤ s := (scalar_age s hAge).2.2
  obtain ⟨b,W,hT,_hNG,_hSame⟩ :=
    actual_nongrowing_twelfth_from_eleventh s J v p r z u a U V hSix hE
  obtain ⟨c,K,hF⟩ :=
    late_actual_thirteenth_from_twelfth s J v p r z u a b U V W hAge hT
  exact ⟨b,W,c,K,hF⟩

#print axioms thirteenth_excluded_prefixes
#print axioms late_actual_thirteenth_from_twelfth
#print axioms late_actual_thirteenth_from_eleventh

end Direct196Overflow.AZeroThirteenthIncomingActual
