import P196.Actual196BSecondNongrowingContinuation
import P196.Actual196BSecondNongrowingElevenPrefixFinite

/-! Eleven-column restriction on the same actual oldest row.
The early-output helper and physical setup are exact attributed copies from
source002de39fd6d9431dce609831d68c647a1b3c026f. No actual witness changes. -/
namespace Actual196BSecondNongrowingElevenPrefix
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196BSecondNongrowingHistoryFinite Actual196BSecondNongrowingHistory
open Actual196BSecondNongrowingContinuationFinite
open Actual196BSecondNongrowingContinuation
open Actual196BSecondNongrowingElevenPrefixFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem early_output (q : Nat → Nat)
    (hp : wordPrefix q 8=ZeroGapB.target 4 11)
    (h8 : q 8=0 ∨ q 8=11) (i : Nat) (hi1 : 1≤i) (hi8 : i≤8) :
    OutputAllowed i (q i) := by
  have h1 : q 1=11 := by
    have h := ZeroGapBWhole.prefix_value q 8 _ hp 1 (by decide)
    change q 1=11 at h
    exact h
  have h2 : q 2=0 := by
    have h := ZeroGapBWhole.prefix_value q 8 _ hp 2 (by decide)
    change q 2=0 at h
    exact h
  have h3 : q 3=0 := by
    have h := ZeroGapBWhole.prefix_value q 8 _ hp 3 (by decide)
    change q 3=0 at h
    exact h
  have h4 : q 4=0 := by
    have h := ZeroGapBWhole.prefix_value q 8 _ hp 4 (by decide)
    change q 4=0 at h
    exact h
  have h5 : q 5=0 := by
    have h := ZeroGapBWhole.prefix_value q 8 _ hp 5 (by decide)
    change q 5=0 at h
    exact h
  have h6 : q 6=11 := by
    have h := ZeroGapBWhole.prefix_value q 8 _ hp 6 (by decide)
    change q 6=11 at h
    exact h
  have h7 : q 7=11 := by
    have h := ZeroGapBWhole.prefix_value q 8 _ hp 7 (by decide)
    change q 7=11 at h
    exact h
  have hi : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

/-- Two coefficients of the SAME supplied actual oldest canonical row. -/
theorem supplied_history_nine_ten
    (t L W Y b c : Nat) (d e f g h j k r s u v w z y : Nat → Nat)
    (ht : 108≤t)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (R : ThirteenRows t L W Y b c d e f g h j k r s u v w z y)
    (hbinary : ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) :
    columnSum y Y 9=7 ∧ columnSum y Y 10=9 := by
  have hY : 27≤Y :=
    Actual196BSecondNongrowingDeeperInverse.oldest_width_lower t Y y ht R.y_can
  have hYW := R.width
  have hWL := R.history.width
  have hL : 31≤L := by omega
  let qs : List Row := historyRows L W Y e f g h j k r s u v w z y
  obtain ⟨hchain,hinit,hwidth⟩ :=
    supplied_history_physical t L W Y b c d e f g h j k r s u v w z y hp R
  have hbound (i : Nat) (_hi1 : 1≤i) (hi13 : i≤13) :
      columnSum y Y i≤18 :=
    (canonical_admissible _ _ _ R.y_can).2.2.1 i (by omega)
  have hsteps (i : Nat) (hi1 : 1≤i) (hi13 : i≤13) :
      (columnSum d L i,physicalCells (specs b c) qs (i+1))∈
        follow (specs b c) (physicalCells (specs b c) qs i) i
          (columnSum y Y i) := by
    exact physical_follow (specs b c) qs (columnSum d L) i hchain
      (by omega) (hwidth i (by omega))
  have hout8 (i : Nat) (hi1 : 1≤i) (hi8 : i≤8) :
      OutputAllowed i (columnSum d L i) :=
    early_output (columnSum d L) hp (hbinary 8 (by omega)) i hi1 hi8
  have hpair := oldest_pair_restricted b c R.second R.third
    (fun i => physicalCells (specs b c) qs i)
    (columnSum y Y) (columnSum d L) hinit
    (fun i hi1 hi8 => hbound i hi1 (by omega)) hout8
    (fun i hi1 hi8 => hsteps i hi1 (by omega))
  exact same_oldest_inputs_forced b c
    (fun i => physicalCells (specs b c) qs i)
    (columnSum y Y) (columnSum d L) hpair
    (fun i hi9 hi13 => hbound i (by omega) hi13)
    (fun i _hi9 hi13 => hbinary i (by omega))
    (fun i hi9 hi13 => hsteps i (by omega) hi13)

private theorem prefix_eleven_split (q : Nat → Nat) :
    wordPrefix q 11=wordPrefix q 9 ++ [q 9,q 10] := by
  rw [wordPrefix_eq_range_map,wordPrefix_eq_range_map]
  rfl

/-- The old nine-word membership and new coefficients use identical y,Y. -/
theorem supplied_history_eleven_columns
    (t L W Y b c : Nat) (d e f g h j k r s u v w z y : Nat → Nat)
    (ht : 108≤t)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (R : ThirteenRows t L W Y b c d e f g h j k r s u v w z y)
    (hfourteen : wordPrefix (columnSum y Y) 9∈continuedWords)
    (hbinary : ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) :
    wordPrefix (columnSum y Y) 11∈extendedWords := by
  obtain ⟨h9,h10⟩ :=
    supplied_history_nine_ten t L W Y b c d e f g h j k r s u v w z y
      ht hp R hbinary
  rw [prefix_eleven_split,h9,h10]
  unfold extendedWords
  exact List.mem_map.mpr ⟨wordPrefix (columnSum y Y) 9,hfourteen,rfl⟩

/-- Fourteen explicit eleven-column words at the original actual time bound. -/
theorem actual_B11_gap_four_oldest_eleven_columns
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hd : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (step (orbit 196 t)))
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    ∃ y Y, Canonical (orbit 196 (t-13)) y Y ∧ Y+4=L ∧
      wordPrefix (columnSum y Y) 11∈extendedWords := by
  have hpvalue : Palindrome (step (value d L)) := by
    rw [hd.2.2.2]
    exact hpal
  obtain ⟨_hhead,hbinary⟩ :=
    (step_palindrome_iff_overflow d L hd.1 hd.2.1 hd.2.2.1 hc).mp hpvalue
  obtain ⟨W,Y,b,c,e,f,g,h,j,k,r,s,u,v,w,z,y,R,_hmem,hfourteen⟩ :=
    actual_B11_gap_four_continued_history t L d ht hd hc hpal hp
  have hW := R.history.width
  have hY := R.width
  exact ⟨y,Y,R.y_can,by omega,
    supplied_history_eleven_columns t L W Y b c
      d e f g h j k r s u v w z y ht hp R hfourteen hbinary⟩

#print axioms supplied_history_nine_ten
#print axioms supplied_history_eleven_columns
#print axioms actual_B11_gap_four_oldest_eleven_columns

end Actual196BSecondNongrowingElevenPrefix
