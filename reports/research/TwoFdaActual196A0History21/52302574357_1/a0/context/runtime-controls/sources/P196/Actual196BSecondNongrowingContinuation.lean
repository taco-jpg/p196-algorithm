import P196.Actual196BSecondNongrowingHistory
import P196.Actual196BSecondNongrowingContinuationFinite

/-! The same canonical oldest row is retained from the existing thirteen-row history.
The accepted width estimate supplies the column13 bound. The next palindrome
supplies binary output coefficients on the same final row. All new conclusions
remain pending independent source review and strict compilation. -/
namespace Actual196BSecondNongrowingContinuation
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196BSecondNongrowingHistoryFinite Actual196BSecondNongrowingHistory
open Actual196BSecondNongrowingContinuationFinite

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

def ContinuedHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ W Y b c : Nat, ∃ e f g h j k r s u v w z y : Nat → Nat,
    ThirteenRows t L W Y b c d e f g h j k r s u v w z y ∧
    wordPrefix (columnSum y Y) 9∈survivors b c ∧
    wordPrefix (columnSum y Y) 9∈continuedWords

/-- The supplied oldest witness is unchanged while its nine-word set shrinks. -/
theorem supplied_history_restricted_fourteen
    (t L W Y b c : Nat) (d e f g h j k r s u v w z y : Nat → Nat)
    (ht : 108≤t)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (R : ThirteenRows t L W Y b c d e f g h j k r s u v w z y)
    (hmem : wordPrefix (columnSum y Y) 9∈survivors b c)
    (hbinary : ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) :
    wordPrefix (columnSum y Y) 9∈continuedWords := by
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
  have hy0 : columnSum y Y 0=10 := by
    have h := ZeroGapBWhole.prefix_value (columnSum y Y) 3 _ R.y_prefix 0 (by decide)
    change columnSum y Y 0=10 at h
    exact h
  have hy1 : columnSum y Y 1=b := by
    have h := ZeroGapBWhole.prefix_value (columnSum y Y) 3 _ R.y_prefix 1 (by decide)
    change columnSum y Y 1=b at h
    exact h
  have hy2 : columnSum y Y 2=c := by
    have h := ZeroGapBWhole.prefix_value (columnSum y Y) 3 _ R.y_prefix 2 (by decide)
    change columnSum y Y 2=c at h
    exact h
  have hinput :
      [10,b,c] ++ suffixWord (columnSum y Y) 6=wordPrefix (columnSum y Y) 9 := by
    rw [wordPrefix_eq_range_map]
    change
      [10,b,c,columnSum y Y 3,columnSum y Y 4,columnSum y Y 5,
        columnSum y Y 6,columnSum y Y 7,columnSum y Y 8]=
      [columnSum y Y 0,columnSum y Y 1,columnSum y Y 2,
        columnSum y Y 3,columnSum y Y 4,columnSum y Y 5,
        columnSum y Y 6,columnSum y Y 7,columnSum y Y 8]
    rw [hy0,hy1,hy2]
  have hmem' : [10,b,c] ++ suffixWord (columnSum y Y) 6∈survivors b c := by
    rw [hinput]
    exact hmem
  have hrestricted := same_oldest_word_restricted b c R.second R.third
    (fun i => physicalCells (specs b c) qs i)
    (columnSum y Y) (columnSum d L) hpair hmem'
    (fun i hi9 hi13 => hbound i (by omega) hi13)
    (fun i _hi9 hi13 => hbinary i (by omega))
    (fun i hi9 hi13 => hsteps i (by omega) hi13)
  rw [hinput] at hrestricted
  exact hrestricted

/-- The original parent selector is called once, with the full same-row tuple retained. -/
theorem actual_B11_gap_four_continued_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hd : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (step (orbit 196 t)))
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    ContinuedHistory t L d := by
  have hwide : 16≤L := by
    obtain ⟨a,K,ha,hlo,_hhi⟩ := numeric196_width_bounds t
    have hKL : K=L := (SevenColumnKernel.PalindromeBridge.canonical_unique ha hd).1
    omega
  have hpvalue : Palindrome (step (value d L)) := by
    rw [hd.2.2.2]
    exact hpal
  obtain ⟨_hhead,hbinary⟩ :=
    (step_palindrome_iff_overflow d L hd.1 hd.2.1 hd.2.2.1 hc).mp hpvalue
  obtain ⟨W,Y,b,c,e,f,g,h,j,k,r,s,u,v,w,z,y,R,hmem⟩ :=
    actual_B11_gap_four_nongrowing_survivor_history_binary
      t L d ht hwide hd hp (hbinary 8 (by omega))
  exact ⟨W,Y,b,c,e,f,g,h,j,k,r,s,u,v,w,z,y,R,hmem,
    supplied_history_restricted_fourteen t L W Y b c
      d e f g h j k r s u v w z y ht hp R hmem hbinary⟩

/-- Fourteen explicit oldest words, with no additional width hypothesis. -/
theorem actual_B11_gap_four_oldest_in_fourteen
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hd : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (step (orbit 196 t)))
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    ∃ y Y, Canonical (orbit 196 (t-13)) y Y ∧ Y+4=L ∧
      wordPrefix (columnSum y Y) 9∈continuedWords := by
  obtain ⟨W,Y,b,c,e,f,g,h,j,k,r,s,u,v,w,z,y,R,_hmem,hfourteen⟩ :=
    actual_B11_gap_four_continued_history t L d ht hd hc hpal hp
  have hW := R.history.width
  have hY := R.width
  exact ⟨y,Y,R.y_can,by omega,hfourteen⟩

#print axioms supplied_history_restricted_fourteen
#print axioms actual_B11_gap_four_continued_history
#print axioms actual_B11_gap_four_oldest_in_fourteen

end Actual196BSecondNongrowingContinuation
