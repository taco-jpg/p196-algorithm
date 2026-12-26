import P196.Direct196Overflow.AZeroNineBranchActualHistory
import P196.Direct196Overflow.AZeroForkBareHighCover

/-!
The original nine-column trace, extended along its eta-zero branch.
Every state and input is taken from the same eleven complete rows.
The eta-one alternative, the three G9 choices, entry and room remain explicit.
-/
namespace Direct196Overflow.AZeroNineBranchExtendedTrace
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroDelayFourteen
open Direct196Overflow.AZeroNineBranchTrace
open Direct196Overflow.AZeroNineBranchActualHistory
open Direct196Overflow.AZeroForkOneHighINext
open Direct196Overflow.AZeroForkHighIZeroNext
open Direct196Overflow.AZeroForkBareNext
open Direct196Overflow.AZeroForkBareHighCover
set_option autoImplicit false
set_option Elab.async false

def ExtendedNineTrace (s : Nat → Nat → State) (a : Nat → Nat → Nat) : Prop :=
  NineBranchTrace s a ∧
  ((s 7 6).high = 1 ∨
    ((s 7 6).high = 0 ∧
      (s 8 6).high = 0 ∧ ForkHighIZeroColumn (a 8) ∧
      ForkHighIZeroFollower (s 9) ∧
      (s 9 6).high = 1 ∧ ForkBareColumn (a 9) ∧
      ForkBareHighFollower (s 10) ∧
      ForkBareHighContinuation (s 10) (s 11) (a 10)))

def HistoryExtendedNineTrace (L : Nat) (rows : Nat → Nat → Nat) : Prop :=
  ∀ j, j+14 < L →
    FourteenSurvivor
      (fun r => actualState (historyWidth L r) (historyColumns L rows r) j) →
    historyColumns L rows 7 j = 9 →
    historyColumns L rows 7 (j+2) = 9 →
    historyColumns L rows 7 (j+6) = 9 →
    ExtendedNineTrace
      (fun c r => actualState (historyWidth L r)
        (historyColumns L rows r) (j+c))
      (fun c r => historyColumns L rows r (j+c))

theorem physical_fourteen_nine_branch_twelve_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+11 < W r)
    (_hwidthHG : W 6 ≤ W 7)
    (_hs : FourteenSurvivor (fun r => actualState (W r) (q r) j))
    (_hb : ∀ c, c < 12 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hg0 : q 7 j = 9) (_hg2 : q 7 (j+2) = 9) (_hg6 : q 7 (j+6) = 9),
    ExtendedNineTrace
      (fun c r => actualState (W r) (q r) (j+c))
      (fun c r => q r (j+c)) := by
  intro W q j ha hcols hfit hwidthHG hs hb hg0 hg2 hg6
  let s : Nat → Nat → State := fun c r => actualState (W r) (q r) (j+c)
  let a : Nat → Nat → Nat := fun c r => q r (j+c)
  change ExtendedNineTrace s a
  have trace : NineBranchTrace s a := by
    apply physical_fourteen_nine_branch_nine_columns W q j ha hcols
      (by
        intro r hr hr11
        have hh := hfit r hr hr11
        omega)
      hwidthHG hs
      (by intro c hc; exact hb c (by omega)) hg0 hg2 hg6
  refine ⟨trace,?_⟩
  obtain ⟨_c0,_c1,_c2,_c3,_c4,_c5,_c6,_c7,hfollow,hzero,_plow,_hprefix⟩ :=
    trace
  have hbit : (s 7 6).high ≤ 1 := hfollow.1
  by_cases heta : (s 7 6).high = 0
  · right
    refine ⟨heta,?_⟩
    have fit : ∀ c, c < 11 → ∀ r, 1 ≤ r → r < 11 → (j+c)+1 < W r := by
      intro c hc r hr hr11
      have hh := hfit r hr hr11
      omega
    have follower0 : ForkOneHighIFollower (s 8) 0 := by
      simpa only [heta] using hfollow
    have hp : (s 8 1).low = 0 ∧ (s 8 1).high = 1 ∧
        (s 8 1).delay.toNat = 8 := (hzero heta).2
    have ninth : (s 8 6).high = 0 ∧ ForkHighIZeroColumn (a 8) ∧
        ForkHighIZeroFollower (s 9) := by
      simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
        physical_fork_high_i_zero_two_columns W q (j+8) ha hcols
          (fit 8 (by decide)) hwidthHG follower0 hp (hb 8 (by decide))
          (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hb 9 (by decide))
    have tenth : (s 9 6).high = 1 ∧ ForkBareColumn (a 9) ∧
        ForkBareHighFollower (s 10) := by
      simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
        physical_fork_bare_two_columns W q (j+9) ha hcols
          (fit 9 (by decide)) ninth.2.2 (hb 9 (by decide))
          (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hb 10 (by decide))
    have eleventh : ForkBareHighContinuation (s 10) (s 11) (a 10) := by
      simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
        physical_fork_bare_high_two_columns_cover W q (j+10) ha hcols
          (fit 10 (by decide)) hwidthHG tenth.2.2 (hb 10 (by decide))
          (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hb 11 (by decide))
    exact ⟨ninth.1,ninth.2.1,ninth.2.2,tenth.1,tenth.2.1,tenth.2.2,eleventh⟩
  · left
    omega

theorem selected_history_extended_nine_trace :
    ∀ (t L : Nat) (rows : Nat → Nat → Nat)
    (_hcan : HistoryCanonical t L rows)
    (_hcols : HistoryMaps L rows)
    (_hc : DecimalDigits.carry (columnSum (rows 10) L) L = 1)
    (_hpal : Palindrome (orbit 196 (t+1))),
    HistoryExtendedNineTrace L rows := by
  intro t L rows hcan hcols hc hpal
  have hd : Canonical (orbit 196 t) (rows 10) L := by
    simpa [historyWidth] using hcan 10 (by decide)
  have hpalStep : Palindrome (step (value (rows 10) L)) := by
    rw [hd.2.2.2]
    exact hpal
  have hbinary : ∀ a, a < L →
      columnSum (rows 10) L a = 0 ∨ columnSum (rows 10) L a = 11 :=
    ((DecimalDigits.step_palindrome_iff_overflow (rows 10) L hd.1
      hd.2.1 hd.2.2.1 hc).mp hpalStep).2
  intro j hj hs hg0 hg2 hg6
  have ha : ∀ r, r < 11 →
      Admissible (historyWidth L r) (historyColumns L rows r) := by
    intro r hr
    exact NormalizationBridge.canonical_admissible _ _ _ (hcan r hr)
  have hfit : ∀ r, 1 ≤ r → r < 11 → j+11 < historyWidth L r := by
    intro r hr0 hr1
    have hcases : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨
        r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h
    all_goals subst r
    all_goals simp only [historyWidth]
    all_goals omega
  have hw : historyWidth L 6 ≤ historyWidth L 7 := by
    simp only [historyWidth]
    omega
  have hb : ∀ c, c < 12 →
      historyColumns L rows 10 (j+c) = 0 ∨
      historyColumns L rows 10 (j+c) = 11 := by
    intro c hc'
    exact hbinary (j+c) (by omega)
  exact physical_fourteen_nine_branch_twelve_columns
    (historyWidth L) (historyColumns L rows) j
    ha hcols hfit hw hs hb hg0 hg2 hg6

theorem earlier_history_supplies_extended_nine_trace :
    ∀ (t L m : Nat) (d e f : Nat → Nat)
    (_hd : Canonical (orbit 196 t) d L)
    (_he : Canonical (orbit 196 (t-1)) e L)
    (_hf : Canonical (orbit 196 (t-2)) f (L-1))
    (_hc : DecimalDigits.carry (columnSum d L) L = 1)
    (_hpal : Palindrome (orbit 196 (t+1)))
    (_hed : ∀ a, a < L →
      nextColumns (columnSum e L) L a = columnSum d L a)
    (_hfe : ∀ a, a < L →
      nextColumns (columnSum f (L-1)) (L-1) a = columnSum e L a)
    (_hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f),
    ∃ rows : Nat → Nat → Nat,
      HistoryCanonical t L rows ∧
      rows 8 = f ∧ rows 9 = e ∧ rows 10 = d ∧
      HistoryMaps L rows ∧ HistoryNineTrace L rows ∧
      HistoryExtendedNineTrace L rows := by
  intro t L m d e f hd he hf hc hpal hed hfe hhistory
  obtain ⟨rows,hcan,hrowf,hrowe,hrowd,hmaps,htrace⟩ :=
    earlier_history_supplies_nine_branch_trace
      t L m d e f hd he hf hc hpal hed hfe hhistory
  have hcarry : DecimalDigits.carry (columnSum (rows 10) L) L = 1 := by
    simpa only [hrowd] using hc
  exact ⟨rows,hcan,hrowf,hrowe,hrowd,hmaps,htrace,
    selected_history_extended_nine_trace t L rows hcan hmaps hcarry hpal⟩

#print axioms Direct196Overflow.AZeroNineBranchExtendedTrace.physical_fourteen_nine_branch_twelve_columns
#print axioms Direct196Overflow.AZeroNineBranchExtendedTrace.selected_history_extended_nine_trace
#print axioms Direct196Overflow.AZeroNineBranchExtendedTrace.earlier_history_supplies_extended_nine_trace

end Direct196Overflow.AZeroNineBranchExtendedTrace
