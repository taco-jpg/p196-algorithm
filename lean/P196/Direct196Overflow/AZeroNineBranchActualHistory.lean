import P196.Direct196Overflow.AZeroNineBranchTrace
import P196.Direct196Overflow.FirstHitEarlierHistory

/-!
Canonical supply for the nine-column branch theorem. The selected earlier
rows are the original orbit rows, with their original complete maps.
Overflowing palindromicity supplies the entire binary D row. Entry and the
three G9 choices remain explicit; no local control is asserted reachable.
-/
namespace Direct196Overflow.AZeroNineBranchActualHistory
open Lychrel196 DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroDelayFourteen
open Direct196Overflow.AZeroNineBranchTrace
set_option autoImplicit false
set_option Elab.async false

def historyWidth (L : Nat) : Nat → Nat
  | 0 => L-4
  | 1 => L-3
  | 2 => L-2
  | 3 => L-2
  | 4 => L-2
  | 5 => L-2
  | 6 => L-2
  | 7 => L-1
  | 8 => L-1
  | _ => L

def historyDigits (r p l k j i h g f e d : Nat → Nat) : Nat → Nat → Nat
  | 0 => r
  | 1 => p
  | 2 => l
  | 3 => k
  | 4 => j
  | 5 => i
  | 6 => h
  | 7 => g
  | 8 => f
  | 9 => e
  | _ => d

def historyColumns (L : Nat) (rows : Nat → Nat → Nat) (r : Nat) : Nat → Nat :=
  columnSum (rows r) (historyWidth L r)

def HistoryCanonical (t L : Nat) (rows : Nat → Nat → Nat) : Prop :=
  ∀ r, r < 11 →
    Canonical (orbit 196 (t-(10-r))) (rows r) (historyWidth L r)

def HistoryMaps (L : Nat) (rows : Nat → Nat → Nat) : Prop :=
  ∀ r, r < 10 → ∀ i, i < historyWidth L (r+1) →
    historyColumns L rows (r+1) i =
      nextColumns (historyColumns L rows r) (historyWidth L r) i

def HistoryNineTrace (L : Nat) (rows : Nat → Nat → Nat) : Prop :=
  ∀ j, j+11 < L →
    FourteenSurvivor
      (fun r => actualState (historyWidth L r) (historyColumns L rows r) j) →
    historyColumns L rows 7 j = 9 →
    historyColumns L rows 7 (j+2) = 9 →
    historyColumns L rows 7 (j+6) = 9 →
    NineBranchTrace
      (fun c r => actualState (historyWidth L r)
        (historyColumns L rows r) (j+c))
      (fun c r => historyColumns L rows r (j+c))

theorem selected_history_nine_branch_trace :
    ∀ (t L : Nat) (rows : Nat → Nat → Nat)
    (_hcan : HistoryCanonical t L rows)
    (_hcols : HistoryMaps L rows)
    (_hc : DecimalDigits.carry (columnSum (rows 10) L) L = 1)
    (_hpal : Palindrome (orbit 196 (t+1))),
    HistoryNineTrace L rows := by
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
  have hfit : ∀ r, 1 ≤ r → r < 11 → j+8 < historyWidth L r := by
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
  have hb : ∀ c, c < 9 →
      historyColumns L rows 10 (j+c) = 0 ∨
      historyColumns L rows 10 (j+c) = 11 := by
    intro c hc'
    exact hbinary (j+c) (by omega)
  exact physical_fourteen_nine_branch_nine_columns
    (historyWidth L) (historyColumns L rows) j
    ha hcols hfit hw hs hb hg0 hg2 hg6

def HistoryInitialPrefixes (L m : Nat) (rows : Nat → Nat → Nat) : Prop :=
  SevenColumnProjection.wordPrefix (historyColumns L rows 7) (m+3) =
    [7,7] ++ List.replicate (m+1) 0 ∧
  SevenColumnProjection.wordPrefix (historyColumns L rows 6) (m+3) =
    [16] ++ List.replicate (m+2) 9

theorem earlier_history_supplies_nine_trace_and_prefixes :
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
      HistoryMaps L rows ∧ HistoryNineTrace L rows ∧ HistoryInitialPrefixes L m rows := by
  intro t L m d e f hd he hf hc hpal hed hfe hhistory
  obtain ⟨g,h,i,j,k,l,p,r,hcan,_hcarry,hprefix,_hroute,_hports,hmaps⟩ :=
    hhistory
  obtain ⟨hg,hh,hi,hj,hk,hl,hp,hr⟩ := hcan
  obtain ⟨hgf,hhg,hih,hji,hkj,hlk,hplmap,hrp⟩ := hmaps
  let rows := historyDigits r p l k j i h g f e d
  have hcans : HistoryCanonical t L rows := by
    intro a ha
    have hcases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨
        a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using hr
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using hp
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using hl
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using hk
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using hj
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using hi
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using hh
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using hg
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using hf
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using he
    · subst a
      simpa only [rows,historyDigits,historyWidth,Nat.reduceSub] using hd
  have hcols : HistoryMaps L rows := by
    intro a ha z hz
    have hcases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨
        a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h
    · subst a
      exact (hrp z hz).symm
    · subst a
      exact (hplmap z hz).symm
    · subst a
      exact (hlk z hz).symm
    · subst a
      exact (hkj z hz).symm
    · subst a
      exact (hji z hz).symm
    · subst a
      exact (hih z hz).symm
    · subst a
      exact (hhg z hz).symm
    · subst a
      exact (hgf z hz).symm
    · subst a
      exact (hfe z hz).symm
    · subst a
      exact (hed z hz).symm
  refine ⟨rows,hcans,rfl,rfl,rfl,hcols,?_,?_⟩
  · exact selected_history_nine_branch_trace t L rows hcans hcols hc hpal
  · exact ⟨by simpa only [rows,historyDigits,historyColumns,historyWidth]
                using hprefix.1,
      by simpa only [rows,historyDigits,historyColumns,historyWidth]
                using hprefix.2.1⟩

theorem earlier_history_supplies_nine_branch_trace :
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
      HistoryMaps L rows ∧ HistoryNineTrace L rows := by
  intro t L m d e f hd he hf hc hpal hed hfe hhistory
  obtain ⟨rows,hcan,hf',he',hd',hcols,htrace,_hprefix⟩ :=
    earlier_history_supplies_nine_trace_and_prefixes t L m d e f
      hd he hf hc hpal hed hfe hhistory
  exact ⟨rows,hcan,hf',he',hd',hcols,htrace⟩

#print axioms selected_history_nine_branch_trace
#print axioms earlier_history_supplies_nine_branch_trace

#print axioms earlier_history_supplies_nine_trace_and_prefixes

end Direct196Overflow.AZeroNineBranchActualHistory
