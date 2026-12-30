import P196.DigitCarry.RunDynamics.BandBudgets.Budget
import P196.DigitCarry.RunDynamics.BandBudgets.Neutral
import P196.DigitCarry.Centres.EvenProfiles.Main

/-! Exact short controls from REPORT220. Every row operation below is the
original finite decimal operation, and each displayed seed has an actual
canonical digit realization. The 1000-step diagnostic repetitions are not
part of these proof claims. -/

namespace PaperBandBudgets

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns
open OverflowCarryNormalization CarryHistory

def rowOf (w : List Nat) (i : Nat) : Nat := w[i]?.getD 0

def WordValid (w : List Nat) : Prop :=
  0<w.length ∧ 0<rowOf w 0 ∧
    ∀ i : Fin w.length, rowOf w i≤18 ∧
      rowOf w i=rowOf w (w.length-1-i) ∧
      (i.val=w.length-1-i.val → rowOf w i%2=0)

theorem wordValid_admissible (w : List Nat) (h : WordValid w) : Admissible w.length (rowOf w) := by
  refine ⟨h.1,h.2.1,?_,?_,?_⟩
  · exact fun i hi => (h.2.2 ⟨i,hi⟩).1
  · exact fun i hi => (h.2.2 ⟨i,hi⟩).2.1
  · exact fun i hi => (h.2.2 ⟨i,hi⟩).2.2

def wordSeed (w : List Nat) : Nat := value (realizingDigit (rowOf w) w.length) w.length

/-- The source's explicit realization, reusing the full established
canonical digit theorem rather than assuming a numerical predecessor. -/
theorem wordSeed_realization (w : List Nat) (h : WordValid w) :
    0<wordSeed w ∧ Canonical (wordSeed w) (realizingDigit (rowOf w) w.length) w.length ∧
      ∀ i, i<w.length → columnSum (realizingDigit (rowOf w) w.length) w.length i=rowOf w i := by
  have ha := wordValid_admissible w h
  have hl := realizingDigit_leading_positive (rowOf w) w.length ha.1 ha.2.1 ha.2.2.2.1 ha.2.2.2.2
  exact ⟨value_positive _ _ ha.1 hl,
    ⟨ha.1,realizingDigit_bounded _ _ ha.2.2.1,hl,rfl⟩,
    realizingDigit_columns _ _ ha.2.2.2.1 ha.2.2.2.2⟩

def rowTrace (w : List Nat) (t : Nat) : List Nat :=
  (List.range (iterPairs (rowOf w) w.length t).1).map (iterPairs (rowOf w) w.length t).2

def carryTrace (w : List Nat) (t : Nat) : List Nat :=
  (List.range ((iterPairs (rowOf w) w.length t).1+1)).map (carry (iterPairs (rowOf w) w.length t).2)

def digitTrace (w : List Nat) (t : Nat) : List Nat :=
  let state := iterPairs (rowOf w) w.length t
  (List.range (nextWidth state.2 state.1)).map (extended state.2 state.1)

def singletonControl : List Nat := [2,10,2]
def complementaryLow : List Nat := [4,4,14,14,4,4]
def complementaryHigh : List Nat := [14,14,4,4,14,14]
def sharpZero : List Nat := [1,10,2,2,2,10,1]
def sharpOne : List Nat := [10,2,2,2,10]
def absorptionControl : List Nat := [4,4,9,9,9,14,14,14,9,9,9,4,4]
def guardFailure : List Nat := [1,0,4,9,9,9,14,0,2,0,14,9,9,9,4,0,1]
def guardFirst : List Nat := [2,0,9,9,9,9,8,1,4,1,8,9,9,9,9,0,2]
def guardSecond : List Nat := [4,0,18,18,18,18,16,2,8,2,16,18,18,18,18,0,4]

theorem short_controls_valid :
    WordValid singletonControl ∧ WordValid complementaryLow ∧ WordValid complementaryHigh ∧
      WordValid sharpZero ∧ WordValid sharpOne ∧ WordValid absorptionControl ∧ WordValid guardFailure := by
  unfold WordValid singletonControl complementaryLow complementaryHigh sharpZero sharpOne absorptionControl guardFailure
  decide +kernel

theorem exact_control_seeds :
    wordSeed singletonControl=250 ∧ wordSeed complementaryLow=449500 ∧
      wordSeed complementaryHigh=994055 ∧ wordSeed sharpZero=1921010 ∧
      wordSeed sharpOne=92101 ∧ wordSeed absorptionControl=4499997500000 ∧
      wordSeed guardFailure=10499990105000000 := by decide +kernel

theorem singleton_and_interfaces :
    digitTrace singletonControl 0=[2,0,3] ∧ carry (rowOf singletonControl) 3=0 ∧
      rowTrace singletonControl 1=[5,0,5] ∧
      digitTrace complementaryLow 0=[4,4,4,5,5,4] ∧ carry (rowOf complementaryLow) 6=0 ∧
      rowTrace complementaryLow 1=[8,9,9,9,9,8] ∧
      digitTrace complementaryHigh 0=[4,5,5,4,4,5,1] ∧ carry (rowOf complementaryHigh) 6=1 ∧
      rowTrace complementaryHigh 1=[5,10,9,8,9,10,5] := by decide +kernel

theorem sharp_core_controls :
    carry (rowOf sharpZero) 7=0 ∧ rowTrace sharpZero 1=[3,0,5,4,5,0,3] ∧
      carry (rowOf sharpOne) 5=1 ∧ rowTrace sharpOne 1=[1,3,4,4,3,1] := by decide +kernel

theorem actual_absorption_control :
    carry (rowOf absorptionControl) 13=0 ∧
      rowTrace absorptionControl 1=[8,9,9,9,9,9,10,9,9,9,9,9,8] := by decide +kernel

theorem bad_guard_trace :
    carryTrace guardFailure 0=[0,0,0,0,0,0,0,1,0,0,0,1,1,1,1,0,0,0] ∧
      digitTrace guardFailure 0=[1,0,4,9,9,9,4,1,2,0,4,0,0,0,5,0,1] ∧
      rowTrace guardFailure 1=guardFirst ∧
      carryTrace guardFailure 1=List.replicate 18 0 ∧
      digitTrace guardFailure 1=guardFirst ∧ rowTrace guardFailure 2=guardSecond := by decide +kernel

theorem bad_guard_flanks :
    rowOf guardFailure 2=4 ∧ rowOf guardFailure 6=14 ∧
      rowOf guardFailure 10=14 ∧ rowOf guardFailure 14=4 ∧
      rowOf guardFirst 1=0 ∧ rowOf guardFirst 6=8 ∧
      rowOf guardFirst 10=8 ∧ rowOf guardFirst 15=0 ∧
      kap (rowOf guardFirst 1)+kap (rowOf guardFirst 6)=0 ∧
      kap (rowOf guardFirst 10)+kap (rowOf guardFirst 15)=0 := by decide +kernel

theorem maximalRun_of_finite (q : Nat → Nat) (L s a b : Nat) (hab : a<b) (hb : b≤L)
    (hw : ∀ i : Fin L, a≤i.val → i.val<b → q i=s)
    (hl : a=0 ∨ q (a-1)≠s) (hr : b=L ∨ q b≠s) : MaximalRun q L s a b :=
  ⟨hab,hb,fun i hi hj => hw ⟨i,by omega⟩ hi hj,hl,hr⟩

theorem actual_absorption_maximal :
    MaximalRun (rowOf absorptionControl) 13 9 2 5 ∧
      MaximalRun (rowOf absorptionControl) 13 9 8 11 ∧
      MaximalRun (nextColumns (rowOf absorptionControl) 13) 13 9 1 6 ∧
      MaximalRun (nextColumns (rowOf absorptionControl) 13) 13 9 7 12 ∧
      (5-2:Nat)=3 ∧ (6-1:Nat)=5 ∧ (11-8:Nat)=3 ∧ (12-7:Nat)=5 := by
  refine ⟨?_,?_,?_,?_,by decide,by decide,by decide,by decide⟩
  all_goals
    apply maximalRun_of_finite <;> decide +kernel

theorem bad_guard_maximal_runs :
    MaximalRun (rowOf guardFailure) 17 9 3 6 ∧
      MaximalRun (rowOf guardFailure) 17 9 11 14 ∧
      MaximalRun (rowOf guardFirst) 17 9 2 6 ∧
      MaximalRun (rowOf guardFirst) 17 9 11 15 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply maximalRun_of_finite <;> decide +kernel

/-- The discarded spacer has a concrete ordinary canonical seed and
first reaches a palindrome at exactly the second ordinary addition. -/
theorem bad_guard_integer_counterexample :
    Canonical 10499990105000000 (realizingDigit (rowOf guardFailure) 17) 17 ∧
      (∀ i, i<17 → columnSum (realizingDigit (rowOf guardFailure) 17) 17 i=rowOf guardFailure i) ∧
      Lychrel196.step 10499990105000000=10500040214999401 ∧
      Lychrel196.step 10500040214999401=20999981418999902 ∧
      ¬Lychrel196.Palindrome 10499990105000000 ∧
      ¬Lychrel196.Palindrome 10500040214999401 ∧ Lychrel196.Palindrome 20999981418999902 := by
  have hvalid := short_controls_valid.2.2.2.2.2.2
  have hcan := (wordSeed_realization guardFailure hvalid).2
  rw [exact_control_seeds.2.2.2.2.2.2] at hcan
  exact ⟨hcan.1,hcan.2,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def digits15 : Nat → Nat := rowOf [5,1]

theorem bulk_cycle_palindrome_counterexample :
    Canonical 15 digits15 2 ∧ (List.range 2).map (columnSum digits15 2)=[6,6] ∧
      (List.range 3).map (carry (columnSum digits15 2))=[0,0,0] ∧
      (List.range 2).map (output (columnSum digits15 2))=[6,6] ∧
      F 6=12 ∧ F 12=6 ∧ ¬Lychrel196.Palindrome 15 ∧
      Lychrel196.step 15=66 ∧ Lychrel196.Palindrome 66 := by
  have hc : Canonical 15 digits15 2 := by
    refine ⟨by decide,?_,by decide,by decide⟩
    have h : ∀ i : Fin 2, digits15 i≤9 := by decide
    exact fun i hi => h ⟨i,hi⟩
  exact ⟨hc,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

#print axioms PaperBandBudgets.wordSeed_realization
#print axioms PaperBandBudgets.short_controls_valid
#print axioms PaperBandBudgets.exact_control_seeds
#print axioms PaperBandBudgets.singleton_and_interfaces
#print axioms PaperBandBudgets.sharp_core_controls
#print axioms PaperBandBudgets.actual_absorption_control
#print axioms PaperBandBudgets.actual_absorption_maximal
#print axioms PaperBandBudgets.bad_guard_trace
#print axioms PaperBandBudgets.bad_guard_flanks
#print axioms PaperBandBudgets.bad_guard_maximal_runs
#print axioms PaperBandBudgets.bad_guard_integer_counterexample
#print axioms PaperBandBudgets.bulk_cycle_palindrome_counterexample

end PaperBandBudgets
