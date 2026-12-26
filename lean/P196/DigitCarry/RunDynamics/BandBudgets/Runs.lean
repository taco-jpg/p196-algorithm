import P196.DigitCarry.Centres.CompanionRuns.Local
import P196.Periodic.Bulk.BulkArithmetic.Local
import P196.DigitCarry.RunDynamics.RunRewrite.Local

/-! REPORT220 Theorems1--2, expressed at literal positions of an actual
finite decimal word. Intervals use the half-open convention `[a,b)`.
The two entering carries below are computed by the original normalizer. -/

namespace PaperBandBudgets

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns

abbrev Band := PaperBulkArithmetic.ConstantRun

def kappa (s x : Nat) : Nat := (s+x)/10
def runDigit (s x : Nat) : Nat := s-9*kappa s x
def runDefect (s x : Nat) : Int := (x:Int)-(kappa s x:Int)

theorem run_arithmetic (s x : Nat) (hs : s≤18) (hx : x≤1) :
    kappa s x≤1 ∧ (s+kappa s x)/10=kappa s x ∧
      (s+kappa s x)%10=runDigit s x ∧
      (((s+x)%10:Nat):Int)=(runDigit s x:Int)+runDefect s x := by
  simp only [runDigit,runDefect,kappa]
  omega

theorem kappa_regular (s x : Nat) (hs : s≤18) (hn : s≠9) (hx : x≤1) :
    kappa s x=kap s := reset_arithmetic s x hs hn hx

theorem runDigit_regular (s x : Nat) (hs : s≤18) (hn : s≠9) (hx : x≤1) :
    runDigit s x=base s := by
  rw [runDigit,kappa_regular s x hs hn hx]
  rfl

theorem run_nine_arithmetic (x : Nat) (hx : x≤1) :
    kappa 9 x=x ∧ runDigit 9 x=9*(1-x) ∧ runDefect 9 x=0 := by
  simp only [runDigit,runDefect,kappa]
  omega

theorem band_mirror (q : Nat → Nat) (L a b s : Nat) (ha : Admissible L q)
    (hb : b≤L) (hr : Band q a b s) : Band q (L-b) (L-a) s := by
  intro i hi hj
  rw [ha.2.2.2.1 i (by omega)]
  exact hr _ (by omega) (by omega)

/-- A positive run has its first-column outgoing carry at every later cut,
including its final cut. Neutral runs keep the actual incoming carry. -/
theorem band_carry (q : Nat → Nat) (L a b s : Nat) (ha : Admissible L q)
    (hab : a<b) (hb : b≤L) (hr : Band q a b s) (i : Nat)
    (hi : a<i) (hj : i≤b) : carry q i=kappa s (carry q a) := by
  have hs : s≤18 := by simpa only [hr a (by omega) hab] using ha.2.2.1 a (by omega)
  have hx := carry_bounded q L ha.2.2.1 a (by omega)
  have hfix := (run_arithmetic s (carry q a) hs hx).2.1
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [carry_pred q i (by omega),hr (i-1) (by omega) (by omega)]
    by_cases he : i-1=a
    · rw [he]
      rfl
    · rw [ih (i-1) (by omega) (by omega) (by omega)]
      exact hfix

/-- Exact first-digit defect, with no omission of singleton runs. -/
theorem band_output (q : Nat → Nat) (L a b s : Nat) (ha : Admissible L q)
    (hab : a<b) (hb : b≤L) (hr : Band q a b s) (i : Nat)
    (hi : a≤i) (hj : i<b) :
    (output q i:Int)=(runDigit s (carry q a):Int)+
      if i=a then runDefect s (carry q a) else 0 := by
  have hs : s≤18 := by simpa only [hr a (by omega) hab] using ha.2.2.1 a (by omega)
  have hx := carry_bounded q L ha.2.2.1 a (by omega)
  by_cases he : i=a
  · subst i
    simp only [output,hr a (by omega) hab,if_true]
    exact (run_arithmetic s (carry q a) hs hx).2.2.2
  · rw [if_neg he,Int.add_zero,output,hr i hi hj,
      band_carry q L a b s ha hab hb hr i (by omega) (by omega),
      (run_arithmetic s (carry q a) hs hx).2.2.1]

theorem band_output_interior (q : Nat → Nat) (L a b s : Nat) (ha : Admissible L q)
    (hab : a<b) (hb : b≤L) (hr : Band q a b s) (i : Nat)
    (hi : a<i) (hj : i<b) : output q i=runDigit s (carry q a) := by
  have h := band_output q L a b s ha hab hb hr i (by omega) hj
  simp only [if_neg (by omega : i≠a),Int.add_zero,Int.ofNat_inj] at h
  exact h

/-- Both transient corrections occur at the same position when `b=a+1`. -/
theorem reflected_run_no_overflow (q : Nat → Nat) (L a b s : Nat)
    (ha : Admissible L q) (hab : a<b) (hb : b≤L) (hr : Band q a b s)
    (hg : carry q L=0) (i : Nat) (hi : a≤i) (hj : i<b) :
    (nextColumns q L i:Int)=
      (runDigit s (carry q a):Int)+(runDigit s (carry q (L-b)):Int)+
      (if i=a then runDefect s (carry q a) else 0)+
      (if i+1=b then runDefect s (carry q (L-b)) else 0) := by
  have hm := band_mirror q L a b s ha hb hr
  have h0 := band_output q L a b s ha hab hb hr i hi hj
  have h1 := band_output q L (L-b) (L-a) s ha (by omega) (by omega) hm
    (L-1-i) (by omega) (by omega)
  have he : L-1-i=L-b ↔ i+1=b := by omega
  simp only [nextColumns,hg,if_true,columnSum,reflected,Int.natCast_add]
  rw [h0,h1]
  simp only [he]
  omega

/-- Overflow keeps the whole half-open interval `[a+1,b)`. The omitted
positions really do touch a neighboring run or the appended carry. -/
theorem reflected_run_overflow (q : Nat → Nat) (L a b s : Nat)
    (ha : Admissible L q) (hab : a<b) (hb : b≤L) (hr : Band q a b s)
    (hg : carry q L=1) (i : Nat) (hi : a<i) (hj : i<b) :
    nextColumns q L i=runDigit s (carry q a)+runDigit s (carry q (L-b)) := by
  have hm := band_mirror q L a b s ha hb hr
  have h0 := band_output_interior q L a b s ha hab hb hr i hi hj
  have h1 := band_output_interior q L (L-b) (L-a) s ha (by omega) (by omega) hm
    (L-i) (by omega) (by omega)
  simp only [nextColumns,hg,Nat.one_ne_zero,if_false,columnSum,reflected,
    Nat.add_sub_cancel,extended,show i<L by omega,show L-i<L by omega,if_true,h0,h1]

/-- The exceptional band law uses both actual entering carries. -/
theorem nine_run_no_overflow (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hab : a<b) (hb : b≤L) (hr : Band q a b 9)
    (hg : carry q L=0) :
    Band (nextColumns q L) a b (9*(2-carry q a-carry q (L-b))) := by
  have hx := carry_bounded q L ha.2.2.1 a (by omega)
  have hy := carry_bounded q L ha.2.2.1 (L-b) (by omega)
  have h0 := run_nine_arithmetic (carry q a) hx
  have h1 := run_nine_arithmetic (carry q (L-b)) hy
  intro i hi hj
  have hh := reflected_run_no_overflow q L a b 9 ha hab hb hr hg i hi hj
  rw [h0.2.1,h1.2.1,h0.2.2,h1.2.2] at hh
  simp only [ite_self,Int.add_zero] at hh
  omega

theorem nine_run_overflow (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hab : a<b) (hb : b≤L) (hr : Band q a b 9)
    (hg : carry q L=1) :
    Band (nextColumns q L) (a+1) b (9*(2-carry q a-carry q (L-b))) := by
  have hx := carry_bounded q L ha.2.2.1 a (by omega)
  have hy := carry_bounded q L ha.2.2.1 (L-b) (by omega)
  have h0 := run_nine_arithmetic (carry q a) hx
  have h1 := run_nine_arithmetic (carry q (L-b)) hy
  intro i hi hj
  rw [reflected_run_overflow q L a b 9 ha hab hb hr hg i (by omega) hj,h0.2.1,h1.2.1]
  omega

#print axioms PaperBandBudgets.band_carry
#print axioms PaperBandBudgets.band_output
#print axioms PaperBandBudgets.reflected_run_no_overflow
#print axioms PaperBandBudgets.reflected_run_overflow
#print axioms PaperBandBudgets.nine_run_no_overflow
#print axioms PaperBandBudgets.nine_run_overflow

end PaperBandBudgets
