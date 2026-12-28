import P196.Foundations.LychrelDigitSums
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "000 after import"

/- Exact source extraction of existing repository declarations.
   No theorem body is rewritten and no new mathematical result is claimed.
   The selected API requires fresh component admission before use. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

namespace PaperBulkArithmetic

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "001 before PaperBulkArithmetic.ConstantRun"
def ConstantRun (q : Nat → Nat) (lo hi s : Nat) : Prop :=
  ∀ i, lo≤i → i<hi → q i=s
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "002 after PaperBulkArithmetic.ConstantRun"

end PaperBulkArithmetic

namespace RunAncestry
open DecimalDigits FoldedDecimal

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "003 before RunAncestry.carry_pred"
theorem carry_pred (q : Nat → Nat) (i : Nat) (hi : 0 < i) :
    carry q i = (q (i - 1) + carry q (i - 1)) / 10 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rfl
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "004 after RunAncestry.carry_pred"

end RunAncestry

namespace PaperBandBudgets
open DecimalDigits FoldedDecimal RunAncestry

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "005 before PaperBandBudgets.Band"
abbrev Band := PaperBulkArithmetic.ConstantRun
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "006 after PaperBandBudgets.Band"

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "007 before PaperBandBudgets.kappa"
def kappa (s x : Nat) : Nat := (s+x)/10
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "008 after PaperBandBudgets.kappa"

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "009 before PaperBandBudgets.runDigit"
def runDigit (s x : Nat) : Nat := s-9*kappa s x
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "010 after PaperBandBudgets.runDigit"

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "011 before PaperBandBudgets.runDefect"
def runDefect (s x : Nat) : Int := (x:Int)-(kappa s x:Int)
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "012 after PaperBandBudgets.runDefect"

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "013 before PaperBandBudgets.run_arithmetic"
theorem run_arithmetic (s x : Nat) (hs : s≤18) (hx : x≤1) :
    kappa s x≤1 ∧ (s+kappa s x)/10=kappa s x ∧
      (s+kappa s x)%10=runDigit s x ∧
      (((s+x)%10:Nat):Int)=(runDigit s x:Int)+runDefect s x := by
  simp only [runDigit,runDefect,kappa]
  omega
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "014 after PaperBandBudgets.run_arithmetic"

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "015 before PaperBandBudgets.run_nine_arithmetic"
theorem run_nine_arithmetic (x : Nat) (hx : x≤1) :
    kappa 9 x=x ∧ runDigit 9 x=9*(1-x) ∧ runDefect 9 x=0 := by
  simp only [runDigit,runDefect,kappa]
  omega
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "016 after PaperBandBudgets.run_nine_arithmetic"

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "017 before PaperBandBudgets.band_mirror"
theorem band_mirror (q : Nat → Nat) (L a b s : Nat) (ha : Admissible L q)
    (hb : b≤L) (hr : Band q a b s) : Band q (L-b) (L-a) s := by
  intro i hi hj
  rw [ha.2.2.2.1 i (by omega)]
  exact hr _ (by omega) (by omega)
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "018 after PaperBandBudgets.band_mirror"

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "019 before PaperBandBudgets.band_carry"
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
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "020 after PaperBandBudgets.band_carry"

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "021 before PaperBandBudgets.band_output"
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
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "022 after PaperBandBudgets.band_output"

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "023 before PaperBandBudgets.reflected_run_no_overflow"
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
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "024 after PaperBandBudgets.reflected_run_no_overflow"

#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "025 before PaperBandBudgets.nine_run_no_overflow"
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
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "026 after PaperBandBudgets.nine_run_no_overflow"

end PaperBandBudgets

#print axioms PaperBandBudgets.band_mirror
#print axioms PaperBandBudgets.band_carry
#print axioms PaperBandBudgets.nine_run_no_overflow
#eval IO.FS.writeFile "CARRIER_DIAGNOSTIC_PROGRESS_170.txt" "027 after all original queries"
