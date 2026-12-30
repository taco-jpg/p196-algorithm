import P196.Foundations.LychrelDigitSums

/-!
A complete-word obstruction for a genuine growing step with source lower
carry zero and both reverse carries one. The SAME source and target words,
their widths, their full column map, and both reverse states are retained.
The propagation pattern is the dual of the accepted zero-reverse-nine
argument in source dce02027a445817e91bc087177f171814d442081, with a different
lower state and a source initial-carry contradiction.
No actual196 entrance or LowGrowthWord premise is assumed here.
-/
namespace GrowingOneReverseNineTail

open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

private theorem step
    (p q : Nat → Nat) (K L i : Nat)
    (hp : Admissible K p) (hq : Admissible L q)
    (hwidth : K+1 = L)
    (hcolumns : ∀ a, a < L → nextColumns p K a = q a)
    (hmode : DecimalDigits.carry p K = 1)
    (hi0 : 0 < i) (hi : i < K)
    (hprevious : p (i-1) = 9)
    (hlower : DecimalDigits.carry p i = 0)
    (hpreverse : DecimalDigits.carry p (K-i) = 1)
    (hqreverse : DecimalDigits.carry q (L-i) = 1) :
    p i = 9 ∧
      DecimalDigits.carry p (i+1) = 0 ∧
      DecimalDigits.carry p (K-(i+1)) = 1 ∧
      DecimalDigits.carry q (L-(i+1)) = 1 := by
  have hiL : i < L := by omega
  have hpbound := hp.2.2.1 i hi
  have hpbit := DecimalDigits.carry_bounded p K hp.2.2.1
    (K-1-i) (by omega)
  have hqbit := DecimalDigits.carry_bounded q L hq.2.2.1
    (L-1-i) (by omega)
  have hptransition := folded_carry_transition p K i hi hp.2.2.2.1
  have hqtransition := folded_carry_transition q L i hiL hq.2.2.2.1
  have hqback := hqtransition.2
  rw [hqreverse] at hqback
  have hqlarge : 9 ≤ q i := by omega
  have hdelay := folded_delay_update p K (i-1) (by omega) hp.2.2.2.1
  have hsuccessor : i-1+1 = i := by omega
  have hmirror : K-1-(i-1) = K-i := by omega
  rw [hsuccessor,hmirror,hprevious,hpreverse] at hdelay
  have hdelayzero : extended p K (K-i) = 0 := hdelay
  have hemission := folded_emission_overflow p K i hi hmode
  rw [hcolumns i hiL,hlower,hdelayzero] at hemission
  have hpvalue : p i = 9 := by omega
  have hqvalue : q i = 9 := by omega
  have hnextlower : DecimalDigits.carry p (i+1) = 0 := by
    rw [hptransition.1,hpvalue,hlower]
  have hpback := hptransition.2
  rw [hpreverse,hpvalue] at hpback
  have hpnext : DecimalDigits.carry p (K-1-i) = 1 := by omega
  rw [hqvalue] at hqback
  have hqnext : DecimalDigits.carry q (L-1-i) = 1 := by omega
  have hpindex : K-(i+1) = K-1-i := by omega
  have hqindex : L-(i+1) = L-1-i := by omega
  exact ⟨hpvalue,hnextlower,by rw [hpindex]; exact hpnext,
    by rw [hqindex]; exact hqnext⟩

theorem growing_one_reverse_nine_tail_impossible
    (p q : Nat → Nat) (K L j : Nat)
    (hp : Admissible K p) (hq : Admissible L q)
    (hwidth : K+1 = L)
    (hcolumns : ∀ a, a < L → nextColumns p K a = q a)
    (hmode : DecimalDigits.carry p K = 1)
    (hj0 : 0 < j) (hj : j < K)
    (hprevious : p (j-1) = 9)
    (hlower : DecimalDigits.carry p j = 0)
    (hpreverse : DecimalDigits.carry p (K-j) = 1)
    (hqreverse : DecimalDigits.carry q (L-j) = 1) :
    False := by
  have hprop : ∀ n, j+n < K →
      p (j+n-1) = 9 ∧
      DecimalDigits.carry p (j+n) = 0 ∧
      DecimalDigits.carry p (K-(j+n)) = 1 ∧
      DecimalDigits.carry q (L-(j+n)) = 1 := by
    intro n
    induction n with
    | zero =>
        intro _hbound
        exact ⟨hprevious,hlower,hpreverse,hqreverse⟩
    | succ n ih =>
        intro hbound
        obtain ⟨hprev,hlow,hpr,hqr⟩ := ih (by omega)
        have hstep := step p q K L (j+n) hp hq hwidth hcolumns hmode
          (by omega) (by omega) hprev hlow hpr hqr
        have hindex : j+Nat.succ n = j+n+1 := by omega
        have hpreviousindex : j+Nat.succ n-1 = j+n := by omega
        exact ⟨by rw [hpreviousindex]; exact hstep.1,
          by rw [hindex]; exact hstep.2.1,
          by rw [hindex]; exact hstep.2.2.1,
          by rw [hindex]; exact hstep.2.2.2⟩
  have hlastindex : j+(K-1-j) = K-1 := by omega
  have hlast := hprop (K-1-j) (by omega)
  rw [hlastindex] at hlast
  have hfinal := step p q K L (K-1) hp hq hwidth hcolumns hmode
    (by omega) (by omega) hlast.1 hlast.2.1 hlast.2.2.1 hlast.2.2.2
  have hpindex : K-(K-1+1) = 0 := by omega
  have hpzeroone : DecimalDigits.carry p 0 = 1 := by
    simpa only [hpindex] using hfinal.2.2.1
  exact Nat.zero_ne_one hpzeroone

#print axioms growing_one_reverse_nine_tail_impossible

end GrowingOneReverseNineTail
