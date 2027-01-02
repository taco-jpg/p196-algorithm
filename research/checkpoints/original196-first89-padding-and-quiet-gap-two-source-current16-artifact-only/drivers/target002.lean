import P196.OriginalCountObserver.FirstHit89QuietGapFamily

namespace P196.OriginalCountObserver.FirstHit89QuietGapFamilyAudit

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard
  (V pairMod33 foldedResidue33 value_mod33_equals_foldedResidue33 residue33_iff_dvd11_not_mod3)
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry (SafePredecessors)

open P196.OriginalCountObserver.FirstHit89QuietGapFamily

set_option autoImplicit false
set_option Elab.async false

theorem family_history_ten (k : Nat) : ModElevenHistory 10 (family k) :=
  P196.OriginalCountObserver.FirstHit89QuietGapFamily.family_history_ten k

theorem family_safe_five (k : Nat) : SafePredecessors 5 (family k) :=
  P196.OriginalCountObserver.FirstHit89QuietGapFamily.family_safe_five k

theorem family_bad (k : Nat) :
    BadWord (width (family k)) (columns (family k)) :=
  P196.OriginalCountObserver.FirstHit89QuietGapFamily.family_bad k

theorem family_width (k : Nat) : width (family k) = 27 + 2 * k :=
  P196.OriginalCountObserver.FirstHit89QuietGapFamily.family_width k

theorem arbitrarily_wide_history_safe_bad (B : Nat) :
    ∃ w : Word, B ≤ width w ∧ ModElevenHistory 10 w ∧
      SafePredecessors 5 w ∧ BadWord (width w) (columns w) :=
  P196.OriginalCountObserver.FirstHit89QuietGapFamily.arbitrarily_wide_history_safe_bad B

#print axioms P196.OriginalCountObserver.FirstHit89QuietGapFamilyAudit.family_history_ten
#print axioms P196.OriginalCountObserver.FirstHit89QuietGapFamilyAudit.family_safe_five
#print axioms P196.OriginalCountObserver.FirstHit89QuietGapFamilyAudit.family_bad
#print axioms P196.OriginalCountObserver.FirstHit89QuietGapFamilyAudit.family_width
#print axioms P196.OriginalCountObserver.FirstHit89QuietGapFamilyAudit.arbitrarily_wide_history_safe_bad

end P196.OriginalCountObserver.FirstHit89QuietGapFamilyAudit
