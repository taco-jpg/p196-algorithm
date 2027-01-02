import P196.OriginalCountObserver.QuietGapNineCapsHistory

namespace P196.OriginalCountObserver.QuietGapNineCapsHistoryAudit

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.QuietGapCompleteCaps
open P196.OriginalCountObserver.QuietGapNineCapsHistory

set_option autoImplicit false
set_option Elab.async false

def checked_excludedCaps : List (List Nat) :=
  P196.OriginalCountObserver.QuietGapNineCapsHistory.excludedCaps

def checked_remainingCaps : List (List Nat) :=
  P196.OriginalCountObserver.QuietGapNineCapsHistory.remainingCaps

def checked_capWord (cap : List Nat) (k : Nat) : Word :=
  P196.OriginalCountObserver.QuietGapNineCapsHistory.capWord cap k

theorem checked_excluded_no_two_steps
    (cap : List Nat) (k : Nat) (hc : cap ∈ excludedCaps)
    (q p : Word) (hq : Ready q) (hp : Ready p)
    (hqp : stepWord q = p) (hpc : stepWord p = capWord cap k) : False :=
  P196.OriginalCountObserver.QuietGapNineCapsHistory.excluded_no_two_steps cap k hc q p hq hp hqp hpc

theorem checked_excluded_not_history_two
    (cap : List Nat) (k : Nat) (hc : cap ∈ excludedCaps) :
    ¬ ModElevenHistory 2 (capWord cap k) :=
  P196.OriginalCountObserver.QuietGapNineCapsHistory.excluded_not_history_two cap k hc

theorem checked_history_two_requires_remaining
    (cap : List Nat) (k : Nat) (hc : cap ∈ overflowNineCaps)
    (hh : ModElevenHistory 2 (capWord cap k)) : cap ∈ remainingCaps :=
  P196.OriginalCountObserver.QuietGapNineCapsHistory.history_two_requires_remaining cap k hc hh

#print axioms P196.OriginalCountObserver.QuietGapNineCapsHistoryAudit.checked_excluded_no_two_steps
#print axioms P196.OriginalCountObserver.QuietGapNineCapsHistoryAudit.checked_excluded_not_history_two
#print axioms P196.OriginalCountObserver.QuietGapNineCapsHistoryAudit.checked_history_two_requires_remaining

end P196.OriginalCountObserver.QuietGapNineCapsHistoryAudit
