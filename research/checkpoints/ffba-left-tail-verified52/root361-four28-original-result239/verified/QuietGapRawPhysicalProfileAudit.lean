import P196.OriginalCountObserver.QuietGapRawPhysicalProfile

namespace P196.OriginalCountObserver.QuietGapRawPhysicalProfileAudit

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalCountObserver.QuietGapCompleteCaps
open P196.OriginalCountObserver.QuietGapRawPhysicalProfile

set_option autoImplicit false
set_option Elab.async false

theorem family_path_endpoints (b k : Nat) (hb : b ≤ 1)
    (xs : List Nat) (t : State)
    (hp : PairPath (initial b) xs
      (outputCap ++ List.replicate k 0) t) :
    t = zeroState ∨ t = overflowState ∨ t = shadowState ∨ t = nineState :=
  P196.OriginalCountObserver.QuietGapRawPhysicalProfile.family_path_endpoints b k hb xs t hp

theorem family_live_path_exact (k b : Nat) (hb : b ≤ 1)
    (xs : List Nat) (t : State) :
    PairPath (initial b) xs
      (outputCap ++ List.replicate (k+1) 0) t ↔
    (b = 0 ∧ ∃ front ∈ zeroCaps,
      xs = front ++ List.replicate (k+1) 0 ∧ t = zeroState) ∨
    (b = 1 ∧ ∃ front ∈ overflowZeroCaps,
      xs = front ++ List.replicate (k+1) 0 ∧
        (t = overflowState ∨ t = shadowState)) ∨
    (b = 1 ∧ ∃ front ∈ overflowNineCaps,
      xs = front ++ List.replicate (k+1) 9 ∧ t = nineState) :=
  P196.OriginalCountObserver.QuietGapRawPhysicalProfile.family_live_path_exact k b hb xs t

theorem family_overflow_path_exact (k b : Nat) (hb : b ≤ 1)
    (xs : List Nat) :
    PairPath (initial b) xs
      (outputCap ++ List.replicate k 0) overflowState ↔
      b = 1 ∧ ∃ front ∈ overflowZeroCaps,
        xs = front ++ List.replicate k 0 :=
  P196.OriginalCountObserver.QuietGapRawPhysicalProfile.family_overflow_path_exact k b hb xs

theorem family_terminal_extra_exact (k b : Nat) (hb : b ≤ 1)
    (xs : List Nat) (t : State) (c : Option Nat) :
    (PairPath (initial b) xs (outputCap ++ List.replicate k 0) t ∧
      Terminal t c ∧ terminalExtra t c = some 0) ↔
    (b = 1 ∧ ∃ front ∈ overflowZeroCaps,
      xs = front ++ List.replicate k 0 ∧
      t = overflowState ∧ c = some 0) :=
  P196.OriginalCountObserver.QuietGapRawPhysicalProfile.family_terminal_extra_exact k b hb xs t c

theorem family_shadow_same_input (k : Nat) (front : List Nat)
    (hm : front ∈ overflowZeroCaps) :
    PairPath (initial 1) (front ++ List.replicate (k+1) 0)
      (outputCap ++ List.replicate (k+1) 0) overflowState ∧
    PairPath (initial 1) (front ++ List.replicate (k+1) 0)
      (outputCap ++ List.replicate (k+1) 0) shadowState :=
  P196.OriginalCountObserver.QuietGapRawPhysicalProfile.family_shadow_same_input k front hm

#print axioms P196.OriginalCountObserver.QuietGapRawPhysicalProfileAudit.family_path_endpoints
#print axioms P196.OriginalCountObserver.QuietGapRawPhysicalProfileAudit.family_live_path_exact
#print axioms P196.OriginalCountObserver.QuietGapRawPhysicalProfileAudit.family_overflow_path_exact
#print axioms P196.OriginalCountObserver.QuietGapRawPhysicalProfileAudit.family_terminal_extra_exact
#print axioms P196.OriginalCountObserver.QuietGapRawPhysicalProfileAudit.family_shadow_same_input

end P196.OriginalCountObserver.QuietGapRawPhysicalProfileAudit
