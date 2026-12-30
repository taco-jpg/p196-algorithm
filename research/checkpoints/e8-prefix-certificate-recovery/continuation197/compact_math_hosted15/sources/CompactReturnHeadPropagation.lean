import CompactPeriodicHeadFootprint
import Lean.PrivateName

/-! An actual positive return extends the original compatible prefix.
This consumes the same row equality tested by a return selector; it adds
no return requirement at the final sixth lap and changes no checker. -/
namespace Rec0Rotation.CompactReturnHeadPropagation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

macro "returnHeadPeriodicRun" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.periodic_run))

private theorem prefix_flag {u N n : Nat} {C : List Nat}
    (hf : (compactRun u C N).2 = true) (hn : n ≤ N) :
    (compactRun u C n).2 = true := by
  apply (compactRun_snd u C n).mpr
  intro j hj
  exact (compactRun_snd u C N).mp hf j (Nat.lt_of_lt_of_le hj hn)

/-- A compatible prefix containing an actual positive whole-lap return
has one more compatible step. No divisibility of N by the return period
and no coefficient, symmetry or cut-bound premise is required. -/
private theorem compact_return_extends_prefix
    (u : Nat) (C : List Nat) (k N : Nat)
    (hk : 0 < k) (hkn : 80*k ≤ N)
    (hf : (compactRun u C N).2 = true)
    (hr : (compactRun u C (80*k)).1 = C) :
    (compactRun u C (N+1)).2 = true := by
  have hs : 80*k+(N+1-80*k) = N+1 := by omega
  have hn : N+1-80*k ≤ N := by omega
  have hleft := prefix_flag hf hkn
  have hright := prefix_flag hf hn
  have he := congrArg (fun r : List Nat × Bool => r.2)
    (returnHeadPeriodicRun u k (N+1-80*k) C)
  simpa only [hs, hr, hleft, hright, Bool.true_and] using he

/-- A selected positive return among the six original checkpoints
supplies the missing terminal flag. All first480 heads therefore satisfy
the original footprint, including the final block. No final sixth-lap
return, SAT interpretation or concrete witness is assumed. -/
theorem six_return_head_footprint
    (C : List Nat) (hb : Bounded C) (hs : C.reverse = C)
    (hl : 4 ≤ C.length) (k : Nat) (hk : 1 ≤ k) (hk6 : k ≤ 6)
    (hf : (compactRun 0 C 480).2 = true)
    (hr : (compactRun 0 C (80*k)).1 = C) :
    ∀ n : Nat, n < 480 →
      digitAt (compactRun 0 C n).1 0 =
        digitAt (run periodicDonor (n%8)) (place (n/8+1) (n%8)) ∨
      (n%80 = 25 ∧ digitAt (compactRun 0 C n).1 0 = 6) ∨
      (n%80 = 26 ∧ digitAt (compactRun 0 C n).1 0 = 12) ∨
      (n%80 = 27 ∧ digitAt (compactRun 0 C n).1 0 = 9) ∨
      (n%80 = 45 ∧ digitAt (compactRun 0 C n).1 0 = 9) := by
  have h481 := compact_return_extends_prefix 0 C k 480
    (by omega) (by omega) hf hr
  intro n hn
  have hbudget : 80*(n/80)+81 ≤ 481 := by omega
  have h := CompactPeriodicHeadFootprint.compact_zero_block_head_footprint
    C hb hs hl (n/80) (prefix_flag h481 hbudget)
    (n%80) (Nat.mod_lt _ (by omega))
  have he : 80*(n/80)+n%80 = n := by omega
  simpa only [he] using h

#print axioms six_return_head_footprint
end Rec0Rotation.CompactReturnHeadPropagation
