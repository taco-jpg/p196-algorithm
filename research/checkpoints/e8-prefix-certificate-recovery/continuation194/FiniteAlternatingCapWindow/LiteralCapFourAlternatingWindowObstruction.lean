import LiteralNormalizedCycleLedger
import LiteralCofinalSeamRealization
import AlternatingRingObstruction
import LiteralCapFourTightWindow

namespace Fusion196.LiteralCapFourAlternatingWindowObstruction
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Fusion196.PrefixHorizon Fusion196.PhysicalLanguage Fusion196.OrbitCuts
open Fusion196.LiteralDeterministicLimit Fusion196.LiteralStableNormalize
open Fusion196.LiteralNormalizedCycle Fusion196.LiteralNormalizedCycleLedger
open Fusion196.LiteralNormalizedLeft Fusion196.LiteralCapDecoupling
open Fusion196.LiteralLimitLedger Fusion196.LiteralLimitPorts
open Fusion196.LiteralCofinalSeamRealization Fusion196.LiteralActualBandQualification
open Fusion196.LiteralReversalSignature Fusion196.LiteralSixStockTransfer
open Fusion196.LiteralCapFourTightWindow Native610.OppositeVirtual Native610.StableStockResize
set_option autoImplicit false
set_option Elab.async false

/-- One sufficiently large genuine actual entry transfers each of the
q original overflow bits to the SAME normalized left trajectory.
A positive normalized return already has even period by the original
symbol-parity theorem, so the existing alternating-left obstruction
applies without a doubled return, a cofinal entry, or a safety check. -/
theorem actual_entry_alternating_clock_excludes_normalized_return
    (C : LimitCap) (hp : Physical (C.word 1)) (hs : StableSix C)
    (q : Nat) (hq : 0<q) (hret : normAt C q=C)
    (t m r : Nat) (hm : 2*q≤m)
    (hentry : (orbit t).word=C.word m)
    (hclock : ∀ j,j<q →
      carry (columns (orbit (t+j)).word)
        (width (orbit (t+j)).word)=(j+r)%2) :
    False := by
  have heven := normalized_return_period_even C hp hs q hret
  have hperiod : 2*(q/2)=q := by omega
  have hreturn : leftAt (leftState C) (2*(q/2))=leftState C := by
    rw [hperiod,←normAt_left_project C hp hs q,hret]
  have hcondition : Fusion196.OpposedOuterFusion.LeftCondition
      (leftState C) (2*(q/2)) := by
    exact ⟨by omega,empty_right_physical C hp,hs,hreturn⟩
  apply Fusion196.AlternatingRingObstruction.no_left_rotated_alternating
    (leftState C) (q/2) r hcondition
  intro j hj
  have hj' : j<q := by omega
  have hphys := normAt_physical_stable C hp hs j
  have hword : (orbit (t+j)).word=
      (normAt C j).word (m-2*j+gainStock C j) := by
    calc
      (orbit (t+j)).word=wordAt j (orbit t).word := by
        rw [←actual_shift t j]
        exact row_word_orbit (orbit t) j
      _=(normAt C j).word (m-2*j+gainStock C j) := by
        rw [hentry]
        exact normAt_exact_large C hp hs j m (by omega)
  have hpositive : 0<m-2*j+gainStock C j := by omega
  have hc := hclock j hj'
  rw [hword] at hc
  have hsample := sample_overflow_all_positive (normAt C j)
    hphys.1 (m-2*j+gainStock C j) hpositive
  have hleft := sample_overflow_left_clock (normAt C j) hphys.1 hphys.2
  calc
    Fusion196.OpposedOuterFusion.clock (leftAt (leftState C) j)=
        Fusion196.OpposedOuterFusion.clock (leftState (normAt C j)) := by
      rw [normAt_left_project C hp hs j]
    _=sampleOverflow (normAt C j) := hleft.symm
    _=carry (columns ((normAt C j).word (m-2*j+gainStock C j)))
        (width ((normAt C j).word (m-2*j+gainStock C j))) := hsample.symm
    _=(j+r)%2 := hc

/-- The original one-window cap-four/stock supplier produces an exact
normalized return INSIDE this same actual finite window. Consequently
its actual overflow cannot strictly alternate throughout the shorter
prefix d<D+5. No eventual or cofinal hypothesis, qualifying-window
occurrence, finite-prefix safety, or E8 border identification is inferred. -/
theorem one_cap_four_stock_window_excludes_alternating_overflow
    (t U r : Nat)
    (hlarge : tightCapReserve U+2*max 2 U<(orbit t).size/2)
    (hwin : ∀ d≤tightCapD U+11,
      adjacentCount (fullCoefficients (orbit (t+d)).word)≤4 ∧
      sixOutsideCount (fullCoefficients (orbit (t+d)).word)≤2*U)
    (hclock : ∀ d,d<tightCapD U+5 →
      carry (columns (orbit (t+d)).word)
        (width (orbit (t+d)).word)=(d+r)%2) :
    False := by
  obtain ⟨E,q,t',m',hp,hs,_hcanonical,hq,hret,_hgain,hm,he,ht,hend⟩ :=
    tight_one_cap_four_window_cycle_entry t U hlarge hwin
  apply actual_entry_alternating_clock_excludes_normalized_return
    E hp hs q hq hret t' m' (t'-t+r) (by omega) he
  intro j hj
  have h := hclock (t'-t+j) (by omega)
  have htime : t+(t'-t+j)=t'+j := by omega
  rw [htime] at h
  have hphase : t'-t+j+r=j+(t'-t+r) := by omega
  simpa only [hphase] using h

#print axioms actual_entry_alternating_clock_excludes_normalized_return
#print axioms one_cap_four_stock_window_excludes_alternating_overflow
end Fusion196.LiteralCapFourAlternatingWindowObstruction
