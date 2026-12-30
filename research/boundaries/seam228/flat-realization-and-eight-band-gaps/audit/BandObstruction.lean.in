import P196.N76LiteralBridge.BandObstruction

namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example (Q : Nat → List Nat) (h : First228 Q) (s B W k : Nat)
    (band : EightBand (row Q s) s B W (cropCount s+k)) (n i : Nat)
    (hl : B + cropCount s + n + marginL (s+n) (i+(cropCount (s+n)+k)) ≤ i + cropCount (s+n))
    (hr : 7*(i+cropCount (s+n)) + 4*n + marginR (s+n) (i+(cropCount (s+n)+k)) <
      7*(B+cropCount s+W)) :
    i < (row Q (s+n)).length ∧
      (row Q (s+n)).getD i 0 = cell8 (s+n) (i+(cropCount (s+n)+k)) := band_propagates Q h s B W k band n i hl hr

example (Q : Nat → List Nat) (h : First228 Q) (s B W r : Nat)
    (hw : 361 ≤ W) (band : EightBand (row Q s) s B W r) :
    (row Q (s+228)).getD (B+199) 0 ≠ (row Q s).getD (B+199) 0 := band_conflicting_cell Q h s B W r hw band

example (Q : Nat → List Nat) (h : First228 Q) (s B W r : Nat)
    (hw : 361 ≤ W) :
    ¬ EightBand (row Q s) s B W r := no_long_eight_band Q h s B W r hw

#print axioms band_propagates
#print axioms band_conflicting_cell
#print axioms no_long_eight_band
end N76LiteralBridge.FlatComplete
