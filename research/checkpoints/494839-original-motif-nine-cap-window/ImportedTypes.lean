import P196.OriginalMotifNineCapWindow

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineCapWindow

set_option autoImplicit false
set_option Elab.async false

example : Frame → Nat := capWidth

example : List Nat → Nat := observedNines

example : List Nat → List Nat := observedCore

example : Nat → List Nat → Int := observedWeight

example {a b : Frame} (e : MotifEdge a b)
    (hMotif : b.motif = [9]) (hBridge : e.bridge = []) :
    capWidth b + 2 * e.rightAdded = capWidth a + e.overflow :=
  edge_right_cap_width e hMotif hBridge

example (Y S R : List Nat) (r : Nat)
    (hStop : ∀ U : List Nat, R ≠ 9 :: U)
    (hWhole : Y ++ S = motifPower [9] r ++ R) :
    observedNines Y ≤ r ∧
      (observedCore Y ≠ [] →
        r = observedNines Y ∧ R = observedCore Y ++ S) ∧
      (observedCore Y = [] →
        Y = motifPower [9] (observedNines Y) ∧
        observedNines Y = Y.length ∧
        S = motifPower [9] (r - observedNines Y) ++ R) :=
  nine_output_prefix_split Y S R r hStop hWhole

example {a b : Frame} (e : MotifEdge a b)
    (hMotif : b.motif = [9]) (hBridge : e.bridge = [])
    (hCore : ∀ R : List Nat, b.right ≠ 9 :: R) (K : Nat) :
    ∃ (u : State) (Y Z : List Nat),
      PairPath e.port (a.right.take K) Y u ∧
      PairPath u (a.right.drop K) Z e.finish ∧
      e.outRight = Y ++ Z ∧
      Y.length = (a.right.take K).length ∧ Y.length ≤ K ∧
      u.overflow = e.overflow ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
      (-1 : Int) ≤ u.delay ∧ u.delay ≤ 9 ∧
      (∀ q ∈ a.right.take K, q ≤ 18) ∧ (∀ q ∈ Y, q ≤ 18) ∧
      Terminal e.finish a.center ∧
      b.center = terminalCenter e.finish a.center ∧
      observedNines Y ≤ e.rightAdded ∧
      (observedCore Y ≠ [] →
        e.rightAdded = observedNines Y ∧
        b.right = observedCore Y ++
          (Z ++ (terminalExtra e.finish a.center).toList) ∧
        (capWidth b : Int) - (capWidth a : Int) =
          observedWeight e.overflow Y) ∧
      (observedCore Y = [] →
        Y = motifPower [9] (observedNines Y) ∧
        observedNines Y = Y.length ∧
        Z ++ (terminalExtra e.finish a.center).toList =
          motifPower [9] (e.rightAdded - observedNines Y) ++ b.right) ∧
      (capWidth b : Int) - (capWidth a : Int) ≤
        observedWeight e.overflow Y ∧
      -(2 * (K : Int)) ≤ observedWeight e.overflow Y ∧
      observedWeight e.overflow Y ≤ 1 :=
  nine_cap_window_sound e hMotif hBridge hCore K

#print axioms P196.OriginalMotifNineCapWindow.capWidth
#print axioms P196.OriginalMotifNineCapWindow.observedNines
#print axioms P196.OriginalMotifNineCapWindow.observedCore
#print axioms P196.OriginalMotifNineCapWindow.observedWeight
#print axioms P196.OriginalMotifNineCapWindow.edge_right_cap_width
#print axioms P196.OriginalMotifNineCapWindow.nine_output_prefix_split
#print axioms P196.OriginalMotifNineCapWindow.nine_cap_window_sound
