import P196.N76LiteralBridge.BandMargin
import P196.N76LiteralBridge.EightStep

/-! A single raw band in an actual First228 row, with arbitrary
surroundings and rotation, is incompatible with its own closing edge
once 361 consecutive coefficients have the indicated eight-cell form. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def EightBand (A : List Nat) (s B W r : Nat) : Prop :=
  B + W ≤ A.length ∧ ∀ i, B ≤ i → i < B+W →
    A.getD i 0 = cell8 s (i+r)

theorem band_propagates (Q : Nat → List Nat) (h : First228 Q) (s B W k : Nat)
    (band : EightBand (row Q s) s B W (cropCount s+k)) (n i : Nat)
    (hl : B + cropCount s + n + marginL (s+n) (i+(cropCount (s+n)+k)) ≤ i + cropCount (s+n))
    (hr : 7*(i+cropCount (s+n)) + 4*n + marginR (s+n) (i+(cropCount (s+n)+k)) <
      7*(B+cropCount s+W)) :
    i < (row Q (s+n)).length ∧
      (row Q (s+n)).getD i 0 = cell8 (s+n) (i+(cropCount (s+n)+k)) := by
  induction n generalizing i with
  | zero =>
    have w := band.1
    simp only [Nat.add_zero] at hl hr ⊢
    refine ⟨by omega,band.2 i (by omega) (by omega)⟩
  | succ n ih =>
    let j := i + (literal (s+n)).targetLeft.length
    have hj : j + cropCount (s+n) = i + cropCount (s+n+1) := by
      have a := (literal_motion (s+n)).1
      dsimp [j]
      omega
    have he : i+(cropCount (s+n+1)+k) = j+(cropCount (s+n)+k) := by omega
    rw [show s+n.succ = s+n+1 by omega,he,← hj] at hl hr
    rw [show s+n.succ = s+n+1 by omega,he]
    let r := cropCount (s+n)+k
    have hC : cropCount (s+n) ≤ cropCount s+n := by
      unfold cropCount
      omega
    have hL : reachL (s+n) (j+r) ≤ j := by
      change B+cropCount s+n.succ+marginL (s+n+1) (j+r) ≤ j+cropCount (s+n) at hl
      unfold reachL
      split
      next hu =>
        have a : marginL (s+n+1) (j+r) = 1 := by
          unfold marginL
          omega
        omega
      next => omega
    apply eight_step Q h (s+n) i j r hj hL
    intro p hp1 hp2
    obtain ⟨a,b⟩ := margin_parent (s+n) (j+r) (p+r) j p (by omega) hp1 hp2
    dsimp [r] at a b
    apply ih p <;> omega

theorem band_conflicting_cell (Q : Nat → List Nat) (h : First228 Q) (s B W r : Nat)
    (hw : 361 ≤ W) (band : EightBand (row Q s) s B W r) :
    (row Q (s+228)).getD (B+199) 0 ≠ (row Q s).getD (B+199) 0 := by
  let k := 8-cropCount s%8+r
  have hsame (i : Nat) : cell8 s (i+r) = cell8 s (i+(cropCount s+k)) := by
    exact cell8_congr _ _ _ _ rfl (by dsimp [k]; omega)
  have start : EightBand (row Q s) s B W (cropCount s+k) := by
    exact ⟨band.1,fun i hi hi' => (band.2 i hi hi').trans (hsame i)⟩
  have h30 : cropCount (s+228) = cropCount s+30 := by
    unfold cropCount
    rw [show 10*(s+228)=10*s+76*30 by omega, Nat.add_mul_div_left _ _ (by decide)]
  obtain ⟨l,r'⟩ := margin_bounds (s+228) (B+199+(cropCount (s+228)+k))
  have a := (band_propagates Q h s B W k start 228 (B+199) (by omega) (by omega)).2
  have b := start.2 (B+199) (by omega) (by omega)
  rw [a,b,show B+199+(cropCount (s+228)+k)=B+199+(cropCount s+k)+30 by omega]
  exact cell8_no_six _ _

theorem no_long_eight_band (Q : Nat → List Nat) (h : First228 Q) (s B W r : Nat)
    (hw : 361 ≤ W) :
    ¬ EightBand (row Q s) s B W r := by
  intro band
  apply band_conflicting_cell Q h s B W r hw band
  unfold row
  rw [show (s+228)%228=s%228 by omega]

#print axioms band_propagates
#print axioms band_conflicting_cell
#print axioms no_long_eight_band
end N76LiteralBridge.FlatComplete
