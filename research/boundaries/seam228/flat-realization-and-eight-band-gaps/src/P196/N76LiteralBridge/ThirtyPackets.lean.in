import P196.N76LiteralBridge.CircularThirty
import P196.N76LiteralBridge.ShortHistory

/-! The three-way constraint improves the cyclic lower bound of 29
to 30, measured over all 114 odd/even row pairs of the three laps. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def streams (Q : Nat → List Nat) (s : Nat) :=
  (Low (literal s) (row Q s), High (literal s) (row Q s))

def packet (Q : Nat → List Nat) (i : Nat) :=
  (streams Q (2*i+1), streams Q (2*i+2))

def mismatch (Q : Nat → List Nat) (i : Nat) : Nat :=
  if packet Q i = packet Q (i+38) then 0 else 1

def lapWeight (Q : Nat → List Nat) (i : Nat) :=
  mismatch Q i + mismatch Q (i+38) + mismatch Q (i+76)

private theorem streams_period (Q : Nat → List Nat) (s : Nat) :
    streams Q (s+228) = streams Q s := by
  unfold streams row literal
  rw [show (s+228)%76=s%76 by omega, show (s+228)%228=s%228 by omega]

private theorem packet_period (Q : Nat → List Nat) (i : Nat) :
    packet Q (i+114) = packet Q i := by
  unfold packet
  rw [show 2*(i+114)+1=2*i+1+228 by omega, show 2*(i+114)+2=2*i+2+228 by omega,
    streams_period, streams_period]

private theorem mismatch_period (Q : Nat → List Nat) (i : Nat) :
    mismatch Q (i+114) = mismatch Q i := by
  unfold mismatch
  rw [packet_period, show i+114+38=i+38+114 by omega, packet_period]

private theorem lapWeight_period (Q : Nat → List Nat) (i : Nat) :
    lapWeight Q (i+38) = lapWeight Q i := by
  unfold lapWeight
  rw [show i+38+76=i+114 by omega, mismatch_period, show i+38+38=i+76 by omega]
  omega

private theorem triangle {α : Type} [DecidableEq α] (a b c : α) :
    let w := (if a=b then 0 else 1) + (if b=c then 0 else 1) + (if c=a then 0 else 1)
    w = 0 ∨ w = 2 ∨ w = 3 := by
  by_cases ab : a = b <;> by_cases bc : b = c <;> by_cases ca : c = a <;> simp_all

private theorem lapWeight_range (Q : Nat → List Nat) (i : Nat) :
    lapWeight Q i = 0 ∨ lapWeight Q i = 2 ∨ lapWeight Q i = 3 := by
  unfold lapWeight mismatch
  rw [show i+76+38=i+114 by omega, packet_period]
  exact triangle (packet Q i) (packet Q (i+38)) (packet Q (i+76))

private theorem matching_packet (Q : Nat → List Nat) (i : Nat)
    (h : mismatch Q i = 0) (s : Nat) (hs : 2*i+1 ≤ s) (he : s ≤ 2*i+2) :
    Joint (literal s) (row Q s) (row Q (s+76)) := by
  have eq : packet Q i = packet Q (i+38) := by
    unfold mismatch at h
    split at h
    next heq => exact heq
    next => contradiction
  have e : streams Q s = streams Q (s+76) := by
    have h1 : 2*(i+38)+1=2*i+1+76 := by omega
    have h2 : 2*(i+38)+2=2*i+2+76 := by omega
    unfold packet at eq
    rw [h1, h2] at eq
    rcases (show s=2*i+1 ∨ s=2*i+2 by omega) with rfl | rfl
    · exact (Prod.mk.inj eq).1
    · exact (Prod.mk.inj eq).2
  have f : literal (s+76) = literal s := by unfold literal; rw [show (s+76)%76=s%76 by omega]
  unfold streams at e
  rw [f] at e
  exact Prod.mk.inj e

theorem packet_cover (Q : Nat → List Nat) (h : First228 Q) (hne : Q 0 ≠ Q 76) (i : Nat) :
    1 ≤ four (mismatch Q) i := by
  by_cases ht : 1 ≤ four (mismatch Q) i
  · exact ht
  exfalso
  unfold four at ht
  let s := 2*i+1
  have m : ∀ j, j < 8 → Joint (literal (s+j)) (row Q (s+j)) (row Q (s+76+j)) := by
    intro j hj
    rw [show s+76+j=s+j+76 by omega]
    dsimp [s]
    by_cases h1 : j < 2
    · exact matching_packet Q i (by omega) _ (by omega) (by omega)
    by_cases h2 : j < 4
    · exact matching_packet Q (i+1) (by omega) _ (by omega) (by omega)
    by_cases h3 : j < 6
    · exact matching_packet Q (i+2) (by omega) _ (by omega) (by omega)
    exact matching_packet Q (i+3) (by omega) _ (by omega) (by omega)
  have e := (fifteen_traces Q Q h h s (s+76) (by omega) (by dsimp [s]; omega)).mpr
    ⟨fun j hj => m j (by omega), Or.inl (m 7 (by decide)).1⟩
  have ha : (s+(228-s%228))%228=0 := by omega
  have hb : (s+76+(228-s%228))%228=76 := by omega
  exact hne (by simpa only [row, ha, hb] using e (228-s%228))

private theorem three_cover (Q : Nat → List Nat) (h : First228 Q)
    (hne : Q 0 ≠ Q 76) (i : Nat) : 3 ≤ four (lapWeight Q) i := by
  have a := packet_cover Q h hne i
  have b := packet_cover Q h hne (i+38)
  have c := packet_cover Q h hne (i+76)
  unfold four at *
  unfold lapWeight
  simp only [Nat.add_assoc, Nat.reduceAdd] at a b c ⊢
  omega

theorem thirty_lap_disagreements (Q : Nat → List Nat) (h : First228 Q)
    (hne : Q 0 ≠ Q 76) : 30 ≤ total (lapWeight Q) 0 38 :=
  circular_thirty _ (lapWeight_period Q) (lapWeight_range Q) (three_cover Q h hne)

#print axioms packet_cover
#print axioms thirty_lap_disagreements
end N76LiteralBridge.FlatComplete
