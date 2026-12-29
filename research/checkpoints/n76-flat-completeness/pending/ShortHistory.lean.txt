import P196.N76LiteralBridge.OppositeOutlets
import P196.N76LiteralBridge.SevenModulus

/-! Short history comparison for arbitrary original First228 solutions
and arbitrary aligned phase offsets. A terminal match in just one direction
suffices. All three laps and the genuine last edge are retained. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def Synchronous (Q Z : Nat → List Nat) (s t : Nat) :=
  ∀ i, row Q (s+i) = row Z (t+i)

def OneSide (f : LiteralFrame) (A B : List Nat) : Prop :=
  Low f A = Low f B ∨ High f A = High f B

private theorem propagate (Q Z : Nat → List Nat) (hq : First228 Q) (hz : First228 Z)
    (s t : Nat) (hst : s%76=t%76) (he : row Q s = row Z t) : Synchronous Q Z s t := by
  intro i
  induction i with
  | zero => exact he
  | succ i ih =>
    have hp : (s+i)%76 < 76 := Nat.mod_lt _ (by decide)
    have hf : literal (t+i) = literal (s+i) := by
      unfold literal
      rw [show (t+i)%76=(s+i)%76 by omega]
    have a := actual_row Q hq (s+i)
    have b := actual_row Z hz (t+i)
    rw [hf, ← ih] at b
    exact N76Construction.accepted_successor_unique ((s+i)%76) (by omega) _ _ _
      ((table_accept_iff_original _ hp _ _).mp a)
      ((table_accept_iff_original _ hp _ _).mp b)

private theorem wrap (Q Z : Nat → List Nat) (s t d : Nat) (hd : d ≤ 228)
    (h : Synchronous Q Z (s+d) (t+d)) : Synchronous Q Z s t := by
  intro i
  have hs : (s+d+(228-d+i))%228=(s+i)%228 := by omega
  have ht : (t+d+(228-d+i))%228=(t+i)%228 := by omega
  simpa only [row,hs,ht] using h (228-d+i)

theorem seven_or_opposite (Q Z : Nat → List Nat) (hq : First228 Q) (hz : First228 Z)
    (s t : Nat) (hst : s%76=t%76) (ho : s%2=1) (hm : Seven Q Z s t) :
    Synchronous Q Z s t ∨ Opposite (literal (s+7)) (row Q (s+7)) (row Z (t+7)) := by
  obtain ⟨len, div⟩ := seven_modulus Q Z hq hz s t hst ho hm
  obtain ⟨_, l, r⟩ := frame_parameters ((s+7)%76) (Nat.mod_lt _ (by decide))
  have d := clash_or_equal _ _ _ l r (actual_row Q hq (s+7)).1
    (actual_row Z hz (t+7)).1 len div
  exact d.imp_left (fun he => wrap Q Z s t 7 (by decide)
    (propagate Q Z hq hz (s+7) (t+7) (by omega) he))

theorem fifteen_traces (Q Z : Nat → List Nat) (hq : First228 Q) (hz : First228 Z)
    (s t : Nat) (hst : s%76=t%76) (ho : s%2=1) :
    Synchronous Q Z s t ↔
      Seven Q Z s t ∧ OneSide (literal (s+7)) (row Q (s+7)) (row Z (t+7)) := by
  constructor
  · intro h
    constructor
    · intro i _
      rw [h i]
      exact ⟨rfl, rfl⟩
    · rw [h 7]
      exact Or.inl rfl
  · rintro ⟨hm, ht⟩
    rcases seven_or_opposite Q Z hq hz s t hst ho hm with he | hc
    · exact he
    · have h := opposite_breaks_both _ _ _ (seven_modulus Q Z hq hz s t hst ho hm).1 hc
      exact False.elim (ht.elim h.1 h.2)

/-- Start at the first odd time at or after s. This requires at most nine
consecutive source times and ignores any initial even source. -/
theorem arbitrary_start (Q Z : Nat → List Nat) (hq : First228 Q) (hz : First228 Z)
    (s t : Nat) (hst : s%76=t%76) :
    Synchronous Q Z s t ↔
      let d := 1-s%2
      Seven Q Z (s+d) (t+d) ∧
      OneSide (literal (s+d+7)) (row Q (s+d+7)) (row Z (t+d+7)) := by
  let d := 1-s%2
  have h := fifteen_traces Q Z hq hz (s+d) (t+d) (by omega) (by dsimp [d]; omega)
  constructor
  · intro hs
    apply h.mp
    intro i
    simpa only [Nat.add_assoc] using hs (d+i)
  · exact fun hs => wrap Q Z s t d (by dsimp [d]; omega) (h.mpr hs)

/-- Every nontrivial three-lap candidate must either break a matched
history within seven starting rows or have the exact opposite-carry witness. -/
theorem adjacent_lap_obstruction (Q : Nat → List Nat) (hq : First228 Q)
    (hne : Q 0 ≠ Q 76) (s : Nat) (ho : s%2=1) :
    ¬Seven Q Q s (s+76) ∨
      Opposite (literal (s+7)) (row Q (s+7)) (row Q (s+76+7)) := by
  by_cases hm : Seven Q Q s (s+76)
  · right
    rcases seven_or_opposite Q Q hq hq s (s+76) (by omega) ho hm with h | c
    · have ha : (s+(228-s%228))%228=0 := by omega
      have hb : (s+76+(228-s%228))%228=76 := by omega
      exact False.elim (hne (by simpa only [row, ha, hb] using h (228-s%228)))
    · exact c
  · exact Or.inl hm

#print axioms seven_or_opposite
#print axioms fifteen_traces
#print axioms arbitrary_start
#print axioms adjacent_lap_obstruction
end N76LiteralBridge.FlatComplete
