import P196.Boundaries.UniformCaps.UniformCapGluing.SixChecker
import P196.Boundaries.Seam228.LapRotation.LapRotation

/-! Canonical API integration of the whole-lap cap rotation argument already
recorded in issue #476, comment 8018608541. The published row permutation is
reused. Independently constructed caps of the same rotation parity can be
aligned. This supplies no cap data and is not a second discovery. -/
namespace N76UniformCapSymmetry
open N76UniformCapGluing N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228Construction.Rotation

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem sixValue_lap (r : Nat) (j : Fin 3) (t : Nat) :
    sixValue r ((t+76*j.val)%228) = sixValue ((r+76*j.val)%6) t := by
  unfold sixValue
  congr 1
  omega

theorem sixCarry_lap (r : Nat) (j : Fin 3) (t : Nat) :
    sixCarry r ((t+76*j.val)%228) = sixCarry ((r+76*j.val)%6) t := by
  simp only [sixCarry,sixValue_lap]

theorem sixDigit_lap (r : Nat) (j : Fin 3) (t : Nat) :
    sixDigit r ((t+76*j.val)%228) = sixDigit ((r+76*j.val)%6) t := by
  simp only [sixDigit,sixValue_lap,sixCarry_lap]

/-- Reindex both physical cap streams together by a published whole-lap
permutation. The source and target frames still use the original phase t. -/
theorem caps228_rotateLaps (P R : Nat → List Nat) (r : Nat) (j : Fin 3)
    (h : Caps228 P R (sixValue r) (sixCarry r) (sixDigit r)) :
    Caps228 (rotateLaps P j) (rotateLaps R j)
      (sixValue ((r+76*j.val)%6)) (sixCarry ((r+76*j.val)%6))
      (sixDigit ((r+76*j.val)%6)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t _
    exact six_bound _ t
  · intro t _ b hb
    exact six_reset _ t b hb
  · intro t _
    rfl
  · intro t _
    exact six_next228 _ t
  · intro t ht
    have hm : ((t+76*j.val)%228)%76=t%76 := by omega
    have hn : (((t+1)%228)+76*j.val)%228=
        (((t+76*j.val)%228)+1)%228 := by omega
    simp only [rotateLaps]
    rw [← sixCarry_lap r j t,← sixDigit_lap r j t,
      ← sixValue_lap r j t,← sixValue_lap r j ((t+1)%228),hn,← hm]
    exact h.left ((t+76*j.val)%228) (Nat.mod_lt _ (by decide))
  · intro t ht
    have hm : ((t+76*j.val)%228)%76=t%76 := by omega
    have hn : (((t+1)%228)+76*j.val)%228=
        (((t+76*j.val)%228)+1)%228 := by omega
    simp only [rotateLaps]
    rw [← sixCarry_lap r j t,← sixDigit_lap r j t,
      ← sixValue_lap r j t,← sixValue_lap r j ((t+1)%228),hn,← hm]
    exact h.right ((t+76*j.val)%228) (Nat.mod_lt _ (by decide))

def canonicalLap (r : Fin 6) : Fin 3 := ⟨r.val/2,by have hr:=r.isLt; omega⟩

/-- Rotations 0,2,4 share one representative; rotations 1,3,5 share another.
The same permutation acts on both cap streams, preserving compatibility. -/
theorem caps228_two_rotations (P R : Nat → List Nat) (r : Fin 6)
    (h : Caps228 P R (sixValue r) (sixCarry r) (sixDigit r)) :
    Caps228 (rotateLaps P (canonicalLap r)) (rotateLaps R (canonicalLap r))
      (sixValue (r.val%2)) (sixCarry (r.val%2)) (sixDigit (r.val%2)) := by
  have hr : (r.val+76*(canonicalLap r).val)%6=r.val%2 := by
    simp only [canonicalLap]
    omega
  simpa only [hr] using caps228_rotateLaps P R r (canonicalLap r) h

/-- Existence at fixed cap widths is unchanged when only two shared bulk
rotations are admitted. There is no orbit-entry or ordinary-seed identity claim. -/
theorem fixed_width_existence_iff_two_rotations (leftWidth rightWidth : Nat) :
    (∃ r : Fin 6, ∃ P R : Nat → List Nat,
      Caps228 P R (sixValue r) (sixCarry r) (sixDigit r) ∧
      (∀ t, t<228 → (P t).length=leftWidth) ∧
      (∀ t, t<228 → (R t).length=rightWidth)) ↔
    (∃ r : Fin 2, ∃ P R : Nat → List Nat,
      Caps228 P R (sixValue r) (sixCarry r) (sixDigit r) ∧
      (∀ t, t<228 → (P t).length=leftWidth) ∧
      (∀ t, t<228 → (R t).length=rightWidth)) := by
  constructor
  · rintro ⟨r,P,R,h,hP,hR⟩
    refine ⟨⟨r.val%2,Nat.mod_lt _ (by decide)⟩,
      rotateLaps P (canonicalLap r),rotateLaps R (canonicalLap r),
      caps228_two_rotations P R r h,?_,?_⟩
    · intro t _
      exact hP _ (Nat.mod_lt _ (by decide))
    · intro t _
      exact hR _ (Nat.mod_lt _ (by decide))
  · rintro ⟨r,P,R,h,hP,hR⟩
    exact ⟨⟨r.val,by have hr:=r.isLt;omega⟩,P,R,h,hP,hR⟩

/-- One physical side of the canonical six-cycle cap obligations. -/
def LeftCaps228 (P : Nat → List Nat) (r : Nat) : Prop :=
  ∀ t, t < 228 →
    Accept (leftFrame (tableFrame (t%76)) (sixCarry r t) (sixDigit r t)
      (sixValue r ((t+1)%228)))
      (P t++[sixValue r t,sixValue r t])
      (P ((t+1)%228)++[sixValue r ((t+1)%228),sixValue r ((t+1)%228)])

def RightCaps228 (R : Nat → List Nat) (r : Nat) : Prop :=
  ∀ t, t < 228 →
    Accept (rightFrame (tableFrame (t%76)) (sixCarry r t) (sixDigit r t)
      (sixValue r ((t+1)%228)))
      ([sixValue r t,sixValue r t]++R t)
      ([sixValue r ((t+1)%228),sixValue r ((t+1)%228)]++R ((t+1)%228))

theorem left_caps_rotateLaps (P : Nat → List Nat) (r : Nat) (j : Fin 3)
    (h : LeftCaps228 P r) :
    LeftCaps228 (rotateLaps P j) ((r+76*j.val)%6) := by
  intro t ht
  have hm : ((t+76*j.val)%228)%76=t%76 := by omega
  have hn : (((t+1)%228)+76*j.val)%228=
      (((t+76*j.val)%228)+1)%228 := by omega
  simp only [rotateLaps]
  rw [← sixCarry_lap r j t,← sixDigit_lap r j t,
    ← sixValue_lap r j t,← sixValue_lap r j ((t+1)%228),hn,← hm]
  exact h _ (Nat.mod_lt _ (by decide))

theorem right_caps_rotateLaps (R : Nat → List Nat) (r : Nat) (j : Fin 3)
    (h : RightCaps228 R r) :
    RightCaps228 (rotateLaps R j) ((r+76*j.val)%6) := by
  intro t ht
  have hm : ((t+76*j.val)%228)%76=t%76 := by omega
  have hn : (((t+1)%228)+76*j.val)%228=
      (((t+76*j.val)%228)+1)%228 := by omega
  simp only [rotateLaps]
  rw [← sixCarry_lap r j t,← sixDigit_lap r j t,
    ← sixValue_lap r j t,← sixValue_lap r j ((t+1)%228),hn,← hm]
  exact h _ (Nat.mod_lt _ (by decide))

/-- Independent cap witnesses of the same rotation parity share a canonical
bulk stream after possibly different whole-lap row permutations. -/
theorem caps228_from_same_parity (P R : Nat → List Nat) (r s : Fin 6)
    (hpar : r.val%2=s.val%2) (hl : LeftCaps228 P r.val) (hr : RightCaps228 R s.val) :
    Caps228 (rotateLaps P (canonicalLap r)) (rotateLaps R (canonicalLap s))
      (sixValue (r.val%2)) (sixCarry (r.val%2)) (sixDigit (r.val%2)) := by
  have hrl : (r.val+76*(canonicalLap r).val)%6=r.val%2 := by
    simp only [canonicalLap]
    omega
  have hsr : (s.val+76*(canonicalLap s).val)%6=s.val%2 := by
    simp only [canonicalLap]
    omega
  have hleft := left_caps_rotateLaps P r.val (canonicalLap r) hl
  have hright := right_caps_rotateLaps R s.val (canonicalLap s) hr
  rw [hrl] at hleft
  rw [hsr,←hpar] at hright
  refine ⟨?_,?_,?_,?_,hleft,hright⟩
  · intro t _
    exact six_bound _ t
  · intro t _ b hb
    exact six_reset _ t b hb
  · intro t _
    rfl
  · intro t _
    exact six_next228 _ t

theorem first228_from_same_parity (P R : Nat → List Nat) (r s : Fin 6)
    (hpar : r.val%2=s.val%2) (hl : LeftCaps228 P r.val) (hr : RightCaps228 R s.val)
    (n : Nat) :
    N228Construction.First228
      (seam (rotateLaps P (canonicalLap r)) (rotateLaps R (canonicalLap s))
        (sixValue (r.val%2)) n) := by
  exact first228_of_caps _ _ _ _ _ (caps228_from_same_parity P R r s hpar hl hr) n

#print axioms sixValue_lap
#print axioms sixCarry_lap
#print axioms sixDigit_lap
#print axioms caps228_rotateLaps
#print axioms caps228_two_rotations
#print axioms fixed_width_existence_iff_two_rotations
#print axioms left_caps_rotateLaps
#print axioms right_caps_rotateLaps
#print axioms caps228_from_same_parity
#print axioms first228_from_same_parity
end N76UniformCapSymmetry
