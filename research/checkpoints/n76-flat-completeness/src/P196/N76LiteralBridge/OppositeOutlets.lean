import P196.N76LiteralBridge.TraceRealization

/-! Terminal test for the shorter carry comparison. An extreme difference
forces two outgoing carries at the same physical column, in opposite directions. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def Outgoing (f : LiteralFrame) (A : List Nat) (i b : Nat) : Prop :=
  (Low f A)[i+1]? = some b ∧ (High f A)[A.length-i]? = some b

/-- The low and reflected positions refer to the same coefficient. -/
def Opposite (f : LiteralFrame) (A B : List Nat) : Prop :=
  ∃ (i : Nat) (ha : i < A.length) (hb : i < B.length),
    (A[i] + 16 = B[i] ∧ Outgoing f A i 0 ∧ Outgoing f B i 1) ∨
    (B[i] + 16 = A[i] ∧ Outgoing f B i 0 ∧ Outgoing f A i 1)

private theorem forced_out (A : List Nat) (c : Nat) (hb : bounded A) (hc : c ≤ 1)
    (i : Nat) (hi : i < A.length) (he : A[i] ≤ 2 ∨ 16 ≤ A[i]) :
    (trace A c)[i+1]? = some (A[i]/10) := by
  induction A generalizing c i with
  | nil => simp at hi
  | cons a A ih =>
    have ha := hb a (by simp)
    cases i with
    | zero =>
      change a ≤ 2 ∨ 16 ≤ a at he
      have h : (a+c)/10 = a/10 := by omega
      change (trace A ((a+c)/10))[0]? = some (a/10)
      rw [h]
      cases A <;> rfl
    | succ i =>
      have hi' : i < A.length := by simpa using hi
      have hA : bounded A := fun b h => hb b (by simp [h])
      exact ih ((a+c)/10) hA (by omega) i hi' he

private theorem forced_both (f : LiteralFrame) (A : List Nat) (hb : bounded A)
    (hl : f.lowIn ≤ 1) (hh : f.highIn ≤ 1) (i : Nat) (hi : i < A.length)
    (he : A[i] ≤ 2 ∨ 16 ≤ A[i]) : Outgoing f A i (A[i]/10) := by
  refine ⟨forced_out A f.lowIn hb hl i hi he, ?_⟩
  let j := A.length-1-i
  have hj : j < A.reverse.length := by rw [List.length_reverse]; dsimp [j]; omega
  have hj' : A.length - 1 - j = i := by dsimp [j]; omega
  have e : A.reverse[j] = A[i] := by
    rw [List.getElem_reverse]
    simp only [hj']
  have hr : bounded A.reverse := fun b h => hb b (List.mem_reverse.mp h)
  have hv := forced_out A.reverse f.highIn hr hh j hj (by rw [e]; exact he)
  rw [e, show j+1 = A.length-i by dsimp [j]; omega] at hv
  exact hv

theorem clash_or_equal (f : LiteralFrame) (A B : List Nat)
    (hl : f.lowIn ≤ 1) (hh : f.highIn ≤ 1)
    (ha : bounded A) (hb : bounded B) (len : A.length = B.length)
    (hd : divisible 16 (delta A B)) : A = B ∨ Opposite f A B := by
  by_cases hc : Opposite f A B
  · exact Or.inr hc
  left
  apply List.ext_getElem len
  intro i hi hj
  have hi' : i < (delta A B).length := by simp [delta, List.length_zipWith, len, hj]
  have h := hd _ (List.getElem_mem hi')
  unfold delta at h
  rw [List.getElem_zipWith] at h
  obtain ⟨q, hq⟩ := h
  have ba := ha _ (List.getElem_mem hi)
  have bb := hb _ (List.getElem_mem hj)
  by_cases he : A[i] = B[i]
  · exact he
  have ea : A[i] ≤ 2 ∨ 16 ≤ A[i] := by omega
  have eb : B[i] ≤ 2 ∨ 16 ≤ B[i] := by omega
  have oa := forced_both f A ha hl hh i hi ea
  have ob := forced_both f B hb hl hh i hj eb
  exfalso
  apply hc
  refine ⟨i, hi, hj, ?_⟩
  rcases ea with hs | hs
  · rw [show A[i]/10 = 0 by omega] at oa
    rw [show B[i]/10 = 1 by omega] at ob
    exact Or.inl ⟨by omega, oa, ob⟩
  · rw [show A[i]/10 = 1 by omega] at oa
    rw [show B[i]/10 = 0 by omega] at ob
    exact Or.inr ⟨by omega, ob, oa⟩

theorem opposite_breaks_both (f : LiteralFrame) (A B : List Nat)
    (len : A.length = B.length) (hc : Opposite f A B) :
    Low f A ≠ Low f B ∧ High f A ≠ High f B := by
  obtain ⟨i, _, _, step⟩ := hc
  rcases step with ⟨_, ⟨la, ha⟩, ⟨lb, hb⟩⟩ | ⟨_, ⟨lb, hb⟩, ⟨la, ha⟩⟩
  all_goals
    constructor
    · intro h
      rw [h, lb] at la
      contradiction
    · intro h
      rw [h, len, hb] at ha
      contradiction

#print axioms clash_or_equal
#print axioms opposite_breaks_both
end N76LiteralBridge.FlatComplete
