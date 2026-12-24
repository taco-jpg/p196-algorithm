import P196.N228SpatialEightB.Width
import P196.N228SpatialEightB.BaseData

/-! Exact finite-horizon checks for the short-cap base obligations.
Every guard, full collar, target border and actual normalization carry is
checked by the existing acceptB reflection. Cropping merely reconstructs
the unique possible successor; it never substitutes for acceptance.
-/
namespace N228SpatialEightB
open N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Full acceptance fixes the next free word exactly. The source and
target widths used by the crop are derived from the same accepted edge. -/
theorem rightNext_of_accept (t s : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAt t s) (word t s++R) (word (t+1) s++Z)) :
    rightNext t s R=Z := by
  have hl := right_cap_width t s R Z h
  have hw : frameWindow (rightFrameAt t s) (word t s++R)=
      ((rightFrameAt t s).targetLeft++word (t+1) s)++
        (Z++(rightFrameAt t s).targetRight) := by
    simpa only [List.append_assoc] using h.2.2.1
  have hp : ((rightFrameAt t s).targetLeft++word (t+1) s).length=
      (rightFrameAt t s).targetLeft.length+8 := by
    simp only [List.length_append,word_length]
  unfold rightNext
  rw [hw,←hp,List.drop_left,hl,List.take_left]

theorem rightAdvanceB_of_accept (t s : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAt t s) (word t s++R) (word (t+1) s++Z)) :
    rightAdvanceB t s R=true := by
  unfold rightAdvanceB
  rw [rightNext_of_accept t s R Z h]
  exact (N76UniformCapGluing.acceptB_iff _ _ _).mpr h

/-- Each tested finite horizon is necessary for the original cap. The
strict endpoint bound keeps every referenced row in the actual228 rows. -/
theorem rightRunB_of_caps (R : Nat → List Nat) (s : Nat)
    (h : RightCaps228 R s) (n t : Nat) (ht : t+n<228) :
    rightRunB n t s (R t)=true := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have he := h t (by omega)
    have hm : (t+1)%228=t+1 := Nat.mod_eq_of_lt (by omega)
    change Accept (rightFrameAt t s) (word t s++R t)
      (word (t+1) s++R ((t+1)%228)) at he
    rw [hm] at he
    have hn := rightNext_of_accept t s (R t) (R (t+1)) he
    have hb := rightAdvanceB_of_accept t s (R t) (R (t+1)) he
    simp only [rightRunB,hb,Bool.true_and,hn]
    exact ih (t+1) (by omega)

theorem root_eight_steps_required (R : Nat → List Nat) (s : Nat)
    (h : RightCaps228 R s) : rightRunB 8 0 s (R 0)=true :=
  rightRunB_of_caps R s h 8 0 (by decide)

theorem no_right_caps228_of_root_check (R : Nat → List Nat) (s : Nat)
    (hcheck : rightRunB 8 0 s (R 0)=false) : ¬RightCaps228 R s := by
  intro h
  have ht := root_eight_steps_required R s h
  rw [hcheck] at ht
  contradiction

#print axioms rightNext_of_accept
#print axioms rightRunB_of_caps
#print axioms no_right_caps228_of_root_check
end N228SpatialEightB
