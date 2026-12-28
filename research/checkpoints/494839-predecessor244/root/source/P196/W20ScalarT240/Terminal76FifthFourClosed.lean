import P196.W20ScalarT240.Terminal76FifthFourDirect
import P196.W20ScalarT240.Terminal76FourZeroExclusionActual
import P196.W20ScalarT240.Terminal77FourFifthFiveExclusionActual

/-! The three exact sixth alternatives close the actual phase76 fifth4 branch. -/
namespace W20ScalarT240.Terminal76FifthFourClosed
open ColumnNormalization ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n++[q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons x q ih =>
      cases n with
      | zero => rfl
      | succ n =>
          have hn' : n<q.length := by
            simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn
          change x :: q.take (n+1)=x :: (q.take n++[q.getD n 0])
          exact congrArg (List.cons x) (ih n hn')

theorem caps_phase76_12044_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+76) []).take 5=[1,2,0,4,4]) : False := by
  let w := (rows.getD (base+76) []).getD 5 0
  have len := (caps_head_data width rows hc (base+76) (by omega)).source_length
  have entry6 : (rows.getD (base+76) []).take 6=[1,2,0,4,4,w] := by
    have h := take_succ_getD (rows.getD (base+76) []) 5 (by omega)
    rw [hentry] at h
    exact h
  have cover : w=0 ∨ w=1 ∨ w=10 :=
    Terminal76FifthFourDirect.caps_phase76_12044_sixth_cover
      width rows hc base hb (by omega) hentry
  rcases cover with zero | one | ten
  · have entry0 : (rows.getD (base+76) []).take 6=[1,2,0,4,4,0] := by
      simpa only [zero] using entry6
    exact Terminal76FourZeroExclusionActual.caps_phase76_120440_excluded
      width rows hc base hb hw entry0
  · have which : w=1 ∨ w=10 := Or.inl one
    exact Terminal77FourFifthFiveExclusionActual.caps_phase76_12044_one_ten_excluded
      width rows hc base hb (by omega) w which entry6
  · have which : w=1 ∨ w=10 := Or.inr ten
    exact Terminal77FourFifthFiveExclusionActual.caps_phase76_12044_one_ten_excluded
      width rows hc base hb (by omega) w which entry6

#print axioms caps_phase76_12044_excluded
end W20ScalarT240.Terminal76FifthFourClosed
