import P196.W20ScalarT240.Terminal76FifthThirteenDirectCases
import P196.W20ScalarT240.Terminal76FifthThirteenNineClosed

/-! Direct four-case closure of the explicit phase76 fifth13 branch. -/
namespace W20ScalarT240.Terminal76FifthThirteenDirectClosed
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

theorem caps_phase76_120413_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+76) []).take 5=[1,2,0,4,13]) : False := by
  let w := (rows.getD (base+76) []).getD 5 0
  have len := (caps_head_data width rows hc (base+76) (by omega)).source_length
  have entry6 : (rows.getD (base+76) []).take 6=[1,2,0,4,13,w] := by
    have h := take_succ_getD (rows.getD (base+76) []) 5 (by omega)
    rw [hentry] at h
    exact h
  have cover : w=0 ∨ w=1 ∨ w=9 ∨ w=10 :=
    Terminal76FifthThirteenDirect.caps_phase76_120413_sixth_cover
      width rows hc base hb (by omega) hentry
  rcases cover with zero | one | nine | ten
  · have entry0 : (rows.getD (base+76) []).take 6=[1,2,0,4,13,0] := by
      simpa only [zero] using entry6
    exact Terminal76FifthThirteenDirect.caps_phase76_1204130_excluded
      width rows hc base hb hw entry0
  · have which : w=1 ∨ w=10 := Or.inl one
    exact Terminal76FifthThirteenDirect.caps_phase76_120413_one_ten_excluded
      width rows hc base hb (by omega) w which entry6
  · have entry9 : (rows.getD (base+76) []).take 6=[1,2,0,4,13,9] := by
      simpa only [nine] using entry6
    exact Terminal76FifthThirteenNine.caps_phase76_1204139_excluded
      width rows hc base hb hw entry9
  · have which : w=1 ∨ w=10 := Or.inr ten
    exact Terminal76FifthThirteenDirect.caps_phase76_120413_one_ten_excluded
      width rows hc base hb (by omega) w which entry6

#print axioms caps_phase76_120413_excluded
end W20ScalarT240.Terminal76FifthThirteenDirectClosed
