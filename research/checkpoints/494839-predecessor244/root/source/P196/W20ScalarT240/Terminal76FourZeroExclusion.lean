import P196.W20ScalarT240.Terminal76FifthFourZeroTransport
import P196.W20ScalarT240.Terminal77FourFifthFourExclusion

/-! Exact attachment of the shared return exclusion to the D76 prefix120440. -/
namespace W20ScalarT240.Terminal76FourZeroExclusion
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary Terminal76FifthFourZero
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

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

theorem caps_phase76_120440_false_of_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,4,0])
    (hrequired : highCarryAt (rows.getD (base+79) [])
      (scalarCarry (base+79)) 4=0) : False := by
  have selected := caps_phase76_120440_next_of_return width rows hc base hb hw
    hentry hrequired
  let v := (rows.getD (base+76) []).getD 6 0
  let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 7
  have len76 := (caps_head_data width rows hc (base+76) (by omega)).source_length
  have entry7 : (rows.getD (base+76) []).take 7=[1,2,0,4,4,0,v] := by
    have h := take_succ_getD (rows.getD (base+76) []) 6 (by omega)
    rw [hentry] at h
    exact h
  have e76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 7 (by decide) hw
  have f76 := partial_edge_forward 76 _ _ a e76
  have vb : v≤18 := by
    have alternatives : v=9 ∨ v=18 := selected.1
    omega
  have q77 : (rows.getD (base+77) []).take 6=[3,2,4,8,4,v%10+(v+a)/10] := by
    have h := f76.2
    change (rows.getD (base+77) []).take 6=
      step 76 ((rows.getD (base+76) []).take 7) a at h
    rw [entry7,zero_seventh_step76 v a vb f76.1] at h
    exact h
  have ab : a≤1 := f76.1
  rcases selected.1 with hv | hv
  · change v=9 at hv
    have eq : v%10+(v+a)/10=9+a := by omega
    rw [eq] at q77
    exact Terminal77FourFifthFourExclusion.caps_phase77_32484_high_sixth_false
      width rows hc base hb (by omega) a ab q77 selected.2
  · change v=18 at hv
    have eq : v%10+(v+a)/10=9 := by omega
    rw [eq] at q77
    exact Terminal77FourFifthFourExclusion.caps_phase77_32484_high_sixth_false
      width rows hc base hb (by omega) 0 (by decide) q77 selected.2

#print axioms caps_phase76_120440_false_of_return
end W20ScalarT240.Terminal76FourZeroExclusion
