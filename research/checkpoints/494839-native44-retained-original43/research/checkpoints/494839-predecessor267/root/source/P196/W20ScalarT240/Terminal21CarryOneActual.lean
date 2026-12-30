import P196.W20ScalarT240.Terminal17ZeroFiveFutureActual
import P196.W20ScalarT240.Terminal17TwoFutureActual
import P196.W20ScalarT240.Terminal17OneFourFutureActual
import P196.W20ScalarT240.Terminal17SixZeroFutureActual
import P196.W20ScalarT240.Terminal17RemainingFutureActual
import P196.W20ScalarT240.Terminal21PairFutureActual
import P196.W20ScalarT240.ThirdGraph

/-! The four accepted phase17 second-coefficient families cover the SAME
actual cap. The established width-three theorem supplies the only width
fact used below. No selected prefix, independent inlet or short row period
is assumed by the global phase21 conclusions. -/
namespace W20ScalarT240.Terminal21CarryOne
open ColumnNormalization Terminal17ThreeFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_three (q : List Nat) (hq : 3≤q.length) :
    q.take 3=[headDigit q,q.getD 1 0,q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

theorem caps_phase17_seven_cut21_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,7,r]) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2=1 := by
  have prior := caps_phase17_seven_third_profile width rows hc base hb hw r hentry
  rcases prior with ⟨hr,h0⟩ | ⟨hr,h1⟩
  · rcases hr with h2 | h4 | h6 | h9
    · have p := Terminal17RemainingFuture.caps_phase17_remaining_future
        width rows hc base hb hw r hentry (Or.inl ⟨h2,h0⟩)
      exact p.2.1
    · have p := Terminal17OneFourFuture.caps_phase17_one_four_future
        width rows hc base hb hw r hentry (Or.inr h4)
      exact p.2.2.1
    · have p := Terminal17SixZeroFuture.caps_phase17_coalesced_future
        width rows hc base hb hw r hentry (Or.inl ⟨h6,h0⟩)
      exact p.2.2.1
    · have p := Terminal17RemainingFuture.caps_phase17_remaining_future
        width rows hc base hb hw r hentry (Or.inr (Or.inr ⟨h9,h0⟩))
      exact p.2.1
  · rcases hr with h1r | h6 | h8
    · have p := Terminal17OneFourFuture.caps_phase17_one_four_future
        width rows hc base hb hw r hentry (Or.inl h1r)
      exact p.2.2.1
    · have p := Terminal17RemainingFuture.caps_phase17_remaining_future
        width rows hc base hb hw r hentry (Or.inr (Or.inl ⟨h6,h1⟩))
      exact p.2.1
    · have p := Terminal17SixZeroFuture.caps_phase17_coalesced_future
        width rows hc base hb hw r hentry (Or.inr ⟨h8,h1⟩)
      exact p.2.2.1

theorem caps_phase21_cut2_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2=1 := by
  have hw : 3≤width := caps_width_three width rows hc
  have ht : base+17<240 := by omega
  have not45 : (base+17)%80≠45 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have bulk := caps_head_bulk_except45 width rows hc (base+17) ht not45
  have rooted : (leftRow (base+17)).getD (cut (base+17)%20) 0=10 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have head17 : headDigit (rows.getD (base+17) [])=10 := bulk.trans rooted
  have len17 := (caps_head_data width rows hc (base+17) ht).source_length
  have hw17 : 3≤(rows.getD (base+17) []).length := by
    rw [len17]
    exact hw
  let k : Nat := (rows.getD (base+17) []).getD 1 0
  let r : Nat := (rows.getD (base+17) []).getD 2 0
  have entry : (rows.getD (base+17) []).take 3=[10,k,r] := by
    have triple := take_three (rows.getD (base+17) []) hw17
    simpa only [head17] using triple
  have profile := caps_phase17_triple_profile width rows hc base hb hw k r entry
  rcases profile with ⟨h0,_⟩ | ⟨h2,_⟩ | ⟨h5,_⟩ | ⟨h7,_⟩
  · exact Terminal17ZeroFiveFuture.caps_phase17_zero_five_cut21_one
      width rows hc base hb hw k r (Or.inl h0) entry
  · have entry2 : (rows.getD (base+17) []).take 3=[10,2,r] := by
      simpa only [h2] using entry
    exact Terminal17TwoFuture.caps_phase17_two_cut21_one
      width rows hc base hb hw r entry2
  · exact Terminal17ZeroFiveFuture.caps_phase17_zero_five_cut21_one
      width rows hc base hb hw k r (Or.inr h5) entry
  · have entry7 : (rows.getD (base+17) []).take 3=[10,7,r] := by
      simpa only [h7] using entry
    exact caps_phase17_seven_cut21_one width rows hc base hb hw r entry7

theorem caps_phase21_one_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ c : Fin 2,
      c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2 ∧
      (rows.getD (base+21) []).take 2=[9,5+2*c.val] ∧
      (rows.getD (base+22) []).take 2=[18,11+4*c.val] ∧
      (rows.getD (base+23) []).take 2=[16,11+4*c.val] ∧
      (rows.getD (base+24) []).take 2=[14,3+9*c.val] := by
  obtain ⟨u,c,uc,cc,q21,q22,q23,q24⟩ :=
    Terminal21PairFuture.caps_phase21_pair_profile width rows hc base hb
  have u1 : u.val=1 := uc.trans (caps_phase21_cut2_one width rows hc base hb)
  refine ⟨c,cc,?_,?_,q23,q24⟩
  · simpa only [u1] using q21
  · simpa only [u1] using q22

#print axioms caps_phase17_seven_cut21_one
#print axioms caps_phase21_cut2_one
#print axioms caps_phase21_one_pair_profile
end W20ScalarT240.Terminal21CarryOne
