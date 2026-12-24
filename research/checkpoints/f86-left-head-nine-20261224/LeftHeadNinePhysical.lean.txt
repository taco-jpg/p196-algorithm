import P196.PeriodicCapReturn.LeftHeadNineArithmetic
import P196.PeriodicCapReturn.LeftFiveHead
import Lean

namespace PeriodicCapReturn.LeftHeadNine
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Reuse the accepted first-head extraction, without repeating its proof. -/
private theorem prior_shifted : ∀ (lo k : Nat)
    {f : CapFrame} {a z : Nat} {A Z : List Nat}
    (h : Accept f (a::A) (z::Z))
    (hl : f.lowIn=lo) (hh0 : f.highLeft0=[k])
    (hh1 : f.highLeft1=[k+1]) (ht : f.targetLeft=[])
    (hc : f.highIn≤1),
    z=(a+lo)%10+k+(a+exitCarry A.reverse f.highIn)/10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.PeriodicCapReturn.LeftFiveHead
      `PeriodicCapReturn.LeftFiveHead.cap_shifted_head
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem prior_aligned : ∀ (lo : Nat)
    {f : CapFrame} {a z : Nat} {A Z : List Nat}
    (h : Accept f (a::A) (z::Z))
    (hl : f.lowIn=lo) (hh0 : f.highLeft0=[])
    (hh1 : f.highLeft1=[]) (ht : f.targetLeft=[]),
    z=(a+lo)%10+(a+exitCarry A.reverse f.highIn)%10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.PeriodicCapReturn.LeftFiveHead
      `PeriodicCapReturn.LeftFiveHead.cap_aligned_head
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem prior_tail_bound : ∀ (a c : Nat) (A : List Nat)
    (ha : bounded (a::A)) (hc : c≤1), exitCarry A.reverse c≤1 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.PeriodicCapReturn.LeftFiveHead
      `PeriodicCapReturn.LeftFiveHead.tail_high_bound
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem prior_high_one : ∀ {f : CapFrame} {Q Z : List Nat}
    (h : Accept f Q Z) (hp : f.prefix0=false) (hc : f.highIn≤1),
    exitCarry Q.reverse f.highIn=1 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.PeriodicCapReturn.LeftFiveHead
      `PeriodicCapReturn.LeftFiveHead.cap_high_one
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem high_zero {f : CapFrame} {Q Z : List Nat}
    (h : Accept f Q Z) (hp : f.prefix1=false) :
    exitCarry Q.reverse f.highIn=0 := by
  by_cases hz : exitCarry Q.reverse f.highIn=0
  · exact hz
  · have hg := h.2.1
    simp only [hz,if_false,hp] at hg
    cases hg

private theorem prior_aligned_raw : ∀ (a lo hi : Nat) (A L R : List Nat),
    (window (a::A) lo hi L [] R).headD 0=
      (a+lo)%10+(a+exitCarry A.reverse hi)%10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.PeriodicCapReturn.LeftFiveHead
      `PeriodicCapReturn.LeftFiveHead.aligned_head
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem aligned_cut_head (lo k : Nat)
    {f : CapFrame} {a : Nat} {A Z : List Nat}
    (h : Accept f (a::A) Z)
    (hl : f.lowIn=lo) (hh0 : f.highLeft0=[])
    (hh1 : f.highLeft1=[]) (ht : f.targetLeft=[k]) :
    (a+lo)%10+(a+exitCarry A.reverse f.highIn)%10=k := by
  have hw := congrArg (fun L : List Nat => L.headD 0) h.2.2.1
  simpa only [frameWindow,hl,hh0,hh1,ite_self,ht,List.nil_append,
    List.cons_append,List.headD_cons,prior_aligned_raw] using hw

/-- Always the exit of the actual omitted reverse suffix, with the
current resetting tile's actual high inlet. -/
def suffixExit (W : Nat → ResetTile) (A : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (A t).reverse (ResetTiles.leftFrameAt W t).highIn

/-- Seven original complete physical edges give one of five head/carry
traces. No cap-width bound, target relaxation, or chosen carry is used. -/
theorem actual_trace9 (W : Nat → ResetTile) (a : Nat → Nat) (A : Nat → List Nat)
    (h : ∀ t, 9≤t → t≤15 → Accept (ResetTiles.leftFrameAt W t)
      (a t::A t) (a (t+1)::A (t+1))) :
    Trace (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15)
      (suffixExit W A 9) (suffixExit W A 11) (suffixExit W A 13) (suffixExit W A 15) ∧
    (a 9=14 → suffixExit W A 10=1) := by
  let b := suffixExit W A
  have h9 := h 9 (by decide) (by decide)
  have h10 := h 10 (by decide) (by decide)
  have h11 := h 11 (by decide) (by decide)
  have h12 := h 12 (by decide) (by decide)
  have h13 := h 13 (by decide) (by decide)
  have h14 := h 14 (by decide) (by decide)
  have h15 := h 15 (by decide) (by decide)
  have ha (t : Nat) (hl : 9≤t) (hu : t≤15) : a t≤18 :=
    (h t hl hu).1 (a t) (by simp)
  have hb (t : Nat) (hl : 9≤t) (hu : t≤15) : b t≤1 :=
    prior_tail_bound _ _ _ (h t hl hu).1 (Dynamics.left_shape W t).highIn
  have p9 : (a 9+b 9)/10=1 := by
    have he := prior_high_one h9 rfl (Dynamics.left_shape W 9).highIn
    rw [high_cons] at he
    exact he
  have e9 : a 10=(a 9+1)%10+(a 9+b 9)%10 :=
    prior_aligned 1 h9 rfl rfl rfl rfl
  have e10 : a 11=a 10%10+6+(a 10+b 10)/10 := by
    simpa only [Nat.add_zero] using
      prior_shifted 0 6 h10 rfl rfl rfl rfl (Dynamics.left_shape W 10).highIn
  have p11 : (a 11+b 11)/10=1 := by
    have he := prior_high_one h11 rfl (Dynamics.left_shape W 11).highIn
    rw [high_cons] at he
    exact he
  have e11 : a 12=(a 11+1)%10+(a 11+b 11)%10 :=
    prior_aligned 1 h11 rfl rfl rfl rfl
  have e12 : a 13=a 12%10+2+(a 12+b 12)/10 := by
    simpa only [Nat.add_zero] using
      prior_shifted 0 2 h12 rfl rfl rfl rfl (Dynamics.left_shape W 12).highIn
  have p13 : (a 13+b 13)/10=0 := by
    have he := high_zero h13 rfl
    rw [high_cons] at he
    exact he
  have e13 : a 14=a 13%10+(a 13+b 13)%10 := by
    simpa only [Nat.add_zero] using prior_aligned 0 h13 rfl rfl rfl rfl
  have e14 : a 15=a 14%10+7+(a 14+b 14)/10 := by
    simpa only [Nat.add_zero] using
      prior_shifted 0 7 h14 rfl rfl rfl rfl (Dynamics.left_shape W 14).highIn
  have p15 : (a 15+b 15)/10=1 := by
    have he := prior_high_one h15 rfl (Dynamics.left_shape W 15).highIn
    rw [high_cons] at he
    exact he
  have e15 : a 15%10+(a 15+b 15)%10=3 := by
    simpa only [Nat.add_zero] using aligned_cut_head 0 3 h15 rfl rfl rfl rfl
  exact trace_of_equations (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15)
    (b 9) (b 10) (b 11) (b 12) (b 13) (b 14) (b 15)
    (ha 9 (by decide) (by decide)) (ha 10 (by decide) (by decide))
    (ha 11 (by decide) (by decide)) (ha 12 (by decide) (by decide))
    (ha 13 (by decide) (by decide)) (ha 14 (by decide) (by decide))
    (ha 15 (by decide) (by decide))
    (hb 9 (by decide) (by decide)) (hb 10 (by decide) (by decide))
    (hb 11 (by decide) (by decide)) (hb 12 (by decide) (by decide))
    (hb 13 (by decide) (by decide)) (hb 14 (by decide) (by decide))
    (hb 15 (by decide) (by decide)) p9 e9 e10 p11 e11 e12 p13 e13 e14 p15 e15

theorem actual_after_cut (W : Nat → ResetTile) (a : Nat → Nat) (A : Nat → List Nat)
    (h : ∀ t, 16≤t → t≤18 → Accept (ResetTiles.leftFrameAt W t)
      (a t::A t) (a (t+1)::A (t+1))) :
    (a 16≤6 ∨ (10≤a 16 ∧ a 16≤15)) ∧
      3≤a 17 ∧ a 17≤9 ∧ 7≤a 18 ∧ a 18≤18 ∧ 4≤a 19 ∧ a 19≤13 := by
  let b := suffixExit W A
  have h16 := h 16 (by decide) (by decide)
  have h17 := h 17 (by decide) (by decide)
  have h18 := h 18 (by decide) (by decide)
  have hb (t : Nat) (hl : 16≤t) (hu : t≤18) : b t≤1 :=
    prior_tail_bound _ _ _ (h t hl hu).1 (Dynamics.left_shape W t).highIn
  have e16 : a 17=a 16%10+3+(a 16+b 16)/10 := by
    simpa only [Nat.add_zero] using
      prior_shifted 0 3 h16 rfl rfl rfl rfl (Dynamics.left_shape W 16).highIn
  have p17 : (a 17+b 17)/10=0 := by
    have he := high_zero h17 rfl
    rw [high_cons] at he
    exact he
  have e17 : a 18=(a 17+1)%10+(a 17+b 17)%10 :=
    prior_aligned 1 h17 rfl rfl rfl rfl
  have e18 : a 19=a 18%10+3+(a 18+b 18)/10 := by
    simpa only [Nat.add_zero] using
      prior_shifted 0 3 h18 rfl rfl rfl rfl (Dynamics.left_shape W 18).highIn
  exact after_cut_of_equations (a 16) (a 17) (a 18) (a 19) (b 16) (b 17) (b 18)
    (h16.1 (a 16) (by simp)) (hb 16 (by decide) (by decide))
    (hb 17 (by decide) (by decide)) (hb 18 (by decide) (by decide)) e16 p17 e17 e18

#print axioms actual_trace9
#print axioms actual_after_cut
end PeriodicCapReturn.LeftHeadNine
