import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport
import P196.W20ScalarT240.Terminal16LowTailRefinement

/-! Width-seven low-tail restriction using the retained scalar declarations.
Only original16 depths6/7 and original17 depths5/6 are used.
The original18 premise ends at its sixth coefficient. -/
namespace W20ScalarT240.Terminal16LowFirstSix
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
open W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

elab "retainedLowTail% " leaf:ident : term => do
  let root := Lean.Name.num `_private.P196.W20ScalarT240.Terminal16LowTailRefinement 0
  let name := Lean.Name.str (Lean.Name.str (Lean.Name.str root "W20ScalarT240") "Terminal16LowTailRefinement") leaf.getId.toString
  unless (← Lean.getEnv).contains name do
    throwError "Missing retained original declaration: {name}"
  return Lean.mkConst name

theorem caps_phase16_low_first_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw7 : 7≤width)
    (p q r s A B : Nat)
    (hp : p=2 ∨ p=11) (hq : q=5 ∨ q=14)
    (hr : r=1 ∨ r=10) (hs : s=3 ∨ s=12)
    (hA : A=3 ∨ A=12) (hB : B=3 ∨ B=12)
    (h16 : (rows.getD (b+16) []).take 5=[17,p,q,r,s])
    (h17 : (rows.getD (b+17) []).take 4=[10,7,6,4])
    (h174 : highCarry (b+17) (rows.getD (b+17) []) 4=0)
    (h18 : (rows.getD (b+18) []).take 6=[1,15,12,8,A,B]) :
    A=12 ∧ B=12 ∧
    (rows.getD (b+17) []).take 6=[10,7,6,4,6,6] ∧
    highCarry (b+17) (rows.getD (b+17) []) 5=0 ∧
    highCarry (b+17) (rows.getD (b+17) []) 6=0 ∧
    ((rows.getD (b+16) []).getD 5 0=3 ∨
      (rows.getD (b+16) []).getD 5 0=12) ∧
    ((rows.getD (b+16) []).getD 6 0=3 ∨
      (rows.getD (b+16) []).getD 6 0=12) := by
  let Q (t : Nat) := rows.getD (b+t) []
  let a (t i : Nat) := (Q t).getD i 0
  let c (t k : Nat) := highCarry (b+t) (Q t) k
  change (Q 16).take 5=[17,p,q,r,s] at h16
  change (Q 17).take 4=[10,7,6,4] at h17
  change c 17 4=0 at h174
  change (Q 18).take 6=[1,15,12,8,A,B] at h18
  change A=12 ∧ B=12 ∧
    (Q 17).take 6=[10,7,6,4,6,6] ∧
    c 17 5=0 ∧ c 17 6=0 ∧
    (a 16 5=3 ∨ a 16 5=12) ∧ (a 16 6=3 ∨ a 16 6=12)
  have hbcap : b+18<240 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have hlen (t : Nat) (ht : t≤18) : (Q t).length=width :=
    (caps_head_data width rows hc (b+t)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left ht b) hbcap)).source_length
  have room (t n : Nat) (ht : t≤18) (hn : n<7) : n<(Q t).length := by
    rw [hlen t ht]
    exact Nat.lt_of_lt_of_le hn hw7
  have p16six : (Q 16).take 6=[17,p,q,r,s,a 16 5] := by
    rw [take_succ_getD (Q 16) 5
      (room 16 5 (by decide) (by decide)),h16] <;> rfl
  have p16seven : (Q 16).take 7=[17,p,q,r,s,a 16 5,a 16 6] := by
    rw [take_succ_getD (Q 16) 6
      (room 16 6 (by decide) (by decide)),p16six] <;> rfl
  have p17five : (Q 17).take 5=[10,7,6,4,a 17 4] := by
    rw [take_succ_getD (Q 17) 4
      (room 17 4 (by decide) (by decide)),h17] <;> rfl
  have p17six : (Q 17).take 6=[10,7,6,4,a 17 4,a 17 5] := by
    rw [take_succ_getD (Q 17) 5
      (room 17 5 (by decide) (by decide)),p17five] <;> rfl
  have p18five : (Q 18).take 5=[1,15,12,8,A] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 5) h18
  have p18six : (Q 18).take 6=[1,15,12,8,A,B] := h18
  have e17five := caps_window_partial_edge width rows hc b hb
    17 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤7) hw7)
  change partialEdgeB 17 ((Q 17).take 5) ((Q 18).take 5) (c 17 5)=true at e17five
  rw [p17five,p18five] at e17five
  have g17five := partial_bounds _ _ _ _ e17five
  have out17five := stationary_output 17 _ _ _ (by decide) e17five
  have eq17five := congrArg (fun P : List Nat => P.getD 4 0) out17five
  change (a 17 4)%10+(a 17 4+c 17 5)%10=A at eq17five
  have step17four := high_carry_step (b+17) (Q 17) 4
    (room 17 4 (by decide) (by decide))
  change c 17 4=(a 17 4+c 17 5)/10 at step17four
  have e17six := caps_window_partial_edge width rows hc b hb
    17 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤7) hw7)
  change partialEdgeB 17 ((Q 17).take 6) ((Q 18).take 6) (c 17 6)=true at e17six
  rw [p17six,p18six] at e17six
  have g17six := partial_bounds _ _ _ _ e17six
  have out17six := stationary_output 17 _ _ _ (by decide) e17six
  have eq17six := congrArg (fun P : List Nat => P.getD 5 0) out17six
  change (a 17 5+(a 17 4)/10)%10+(a 17 5+c 17 6)%10=B at eq17six
  have step17five := high_carry_step (b+17) (Q 17) 5
    (room 17 5 (by decide) (by decide))
  change c 17 5=(a 17 5+c 17 6)/10 at step17five
  have e16six := caps_window_partial_edge width rows hc b hb
    16 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤7) hw7)
  change partialEdgeB 16 ((Q 16).take 6) ((Q 17).take 5) (c 16 6)=true at e16six
  rw [p16six,p17five] at e16six
  have g16six := partial_bounds _ _ _ _ e16six
  have out16six := moving_output 16 _ _ _ (by decide) e16six
  have eq16six := congrArg (fun P : List Nat => P.getD 4 0) out16six
  change (a 16 5+(s+(r+(q+(p+1)/10)/10)/10)/10)%10+
    (s+(a 16 5+c 16 6)/10)%10=a 17 4 at eq16six
  have e16seven := caps_window_partial_edge width rows hc b hb
    16 (by decide) 7 (by decide) (Nat.le_trans (by decide : 7≤7) hw7)
  change partialEdgeB 16 ((Q 16).take 7) ((Q 17).take 6) (c 16 7)=true at e16seven
  rw [p16seven,p17six] at e16seven
  have g16seven := partial_bounds _ _ _ _ e16seven
  have out16seven := moving_output 16 _ _ _ (by decide) e16seven
  have eq16seven := congrArg (fun P : List Nat => P.getD 5 0) out16seven
  change (a 16 6+(a 16 5+(s+(r+(q+(p+1)/10)/10)/10)/10)/10)%10+
    (a 16 5+(a 16 6+c 16 7)/10)%10=a 17 5 at eq16seven
  have carryfour : (r+(q+(p+1)/10)/10)/10≤1 := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      rcases hr with rfl | rfl <;> decide
  have stablefive := (retainedLowTail% carry_stable_below_nine) s ((r+(q+(p+1)/10)/10)/10)
    (by rcases hs with rfl | rfl <;> decide) carryfour
  rw [stablefive] at eq16six
  have fifth17lower := (retainedLowTail% three_twelve_output_lower)
    s (a 16 5) (c 16 6) (s/10) (a 17 4)
    hs (g16six.1 (a 16 5) (by simp)) g16six.2 eq16six
  have fifth17domain := (retainedLowTail% phase19_zero_three_twelve_lowzero)
    (a 17 4) (c 17 5) A (g17five.1 (a 17 4) (by simp)) g17five.2 hA
    (step17four.symm.trans h174) eq17five
  have fifth17fixed : a 17 4=6 ∧ c 17 5=0 ∧ A=12 := by
    rcases fifth17domain with one | six
    · exact False.elim ((by decide : ¬ (2≤1))
        (by simpa only [one.1] using fifth17lower))
    · exact six
  have sixth16 := (retainedLowTail% phase18_three_twelve_to_six)
    s (a 16 5) (c 16 6) hs (g16six.1 (a 16 5) (by simp)) g16six.2
    (by simpa only [fifth17fixed.1] using eq16six)
  have sixth17lower := (retainedLowTail% three_twelve_output_lower)
    (a 16 5) (a 16 6) (c 16 7)
    ((a 16 5+(s+(r+(q+(p+1)/10)/10)/10)/10)/10) (a 17 5)
    sixth16 (g16seven.1 (a 16 6) (by simp)) g16seven.2 eq16seven
  have sixth17domain := (retainedLowTail% phase19_zero_three_twelve_lowzero)
    (a 17 5) (c 17 6) B (g17six.1 (a 17 5) (by simp)) g17six.2 hB
    (step17five.symm.trans fifth17fixed.2.1)
    (by simpa only [fifth17fixed.1] using eq17six)
  have sixth17fixed : a 17 5=6 ∧ c 17 6=0 ∧ B=12 := by
    rcases sixth17domain with one | six
    · exact False.elim ((by decide : ¬ (2≤1))
        (by simpa only [one.1] using sixth17lower))
    · exact six
  have carryfive : s/10≤1 := by rcases hs with rfl | rfl <;> decide
  have stablesix := (retainedLowTail% carry_stable_below_nine) (a 16 5) (s/10)
    (by rcases sixth16 with h | h <;> rw [h] <;> decide) carryfive
  have eq16sevenfixed := eq16seven
  rw [stablefive,stablesix,sixth17fixed.1] at eq16sevenfixed
  have seventh16 := (retainedLowTail% phase18_three_twelve_to_six)
    (a 16 5) (a 16 6) (c 16 7)
    sixth16 (g16seven.1 (a 16 6) (by simp)) g16seven.2 eq16sevenfixed
  exact ⟨fifth17fixed.2.2,sixth17fixed.2.2,
    by simpa only [fifth17fixed.1,sixth17fixed.1] using p17six,
    fifth17fixed.2.1,sixth17fixed.2.1,sixth16,seventh16⟩

#print axioms caps_phase16_low_first_six

end W20ScalarT240.Terminal16LowFirstSix
