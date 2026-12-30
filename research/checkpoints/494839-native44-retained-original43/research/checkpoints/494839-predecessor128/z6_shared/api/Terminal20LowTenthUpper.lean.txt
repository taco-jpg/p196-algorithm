import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport
import P196.W20ScalarT240.Terminal20LowTenthUpperSupport

namespace W20ScalarT240.Terminal20LowTenthUpper
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
open Terminal20LowTenthUpperSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem getD_take_before (Q : List Nat) (n j : Nat)
    (hn : n≤Q.length) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  have hjQ : j<Q.length := Nat.lt_of_lt_of_le hj hn
  have hjT : j<(Q.take n).length := by
    simp only [List.length_take]
    omega
  rw [getD_at (Q.take n) j hjT,getD_at Q j hjQ]
  exact List.getElem_take

theorem caps_low_ninth_tenth_bounds_and_fourteen_sources
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw10 : 10≤width)
    (h18 : (rows.getD (b+18) []).take 9=[1,15,12,8,12,12,17,9,7])
    (h19 : (rows.getD (b+19) []).take 9=[6,7,9,11,11,6,11,7,17])
    (h199 : highCarry (b+19) (rows.getD (b+19) []) 9=1)
    (h20 : (rows.getD (b+20) []).take 9=[12,15,9,3,3,14,2,16,15]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    a 19 9≤17 ∧ a 20 9≤16 ∧ a 21 8≤14 ∧
    (a 21 8=14 →
      a 20 9=8 ∧ c 20 9=0 ∧ a 19 9=13 ∧ c 19 10=1 ∧
      ((a 18 9=6 ∧ c 18 9=0) ∨ (a 18 9=15 ∧ c 18 9=1))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 18).take 9=[1,15,12,8,12,12,17,9,7] at h18
  change (Q 19).take 9=[6,7,9,11,11,6,11,7,17] at h19
  change (Q 20).take 9=[12,15,9,3,3,14,2,16,15] at h20
  change c 19 9=1 at h199
  have hlen (s : Nat) (hs : s≤21) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (by rcases hb with rfl | rfl | rfl <;> omega)).source_length
  have idx (s : Nat) (hs : s≤21) : 9<(Q s).length := by
    rw [hlen s hs]
    exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10
  have p18ten : (Q 18).take 10=[1,15,12,8,12,12,17,9,7,a 18 9] := by
    rw [take_succ_getD (Q 18) 9 (idx 18 (by decide)),h18] <;> rfl
  have p19ten : (Q 19).take 10=[6,7,9,11,11,6,11,7,17,a 19 9] := by
    rw [take_succ_getD (Q 19) 9 (idx 19 (by decide)),h19] <;> rfl
  have p20ten : (Q 20).take 10=[12,15,9,3,3,14,2,16,15,a 20 9] := by
    rw [take_succ_getD (Q 20) 9 (idx 20 (by decide)),h20] <;> rfl
  have e18 := caps_window_partial_edge width rows hc b hb 18 (by decide) 10 (by decide) hw10
  change partialEdgeB 18 ((Q 18).take 10) ((Q 19).take 10) (c 18 10)=true at e18
  rw [p18ten,p19ten] at e18
  have g18 := partial_bounds _ _ _ _ e18
  have eq18 := congrArg (fun K : List Nat => K.getD 9 0)
    (stationary_output 18 _ _ _ (by decide) e18)
  change (a 18 9)%10+(7+(a 18 9+c 18 10)/10)%10=a 19 9 at eq18
  have upper19 : a 19 9≤17 := by
    rw [← eq18]
    exact phase18_after_seven_upper
      ⟨a 18 9,Nat.lt_succ_of_le (g18.1 (a 18 9) (by simp))⟩
      ⟨c 18 10,Nat.lt_succ_of_le g18.2⟩
  have e19 := caps_window_partial_edge width rows hc b hb 19 (by decide) 10 (by decide) hw10
  change partialEdgeB 19 ((Q 19).take 10) ((Q 20).take 10) (c 19 10)=true at e19
  rw [p19ten,p20ten] at e19
  have g19 := partial_bounds _ _ _ _ e19
  have eq19 := congrArg (fun K : List Nat => K.getD 9 0)
    (stationary_output 19 _ _ _ (by decide) e19)
  change (a 19 9+1)%10+(a 19 9+c 19 10)%10=a 20 9 at eq19
  have step19 := high_carry_step (b+19) (Q 19) 9 (idx 19 (by decide))
  change c 19 9=(a 19 9+c 19 10)/10 at step19
  have quotient19 : (a 19 9+c 19 10)/10=1 := step19.symm.trans h199
  have upper20 : a 20 9≤16 := by
    rw [← eq19]
    exact phase19_high_seventeen_upper
      ⟨a 19 9,Nat.lt_succ_of_le upper19⟩
      ⟨c 19 10,Nat.lt_succ_of_le g19.2⟩ quotient19
  have e20 := caps_window_partial_edge width rows hc b hb 20 (by decide) 10 (by decide) hw10
  change partialEdgeB 20 ((Q 20).take 10) ((Q 21).take 9) (c 20 10)=true at e20
  rw [p20ten] at e20
  have g20 := partial_bounds _ _ _ _ e20
  have eq20 := congrArg (fun K : List Nat => K.getD 8 0)
    (moving_output 20 _ _ _ (by decide) e20)
  change (a 20 9+1)%10+(15+(a 20 9+c 20 10)/10)%10=((Q 21).take 9).getD 8 0 at eq20
  rw [getD_take_before (Q 21) 9 8 (by rw [hlen 21 (by decide)]; omega) (by decide)] at eq20
  change (a 20 9+1)%10+(15+(a 20 9+c 20 10)/10)%10=a 21 8 at eq20
  have upper21 : a 21 8≤14 := by
    rw [← eq20]
    exact phase20_after_fifteen_upper
      ⟨a 20 9,Nat.lt_succ_of_le upper20⟩
      ⟨c 20 10,Nat.lt_succ_of_le g20.2⟩
  refine ⟨upper19,upper20,upper21,?_⟩
  intro fourteen
  have a20eight := phase20_fourteen_source_eight
    ⟨a 20 9,Nat.lt_succ_of_le upper20⟩
    ⟨c 20 10,Nat.lt_succ_of_le g20.2⟩ (eq20.trans fourteen)
  change a 20 9=8 at a20eight
  have a19thirteen := phase19_eight_source_thirteen
    ⟨a 19 9,Nat.lt_succ_of_le upper19⟩
    ⟨c 19 10,Nat.lt_succ_of_le g19.2⟩ quotient19 (eq19.trans a20eight)
  change a 19 9=13 ∧ c 19 10=1 at a19thirteen
  have earlier := phase18_thirteen_sources
    ⟨a 18 9,Nat.lt_succ_of_le (g18.1 (a 18 9) (by simp))⟩
    ⟨c 18 10,Nat.lt_succ_of_le g18.2⟩ (eq18.trans a19thirteen.1)
  have step20 := high_carry_step (b+20) (Q 20) 9 (idx 20 (by decide))
  change c 20 9=(a 20 9+c 20 10)/10 at step20
  have h209 : c 20 9=0 := by
    rw [step20,a20eight]
    have hc2010 := g20.2
    omega
  have step18 := high_carry_step (b+18) (Q 18) 9 (idx 18 (by decide))
  change c 18 9=(a 18 9+c 18 10)/10 at step18
  refine ⟨a20eight,h209,a19thirteen.1,a19thirteen.2,?_⟩
  rcases earlier with six | fifteen
  · exact Or.inl ⟨six.1,step18.trans six.2⟩
  · exact Or.inr ⟨fifteen.1,step18.trans fifteen.2⟩

#print axioms caps_low_ninth_tenth_bounds_and_fourteen_sources
end W20ScalarT240.Terminal20LowTenthUpper
