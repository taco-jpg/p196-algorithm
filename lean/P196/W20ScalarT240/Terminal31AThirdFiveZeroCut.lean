import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.Terminal31AThirdBackwardHistory
import P196.W20ScalarT240.Terminal31TenNineThirteenAThirdSeventhHistory

/-!
The original A3 seventh5 case must have actualH23(7)=1.
Its SAME original22 seventh is9, with lowCarry at depth7 equal1
and highCarry at depth7 equal0. ActualH23(7)=0 would contradict
the existing nonadvancing clock-one nine-tail theorem at actual22.
All three independent offsets and the physical edge are retained.
No stationary-nine theorem is applied to odd23.
Four complete helper blocks are unchanged. Source only; native pending.
-/
namespace W20ScalarT240.Terminal31AThirdFiveZeroCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem phase22_fifteen_to_five (Z c : Nat)
    (hZ : Z≤18) (hc : c≤1)
    (he : (Z+1)%10+(15+(Z+c)/10)%10=5) :
    Z=9 ∧ c=0 := by
  have bits : (Z+c)/10=0 ∨ (Z+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

theorem caps_phase31_ten_nine_thirteen_A_third_five_requires_high_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11])
    (five : (rows.getD (b+23) []).getD 6 0=5) :
    highCarry (b+23) (rows.getD (b+23) []) 7=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 23 6=5 at five
  change c 23 7=1
  have history :=
    Terminal31TenNineThirteenAThirdSeventhHistory.caps_phase31_ten_nine_thirteen_A_third_seventh_history
      width rows hc b hb h31 h27 h25
  have backward :=
    Terminal31AThirdBackwardHistory.caps_phase31_ten_nine_thirteen_A_third_backward_history
      width rows hc b hb h31 h27 h25
  have hw8 : 8≤width := backward.1
  have p22six : (Q 22).take 6=[18,11,6,13,16,15] := backward.2.2.2.2.1
  have p23six : (Q 23).take 6=[16,11,8,10,11,13] := history.2.1
  have len22 : (Q 22).length=width :=
    (caps_head_data width rows hc (b+22) (by omega)).source_length
  have len23 : (Q 23).length=width :=
    (caps_head_data width rows hc (b+23) (by omega)).source_length
  have p22seven : (Q 22).take 7=[18,11,6,13,16,15,a 22 6] := by
    rw [take_succ_getD (Q 22) 6 (by omega),p22six] <;> rfl
  have p23seven : (Q 23).take 7=[16,11,8,10,11,13,5] := by
    rw [take_succ_getD (Q 23) 6 (by omega),p23six]
    change [16,11,8,10,11,13]++[a 23 6]=_
    rw [five] <;> rfl
  have e22seven := caps_window_partial_edge width rows hc b hb
    22 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 7) ((Q 23).take 7) (c 22 7)=true at e22seven
  rw [p22seven,p23seven] at e22seven
  have g22seven := partial_bounds _ _ _ _ e22seven
  have out22seven := stationary_output 22 _ _ _ (by decide) e22seven
  have eq22seven := congrArg (fun P : List Nat => P.getD 6 0) out22seven
  change (a 22 6+1)%10+(15+(a 22 6+c 22 7)/10)%10=5 at eq22seven
  have forced := phase22_fifteen_to_five (a 22 6) (c 22 7)
    (g22seven.1 _ (by simp)) g22seven.2 eq22seven
  rw [forced.1] at p22seven
  have low22 : lowCarry (b+22) (Q 22) 7=1 := by
    unfold lowCarry
    rw [p22seven]
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have physical := caps_edge width rows hc (b+22) (by omega)
  have next : (b+22+1)%240=b+23 := by omega
  rw [next] at physical
  have clock22 : clock (b+22)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have advance22 : advance (b+22)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have nonzero : c 23 7≠0 := by
    intro zero
    exact StationaryNineTail.stationary_nine_tail_impossible
      width (b+22) (b+23) (Q 22) (Q 23) 7
      physical clock22 advance22 (by decide) (by omega)
      forced.1 low22 forced.2 zero
  have e23seven := caps_window_partial_edge width rows hc b hb
    23 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 23 ((Q 23).take 7) ((Q 24).take 7) (c 23 7)=true at e23seven
  have bound := (partial_bounds _ _ _ _ e23seven).2
  omega

end W20ScalarT240.Terminal31AThirdFiveZeroCut
