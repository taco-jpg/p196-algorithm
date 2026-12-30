import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenthActual
import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.MovingColumnTrap
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate
open Terminal76Boundary ActualPrefixForward
open Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal56SixSixteenSixteenTwoEightTenth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

private theorem value_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s i : Nat) (hs : s≤69) : X rows base s i≤18 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  exact getD_bound _ i ports.2.2.1

private theorem high_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s i : Nat) (hs : s≤69) : H rows base s i≤1 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  exact ports.2.2.2.2.1 i

private theorem extend_observed
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s n : Nat) (hs : s≤69) (hw : n+1≤width)
    (p : List Nat) (hp : (Q rows base s).take n=p) :
    (Q rows base s).take (n+1)=p ++ [X rows base s n] := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have index : n<(Q rows base s).length := by rw [ports.1]; omega
  rw [take_succ_getD _ n index,hp]

private theorem step_observed
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    (Q rows base (s+1)).take r=
      (step s ((Q rows base s).take k) (H rows base s k)).take r := by
  obtain ⟨a,acut,out⟩ := actual_forward width rows hc base hb s hs k hk hkw r hr
  change (Q rows base (s+1)).take r=
    (step s ((Q rows base s).take k) a.val).take r at out
  rw [acut] at out
  exact out

private theorem high_recurrence
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s i : Nat) (hs : s≤69) (hw : i<width) :
    H rows base s i=(X rows base s i+H rows base s (i+1))/10 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have index : i<(Q rows base s).length := by rw [ports.1]; exact hw
  exact highCarryAt_eq _ _ i index

theorem caps_shifted58_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (entry : (Q rows base 58).take 9=[16,18,14,17,9,5,11,17,9])
    (cut58 : H rows base 58 9=0) (cut59 : H rows base 59 9=0) : False := by
  have facts57 := phase_facts base 57 hb (by decide)
  have facts58 := phase_facts base 58 hb (by decide)
  have edge58 : edgeB width (base+58) (Q rows base 58) (Q rows base 59)=true := by
    simpa only [facts58.2.1] using actual_edge width rows hc (base+58) facts58.1
  have edge57 : edgeB width (base+58-1) (Q rows base 57) (Q rows base 58)=true := by
    have time : base+58-1=base+57 := by omega
    rw [time]
    simpa only [facts57.2.1] using actual_edge width rows hc (base+57) facts57.1
  have ports := edge_ports width (base+58) _ _ edge58
  have index7 : 7<(Q rows base 58).length := by rw [ports.1]; omega
  have index8 : 8<(Q rows base 58).length := by rw [ports.1]; omega
  have value7 : X rows base 58 7=17 := take_value _ _ 9 7 (by decide) entry
  have value8 : X rows base 58 8=9 := take_value _ _ 9 8 (by decide) entry
  have bound7 := ports.2.2.2.1 7
  have low8 := lowCarryAt_succ (Q rows base 58) (leftLow (base+58) (cut (base+58))) 7 index7
  have low9 := lowCarryAt_succ (Q rows base 58) (leftLow (base+58) (cut (base+58))) 8 index8
  change L rows base 58 8=(X rows base 58 7+L rows base 58 7)/10 at low8
  change L rows base 58 9=(X rows base 58 8+L rows base 58 8)/10 at low9
  change L rows base 58 7≤1 at bound7
  rw [value7] at low8
  rw [value8] at low9
  have low : L rows base 58 9=1 := by omega
  have previous : highDigitAt (Q rows base 58) (scalarCarry (base+58)) 8=9 := by
    rw [highDigitAt_eq _ _ 8 index8,value8,cut58]
  have clock57 : clock (base+58-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance57 : advance (base+58-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock58 : clock (base+58)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance58 : advance (base+58)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+58)
    (Q rows base 57) (Q rows base 58) (Q rows base 59)
    edge57 edge58 clock57 advance57 clock58 advance58 9 (by decide) hw
    low cut58 (by simpa only [facts58.2.1] using cut59) previous

theorem caps_moving60_nine_link
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (entry59 : (Q rows base 59).take 9=[15,16,14,13,7,15,7,10,9])
    (entry60 : (Q rows base 60).take 9=[11,14,10,7,16,10,16,0,9])
    (cut59 : H rows base 59 9=0) :
    H rows base 60 9+H rows base 61 8=1 := by
  have facts59 := phase_facts base 59 hb (by decide)
  have facts60 := phase_facts base 60 hb (by decide)
  have edge60 : edgeB width (base+60) (Q rows base 60) (Q rows base 61)=true := by
    simpa only [facts60.2.1] using actual_edge width rows hc (base+60) facts60.1
  have edge59 : edgeB width (base+60-1) (Q rows base 59) (Q rows base 60)=true := by
    have time : base+60-1=base+59 := by omega
    rw [time]
    simpa only [facts59.2.1] using actual_edge width rows hc (base+59) facts59.1
  have ports59 := edge_ports width (base+60-1) _ _ edge59
  have ports60 := edge_ports width (base+60) _ _ edge60
  have index59 : 8<(Q rows base 59).length := by rw [ports59.1]; omega
  have index60 : 8<(Q rows base 60).length := by rw [ports60.1]; omega
  have value59_7 : X rows base 59 7=10 := take_value _ _ 9 7 (by decide) entry59
  have value59_8 : X rows base 59 8=9 := take_value _ _ 9 8 (by decide) entry59
  have value60_7 : X rows base 60 7=0 := take_value _ _ 9 7 (by decide) entry60
  have value60_8 : X rows base 60 8=9 := take_value _ _ 9 8 (by decide) entry60
  have bound59 : L rows base 59 7≤1 := by
    have ports := edge_ports width (base+59) _ _
      (actual_edge width rows hc _ facts59.1)
    exact ports.2.2.2.1 7
  have bound60 : L rows base 60 7≤1 := ports60.2.2.2.1 7
  have low59_8 := lowCarryAt_succ (Q rows base 59) (leftLow (base+59) (cut (base+59))) 7 (by omega)
  have low59_9 := lowCarryAt_succ (Q rows base 59) (leftLow (base+59) (cut (base+59))) 8 index59
  have low60_8 := lowCarryAt_succ (Q rows base 60) (leftLow (base+60) (cut (base+60))) 7 (by omega)
  have low60_9 := lowCarryAt_succ (Q rows base 60) (leftLow (base+60) (cut (base+60))) 8 index60
  change L rows base 59 8=(X rows base 59 7+L rows base 59 7)/10 at low59_8
  change L rows base 59 9=(X rows base 59 8+L rows base 59 8)/10 at low59_9
  change L rows base 60 8=(X rows base 60 7+L rows base 60 7)/10 at low60_8
  change L rows base 60 9=(X rows base 60 8+L rows base 60 8)/10 at low60_9
  rw [value59_7] at low59_8
  rw [value59_8] at low59_9
  rw [value60_7] at low60_8
  rw [value60_8] at low60_9
  have lowA : L rows base 59 9=1 := by omega
  have lowB : L rows base 60 9=0 := by omega
  have h60 := high_bound width rows hc base hb 60 9 (by decide)
  have h61 := high_bound width rows hc base hb 61 8 (by decide)
  have clock59 : clock (base+60-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance59 : advance (base+60-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock60 : clock (base+60)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance60 : advance (base+60)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  by_cases b0 : H rows base 60 9=0
  · have c1 : H rows base 61 8=1 := by
      by_cases c0 : H rows base 61 8=0
      · have previous : highDigitAt (Q rows base 60) (scalarCarry (base+60)) 8=9 := by
          rw [highDigitAt_eq _ _ 8 index60,value60_8,b0]
        have time : base+60-1=base+59 := by omega
        exact False.elim (MovingColumnDeadEnds.moving_no_low_dead_end width (base+60)
          (Q rows base 59) (Q rows base 60) (Q rows base 61)
          edge59 edge60 clock59 advance59 clock60 advance60 9 (by decide) hw
          (by simpa only [time] using lowA) (by simpa only [time] using cut59)
          lowB b0 (by simpa only [facts60.2.1] using c0) previous)
      · omega
    omega
  · have b1 : H rows base 60 9=1 := by omega
    have c0 : H rows base 61 8=0 := by
      by_cases zero : H rows base 61 8=0
      · exact zero
      · have c1 : H rows base 61 8=1 := by omega
        have previous : highDigitAt (Q rows base 60) (scalarCarry (base+60)) 8=0 := by
          rw [highDigitAt_eq _ _ 8 index60,value60_8,b1]
        exact False.elim (MovingColumnTrap.moving_no_trap width (base+60)
          (Q rows base 59) (Q rows base 60) (Q rows base 61)
          edge59 edge60 clock59 advance59 clock60 advance60 9 (by decide) hw
          lowB b1 (by simpa only [facts60.2.1] using c1) previous)
    omega

theorem caps_shifted66_last_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (entry : (Q rows base 66).take 6=[11,6,18,0,18,9])
    (cut66 : H rows base 66 6=0) (cut67 : H rows base 67 6=0) : False := by
  have facts65 := phase_facts base 65 hb (by decide)
  have facts66 := phase_facts base 66 hb (by decide)
  have edge66 : edgeB width (base+66) (Q rows base 66) (Q rows base 67)=true := by
    simpa only [facts66.2.1] using actual_edge width rows hc (base+66) facts66.1
  have edge65 : edgeB width (base+66-1) (Q rows base 65) (Q rows base 66)=true := by
    have time : base+66-1=base+65 := by omega
    rw [time]
    simpa only [facts65.2.1] using actual_edge width rows hc (base+65) facts65.1
  have ports := edge_ports width (base+66) _ _ edge66
  have index4 : 4<(Q rows base 66).length := by rw [ports.1]; omega
  have index5 : 5<(Q rows base 66).length := by rw [ports.1]; omega
  have value4 : X rows base 66 4=18 := take_value
    (Q rows base 66) [11,6,18,0,18,9] 6 4 (by decide) entry
  have value5 : X rows base 66 5=9 := take_value
    (Q rows base 66) [11,6,18,0,18,9] 6 5 (by decide) entry
  have bound4 : L rows base 66 4≤1 := ports.2.2.2.1 4
  have low5 := lowCarryAt_succ (Q rows base 66) (leftLow (base+66) (cut (base+66))) 4 index4
  have low6 := lowCarryAt_succ (Q rows base 66) (leftLow (base+66) (cut (base+66))) 5 index5
  change L rows base 66 5=(X rows base 66 4+L rows base 66 4)/10 at low5
  change L rows base 66 6=(X rows base 66 5+L rows base 66 5)/10 at low6
  rw [value4] at low5
  rw [value5] at low6
  have low : L rows base 66 6=1 := by omega
  have previous : highDigitAt (Q rows base 66) (scalarCarry (base+66)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 index5,value5,cut66]
  have clock65 : clock (base+66-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance65 : advance (base+66-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock66 : clock (base+66)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance66 : advance (base+66)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+66)
    (Q rows base 65) (Q rows base 66) (Q rows base 67)
    edge65 edge66 clock65 advance65 clock66 advance66 6 (by decide) hw
    low cut66 (by simpa only [facts66.2.1] using cut67) previous

structure Small65Profile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal65ThirteenEightTenEightHigh.ActualProfile rows base
  q65 : (Q rows base 65).take 6=[5,13,8,10,8,X rows base 65 5]
  rows66 : ∃ i : Fin 3, ∃ a b c d : Fin 2,
    9+i.val=X rows base 65 5 ∧
    a.val=H rows base 65 6 ∧ b.val=H rows base 66 6 ∧
    c.val=H rows base 67 6 ∧ d.val=H rows base 68 6 ∧
    (Q rows base 66).take 6=row66 i a ∧
    (Q rows base 67).take 6=row67 i a b ∧
    (Q rows base 68).take 6=row68 i a b c ∧
    (Q rows base 69).take 5=row69 i a b c d
  image65 : (Q rows base 66).take 6=
    (step 65 ((Q rows base 65).take 6) (H rows base 65 6)).take 6
  image66 : (Q rows base 67).take 6=
    (step 66 ((Q rows base 66).take 6) (H rows base 66 6)).take 6
  image67 : (Q rows base 68).take 6=
    (step 67 ((Q rows base 67).take 6) (H rows base 67 6)).take 6
  image68 : (Q rows base 69).take 5=
    (step 68 ((Q rows base 68).take 6) (H rows base 68 6)).take 5
  q66 : (Q rows base 66).take 6=[11,6,18,0,18,X rows base 66 5]
  q67 : (Q rows base 67).take 6=[11,8,15,9,9,X rows base 67 5]
  q68 : (Q rows base 68).take 6=[3,18,10,9,9,X rows base 68 5]
  q69 : (Q rows base 69).take 5=[12,10,1,0,X rows base 69 4]
  raw : Raw65Port (X rows base 65 5)
    (H rows base 65 6) (H rows base 66 6) (H rows base 67 6) (H rows base 68 6)
    (X rows base 66 5) (X rows base 67 5) (X rows base 68 5) (X rows base 69 4)
  selected : Small65Port (X rows base 65 5)
    (H rows base 65 6) (H rows base 66 6) (H rows base 67 6) (H rows base 68 6)
    (X rows base 66 5) (X rows base 67 5) (X rows base 68 5) (X rows base 69 4)
  carry69 : H rows base 69 4=(X rows base 69 4+H rows base 69 5)/10

theorem caps_small65_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (i : Fin 3) (entry : (Q rows base 65).take 6=[5,13,8,10,8,9+i.val]) :
    Small65Profile rows base := by
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  have size := congrArg List.length entry
  simp only [List.length_take,List.length_cons,List.length_nil,ports65.1] at size
  have hw6 : 6≤width := by omega
  have entry5 : (Q rows base 65).take 5=[5,13,8,10,8] := by
    have h := congrArg (List.take 5) entry
    simpa only [List.take_take] using h
  have prior := Terminal65ThirteenEightTenEightHigh.caps_phase65_thirteen_eight_ten_eight_profile
    width rows hc base hb entry5
  let a : Fin 2 := ⟨H rows base 65 6,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 65 6 (by decide))⟩
  let b : Fin 2 := ⟨H rows base 66 6,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 66 6 (by decide))⟩
  let c : Fin 2 := ⟨H rows base 67 6,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 67 6 (by decide))⟩
  let d : Fin 2 := ⟨H rows base 68 6,Nat.lt_succ_of_le
    (high_bound width rows hc base hb 68 6 (by decide))⟩
  have image65 := step_observed width rows hc base hb 65 (by decide) 6
    (by decide) hw6 6 (by decide)
  have image66 := step_observed width rows hc base hb 66 (by decide) 6
    (by decide) hw6 6 (by decide)
  have image67 := step_observed width rows hc base hb 67 (by decide) 6
    (by decide) hw6 6 (by decide)
  have image68 := step_observed width rows hc base hb 68 (by decide) 6
    (by decide) hw6 5 (by decide)
  have q66 : (Q rows base 66).take 6=row66 i a := by
    rw [entry] at image65
    exact image65
  have q67 : (Q rows base 67).take 6=row67 i a b := by
    rw [q66] at image66
    exact image66
  have q68 : (Q rows base 68).take 6=row68 i a b c := by
    rw [q67] at image67
    exact image67
  have q69 : (Q rows base 69).take 5=row69 i a b c d := by
    rw [q68] at image68
    exact image68
  have value65 : X rows base 65 5=9+i.val :=
    take_value (Q rows base 65) [5,13,8,10,8,9+i.val] 6 5 (by decide) entry
  have value67 : X rows base 67 5=(row67 i a b).getD 5 0 :=
    take_value (Q rows base 67) (row67 i a b) 6 5 (by decide) q67
  have value68 : X rows base 68 5=(row68 i a b c).getD 5 0 :=
    take_value (Q rows base 68) (row68 i a b c) 6 5 (by decide) q68
  have cut65 : H rows base 65 5=1 := prior.cut65_five
  have cut67 : H rows base 67 5=0 := prior.cut67_five
  have cut68 : H rows base 68 5=1 := prior.cut68_five
  have gate65 := high_recurrence width rows hc base hb 65 5 (by decide) (by omega)
  have gate67 := high_recurrence width rows hc base hb 67 5 (by decide) (by omega)
  have gate68 := high_recurrence width rows hc base hb 68 5 (by decide) (by omega)
  rw [cut65,value65] at gate65
  rw [cut67,value67] at gate67
  rw [cut68,value68] at gate68
  have certificate := small65_raw i a b c d gate65.symm gate67.symm gate68.symm
  have value66 : X rows base 66 5=(row66 i a).getD 5 0 :=
    take_value (Q rows base 66) (row66 i a) 6 5 (by decide) q66
  have value69 : X rows base 69 4=(row69 i a b c d).getD 4 0 :=
    take_value (Q rows base 69) (row69 i a b c d) 5 4 (by decide) q69
  have prefix66 : (Q rows base 66).take 5=[11,6,18,0,18] := by
    simpa only [List.take_take] using
      (congrArg (List.take 5) q66).trans certificate.2.1
  have prefix67 : (Q rows base 67).take 5=[11,8,15,9,9] := by
    simpa only [List.take_take] using
      (congrArg (List.take 5) q67).trans certificate.2.2.1
  have prefix68 : (Q rows base 68).take 5=[3,18,10,9,9] := by
    simpa only [List.take_take] using
      (congrArg (List.take 5) q68).trans certificate.2.2.2.1
  have prefix69 : (Q rows base 69).take 4=[12,10,1,0] := by
    simpa only [List.take_take] using
      (congrArg (List.take 4) q69).trans certificate.2.2.2.2
  have literal66 := extend_observed width rows hc base hb 66 (by decide) 5
    hw6 [11,6,18,0,18] prefix66
  change (Q rows base 66).take 6=[11,6,18,0,18,X rows base 66 5] at literal66
  have literal67 := extend_observed width rows hc base hb 67 (by decide) 5
    hw6 [11,8,15,9,9] prefix67
  change (Q rows base 67).take 6=[11,8,15,9,9,X rows base 67 5] at literal67
  have literal68 := extend_observed width rows hc base hb 68 (by decide) 5
    hw6 [3,18,10,9,9] prefix68
  change (Q rows base 68).take 6=[3,18,10,9,9,X rows base 68 5] at literal68
  have literal69 := extend_observed width rows hc base hb 69 (by decide) 4
    (by omega) [12,10,1,0] prefix69
  change (Q rows base 69).take 5=[12,10,1,0,X rows base 69 4] at literal69
  have raw : Raw65Port (X rows base 65 5)
      (H rows base 65 6) (H rows base 66 6) (H rows base 67 6) (H rows base 68 6)
      (X rows base 66 5) (X rows base 67 5) (X rows base 68 5) (X rows base 69 4) := by
    have h := certificate.1
    rw [←value65,←value66,←value67,←value68,←value69] at h
    exact h
  have selected := small65_refine _ _ _ _ _ _ _ _ _
    (high_bound width rows hc base hb 67 6 (by decide)) raw (by
      intro u9 b0 c0
      have entry66 : (Q rows base 66).take 6=[11,6,18,0,18,9] := by
        rw [u9] at literal66
        exact literal66
      exact caps_shifted66_last_nine_excluded width rows hc base hb hw6 entry66 b0 c0)
  refine ⟨prior,?_,?_,?_,?_,?_,?_,literal66,literal67,literal68,literal69,
    raw,selected,?_⟩
  · rw [value65]
    exact entry
  · exact ⟨i,a,b,c,d,value65.symm,rfl,rfl,rfl,rfl,q66,q67,q68,q69⟩
  · exact step_observed width rows hc base hb 65 (by decide) 6
      (by decide) hw6 6 (by decide)
  · exact step_observed width rows hc base hb 66 (by decide) 6
      (by decide) hw6 6 (by decide)
  · exact step_observed width rows hc base hb 67 (by decide) 6
      (by decide) hw6 6 (by decide)
  · exact step_observed width rows hc base hb 68 (by decide) 6
      (by decide) hw6 5 (by decide)
  · exact high_recurrence width rows hc base hb 69 4 (by decide) (by omega)

structure Late61Profile (rows : List (List Nat)) (base : Nat) : Prop where
  q60 : (Q rows base 60).take 9=[11,14,10,7,16,10,16,0,X rows base 60 8]
  q61 : (Q rows base 61).take 8=[7,6,8,14,8,8,7,X rows base 61 7]
  image59 : (Q rows base 60).take 9=
    (step 59 ((Q rows base 59).take 9) (H rows base 59 9)).take 9
  image60 : (Q rows base 61).take 8=
    (step 60 ((Q rows base 60).take 9) (H rows base 60 9)).take 8
  next60 : X rows base 60 8=ninth60 (X rows base 59 8) (H rows base 59 9)
  next61 : X rows base 61 7=eighth61 (X rows base 60 8) (H rows base 60 9)
  fourteen_port : X rows base 57 8=14 →
    H rows base 58 9=0 → H rows base 59 9=1
  fifteen_port : X rows base 57 8=15 →
    H rows base 60 9+H rows base 61 8=1 ∧
      X rows base 61 7=9+H rows base 60 9 ∧ H rows base 61 7=1

theorem caps_late61_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Terminal56SixSixteenSixteenTwoEightTenth.OriginalProfile width rows base) :
    Late61Profile rows base := by
  have hw11 := p.width_eleven
  have value60_7 : X rows base 60 7=0 := by
    have h57 := p.forward.cut57_eight
    rcases p.prior.later with h | h
    · omega
    · exact h.2.2.2.2
  have q60_8 := extend_observed width rows hc base hb 60 (by decide) 7
    (by omega) [11,14,10,7,16,10,16] p.prior.boundary.q60
  change (Q rows base 60).take 8=[11,14,10,7,16,10,16,X rows base 60 7] at q60_8
  rw [value60_7] at q60_8
  have q60 := extend_observed width rows hc base hb 60 (by decide) 8
    (by omega) [11,14,10,7,16,10,16,0] q60_8
  change (Q rows base 60).take 9=[11,14,10,7,16,10,16,0,X rows base 60 8] at q60
  have q61 := extend_observed width rows hc base hb 61 (by decide) 7
    (by omega) [7,6,8,14,8,8,7] p.prior.boundary.q61
  change (Q rows base 61).take 8=[7,6,8,14,8,8,7,X rows base 61 7] at q61
  have image59 := step_observed width rows hc base hb 59 (by decide) 9
    (by decide) (by omega) 9 (by decide)
  have image60 := step_observed width rows hc base hb 60 (by decide) 9
    (by decide) (by omega) 8 (by decide)
  have next60 : X rows base 60 8=ninth60 (X rows base 59 8) (H rows base 59 9) := by
    have h := take_value (Q rows base 60)
      ((step 59 ((Q rows base 59).take 9) (H rows base 59 9)).take 9)
      9 8 (by decide) image59
    rw [p.forward.q59,ninth60_image] at h
    exact h
  have next61 : X rows base 61 7=eighth61 (X rows base 60 8) (H rows base 60 9) := by
    have h := take_value (Q rows base 61)
      ((step 60 ((Q rows base 60).take 9) (H rows base 60 9)).take 8)
      8 7 (by decide) image60
    rw [q60,eighth61_image] at h
    exact h
  refine ⟨q60,q61,image59,image60,next60,next61,?_,?_⟩
  · intro fourteen zero
    have value58 : X rows base 58 8=9 := by
      have selected := p.forward.selected
      simp only [Terminal56SixSixteenSixteenTwoEightTenth.SourcePort] at selected
      omega
    have entry58 : (Q rows base 58).take 9=[16,18,14,17,9,5,11,17,9] := by
      have out := p.forward.q58
      rw [value58] at out
      exact out
    have bound := high_bound width rows hc base hb 59 9 (by decide)
    by_cases h0 : H rows base 59 9=0
    · exact False.elim (caps_shifted58_nine_excluded width rows hc base hb (by omega)
        entry58 zero h0)
    · omega
  · intro fifteen
    have retained : X rows base 59 8=9 ∧ H rows base 59 9=0 := by
      have selected := p.forward.selected
      simp only [Terminal56SixSixteenSixteenTwoEightTenth.SourcePort] at selected
      omega
    have value60 : X rows base 60 8=9 := by
      rw [retained.1,retained.2] at next60
      exact next60
    have entry59 : (Q rows base 59).take 9=[15,16,14,13,7,15,7,10,9] := by
      have out := p.forward.q59
      rw [retained.1] at out
      exact out
    have entry60 : (Q rows base 60).take 9=[11,14,10,7,16,10,16,0,9] := by
      rw [value60] at q60
      exact q60
    have linked := caps_moving60_nine_link width rows hc base hb (by omega)
      entry59 entry60 retained.2
    let d : Fin 2 := ⟨H rows base 60 9,Nat.lt_succ_of_le
      (high_bound width rows hc base hb 60 9 (by decide))⟩
    let h : Fin 2 := ⟨H rows base 61 8,Nat.lt_succ_of_le
      (high_bound width rows hc base hb 61 8 (by decide))⟩
    have scalar := fifteen_late d h linked
    have output : X rows base 61 7=9+H rows base 60 9 := by
      rw [value60] at next61
      exact next61.trans scalar.2.1
    have recurrence := high_recurrence width rows hc base hb 61 7 (by decide) (by omega)
    have actual_cut : H rows base 61 7=1 := by
      rw [output] at recurrence
      exact recurrence.trans scalar.2.2
    exact ⟨linked,output,actual_cut⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEightTenth.OriginalProfile width rows base
  late : Late61Profile rows base
  small65 : Small65Profile rows base
  future_port :
    (H rows base 61 7=0 ∧ H rows base 63 7=1 ∧
      H rows base 65 6=1 ∧ X rows base 65 5=9) ∨
    (H rows base 61 7=1 ∧ H rows base 63 7=0 ∧
      H rows base 65 6=0 ∧ X rows base 65 5=10)

theorem caps_phase56_six_sixteen_sixteen_two_eight_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (hSixteen : (Q rows base 56).getD 5 0=16)
    (hTwo : (Q rows base 55).getD 6 0=2)
    (hEight : (Q rows base 61).getD 5 0=8) :
    OriginalProfile width rows base := by
  have prior := caps_phase56_six_sixteen_sixteen_two_eight_tenth_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  have late := caps_late61_profile width rows hc base hb prior
  let future : Terminal56SixSixteenSixteenTwoEightFuture.OriginalProfile width rows base :=
    prior.prior.prior
  obtain ⟨k,u,v,w,z,a,b,c,d,e,column⟩ := future.column
  have values : X rows base 65 5=9 ∨ X rows base 65 5=10 ∨ X rows base 65 5=11 := by
    have h := future.sixth65
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
  let i : Fin 3 := ⟨X rows base 65 5-9,by omega⟩
  have ival : 9+i.val=X rows base 65 5 := by
    change 9+(X rows base 65 5-9)=X rows base 65 5
    omega
  have entry65 : (Q rows base 65).take 6=[5,13,8,10,8,9+i.val] := by
    have out := column.q65
    change (Q rows base 65).take 6=[5,13,8,10,8,z.val] at out
    rw [column.zval,←ival] at out
    exact out
  have small65 := caps_small65_profile width rows hc base hb i entry65
  have kseven : k.val=7 := column.kval.trans future.seventh61
  have oldport : Terminal56SixSixteenSixteenTwoEightFuture.Port 7
      (H rows base 61 7) (H rows base 63 7) (H rows base 65 6) (X rows base 65 5) := by
    have h := column.selected
    rw [kseven,column.acut,column.ccut,column.ecut,column.zval] at h
    exact h
  have joined := future65_join (H rows base 61 7) (H rows base 63 7)
    (H rows base 65 6) (X rows base 65 5) (H rows base 66 6)
    (H rows base 67 6) (H rows base 68 6)
    (X rows base 66 5) (X rows base 67 5) (X rows base 68 5) (X rows base 69 4)
    oldport small65.selected
  exact ⟨prior,late,small65,joined⟩

theorem caps_phase56_six_sixteen_sixteen_two_eight_late_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (hSixteen : (Q rows base 56).getD 5 0=16)
    (hTwo : (Q rows base 55).getD 6 0=2)
    (hEight : (Q rows base 61).getD 5 0=8) :
    X rows base 65 5∈[9,10] ∧
    X rows base 69 4∈[0,9] ∧
    (Q rows base 69).take 5=[12,10,1,0,X rows base 69 4] ∧
    ((H rows base 61 7=0 ∧ H rows base 63 7=1 ∧
      H rows base 65 6=1 ∧ X rows base 65 5=9) ∨
     (H rows base 61 7=1 ∧ H rows base 63 7=0 ∧
      H rows base 65 6=0 ∧ X rows base 65 5=10)) ∧
    (X rows base 57 8=15 → X rows base 65 5=10 ∧ X rows base 69 4=0) ∧
    (X rows base 65 5=9 →
      X rows base 53 9=4 ∧ H rows base 54 10=0 ∧ H rows base 55 10=1) := by
  have p := caps_phase56_six_sixteen_sixteen_two_eight_late_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  have values := small65_values _ _ _ _ _ _ _ _ _ p.small65.selected
  refine ⟨values.1,values.2.1,p.small65.q69,p.future_port,?_,?_⟩
  · intro fifteen
    have high := (p.late.fifteen_port fifteen).2.2
    have port := p.future_port
    have ten : X rows base 65 5=10 := by omega
    exact ⟨ten,values.2.2 ten⟩
  · intro nine
    have port := p.future_port
    have low : H rows base 61 7=0 := by omega
    have notFifteen : X rows base 57 8≠15 := by
      intro fifteen
      have high := (p.late.fifteen_port fifteen).2.2
      omega
    have selected := p.prior.forward.selected
    simp only [Terminal56SixSixteenSixteenTwoEightTenth.SourcePort] at selected
    omega

#print axioms caps_shifted66_last_nine_excluded
#print axioms caps_small65_profile
#print axioms caps_shifted58_nine_excluded
#print axioms caps_moving60_nine_link
#print axioms caps_late61_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_late_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_late_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate
