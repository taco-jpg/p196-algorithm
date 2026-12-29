import P196.W20ScalarT240.Terminal56FourMovingTrapAlgebra
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.MovingColumnTrap
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.Terminal57FourthActual

namespace W20ScalarT240.Terminal56FourMovingTrap
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤57) : base+s<240 := by omega

private theorem next_index (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤56) :
    (base+s+1)%240=base+(s+1) := by omega

private theorem advance_base (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    advance (base+s)=advance s := by
  have hm : (base+s)%4=s%4 := by omega
  simp only [advance,hm]

private theorem shifted_checker (base s : Nat) (q z : List Nat) (c : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z c=partialEdgeB s q z c := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z c (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z c hs

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

/-- The prefix checker is shifted; the scalar inlet and omitted suffix are
retained at the original phase base+s. -/
private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤56) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ c : Fin 2,
      c.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        (step s ((rows.getD (base+s) []).take k) c.val).take r := by
  have ht := phase_lt base s hb (Nat.le_trans hs (by decide))
  have edge := actual_edge width rows hc (base+s) ht
  have prefixEdge := edge_partial_prefix width (base+s)
    (rows.getD (base+s) []) (rows.getD ((base+s+1)%240) []) k edge ht hk hkw
  rw [next_index base s hb hs,advance_base base s hb] at prefixEdge
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at prefixEdge
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have forward := partial_edge_forward s _ _ inward prefixEdge
  refine ⟨⟨inward,Nat.lt_succ_of_le forward.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) forward.2
  simpa only [step,List.take_take,Nat.min_eq_left hr] using cropped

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

/-- The complete selected source prefix, actual suffix carry, and moving
destination prefix belong to the same actual edge56. Width5 is internal. -/
theorem caps_phase56_moving_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 4=[14,12,4,0])
    (hthird : (rows.getD (base+57) []).getD 2 0=4)
    (hlower : 10≤(rows.getD (base+57) []).getD 3 0) :
    (rows.getD (base+56) []).take 5=[14,12,4,0,9] ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5=1 ∧
    (rows.getD (base+57) []).take 4=[8,7,4,10] := by
  have hw : 5≤width := caps_width_five width rows hc
  have ports := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (phase_lt base 56 hb (by decide)))
  let value := (rows.getD (base+56) []).getD 4 0
  have q56raw : (rows.getD (base+56) []).take 5=[14,12,4,0,value] := by
    calc
      _ = (rows.getD (base+56) []).take 4 ++ [value] :=
        take_succ_getD _ 4 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [14,12,4,0,value] :=
        congrArg (fun q : List Nat => q ++ [value]) h56
  have bound : value≤18 := ports.2.2.1 value
    (List.mem_of_mem_take (by rw [q56raw]; simp))
  let x : Fin 19 := ⟨value,Nat.lt_succ_of_le bound⟩
  have q56 : (rows.getD (base+56) []).take 5=[14,12,4,0,x.val] := q56raw
  obtain ⟨e,ecut,image⟩ := actual_forward width rows hc base hb
    56 (by decide) 5 (by decide) hw 4 (by decide)
  have q57 : (rows.getD (base+57) []).take 4=row57 x e := by
    change (rows.getD (base+57) []).take 4=
      (step 56 ((rows.getD (base+56) []).take 5) e.val).take 4 at image
    rw [q56] at image
    exact image
  have third57 := take_value _ _ 4 2 (by decide) q57
  have fourth57 := take_value _ _ 4 3 (by decide) q57
  have third : (row57 x e).getD 2 0=4 := third57.symm.trans hthird
  have lower : 10≤(row57 x e).getD 3 0 := by
    rw [←fourth57]
    exact hlower
  obtain ⟨x9,e1,fixed57⟩ := certificate x e third lower
  have fixed56 : (rows.getD (base+56) []).take 5=[14,12,4,0,9] := by
    simpa only [x9] using q56
  exact ⟨fixed56,ecut.symm.trans e1,q57.trans fixed57⟩

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+56)-1=base+55 ∧ (base+55+1)%240=base+56 ∧
    (base+56+1)%240=base+57 ∧ base+55<240 ∧ base+56<240 ∧
    clock ((base+56)-1)=0 ∧ advance ((base+56)-1)≠1 ∧
    clock (base+56)=1 ∧ advance (base+56)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem actual_trap
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q56 : (rows.getD (base+56) []).take 5=[14,12,4,0,9])
    (cut56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5=1)
    (cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) :
    False := by
  have hw : 5≤width := caps_width_five width rows hc
  obtain ⟨prev,next55,next56,lt55,lt56,clockA,advanceA,clockB,advanceB⟩ :=
    moving_phases base hb
  have edgeA0 := actual_edge width rows hc (base+55) lt55
  have edgeA : edgeB width ((base+56)-1) (rows.getD (base+55) [])
      (rows.getD (base+56) [])=true := by
    simpa only [prev,next55] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+56) lt56
  have edgeB' : edgeB width (base+56) (rows.getD (base+56) [])
      (rows.getD (base+57) [])=true := by
    simpa only [next56] using edgeB0
  have lo : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 5=0 := by
    change (norm ((rows.getD (base+56) []).take 5)
      (leftLow (base+56) (cut (base+56)))).2=0
    rw [q56]
    exact low_prefix_exit _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+56) _ _ edgeB'
  have value56 : (rows.getD (base+56) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q56
  have prevB : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=0 := by
    rw [highDigitAt_eq _ _ 4 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+56) []).getD 4 0+
      highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5)%10=0
    rw [value56,cut56]
  have nextCut : highCarryAt (rows.getD (base+57) [])
      (scalarCarry ((base+56+1)%240)) (5-1)=1 := by
    simpa only [next56] using cut57
  exact MovingColumnTrap.moving_no_trap width (base+56)
    (rows.getD (base+55) []) (rows.getD (base+56) []) (rows.getD (base+57) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    5 (by decide) hw lo cut56 nextCut prevB

/-- No phase57 future selector is assumed implicitly: its needed lower bound
and conditional cut are explicit, on the original row57. -/
theorem caps_phase56_moving_fourth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 4=[14,12,4,0])
    (hthird : (rows.getD (base+57) []).getD 2 0=4)
    (hlower : 10≤(rows.getD (base+57) []).getD 3 0)
    (hten : (rows.getD (base+57) []).getD 3 0=10 →
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) : False := by
  obtain ⟨q56,cut56,q57⟩ :=
    caps_phase56_moving_selected width rows hc base hb h56 hthird hlower
  have fourth57 : (rows.getD (base+57) []).getD 3 0=10 :=
    take_value _ _ 4 3 (by decide) q57
  exact actual_trap width rows hc base hb q56 cut56 (hten fourth57)

/-- The accepted phase57 fourth selector supplies both future gates. -/
theorem caps_phase56_four_zero_from_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 4=[14,12,4,0])
    (h57 : (rows.getD (base+57) []).take 3=[8,7,4]) : False := by
  have future := Terminal57Fourth.caps_phase57_seven_fourth_selected
    width rows hc base hb h57
  have third : (rows.getD (base+57) []).getD 2 0=4 :=
    take_value _ _ 3 2 (by decide) h57
  exact caps_phase56_moving_fourth_excluded width rows hc base hb h56
    third future.1 future.2.1

#print axioms caps_phase56_moving_selected
#print axioms caps_phase56_moving_fourth_excluded
#print axioms caps_phase56_four_zero_from_seven
end W20ScalarT240.Terminal56FourMovingTrap

