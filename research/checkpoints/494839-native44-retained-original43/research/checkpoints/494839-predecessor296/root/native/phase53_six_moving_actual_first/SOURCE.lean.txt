import P196.W20ScalarT240.Terminal53SixMovingAlgebra
import P196.W20ScalarT240.Terminal53CarryDomain
import P196.W20ScalarT240.Terminal57SevenThirdActual
import P196.W20ScalarT240.Terminal57FourthActual
import P196.W20ScalarT240.Terminal56MovingTrapActual

namespace W20ScalarT240.Terminal53SixMoving
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤57) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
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

private theorem base_index (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ k : Fin 3, base=80*k.val := by
  rcases hb with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega


private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

/-- Only the exterior checker is transported; the omitted suffix and scalar
inlet remain at the original time. Moving phase64 crops two cells to one. -/


private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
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


private theorem actual_cut3
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 4≤width)
    (p : List Nat) (hp : (rows.getD t []).take 4=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 4) :
    highCarryAt (rows.getD t []) (scalarCarry t) 3=(p.getD 3 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 3<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<4) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 3 =
        ((rows.getD t []).getD 3 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 4)/10 :=
      highCarryAt_eq _ _ 3 hi
    _ = (p.getD 3 0+a.val)/10 := by
      rw [take_value _ _ 4 3 (by decide) hp,←ha]

/-- Whole original53 pair(10,6) exclusion, with no added width or carry premise. -/
theorem caps_phase53_ten_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,6]) : False := by
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  let value := (rows.getD (base+53) []).getD 3 0
  have q53raw : (rows.getD (base+53) []).take 4=[12,10,6,value] := by
    rw [take_succ_getD _ 3
      (by rw [ports53.1]; exact Nat.lt_of_lt_of_le (by decide : 3<4) hw),hentry]
    rfl
  have bound : value≤18 := ports53.2.2.1 value
    (List.mem_of_mem_take (by rw [q53raw]; simp))
  let x : Fin 19 := ⟨value,Nat.lt_succ_of_le bound⟩
  have q53 : (rows.getD (base+53) []).take 4=[12,10,6,x.val] := q53raw
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 4 (by decide) hw 4 (by decide)
  have q54 : (rows.getD (base+54) []).take 4=row54 x a := by
    change (rows.getD (base+54) []).take 4=
      (step 53 ((rows.getD (base+53) []).take 4) a.val).take 4 at out53
    simpa only [q53,row54] using out53
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw 4 (by decide)
  have q55 : (rows.getD (base+55) []).take 4=row55 x a b := by
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) b.val).take 4 at out54
    simpa only [q54,row55] using out54
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 4 (by decide) hw 4 (by decide)
  have q56 : (rows.getD (base+56) []).take 4=row56 x a b c := by
    change (rows.getD (base+56) []).take 4=
      (step 55 ((rows.getD (base+55) []).take 4) c.val).take 4 at out55
    simpa only [q55,row56] using out55
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw 3 (by decide)
  have q57 : (rows.getD (base+57) []).take 3=row57 x a b c d := by
    change (rows.getD (base+57) []).take 3=
      (step 56 ((rows.getD (base+56) []).take 4) d.val).take 3 at out56
    simpa only [q56,row57] using out56
  obtain ⟨lap,hlap⟩ := base_index base hb
  have time53 : 53+80*lap.val=base+53 := by omega
  have time55 : 55+80*lap.val=base+55 := by omega
  have time56 : 56+80*lap.val=base+56 := by omega
  have history := OuterThird53Ports.caps_high_port_history width rows
    (Nat.le_trans (by decide : 3≤4) hw) hc lap
  rw [time53,time55,time56] at history
  change OuterThird53Ports.CarryHistory ((rows.getD (base+53) []).getD 2 0)
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3) at history
  have third53 : (rows.getD (base+53) []).getD 2 0=6 :=
    take_value _ _ 3 2 (by decide) hentry
  rw [third53] at history
  have gates : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=1 ∧
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=1 := by
    simpa [OuterThird53Ports.CarryHistory] using history
  have link53 := actual_cut3 width rows hc _ (phase_lt base 53 hb (by decide)) hw _ q53 a acut
  have link55 := actual_cut3 width rows hc _ (phase_lt base 55 hb (by decide)) hw _ q55 c ccut
  have gate53 : (x.val+a.val)/10=1 := link53.symm.trans gates.1
  have gate55 : ((row55 x a b).getD 3 0+c.val)/10=1 := link55.symm.trans gates.2
  have checked := certificate x a b c d gate53 gate55
  have crop57 : (rows.getD (base+57) []).take 2=(row57 x a b c d).take 2 := by
    simpa only [List.take_take] using congrArg (List.take 2) q57
  have pair57 : (rows.getD (base+57) []).take 2=[8,7] := crop57.trans checked.1
  have values := (Terminal57SevenThird.caps_phase57_seven_selected_values
    width rows hc base hb pair57).1
  rw [take_value _ _ 3 2 (by decide) q57] at values
  have selected := checked.2 values
  have fixed57 : (rows.getD (base+57) []).take 3=[8,7,4] := q57.trans selected.2
  have third57 : (rows.getD (base+57) []).getD 2 0=4 :=
    take_value _ _ 3 2 (by decide) fixed57
  have future := Terminal57Fourth.caps_phase57_seven_fourth_selected width rows hc base hb fixed57
  rcases selected.1 with zero | nine
  · exact Terminal56MovingTrap.caps_phase56_moving_fourth_excluded
      width rows hc base hb 0 (q56.trans zero) third57 future.1 future.2.1
  · exact Terminal56MovingTrap.caps_phase56_moving_fourth_excluded
      width rows hc base hb 1 (q56.trans nine) third57 future.1 future.2.1

private theorem take_three (q : List Nat) (h : 3≤q.length) :
    q.take 3=[q.getD 0 0,q.getD 1 0,q.getD 2 0] := by
  cases q with
  | nil => simp at h
  | cons a q =>
    cases q with
    | nil => simp at h
    | cons b q =>
      cases q with
      | nil => simp at h
      | cons c q => rfl

theorem caps_phase53_third_ne_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+53) []).getD 2 0≠6 := by
  intro six
  have member := Terminal53CarryDomain.caps_phase53_pair_domain width rows hc base hb
  rw [six] at member
  have second : (rows.getD (base+53) []).getD 1 0=10 := by
    simpa [Terminal53CarryDomain.pairDomain] using member
  have domain : headDomain (base+53)=[12] := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head := caps_head_domain width rows hc (base+53) (phase_lt base 53 hb (by decide))
  rw [domain] at head
  have first : (rows.getD (base+53) []).getD 0 0=12 := by
    simpa only [headDigit,List.mem_singleton] using head
  have ports := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  have hw := caps_width_five width rows hc
  have entry := take_three (rows.getD (base+53) []) (by rw [ports.1]; omega)
  rw [first,second,six] at entry
  exact caps_phase53_ten_six_excluded width rows hc base hb entry

#print axioms caps_phase53_ten_six_excluded
#print axioms caps_phase53_third_ne_six
end W20ScalarT240.Terminal53SixMoving
