from pathlib import Path
W=Path(__file__).resolve().parents[3]
old=(W/'root_pending/checkpoint295/source/P196/W20ScalarT240/Terminal49EightSixFiveActual.lean').read_text()
header='''import P196.W20ScalarT240.Terminal53SixMovingAlgebra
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

'''
header+=old[old.index('private theorem phase_lt'):old.index('private theorem actual_cut4')]
header+=old[old.index('private theorem base_index'):old.index('/-- All eight actual suffix')]
body='''/-- Whole original53 pair(10,6) exclusion, with no added width or carry premise. -/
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
'''
for t,letter,depth in [(53,'a',4),(54,'b',4),(55,'c',4),(56,'d',3)]:
    args='x '+' '.join('abcd'[:t-52])
    body+=f'''  obtain ⟨{letter},{letter}cut,out{t}⟩ := actual_forward width rows hc base hb
    {t} (by decide) 4 (by decide) hw {depth} (by decide)
  have q{t+1} : (rows.getD (base+{t+1}) []).take {depth}=row{t+1} {args} := by
    change (rows.getD (base+{t+1}) []).take {depth}=
      (step {t} ((rows.getD (base+{t}) []).take 4) {letter}.val).take {depth} at out{t}
    simpa only [q{t},row{t+1}] using out{t}
'''
body+='''  obtain ⟨lap,hlap⟩ := base_index base hb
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
'''
out=W/'root_pending/checkpoint296/source/P196/W20ScalarT240/Terminal53SixMovingActual.lean'
assert not out.exists(),'Preserve prior source.'
out.write_text(header+body)
print({'path':str(out),'bytes':len((header+body).encode()),'status':'SOURCE_ONLY_UNINVOKED'})
