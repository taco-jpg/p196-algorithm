import P196.W20ScalarT240.Terminal57SevenFourthFifthActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal57SevenFourthFifth
open ColumnNormalization Terminal76Boundary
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem phase58 (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+58-1=base+57 ∧
    (base+57+1)%240=base+58 ∧ (base+58+1)%240=base+59 ∧
    clock (base+58-1)=0 ∧ advance (base+58-1)≠1 ∧
    clock (base+58)=1 ∧ advance (base+58)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- Generic actual58 prefix trap; the preceding row is the same caps row57. -/
theorem caps_phase58_fifteen_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+58) []).take 5=[16,18,14,15,9])
    (h58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0)
    (h59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0) : False := by
  have hw5 : 5≤width := caps_width_five width rows hc
  obtain ⟨prev,nextA,nextB,clockA,advanceA,clockB,advanceB⟩ := phase58 base hb
  have edgeA0 := actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide))
  have edgeB0 := actual_edge width rows hc (base+58) (phase_lt base 58 hb (by decide))
  have edgeA : edgeB width (base+58-1) (rows.getD (base+57) [])
      (rows.getD (base+58) [])=true := by
    simpa only [prev,nextA] using edgeA0
  have edgeB' : edgeB width (base+58) (rows.getD (base+58) [])
      (rows.getD (base+59) [])=true := by
    simpa only [nextB] using edgeB0
  have ports := edge_ports width (base+58) _ _ edgeB'
  have lowB : lowCarryAt (rows.getD (base+58) [])
      (leftLow (base+58) (cut (base+58))) 5=1 := by
    change (norm ((rows.getD (base+58) []).take 5)
      (leftLow (base+58) (cut (base+58)))).2=1
    rw [hentry]
    rcases hb with rfl | rfl | rfl <;> decide
  have value : (rows.getD (base+58) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) hentry
  have digit : highDigitAt (rows.getD (base+58) []) (scalarCarry (base+58)) 4=9 := by
    rw [highDigitAt_eq _ _ 4
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)]
    change ((rows.getD (base+58) []).getD 4 0+
      highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5)%10=9
    rw [value,h58]
  have highC : highCarryAt (rows.getD (base+59) [])
      (scalarCarry ((base+58+1)%240)) 5=0 := by
    simpa only [nextB] using h59
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+58)
    (rows.getD (base+57) []) (rows.getD (base+58) []) (rows.getD (base+59) [])
    edgeA edgeB' clockA advanceA clockB advanceB 5 (by decide) hw5 lowB h58 highC digit

private theorem filtered_rows (z a b c : Nat) (q58 q59 q60 q61 : List Nat)
    (p : Profile z a b c q58 q59 q60 q61) (hb : b≤1) (hc : c≤1)
    (nozero : q58=[16,18,14,15,9] → ¬(b=0 ∧ c=0)) :
    q61.getD 3 0∈[6,7,8] := by
  rcases p with p | p
  · rcases p with ⟨_z,_a,e58,_e59,_e60,e61⟩
    have nz := nozero e58
    rw [e61]
    change 5+2*b+c∈[6,7,8]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · rcases p with ⟨_z,_a,_e58,_e59,_e60,e61⟩
    rw [e61]
    change 7+c∈[6,7,8]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

theorem caps_phase57_seven_fourth_later_fourth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 4=[8,9,7,7]) :
    (rows.getD (base+61) []).getD 3 0∈[6,7,8] := by
  obtain ⟨z,a,b,c,d,p⟩ := caps_phase57_seven_fourth_fifth_profile width rows hc base hb hentry
  have nozero : row58 z a=[16,18,14,15,9] → ¬(b.val=0 ∧ c.val=0) := by
    intro eq zero
    exact caps_phase58_fifteen_nine_zero_excluded width rows hc base hb
      (p.q58.trans eq) (p.bcut.symm.trans zero.1) (p.ccut.symm.trans zero.2)
  have out := filtered_rows _ _ _ _ _ _ _ _ p.scalar
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt) nozero
  have value := take_value _ _ 4 3 (by decide) p.q61
  rw [value]
  exact out

private theorem later_pairs
    (r a c h : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Terminal61SixFourFourth.Profile r a c h q62 q63 q64 q65)
    (hr : r∈[6,7,8]) : (r,h)∈[(6,0),(7,1),(8,1)] := by
  rcases p with p | p | p | p | p | p
  all_goals
    have hh := p.2.2.1
    rcases p.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp_all

theorem caps_phase57_seven_fourth_late_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 4=[8,9,7,7]) :
    ((rows.getD (base+61) []).getD 3 0,
      highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3)∈
      [(6,0),(7,1),(8,1)] := by
  obtain ⟨z,a,b,c,d,p⟩ := caps_phase57_seven_fourth_fifth_profile width rows hc base hb hentry
  obtain ⟨r,A,B,C,D,later⟩ := p.later61
  have cover := caps_phase57_seven_fourth_later_fourth_cover width rows hc base hb hentry
  have hr : r.val∈[6,7,8] := by
    rw [later.rval]
    exact cover
  simpa only [later.rval] using later_pairs _ _ _ _ _ _ _ _ later.scalar hr

private theorem width_five (width : Nat) (hw5 : 5≤width) (hn6 : ¬6≤width) :
    width=5 := by omega

private theorem high_at_five (q : List Nat) (inward : Nat) (hlen : q.length=5) :
    highCarryAt q inward 5=inward := by
  change (norm (q.drop 5).reverse inward).2=inward
  rw [←hlen,List.drop_length]
  rfl

private theorem boundary_not_pairs (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (scalar (base+57),scalarCarry (base+57))∉[(9,1),(10,0),(14,1)] := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase57_seven_fourth_width_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 4=[8,9,7,7]) : 6≤width := by
  by_cases hw6 : 6≤width
  · exact hw6
  · have hw5 := width_five width (caps_width_five width rows hc) hw6
    have selected := caps_phase57_seven_fourth_fifth_pairs width rows hc base hb hentry
    have tail := caps_scalar_tail width rows hc (base+57) (phase_lt base 57 hb (by decide))
    have value : (rows.getD (base+57) []).getD 4 0=scalar (base+57) := by
      simpa only [tailDigit,hw5] using tail
    have ports := edge_ports width (base+57) _ _
      (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
    have ending : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=
        scalarCarry (base+57) :=
      high_at_five _ _ (ports.1.trans hw5)
    rw [value,ending] at selected
    exact False.elim (boundary_not_pairs base hb selected)

#print axioms caps_phase58_fifteen_nine_zero_excluded
#print axioms caps_phase57_seven_fourth_later_fourth_cover
#print axioms caps_phase57_seven_fourth_late_pairs
#print axioms caps_phase57_seven_fourth_width_six
end W20ScalarT240.Terminal57SevenFourthFifth
