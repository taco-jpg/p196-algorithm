import P196.W20ScalarT240.Terminal56SixSixteenSixthSourceActual
import P196.W20ScalarT240.Terminal54FourteenNineZero

namespace W20ScalarT240.Terminal56SixSixteenEightClosed
open ColumnNormalization Terminal56SixSixteenSixthSource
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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem high_values_cut (u h : Nat)
    (hu : u∈[11,12,13,15,16,17]) (hh : h≤1) : (u+h)/10=1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The original16 low candidate meets the actual shifted54 dual obstruction. -/
theorem caps_phase56_six_sixteen_sixth_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) : False := by
  obtain ⟨j,x,a,b,c,p⟩ :=
    caps_phase56_six_sixteen_source_sixth_profile width rows hc base hb h56 hvalue
  have selection8 : Selection j.val x.val a.val 8 := by
    simpa only [h8] using p.selection
  have value56 := take_value _ _ 6 5 (by decide) p.q56
  have image8 : (row56 j x a b c).getD 5 0=8 := value56.symm.trans h8
  have ports := eight_ports j x a b c selection8 image8
  have actual14 : (rows.getD (base+54) []).getD 4 0=14 :=
    (take_value _ _ 6 4 (by decide) p.q54).trans ports.1
  have actual9 : (rows.getD (base+54) []).getD 5 0=9 :=
    (take_value _ _ 6 5 (by decide) p.q54).trans ports.2.1
  have actual54 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6=0 :=
    p.bcut.symm.trans ports.2.2.1
  have actual55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0 :=
    p.ccut.symm.trans ports.2.2.2
  obtain ⟨u,y,t,A,B,C,D,E,F,G,H,future⟩ := p.prior
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) future.width_seven
  exact Terminal54FourteenNineZero.caps_phase54_fourteen_nine_zero_excluded
    width rows hc base hb hw6 actual14 actual9 actual54 actual55

theorem caps_phase56_six_sixteen_six_sixths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    (rows.getD (base+56) []).getD 5 0∈[11,12,13,15,16,17] := by
  have values := caps_phase56_six_sixteen_seven_sixths width rows hc base hb h56 hvalue
  have hnot : (rows.getD (base+56) []).getD 5 0≠8 :=
    fun h8 => caps_phase56_six_sixteen_sixth_eight_excluded
      width rows hc base hb h56 hvalue h8
  simpa only [List.mem_cons,List.not_mem_nil,or_false,hnot,false_or] using values

/-- All six surviving actual sixth entries force the original cut5 to one. -/
theorem caps_phase56_six_sixteen_cut_five_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5=1 := by
  have values := caps_phase56_six_sixteen_six_sixths width rows hc base hb h56 hvalue
  obtain ⟨j,x,a,b,c,p⟩ :=
    caps_phase56_six_sixteen_source_sixth_profile width rows hc base hb h56 hvalue
  obtain ⟨u,y,t,A,B,C,D,E,F,G,H,future⟩ := p.prior
  have edge := actual_edge width rows hc (base+56) (phase_lt base 56 hb (by decide))
  have ports := edge_ports width (base+56) _ _ edge
  have index : 5<(rows.getD (base+56) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<7) future.width_seven
  have link := highCarryAt_eq (rows.getD (base+56) []) (scalarCarry (base+56)) 5 index
  exact link.trans (high_values_cut _ _ values (ports.2.2.2.2.1 6))

#print axioms caps_phase56_six_sixteen_sixth_eight_excluded
#print axioms caps_phase56_six_sixteen_six_sixths
#print axioms caps_phase56_six_sixteen_cut_five_one
end W20ScalarT240.Terminal56SixSixteenEightClosed
