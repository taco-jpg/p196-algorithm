import P196.W20ScalarT240.Terminal65ThirteenEightTenNineClosedAlgebra
import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds

namespace W20ScalarT240.Terminal65ThirteenEightTenNineClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal65ThirteenEightTenFifth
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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

theorem profile_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Fin 19) (a b c d : Fin 2)
    (p : Terminal65ThirteenEightTenFifth.ActualProfile rows base w a b c d)
    (nine : w.val=9) : False := by
  have hw5 : 5≤width := caps_width_five width rows hc
  obtain ⟨v,A,B,C,D,old⟩ := p.prior
  have vTen : v.val=10 :=
    old.trace.wval.trans (take_value _ _ 5 3 (by decide) p.q65)
  have sourcePorts := Terminal65ThirteenNext.eight_source_ports _ _ _ _ old.selected.1
  have A0 : A.val=0 := by
    rcases sourcePorts with good | other
    · rcases good.1 with nine | fourteen <;> omega
    · exact other.2
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 4 hw5 _ p.q65 a p.acut
  have firstW : (w.val+a.val)/10=0 :=
    rec65.symm.trans (old.trace.acut.symm.trans A0)
  have first : (9+a.val)/10=0 := by
    simpa only [nine] using firstW
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 4 hw5 _ p.q67 c p.ccut
  have third : ((row67 w a b).getD 4 0+c.val)/10=0 :=
    rec67.symm.trans (old.trace.ccut.symm.trans old.selected.2.1)
  have eqw : w=(9 : Fin 19) := Fin.ext nine
  have thirdNine : ((row67 (9 : Fin 19) a b).getD 4 0+c.val)/10=0 := by
    simpa only [eqw] using third
  obtain ⟨azero,bzero,czero⟩ := nine_ports a b c first thirdNine
  have eqa : a=(0 : Fin 2) := Fin.ext azero
  have eqb : b=(0 : Fin 2) := Fin.ext bzero
  have q65 : (rows.getD (base+65) []).take 5=[5,13,8,10,9] := by
    simpa only [nine] using p.q65
  have q66 : (rows.getD (base+66) []).take 5=[11,6,18,0,9] := by
    calc
      _=row66 (9 : Fin 19) (0 : Fin 2) := by
        simpa only [eqw,eqa] using p.q66
      _=[11,6,18,0,9] := nine_rows.1
  have fourth65 : (rows.getD (base+65) []).getD 3 0=10 :=
    take_value _ _ 5 3 (by decide) q65
  have fifth65 : (rows.getD (base+65) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q65
  have fourth66 : (rows.getD (base+66) []).getD 3 0=0 :=
    take_value _ _ 5 3 (by decide) q66
  have fifth66 : (rows.getD (base+66) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q66
  have facts65 := phase_facts base 65 hb (by decide)
  have facts66 := phase_facts base 66 hb (by decide)
  have edge65 : edgeB width (base+65) (rows.getD (base+65) [])
      (rows.getD (base+66) [])=true := by
    simpa only [facts65.2.1] using actual_edge width rows hc (base+65) facts65.1
  have edge66 : edgeB width (base+66) (rows.getD (base+66) [])
      (rows.getD (base+67) [])=true := by
    simpa only [facts66.2.1] using actual_edge width rows hc (base+66) facts66.1
  have ports65 := edge_ports width (base+65) _ _ edge65
  have ports66 := edge_ports width (base+66) _ _ edge66
  have index65three : 3<(rows.getD (base+65) []).length := by rw [ports65.1]; omega
  have index65four : 4<(rows.getD (base+65) []).length := by rw [ports65.1]; omega
  have index66three : 3<(rows.getD (base+66) []).length := by rw [ports66.1]; omega
  have index66four : 4<(rows.getD (base+66) []).length := by rw [ports66.1]; omega
  have low65four : lowCarryAt (rows.getD (base+65) [])
      (leftLow (base+65) (cut (base+65))) 4=1 := by
    rw [lowCarryAt_succ _ _ 3 index65three,fourth65]
    have bound := ports65.2.2.2.1 3
    omega
  have low65five : lowCarryAt (rows.getD (base+65) [])
      (leftLow (base+65) (cut (base+65))) 5=1 := by
    rw [lowCarryAt_succ _ _ 4 index65four,fifth65,low65four]
  have low66four : lowCarryAt (rows.getD (base+66) [])
      (leftLow (base+66) (cut (base+66))) 4=0 := by
    rw [lowCarryAt_succ _ _ 3 index66three,fourth66]
    have bound := ports66.2.2.2.1 3
    omega
  have low66five : lowCarryAt (rows.getD (base+66) [])
      (leftLow (base+66) (cut (base+66))) 5=0 := by
    rw [lowCarryAt_succ _ _ 4 index66four,fifth66,low66four]
  have high65 : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=0 :=
    p.acut.symm.trans azero
  have high66 : highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 5=0 :=
    p.bcut.symm.trans bzero
  have high67 : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 5=0 :=
    p.ccut.symm.trans czero
  have previous : highDigitAt (rows.getD (base+66) []) (scalarCarry (base+66)) 4=9 := by
    rw [highDigitAt_eq _ _ 4 index66four,fifth66,high66]
  have time : base+66-1=base+65 := by omega
  have clock65 : clock (base+66-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance65 : advance (base+66-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock66 : clock (base+66)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance66 : advance (base+66)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+66)
    (rows.getD (base+65) []) (rows.getD (base+66) []) (rows.getD (base+67) [])
    (by simpa only [time] using edge65) edge66 clock65 advance65 clock66 advance66
    5 (by decide) hw5
    (by simpa only [time] using low65five)
    (by simpa only [time] using high65)
    low66five high66
    (by simpa only [facts66.2.1] using high67) previous

theorem caps_phase65_thirteen_eight_ten_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,9]) : False := by
  have entry4 : (rows.getD (base+65) []).take 4=[5,13,8,10] := by
    have cropped := congrArg (List.take 4) entry
    simpa only [List.take_take] using cropped
  obtain ⟨w,a,b,c,d,p⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb entry4
  have nine : w.val=9 := p.wval.trans (take_value _ _ 5 4 (by decide) entry)
  exact profile_nine_excluded width rows hc base hb w a b c d p nine

structure RefinedProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal65ThirteenEightTenFifth.ActualProfile rows base w a b c d
  fifth_values : (rows.getD (base+65) []).getD 4 0∈[1,2,3,4,6,7,8]

theorem caps_phase65_thirteen_eight_ten_no_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 4=[5,13,8,10]) :
    RefinedProfile rows base := by
  obtain ⟨w,a,b,c,d,p⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb entry
  have notNine : w.val≠9 := by
    intro nine
    exact profile_nine_excluded width rows hc base hb w a b c d p nine
  have selected := p.selected
  have values : w.val∈[1,2,3,4,6,7,8] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected ⊢
    omega
  exact {
    prior := ⟨w,a,b,c,d,p⟩
    fifth_values := by simpa only [p.wval] using values }

theorem caps_phase65_thirteen_eight_ten_no_nine_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 4=[5,13,8,10]) :
    (rows.getD (base+65) []).getD 4 0∈[1,2,3,4,6,7,8] :=
  (caps_phase65_thirteen_eight_ten_no_nine_profile width rows hc base hb entry).fifth_values

#print axioms profile_nine_excluded
#print axioms caps_phase65_thirteen_eight_ten_nine_excluded
#print axioms caps_phase65_thirteen_eight_ten_no_nine_profile
#print axioms caps_phase65_thirteen_eight_ten_no_nine_values
end W20ScalarT240.Terminal65ThirteenEightTenNineClosed
