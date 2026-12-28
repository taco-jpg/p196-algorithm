import P196.W20ScalarT240.Terminal17SixteenSeventhClosed
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal17SixteenHighReturn
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem bit_one (x : Nat) (hx : x≤1) (hn : x≠0) : x=1 := by omega

private theorem prefix_low (l : Nat) (hl : l≤1) :
    (norm [6,7,9,11,12,9,9] l).2=1 ∧
    (norm [12,15,9,3,5,9,9] l).2=0 := by
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem caps_phase20_nine_nine_cut_six_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q19 : (rows.getD (base+19) []).take 7=[6,7,9,11,12,9,9])
    (q20 : (rows.getD (base+20) []).take 7=[12,15,9,3,5,9,9])
    (h19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=0)
    (h20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7=0) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1 := by
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have length7 : 7≤(rows.getD (base+20) []).length := by
    have size := congrArg List.length q20
    simp only [List.length_take,List.length_cons,List.length_nil] at size
    omega
  have hw : 7≤width := by simpa only [ports20.1] using length7
  have low19 : lowCarryAt (rows.getD (base+19) [])
      (leftLow (base+19) (cut (base+19))) 7=1 := by
    change (norm ((rows.getD (base+19) []).take 7)
      (leftLow (base+19) (cut (base+19)))).2=1
    rw [q19]
    exact (prefix_low _ (leftLow_le_one _ _)).1
  have low20 : lowCarryAt (rows.getD (base+20) [])
      (leftLow (base+20) (cut (base+20))) 7=0 := by
    change (norm ((rows.getD (base+20) []).take 7)
      (leftLow (base+20) (cut (base+20)))).2=0
    rw [q20]
    exact (prefix_low _ (leftLow_le_one _ _)).2
  have value20 : (rows.getD (base+20) []).getD 6 0=9 :=
    take_value _ [12,15,9,3,5,9,9] 7 6 (by decide) q20
  have previous : highDigitAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 6=9 := by
    have digit := highDigitAt_eq (rows.getD (base+20) []) (scalarCarry (base+20))
      6 (Nat.lt_of_lt_of_le (by decide : 6<7) length7)
    simpa only [value20,h20] using digit
  apply bit_one _ (ports21.2.2.2.2.1 6)
  intro h21
  rcases hb with rfl | rfl | rfl
  · exact MovingColumnDeadEnds.moving_no_low_dead_end width 20
      (rows.getD 19 []) (rows.getD 20 []) (rows.getD 21 [])
      (actual_edge width rows hc 19 (by decide))
      (actual_edge width rows hc 20 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw low19 h19 low20 h20 h21 previous
  · exact MovingColumnDeadEnds.moving_no_low_dead_end width 100
      (rows.getD 99 []) (rows.getD 100 []) (rows.getD 101 [])
      (actual_edge width rows hc 99 (by decide))
      (actual_edge width rows hc 100 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw low19 h19 low20 h20 h21 previous
  · exact MovingColumnDeadEnds.moving_no_low_dead_end width 180
      (rows.getD 179 []) (rows.getD 180 []) (rows.getD 181 [])
      (actual_edge width rows hc 179 (by decide))
      (actual_edge width rows hc 180 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw low19 h19 low20 h20 h21 previous

private theorem eighteen_first (b : Fin 2) :
    Terminal21EightFourteenSixth.row22 ⟨18,by decide⟩ ⟨1,by decide⟩=
      [18,11,6,18,9,18] ∧
    Terminal21EightFourteenSixth.row23 ⟨18,by decide⟩ ⟨1,by decide⟩ b=
      [16,11,8,15,9,9] := by
  have r22 : Terminal21EightFourteenSixth.row22 ⟨18,by decide⟩ ⟨1,by decide⟩=
      [18,11,6,18,9,18] := rfl
  refine ⟨r22,?_⟩
  unfold Terminal21EightFourteenSixth.row23
  rw [r22]
  have zero : (step 22 [18,11,6,18,9,18] 0).take 6=[16,11,8,15,9,9] := by
    decide +kernel
  have one : (step 22 [18,11,6,18,9,18] 1).take 6=[16,11,8,15,9,9] := by
    decide +kernel
  rcases b with ⟨b,hb⟩
  have bits : b=0 ∨ b=1 := by omega
  rcases bits with rfl | rfl
  · exact zero
  · exact one

private theorem eighteen_last (b : Fin 2) :
    Terminal21EightFourteenSixth.row24 ⟨18,by decide⟩ ⟨1,by decide⟩ b ⟨0,by decide⟩=
      [14,3,18,10,9,9] ∧
    Terminal21EightFourteenSixth.row25 ⟨18,by decide⟩ ⟨1,by decide⟩ b
      ⟨0,by decide⟩ ⟨1,by decide⟩=[8,12,10,1,0] := by
  have r23 := (eighteen_first b).2
  have r24 : Terminal21EightFourteenSixth.row24
      ⟨18,by decide⟩ ⟨1,by decide⟩ b ⟨0,by decide⟩=[14,3,18,10,9,9] := by
    unfold Terminal21EightFourteenSixth.row24
    rw [r23]
    decide +kernel
  refine ⟨r24,?_⟩
  unfold Terminal21EightFourteenSixth.row25
  rw [r24]
  decide +kernel

private theorem nine_zero (x : Nat) (h : (9+x)/10=0) : x=0 := by omega

private theorem nine_one (x : Nat) (hx : x≤1) (h : (9+x)/10=1) : x=1 := by omega

def LateProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  Terminal21EightFourteenSixth.ActualProfile rows base ∧
  highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1 ∧
  highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0 ∧
  highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6=1 ∧
  (rows.getD (base+21) []).take 6=[9,5,13,8,14,18] ∧
  (rows.getD (base+22) []).take 6=[18,11,6,18,9,18] ∧
  (rows.getD (base+23) []).take 6=[16,11,8,15,9,9] ∧
  (rows.getD (base+24) []).take 6=[14,3,18,10,9,9] ∧
  (rows.getD (base+25) []).take 5=[8,12,10,1,0]

private theorem eighteen_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (p : Terminal21EightFourteenSixth.ActualProfile rows base)
    (q21 : (rows.getD (base+21) []).take 6=[9,5,13,8,14,18])
    (h21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1) :
    LateProfile rows base := by
  have retained : Terminal21EightFourteenSixth.ActualProfile rows base := p
  obtain ⟨_earlier,_later,_cut21,_cut22,cut23,cut24,_q21,_q22,_q23,_q24,_q25⟩ := p.1
  obtain ⟨z,a,b,c,d,zval,acut,_bcut,ccut,dcut,_q21six,q22,q23,q24,q25,_lower⟩ := p.2
  have z18 : z.val=18 := zval.trans (take_value _ [9,5,13,8,14,18] 6 5 (by decide) q21)
  have a1 : a.val=1 := acut.trans h21
  have zeq : z=⟨18,by decide⟩ := Fin.ext z18
  have aeq : a=⟨1,by decide⟩ := Fin.ext a1
  have r22 : (rows.getD (base+22) []).take 6=[18,11,6,18,9,18] := by
    simpa only [zeq,aeq,(eighteen_first b).1] using q22
  have r23 : (rows.getD (base+23) []).take 6=[16,11,8,15,9,9] := by
    simpa only [zeq,aeq,(eighteen_first b).2] using q23
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have value23 : (rows.getD (base+23) []).getD 5 0=9 :=
    take_value _ [16,11,8,15,9,9] 6 5 (by decide) r23
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=
      ((rows.getD (base+23) []).getD 5 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6)/10 :=
    highCarryAt_eq _ _ 5 (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  rw [value23,←ccut,cut23] at rec23
  have c0 : c.val=0 := nine_zero _ rec23.symm
  have ceq : c=⟨0,by decide⟩ := Fin.ext c0
  have r24 : (rows.getD (base+24) []).take 6=[14,3,18,10,9,9] := by
    simpa only [zeq,aeq,ceq,(eighteen_last b).1] using q24
  have ports24 := edge_ports width (base+24) _ _
    (actual_edge width rows hc (base+24) (phase_lt base 24 hb (by decide)))
  have value24 : (rows.getD (base+24) []).getD 5 0=9 :=
    take_value _ [14,3,18,10,9,9] 6 5 (by decide) r24
  have rec24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=
      ((rows.getD (base+24) []).getD 5 0+
        highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6)/10 :=
    highCarryAt_eq _ _ 5 (by rw [ports24.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  rw [value24,←dcut,cut24] at rec24
  have d1 : d.val=1 := nine_one _ (Nat.le_of_lt_succ d.isLt) rec24.symm
  have deq : d=⟨1,by decide⟩ := Fin.ext d1
  have r25 : (rows.getD (base+25) []).take 5=[8,12,10,1,0] := by
    simpa only [zeq,aeq,ceq,deq,(eighteen_last b).2] using q25
  exact ⟨retained,h21,ccut.symm.trans c0,dcut.symm.trans d1,q21,r22,r23,r24,r25⟩

private theorem three_not_fourteen (z a : Nat)
    (h : Terminal17SixteenSeventhClosed.ThreePairCover z a) : z≠14 := by
  intro hz
  rcases h with h | h | h <;> omega

private theorem high_entry (r z a b c d : Nat) (q18 q19 q20 q21 : List Nat)
    (h : Terminal17SixteenSeventh.Profile r z a b c d q18 q19 q20 q21)
    (hr : r=1) (hz : z≠14) :
    c=0 ∧ d=0 ∧ q19=[6,7,9,11,12,9,9] ∧
    q20=[12,15,9,3,5,9,9] ∧ q21=[9,5,13,8,14,18] := by
  rcases h with lo | hi
  · have impossible : (0 : Nat)=1 := lo.1.symm.trans hr
    cases impossible
  · rcases hi with ⟨_r1,c0,d0,r20,r21,h⟩
    rcases h with h | h | h
    · exact ⟨c0,d0,h.2.2.2,r20,r21⟩
    · exact False.elim (hz h.1)
    · exact ⟨c0,d0,h.2.2.2,r20,r21⟩

def HighProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  Terminal17SixteenSeventh.ActualProfile rows base ∧
  Terminal17SixteenSeventhClosed.ThreePairCover
    ((rows.getD (base+17) []).getD 6 0)
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7) ∧
  LateProfile rows base

theorem caps_phase17_sixteen_high_seventh_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16])
    (hhigh : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1) :
    HighProfile rows base := by
  have p := Terminal17SixteenSeventhClosed.caps_phase17_sixteen_seventh_refined
    width rows hc base hb hw q17
  have retained : Terminal17SixteenSeventh.ActualProfile rows base := p.1
  have late : Terminal21EightFourteenSixth.ActualProfile rows base := p.1.2.1
  obtain ⟨z,a,b,c,d,zval,acut,_bcut,ccut,dcut,_q17,_q18,_q19,_q20,_q21,selected⟩ := p.1.2.2
  have cover : Terminal17SixteenSeventhClosed.ThreePairCover z.val a.val := by
    simpa only [zval,acut] using p.2
  obtain ⟨c0,d0,r19,r20,r21⟩ :=
    high_entry _ _ _ _ _ _ _ _ _ _ selected hhigh (three_not_fourteen _ _ cover)
  have h21 := caps_phase20_nine_nine_cut_six_one width rows hc base hb
    r19 r20 (ccut.symm.trans c0) (dcut.symm.trans d0)
  exact ⟨retained,p.2,eighteen_return width rows hc base hb
    (Nat.le_trans (by decide) hw) late r21 h21⟩

theorem caps_low11_phase13_seven_eleven_high_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    Terminal13SevenElevenHighSeventh.ActualProfile rows base ∧
    Terminal17SixteenSeventh.ActualProfile rows base ∧
    Terminal17SixteenSeventhClosed.ThreePairCover
      ((rows.getD (base+17) []).getD 6 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7) ∧
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 →
      HighProfile rows base) := by
  have p := Terminal17SixteenSeventhClosed.caps_low11_phase13_seven_eleven_high_seventh_refined
    width rows hc base hb k11 hentry hfifth hsixth hcut
  have q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16] := by
    obtain ⟨_b,_d,_a7,_b7,_b6,_c7,_d7,_q13,_q14,_q15,_q16,q17⟩ := p.1.2
    exact q17
  have hw := Terminal13SevenSixthResidual.caps_low11_phase13_seven_width_seven
    width rows hc base hb k11 hentry hfifth
  exact ⟨p.1,p.2.1,p.2.2,fun hhigh =>
    caps_phase17_sixteen_high_seventh_return width rows hc base hb hw q17 hhigh⟩

#print axioms caps_phase20_nine_nine_cut_six_one
#print axioms caps_phase17_sixteen_high_seventh_return
#print axioms caps_low11_phase13_seven_eleven_high_return
end W20ScalarT240.Terminal17SixteenHighReturn
