import P196.W20ScalarT240.Terminal13SevenTenThirteenFourFiveReturnAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenFourteenNinthActual
import P196.W20ScalarT240.Terminal13LowSevenNine
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal13SevenTenThirteenFourFiveReturn
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤37) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

theorem caps_phase22_eight_opposite
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (eighth21 : (rows.getD (base+21) []).getD 7 0=4)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1)
    (seventh22 : (rows.getD (base+22) []).getD 6 0=14)
    (eighth22 : (rows.getD (base+22) []).getD 7 0=9) :
    highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8+
      highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8=1 := by
  have p21:=edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have p22:=edge_ports width (base+22) _ _
    (actual_edge width rows hc (base+22) (phase_lt base 22 hb (by decide)))
  have p23:=edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have l21:=lowCarryAt_le_one (rows.getD (base+21) [])
    (leftLow (base+21) (cut (base+21))) 7 p21.2.2.1 (leftLow_le_one _ _)
  have low21 : lowCarryAt (rows.getD (base+21) []) (leftLow (base+21) (cut (base+21))) 8=0 := by
    have rr:=lowCarryAt_succ (rows.getD (base+21) []) (leftLow (base+21) (cut (base+21))) 7
      (by rw [p21.1]; omega)
    rw [eighth21] at rr
    omega
  have l22:=lowCarryAt_le_one (rows.getD (base+22) [])
    (leftLow (base+22) (cut (base+22))) 6 p22.2.2.1 (leftLow_le_one _ _)
  have low22seven : lowCarryAt (rows.getD (base+22) []) (leftLow (base+22) (cut (base+22))) 7=1 := by
    have rr:=lowCarryAt_succ (rows.getD (base+22) []) (leftLow (base+22) (cut (base+22))) 6
      (by rw [p22.1]; omega)
    rw [seventh22] at rr
    omega
  have low22 : lowCarryAt (rows.getD (base+22) []) (leftLow (base+22) (cut (base+22))) 8=1 := by
    have rr:=lowCarryAt_succ (rows.getD (base+22) []) (leftLow (base+22) (cut (base+22))) 7
      (by rw [p22.1]; omega)
    rw [eighth22,low22seven] at rr
    exact rr
  have bbound:=highCarryAt_le_one (rows.getD (base+22) []) (scalarCarry (base+22)) 8
    p22.2.2.1 (scalarCarry_le_one _)
  have cbound:=highCarryAt_le_one (rows.getD (base+23) []) (scalarCarry (base+23)) 8
    p23.2.2.1 (scalarCarry_le_one _)
  have pred : (base+22)-1=base+21 := by omega
  have next21 : (base+21+1)%240=base+22 := by have bound:=phase_lt base 22 hb (by decide); omega
  have next22 : (base+22+1)%240=base+23 := by have bound:=phase_lt base 23 hb (by decide); omega
  have edge21 : edgeB width ((base+22)-1) (rows.getD (base+21) []) (rows.getD (base+22) [])=true := by
    rw [pred]
    simpa only [next21] using actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide))
  have edge22 : edgeB width (base+22) (rows.getD (base+22) []) (rows.getD (base+23) [])=true := by
    simpa only [next22] using actual_edge width rows hc (base+22) (phase_lt base 22 hb (by decide))
  have clock21 : clock ((base+22)-1)=0 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance21 : advance ((base+22)-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock22 : clock (base+22)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance22 : advance (base+22)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have different : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8≠
      highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8 := by
    intro same
    have cases : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8=0 ∨
        highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8=1 := by omega
    rcases cases with zero | one
    · have target : highCarryAt (rows.getD (base+23) []) (scalarCarry ((base+22+1)%240)) 8=0 := by
        rw [next22]
        omega
      have previous : highDigitAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7=9 := by
        rw [highDigitAt_eq _ _ 7 (by rw [p22.1]; omega),eighth22,zero]
        rfl
      exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+22)
        (rows.getD (base+21) []) (rows.getD (base+22) []) (rows.getD (base+23) [])
        edge21 edge22 clock21 advance21 clock22 advance22
        8 (by decide) hw low22 zero target previous
    · have source_low : lowCarryAt (rows.getD (base+21) [])
          (leftLow ((base+22)-1) (cut ((base+22)-1))) 8=0 := by
        simpa only [pred] using low21
      have source_high : highCarryAt (rows.getD (base+21) []) (scalarCarry ((base+22)-1)) 8=1 := by
        simpa only [pred] using cut21
      have target : highCarryAt (rows.getD (base+23) []) (scalarCarry ((base+22+1)%240)) 8=1 := by
        rw [next22]
        omega
      have previous : highDigitAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7=0 := by
        rw [highDigitAt_eq _ _ 7 (by rw [p22.1]; omega),eighth22,one]
        rfl
      exact Terminal13LowSevenNine.shifted_no_high_dead_end width (base+22)
        (rows.getD (base+21) []) (rows.getD (base+22) []) (rows.getD (base+23) [])
        edge21 edge22 clock21 advance21 clock22 advance22
        8 (by decide) hw source_low source_high low22 one target previous
  omega

structure ReturnProfile (rows : List (List Nat)) (base : Nat)
    (t : Fin 19) (a b c d e : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenFourteenNinth.LateProfile rows base t a b c
  ports : (t.val=4 ∧ a.val=1) ∨ (t.val=5 ∧ a.val=0)
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8
  ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7
  q24 : (rows.getD (base+24) []).take 8=row24 t.val a.val b.val c.val
  q25 : (rows.getD (base+25) []).take 7=row25 t.val a.val b.val c.val d.val
  opposite : t.val=4 → b.val+c.val=1
  gate25 : ((row25 t.val a.val b.val c.val d.val).getD 6 0+e.val)/10=1
  selected : ReturnCases t.val a.val b.val c.val e.val ((rows.getD (base+25) []).getD 6 0)
  four_rows : t.val=4 →
    (rows.getD (base+24) []).take 8=[14,3,18,5,8,1,17,10] ∧
    (rows.getD (base+25) []).take 7=[8,12,14,13,9,9,9]
  five_rows : t.val=5 →
    (rows.getD (base+24) []).take 8=[14,3,18,5,8,1,17,12+c.val] ∧
    (rows.getD (base+25) []).take 7=[8,12,14,13,9,9,11+c.val]

theorem caps_phase21_four_five_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (t : Fin 19) (a b c : Fin 2)
    (prior : Terminal13SevenTenThirteenFourteenNinth.LateProfile rows base t a b c)
    (ports : (t.val=4 ∧ a.val=1) ∨ (t.val=5 ∧ a.val=0))
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1) :
    ∃ d e : Fin 2, ReturnProfile rows base t a b c d e := by
  obtain ⟨C,Ccut,e23⟩:=caps_forward_prefix width rows hc base hb
    23 (by decide) 8 (by decide) hw 8 (by decide)
  have shared : C.val=c.val := Ccut.trans prior.ccut.symm
  have q24 : (rows.getD (base+24) []).take 8=row24 t.val a.val b.val c.val := by
    change (rows.getD (base+24) []).take 8=
      (step 23 ((rows.getD (base+23) []).take 8) C.val).take 8 at e23
    simpa only [prior.q23,shared,row24] using e23
  obtain ⟨d,dd,e24⟩:=caps_forward_prefix width rows hc base hb
    24 (by decide) 8 (by decide) hw 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8:=dd
  have q25 : (rows.getD (base+25) []).take 7=row25 t.val a.val b.val c.val d.val := by
    change (rows.getD (base+25) []).take 7=
      (step 24 ((rows.getD (base+24) []).take 8) d.val).take 7 at e24
    simpa only [q24,row25] using e24
  have p25:=edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let e0:=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7
  have eb : e0≤1:=highCarryAt_le_one _ _ 7 p25.2.2.1 (scalarCarry_le_one _)
  let e : Fin 2:=⟨e0,Nat.lt_succ_of_le eb⟩
  have ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7:=rfl
  have rec25:=highCarryAt_eq (rows.getD (base+25) []) (scalarCarry (base+25)) 6
    (by rw [p25.1]; omega)
  have gate25 : ((row25 t.val a.val b.val c.val d.val).getD 6 0+e.val)/10=1 := by
    rw [take_value _ _ 7 6 (by decide) q25,←ecut] at rec25
    exact rec25.symm.trans cut25
  have opposite : t.val=4 → b.val+c.val=1 := by
    intro ht
    have ha : a.val=1 := by rcases ports with p | p <;> omega
    have q22 : (rows.getD (base+22) []).take 8=[18,11,6,15,16,12,14,9] :=
      prior.q22.trans (by simpa only [ht,ha] using four22_row)
    have seventh22 : (rows.getD (base+22) []).getD 6 0=14 :=
      take_value _ _ 8 6 (by decide) q22
    have eighth22 : (rows.getD (base+22) []).getD 7 0=9 :=
      take_value _ _ 8 7 (by decide) q22
    have opp:=caps_phase22_eight_opposite width rows hc base hb hw
      (prior.tval.symm.trans ht) (prior.acut.symm.trans ha) seventh22 eighth22
    simpa only [prior.bcut,prior.ccut] using opp
  have checked:=return_certificate t.val a b c d e ports opposite gate25
  have physical_selected : ReturnCases t.val a.val b.val c.val e.val
      ((rows.getD (base+25) []).getD 6 0) := by
    rw [take_value _ _ 7 6 (by decide) q25]
    exact checked
  have fixed:=return_rows t a b c d e checked
  have four_rows : t.val=4 →
      (rows.getD (base+24) []).take 8=[14,3,18,5,8,1,17,10] ∧
      (rows.getD (base+25) []).take 7=[8,12,14,13,9,9,9] := by
    intro ht
    exact ⟨q24.trans (fixed.1 ht).1,q25.trans (fixed.1 ht).2⟩
  have five_rows : t.val=5 →
      (rows.getD (base+24) []).take 8=[14,3,18,5,8,1,17,12+c.val] ∧
      (rows.getD (base+25) []).take 7=[8,12,14,13,9,9,11+c.val] := by
    intro ht
    exact ⟨q24.trans (fixed.2 ht).1,q25.trans (fixed.2 ht).2⟩
  exact ⟨d,e,{ prior:=prior,ports:=ports,dcut:=dcut,ecut:=ecut,q24:=q24,q25:=q25
    opposite:=opposite,gate25:=gate25,selected:=physical_selected
    four_rows:=four_rows,five_rows:=five_rows }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenFourteenNinth.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    ∃ t : Fin 19, ∃ a b c d e : Fin 2, ReturnProfile rows base t a b c d e

theorem caps_low11_phase13_seven_ten_thirteen_four_five_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenFourteenNinth.caps_low11_phase13_seven_ten_thirteen_fourteen_ninth_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior,nine_high:=?_ }
  intro fifth25 cut25
  have old:=prior.nine_high fifth25 cut25
  obtain ⟨t,a,b,c,late⟩:=old.late
  have ports : (t.val=4 ∧ a.val=1) ∨ (t.val=5 ∧ a.val=0) := by
    rcases old.selected with h | h
    · exact Or.inl ⟨late.tval.trans h.2.1,late.acut.trans h.2.2⟩
    · exact Or.inr ⟨late.tval.trans h.2.1,late.acut.trans h.2.2⟩
  have retained:=Terminal13SevenTenThirteenNineHighSixth.caps_low11_phase13_seven_ten_thirteen_nine_high_nine_ports
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25
  obtain ⟨d,e,p⟩:=caps_phase21_four_five_return_profile width rows hc base hb
    (Nat.le_trans (by decide) retained.1) t a b c late ports retained.2.2.1
  exact ⟨t,a,b,c,d,e,p⟩

theorem caps_low11_phase13_seven_ten_thirteen_four_five_return_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (fifth25 : (rows.getD (base+25) []).getD 4 0=9)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1) :
    (((rows.getD (base+25) []).getD 6 0=9 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1) ∨
      (rows.getD (base+25) []).getD 6 0=11 ∨
      (rows.getD (base+25) []).getD 6 0=12) ∧
    ((rows.getD (base+21) []).getD 7 0=4 →
      highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8=1 ∧
      highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8=0 ∧
      (rows.getD (base+25) []).take 7=[8,12,14,13,9,9,9] ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1) ∧
    ((rows.getD (base+21) []).getD 7 0=5 →
      (rows.getD (base+25) []).getD 6 0=
        11+highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8) := by
  have profile:=caps_low11_phase13_seven_ten_thirteen_four_five_return_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨t,a,b,c,d,e,p⟩:=profile.nine_high fifth25 cut25
  have values:=return_values t.val a.val b.val c.val e.val
    ((rows.getD (base+25) []).getD 6 0) (Nat.le_of_lt_succ c.isLt) p.selected
  refine ⟨?_,?_,?_⟩
  · simpa only [p.ecut] using values
  · intro ht
    have t4 : t.val=4:=p.prior.tval.trans ht
    rcases p.selected with h | h
    · exact ⟨p.prior.bcut.symm.trans h.2.2.1,
        p.prior.ccut.symm.trans h.2.2.2.1,(p.four_rows t4).2,
        p.ecut.symm.trans h.2.2.2.2.1⟩
    · omega
  · intro ht
    have t5 : t.val=5:=p.prior.tval.trans ht
    rcases p.selected with h | h
    · omega
    · simpa only [p.prior.ccut] using h.2.2

#print axioms caps_phase22_eight_opposite
#print axioms caps_phase21_four_five_return_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_four_five_return_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_four_five_return_ports
end W20ScalarT240.Terminal13SevenTenThirteenFourFiveReturn
