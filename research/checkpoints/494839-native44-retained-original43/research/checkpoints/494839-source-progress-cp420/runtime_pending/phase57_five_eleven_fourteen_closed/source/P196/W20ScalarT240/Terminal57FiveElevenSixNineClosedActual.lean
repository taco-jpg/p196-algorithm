import Lean
import P196.W20ScalarT240.Terminal57FiveElevenFourteenClosedAlgebra
import P196.W20ScalarT240.Terminal57FiveElevenIncomingActual
import P196.W20ScalarT240.Terminal13LowSevenNine

namespace W20ScalarT240.Terminal57FiveElevenFourteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196ElevenIncomingEdge
private abbrev take_value := p196ElevenIncomingValue
private abbrev actual_forward := p196ElevenIncomingForward

private theorem phase_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

/-- Generic actual57 entry. The original return profile supplies its cut5
and accepted61 history; all four fresh depth6 cuts are actual and distinct. -/
theorem caps_phase57_five_eleven_six_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+57) []).take 6=[8,9,5,11,4,9]) : False := by
  have hfive : (rows.getD (base+57) []).getD 2 0=5 :=
    take_value _ _ 6 2 (by decide) entry
  have heleven : (rows.getD (base+57) []).getD 3 0=11 :=
    take_value _ _ 6 3 (by decide) entry
  have fifth57 : (rows.getD (base+57) []).getD 4 0=4 :=
    take_value _ _ 6 4 (by decide) entry
  have sixth57 : (rows.getD (base+57) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) entry
  obtain ⟨m,y,z,a55,b56,prior⟩ :=
    Terminal57FiveElevenIncoming.caps_phase57_five_eleven_incoming_profile
      width rows hc base hb hfive heleven
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have edge57 := phase_edge width rows hc base hb 57 (by decide)
  have ports57 := edge_ports width (base+57) _ _ edge57
  have i57four : 4<(rows.getD (base+57) []).length := by rw [ports57.1]; omega
  have i57five : 5<(rows.getD (base+57) []).length := by rw [ports57.1]; omega
  obtain ⟨a57,a57cut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have link57 := highCarryAt_eq (rows.getD (base+57) [])
    (scalarCarry (base+57)) 5 i57five
  change highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=
    ((rows.getD (base+57) []).getD 5 0+
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6)/10 at link57
  rw [sixth57,←a57cut,prior.cut57_five] at link57
  have a57one : a57.val=1 := by have h := a57.isLt; omega
  have q58model : (rows.getD (base+58) []).take 6=row58 := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) a57.val).take 6 at out57
    simpa only [entry,a57one,row58] using out57
  obtain ⟨b58,b58cut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59model : (rows.getD (base+59) []).take 6=row59 b58 := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) b58.val).take 6 at out58
    simpa only [q58model,row59] using out58
  obtain ⟨c59,c59cut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have q60model : (rows.getD (base+60) []).take 6=row60 b58 c59 := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) c59.val).take 6 at out59
    simpa only [q59model,row60] using out59
  obtain ⟨d60,d60cut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61model : (rows.getD (base+61) []).take 5=row61 b58 c59 d60 := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) d60.val).take 5 at out60
    simpa only [q60model,row61] using out60
  have literals := future_rows b58 c59 d60
  have q58 : (rows.getD (base+58) []).take 6=[16,18,11,2,10,9] :=
    q58model.trans literals.1
  have q59 : (rows.getD (base+59) []).take 6=[15,16,11,4,3,b58.val] :=
    q59model.trans literals.2.1
  have q60 : (rows.getD (base+60) []).take 6=[11,14,3,9,6,2*b58.val+c59.val] :=
    q60model.trans literals.2.2.1
  have q61 : (rows.getD (base+61) []).take 5=[7,8,12,15,6+2*b58.val+c59.val] :=
    q61model.trans literals.2.2.2
  obtain ⟨w,x,A,B,C,D,nine⟩ := prior.later
  obtain ⟨w61,A61,B62,C63,D64,later⟩ := nine.later
  have fourth61 : (rows.getD (base+61) []).getD 3 0=15 :=
    take_value _ _ 5 3 (by decide) q61
  have w15 : w61.val=15 := later.wval.trans fourth61
  have selected := later.selection
  rw [w15] at selected
  have A61one := selected_fifteen_cut_one _ _ _ _ selected
  have high61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1 :=
    later.acut.symm.trans A61one
  have fifth61 : (rows.getD (base+61) []).getD 4 0=6+2*b58.val+c59.val :=
    take_value _ _ 5 4 (by decide) q61
  have edge61 := phase_edge width rows hc base hb 61 (by decide)
  have ports61 := edge_ports width (base+61) _ _ edge61
  have i61four : 4<(rows.getD (base+61) []).length := by rw [ports61.1]; omega
  have link61 := highCarryAt_eq (rows.getD (base+61) [])
    (scalarCarry (base+61)) 4 i61four
  change highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=
    ((rows.getD (base+61) []).getD 4 0+
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5)/10 at link61
  rw [high61,fifth61] at link61
  have high61five_bound := ports61.2.2.2.2.1 5
  have cuts := late_cuts b58.val c59.val
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5)
    (Nat.le_of_lt_succ b58.isLt) (Nat.le_of_lt_succ c59.isLt)
    high61five_bound link61.symm
  have high57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1 :=
    a57cut.symm.trans a57one
  have high58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=1 :=
    b58cut.symm.trans cuts.1
  have high59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=1 :=
    c59cut.symm.trans cuts.2
  have low57five : lowCarryAt (rows.getD (base+57) [])
      (leftLow (base+57) (cut (base+57))) 5=0 := by
    have bound := ports57.2.2.2.1 4
    have link := lowCarryAt_succ (rows.getD (base+57) [])
      (leftLow (base+57) (cut (base+57))) 4 i57four
    rw [fifth57] at link
    omega
  have low57 : lowCarryAt (rows.getD (base+57) [])
      (leftLow (base+57) (cut (base+57))) 6=0 := by
    calc
      _ = ((rows.getD (base+57) []).getD 5 0+
          lowCarryAt (rows.getD (base+57) [])
            (leftLow (base+57) (cut (base+57))) 5)/10 :=
        lowCarryAt_succ _ _ 5 i57five
      _ = 0 := by rw [sixth57,low57five]
  have edge58 := phase_edge width rows hc base hb 58 (by decide)
  have ports58 := edge_ports width (base+58) _ _ edge58
  have i58four : 4<(rows.getD (base+58) []).length := by rw [ports58.1]; omega
  have i58five : 5<(rows.getD (base+58) []).length := by rw [ports58.1]; omega
  have fifth58 : (rows.getD (base+58) []).getD 4 0=10 :=
    take_value _ _ 6 4 (by decide) q58
  have sixth58 : (rows.getD (base+58) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q58
  have low58five : lowCarryAt (rows.getD (base+58) [])
      (leftLow (base+58) (cut (base+58))) 5=1 := by
    have bound := ports58.2.2.2.1 4
    have link := lowCarryAt_succ (rows.getD (base+58) [])
      (leftLow (base+58) (cut (base+58))) 4 i58four
    rw [fifth58] at link
    omega
  have low58 : lowCarryAt (rows.getD (base+58) [])
      (leftLow (base+58) (cut (base+58))) 6=1 := by
    calc
      _ = ((rows.getD (base+58) []).getD 5 0+
          lowCarryAt (rows.getD (base+58) [])
            (leftLow (base+58) (cut (base+58))) 5)/10 :=
        lowCarryAt_succ _ _ 5 i58five
      _ = 1 := by rw [sixth58,low58five]
  have previous : highDigitAt (rows.getD (base+58) [])
      (scalarCarry (base+58)) 5=0 := by
    calc
      _ = ((rows.getD (base+58) []).getD 5 0+
          highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6)%10 :=
        highDigitAt_eq _ _ 5 i58five
      _ = 0 := by rw [sixth58,high58]
  have before : base+58-1=base+57 := by omega
  have next : (base+58+1)%240=base+59 := by omega
  exact Terminal13LowSevenNine.shifted_no_high_dead_end width (base+58)
    (rows.getD (base+57) []) (rows.getD (base+58) []) (rows.getD (base+59) [])
    (by simpa only [before] using edge57) edge58
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    6 (by decide) hw6
    (by simpa only [before] using low57)
    (by simpa only [before] using high57) low58 high58
    (by simpa only [next] using high59) previous

#print axioms caps_phase57_five_eleven_six_nine_excluded
end W20ScalarT240.Terminal57FiveElevenFourteenClosed
