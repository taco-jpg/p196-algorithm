import P196.W20ScalarT240.Terminal73ThirteenFourFiveClosedAlgebra
import P196.W20ScalarT240.Terminal73ThirdLowerActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal73ThirteenFourFiveClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary Terminal73ThirteenSelectedClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e : Fin 2) : Prop where
  width_four : 4≤width
  acut : a.val=highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 4
  bcut : b.val=highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 4
  ccut : c.val=highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 4
  dcut : d.val=highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 4
  ecut : e.val=highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 3
  q73 : (rows.getD (base+73) []).take 4=[11,12,13,w.val]
  q74 : (rows.getD (base+74) []).take 4=row74 w a
  q75 : (rows.getD (base+75) []).take 4=row75 w a b
  q76 : (rows.getD (base+76) []).take 4=row76 w a b c
  q77 : (rows.getD (base+77) []).take 3=row77 w a b c d
  q78 : (rows.getD (base+78) []).take 3=row78 w a b c d e
  head78 : (row78 w a b c d e).getD 0 0=7

theorem caps_phase73_thirteen_four_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (w : Fin 19)
    (entry : (rows.getD (base+73) []).take 4=[11,12,13,w.val]) :
    ∃ a b c d e : Fin 2, ActualProfile width rows base w a b c d e := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤4) hw4
  obtain ⟨a,acut,out73⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q74 : (rows.getD (base+74) []).take 4=row74 w a := by
    simpa only [entry,row74] using out73
  obtain ⟨b,bcut,out74⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q75 : (rows.getD (base+75) []).take 4=row75 w a b := by
    simpa only [q74,row75] using out74
  obtain ⟨c,ccut,out75⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q76 : (rows.getD (base+76) []).take 4=row76 w a b c := by
    simpa only [q75,row76] using out75
  obtain ⟨d,dcut,out76⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 4 (by decide) hw4 3 (by decide)
  have q77 : (rows.getD (base+77) []).take 3=row77 w a b c d := by
    simpa only [q76,row77] using out76
  obtain ⟨e,ecut,out77⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q78 : (rows.getD (base+78) []).take 3=row78 w a b c d e := by
    simpa only [q77,row78] using out77
  have guard:=LatePrefixTransport.caps_late_head_guard width rows hc base hb
    78 (by decide) (by decide) 3 (by decide)
  have member : headDigit ((rows.getD (base+78) []).take 3)∈headDomain 78 :=
    of_decide_eq_true guard
  have domain78 : headDomain 78=[7] := rfl
  have actualHead : headDigit ((rows.getD (base+78) []).take 3)=7 := by
    simpa only [domain78,List.mem_singleton] using member
  have head78 : (row78 w a b c d e).getD 0 0=7 := by
    rw [q78] at actualHead
    exact actualHead
  exact ⟨a,b,c,d,e,{
    width_four:=hw4,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut,ecut:=ecut,
    q73:=entry,q74:=q74,q75:=q75,q76:=q76,q77:=q77,q78:=q78,head78:=head78 }⟩

theorem caps_phase73_thirteen_four_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (w : Nat)
    (small : w=4 ∨ w=5)
    (entry : (rows.getD (base+73) []).take 4=[11,12,13,w]) : False := by
  let W : Fin 19 := ⟨w,by omega⟩
  obtain ⟨a,b,c,d,e,p⟩:=
    caps_phase73_thirteen_four_five_profile width rows hc base hb W entry
  exact excluded W a b c d e small p.head78

#print axioms caps_phase73_thirteen_four_five_profile
#print axioms caps_phase73_thirteen_four_five_excluded
end W20ScalarT240.Terminal73ThirteenFourFiveClosed
