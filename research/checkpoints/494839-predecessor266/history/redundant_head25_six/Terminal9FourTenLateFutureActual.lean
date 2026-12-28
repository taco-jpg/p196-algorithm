import P196.W20ScalarT240.Terminal9FourTenLateTailActual
import P196.W20ScalarT240.Terminal17OneFourFutureActual

namespace W20ScalarT240.Terminal9FourTenLateFuture
open ExceptionalPrefix ColumnNormalization Terminal9FourTenLateTail
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def SixHeadTail (B C : List Nat) (i : Nat) : Prop :=
  (B=[17,11,14,10] ∧ C=[10,7,6] ∧ i=1) ∨
  (B=[17,11,14,13] ∧ C=[10,7,9] ∧ i=0)

theorem caps_phase9_eleven_fifteen_head25_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat) (hp : p=11 ∨ p=15)
    (hentry : (rows.getD (base+9) []).take 5=[5,12,14,10,p])
    (h25 : headDigit (rows.getD (base+25) [])=6) :
    SixHeadTail ((rows.getD (base+16) []).take 4)
      ((rows.getD (base+17) []).take 3)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) := by
  have tail := caps_phase9_5121410_eleven_fifteen_late_rows
    width rows hc base hb hw p hp hentry
  rcases tail with ⟨b,c⟩ | ⟨b,c,i⟩ | ⟨b,c,i⟩
  · have residual := Terminal17OneFourFuture.caps_phase17_seven_head25_six_residual
      width rows hc base hb (by omega) 6 c h25
    have i : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1 := by
      rcases residual with ⟨bad,_⟩ | ⟨_,good⟩ | ⟨bad,_⟩
      · omega
      · exact good
      · omega
    exact Or.inl ⟨b,c,i⟩
  · have clash := Terminal17SixZeroFuture.caps_phase17_1078_one_head25
      width rows hc base hb (by omega) c i
    omega
  · exact Or.inr ⟨b,c,i⟩

theorem caps_phase9_eleven_fifteen_head25_alternative
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat) (hp : p=11 ∨ p=15)
    (hentry : (rows.getD (base+9) []).take 5=[5,12,14,10,p]) :
    headDigit (rows.getD (base+25) [])=8 ∨
    SixHeadTail ((rows.getD (base+16) []).take 4)
      ((rows.getD (base+17) []).take 3)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) := by
  have hd := caps_head_domain width rows hc (base+25) (by omega)
  have dom : headDomain (base+25)=[6,8] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have cases : headDigit (rows.getD (base+25) [])=6 ∨
      headDigit (rows.getD (base+25) [])=8 := by
    simpa [dom] using hd
  rcases cases with h6 | h8
  · exact Or.inr (caps_phase9_eleven_fifteen_head25_six width rows hc base hb hw p hp hentry h6)
  · exact Or.inl h8

theorem caps_phase5_71039139_head25_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,9])
    (h25 : headDigit (rows.getD (base+25) [])=6) :
    SixHeadTail ((rows.getD (base+16) []).take 4)
      ((rows.getD (base+17) []).take 3)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) := by
  obtain ⟨_c5,_c7,_c9,_q8,q9⟩ :=
    Terminal5ThirteenNineCarry.caps_phase5_71039139_actual_profile
      width rows hc base hb hw hentry
  exact caps_phase9_eleven_fifteen_head25_six
    width rows hc base hb (by omega) 11 (Or.inl rfl) q9 h25

theorem caps_phase5_71039139_head25_alternative
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,9]) :
    headDigit (rows.getD (base+25) [])=8 ∨
    SixHeadTail ((rows.getD (base+16) []).take 4)
      ((rows.getD (base+17) []).take 3)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) := by
  obtain ⟨_c5,_c7,_c9,_q8,q9⟩ :=
    Terminal5ThirteenNineCarry.caps_phase5_71039139_actual_profile
      width rows hc base hb hw hentry
  exact caps_phase9_eleven_fifteen_head25_alternative
    width rows hc base hb (by omega) 11 (Or.inl rfl) q9

#print axioms caps_phase9_eleven_fifteen_head25_six
#print axioms caps_phase9_eleven_fifteen_head25_alternative
#print axioms caps_phase5_71039139_head25_six
#print axioms caps_phase5_71039139_head25_alternative
end W20ScalarT240.Terminal9FourTenLateFuture
