import P196.W20ScalarT240.Terminal21EightSeventhActual
import P196.W20ScalarT240.Terminal25ZeroSixthActual

namespace W20ScalarT240.Terminal21EightZeroReturn
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem ten_return_zero (p a b c d x : Nat)
    (selected : Terminal21EightSeventh.Selected p a b c d x) (hp : p=10) :
    x=0 := by
  rcases selected with ⟨_,_,_,_,zero⟩ |
    ⟨_,_,_,_,_,zero⟩ | ⟨pvalues,_,_,_,_⟩
  · exact zero
  · exact zero
  · rcases pvalues with nine | fourteen <;> omega

/-- Both existential blocks are tied to the same original rows and base.
The phase21..24 cut-seven carries and phase25..28 cut-six carries are distinct. -/
def JoinedProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ p : Fin 19, ∃ a b c d : Fin 2, ∃ x : Fin 19, ∃ A B C D : Fin 2,
    Terminal21EightSeventh.SeventhProfile rows base p a b c d ∧
    Terminal25ZeroSixth.ReturnProfile rows base x A B C D

theorem caps_phase21_ten_eight_zero_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8) :
    JoinedProfile rows base := by
  obtain ⟨p,a,b,c,d,s⟩ :=
    Terminal21EightSeventh.caps_phase21_ten_eight_seventh_profile
      width rows hc base hb hw hpref cut21 cut23 cut24 hz
  obtain ⟨z,aa,bb,cc,dd,q,ee,ff,gg,hh,tail,fifth,rule,z8⟩ := s.prior
  have ge6 : 6≤z.val := by rw [z8]; decide
  have qzero : q.val=0 :=
    (Terminal21EightTenTail.eight_carry_one _ _ _ _ _ _ (rule ge6) z8).2
  have q25five : (rows.getD (base+25) []).take 5=[8,12,10,1,0] := by
    simpa only [qzero] using fifth.q25
  have allowed := (Terminal21EightSeventh.selected_values _ _ _ _ _ _ s.selected).2
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  obtain ⟨x,A,B,C,D,r⟩ :=
    Terminal25ZeroSixth.caps_phase25_zero_sixth_return_profile
      width rows hc base hb hw6 q25five allowed
  exact ⟨p,a,b,c,d,x,A,B,C,D,s,r⟩

theorem caps_phase21_ten_eight_phase29_fourth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8) :
    (rows.getD (base+29) []).getD 3 0=14 ∨
      (rows.getD (base+29) []).getD 3 0=15 ∨
      (rows.getD (base+29) []).getD 3 0=17 := by
  obtain ⟨p,a,b,c,d,x,A,B,C,D,s,r⟩ :=
    caps_phase21_ten_eight_zero_return_profile
      width rows hc base hb hw hpref cut21 cut23 cut24 hz
  have out := Terminal25ZeroSixth.fourth_values _ _ _ _ _ _ _ _ _ r.selected
  simpa only [take_getD (rows.getD (base+29) []) 5 3 (by decide)] using out

theorem caps_phase21_ten_eight_seventh_ten_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8)
    (hten : (rows.getD (base+21) []).getD 6 0=10) :
    JoinedProfile rows base ∧
    Terminal25TenZeroReturn.ZeroReturnProfile rows base ∧
    (rows.getD (base+29) []).take 4=[17,11,12,14] ∧
    6≤(rows.getD (base+29) []).getD 4 0 ∧
    (rows.getD (base+29) []).getD 4 0≤9 ∧
    highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 5=0 := by
  obtain ⟨p,a,b,c,d,x,A,B,C,D,s,r⟩ :=
    caps_phase21_ten_eight_zero_return_profile
      width rows hc base hb hw hpref cut21 cut23 cut24 hz
  have zero25 : (rows.getD (base+25) []).getD 5 0=0 :=
    ten_return_zero _ _ _ _ _ _ s.selected (s.xval.trans hten)
  have q25five : (rows.getD (base+25) []).take 5=[8,12,10,1,0] := by
    have crop := congrArg (List.take 5) r.q25
    simpa only [List.take_take] using crop
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  have future := Terminal25ZeroSixth.caps_phase25_zero_sixth_zero_future
    width rows hc base hb hw6 q25five zero25
  exact ⟨⟨p,a,b,c,d,x,A,B,C,D,s,r⟩,future⟩

theorem caps_phase21_ten_eight_large_return_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8)
    (hlarge : 15≤(rows.getD (base+29) []).getD 3 0) :
    JoinedProfile rows base ∧
    (rows.getD (base+25) []).getD 5 0=9 ∧
    ((rows.getD (base+21) []).getD 6 0=9 ∨
      (rows.getD (base+21) []).getD 6 0=14) ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=1 ∧
    highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7=0 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=1 := by
  obtain ⟨p,a,b,c,d,x,A,B,C,D,s,r⟩ :=
    caps_phase21_ten_eight_zero_return_profile
      width rows hc base hb hw hpref cut21 cut23 cut24 hz
  rcases r.xcases with zero | nine
  · have future := Terminal25ZeroSixth.zero_return _ _ _ _ _ _ _ _ _ r.selected zero
    have fourth : (rows.getD (base+29) []).getD 3 0=14 :=
      take_value _ _ 5 3 (by decide) future.1
    have impossible : 15≤14 := by simpa only [fourth] using hlarge
    exact False.elim ((by decide : ¬(15≤14)) impossible)
  · have nine25 : (rows.getD (base+25) []).getD 5 0=9 := r.xval.symm.trans nine
    have ports := Terminal21EightSeventh.nine_ports _ _ _ _ _ _ s.selected nine25
    refine ⟨⟨p,a,b,c,d,x,A,B,C,D,s,r⟩,nine25,?_,
      s.acut.symm.trans ports.2.1,s.bcut.symm.trans ports.2.2.1,
      s.ccut.symm.trans ports.2.2.2⟩
    simpa only [s.xval] using ports.1

#print axioms caps_phase21_ten_eight_zero_return_profile
#print axioms caps_phase21_ten_eight_phase29_fourth_cover
#print axioms caps_phase21_ten_eight_seventh_ten_future
#print axioms caps_phase21_ten_eight_large_return_ports
end W20ScalarT240.Terminal21EightZeroReturn
