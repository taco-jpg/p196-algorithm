import P196.W20ScalarT240.Terminal17SixteenSeventhActual
import P196.W20ScalarT240.Terminal18FourteenNineDualExcluded

namespace W20ScalarT240.Terminal17SixteenSeventhClosed
open ColumnNormalization Terminal17SixteenSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def ThreePairCover (z a : Nat) : Prop :=
  (z=8 ∧ a=1) ∨ (z=11 ∧ a=1) ∨ (z=16 ∧ a=0)

private theorem fourteen_entry (r z a b c d : Nat) (q18 q19 q20 q21 : List Nat)
    (h : Profile r z a b c d q18 q19 q20 q21) (hz : z=14) :
    b=0 ∧ c=0 ∧ q18=[1,15,12,17,13,14,9] := by
  rcases h with lo | hi
  · have impossible : (8 : Nat)=14 := lo.2.1.symm.trans hz
    cases impossible
  · have c0 := hi.2.1
    rcases hi.2.2.2.2.2 with h | h | h
    · have impossible : (11 : Nat)=14 := h.1.symm.trans hz
      cases impossible
    · exact ⟨h.2.2.1,c0,h.2.2.2.1⟩
    · have impossible : (16 : Nat)=14 := h.1.symm.trans hz
      cases impossible

private theorem fourteen_false_of_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : ActualProfile rows base)
    (hz : (rows.getD (base+17) []).getD 6 0=14) : False := by
  obtain ⟨z,a,b,c,d,zval,_acut,bcut,ccut,_dcut,_q17,_q18,_q19,_q20,_q21,selected⟩ :=
    p.2.2
  obtain ⟨b0,c0,q18⟩ := fourteen_entry _ _ _ _ _ _ _ _ _ _ selected (zval.trans hz)
  exact Terminal18FourteenNineDual.caps_phase18_fourteen_nine_dual_excluded
    width rows hc base hb q18 (bcut.symm.trans b0) (ccut.symm.trans c0)

private theorem refine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : ActualProfile rows base) :
    ActualProfile rows base ∧
    ThreePairCover ((rows.getD (base+17) []).getD 6 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7) := by
  have retained : ActualProfile rows base := p
  obtain ⟨z,a,b,c,d,zval,acut,_bcut,_ccut,_dcut,_q17,_q18,_q19,_q20,_q21,selected⟩ :=
    p.2.2
  have cover : PairCover ((rows.getD (base+17) []).getD 6 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7) := by
    simpa only [zval,acut] using profile_seventh_cover _ _ _ _ _ _ _ _ _ _ selected
  refine ⟨retained,?_⟩
  rcases cover with eight | eleven | fourteen | sixteen
  · exact Or.inl eight
  · exact Or.inr (Or.inl eleven)
  · exact False.elim (fourteen_false_of_profile width rows hc base hb retained fourteen.1)
  · exact Or.inr (Or.inr sixteen)

theorem caps_phase17_sixteen_seventh_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16])
    (hz : (rows.getD (base+17) []).getD 6 0=14) : False := by
  have p := caps_phase17_sixteen_sixteen_seventh_profile width rows hc base hb hw hentry
  exact fourteen_false_of_profile width rows hc base hb p hz

theorem caps_phase17_sixteen_seventh_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16]) :
    ActualProfile rows base ∧
    ThreePairCover ((rows.getD (base+17) []).getD 6 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7) := by
  exact refine_profile width rows hc base hb
    (caps_phase17_sixteen_sixteen_seventh_profile width rows hc base hb hw hentry)

theorem caps_low11_phase13_seven_eleven_high_seventh_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    Terminal13SevenElevenHighSeventh.ActualProfile rows base ∧
    ActualProfile rows base ∧
    ThreePairCover ((rows.getD (base+17) []).getD 6 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7) := by
  have p := caps_low11_phase13_seven_eleven_high_seventh_late_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut
  exact ⟨p.1,refine_profile width rows hc base hb p.2⟩

#print axioms caps_phase17_sixteen_seventh_fourteen_excluded
#print axioms caps_phase17_sixteen_seventh_refined
#print axioms caps_low11_phase13_seven_eleven_high_seventh_refined
end W20ScalarT240.Terminal17SixteenSeventhClosed
