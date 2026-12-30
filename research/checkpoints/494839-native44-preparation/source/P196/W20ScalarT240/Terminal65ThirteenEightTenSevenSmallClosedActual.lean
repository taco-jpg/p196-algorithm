import P196.W20ScalarT240.Terminal65ThirteenEightTenSevenSmallActual
import P196.W20ScalarT240.Terminal65SevenSmallNineAlgebra
import P196.W20ScalarT240.Terminal66HighFifthNineZero
import P196.W20ScalarT240.Terminal69OneSixSmallRefinedActual

namespace W20ScalarT240.Terminal65ThirteenEightTenSevenSmallClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem profile_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m n l z v : Nat) (b c d A B C D : Fin 2)
    (p : Terminal65ThirteenEightTenSevenSmall.ActualProfile
      width rows base m n l z v b c d A B C D) : False := by
  rcases p.selected with zero | one
  · have entry69 : (rows.getD (base+69) []).take 5=[12,10,1,6,v] := by
      simpa only [zero.1,Nat.add_zero] using p.q69
    have nine : v=9 :=
      (Terminal69OneSixSmallRefined.caps_phase69_one_six_small_refined_ports
        width rows hc base hb v entry69 zero.2.1 zero.2.2).1
    have cut67 : (l+C.val)/10=0 := p.cut67.symm.trans zero.1
    have image69 : 9=(z+1)%10+(15+(z+D.val)/10)%10 := by
      simpa only [zero.1,nine,Nat.add_zero] using p.image69
    obtain ⟨hm,hA,hn,hB,hl,hC,hz⟩ := Terminal65SevenSmallNine.source_ports
      m n l z A.val B.val C.val D.val p.upper65
      (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt)
      (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
      p.cut65 p.image66 p.image67 cut67 p.image68 image69
    have entry66 : (rows.getD (base+66) []).take 6=[11,6,18,0,16,9] := by
      simpa only [hn] using p.q66
    exact Terminal66HighFifthNineZero.caps_phase66_sixteen_nine_zero_excluded
      width rows hc base hb entry66 (p.Bcut.symm.trans hB) (p.Ccut.symm.trans hC)
  · have entry69 : (rows.getD (base+69) []).take 5=[12,10,1,7,v] := by
      simpa only [one.1] using p.q69
    exact Terminal69OneSixSevenFifth.caps_phase69_one_seven_small_excluded
      width rows hc base hb v entry69 one.2.1 one.2.2

theorem caps_phase65_thirteen_eight_ten_seven_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw6 : 6≤width)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,7])
    (upper : (rows.getD (base+65) []).getD 5 0≤12) : False := by
  obtain ⟨m,n,l,z,v,b,c,d,A,B,C,D,p⟩ :=
    Terminal65ThirteenEightTenSevenSmall.caps_phase65_thirteen_eight_ten_seven_small_profile
      width rows hc base hb hw6 entry upper
  exact profile_excluded width rows hc base hb m n l z v b c d A B C D p

#print axioms profile_excluded
#print axioms caps_phase65_thirteen_eight_ten_seven_small_excluded
end W20ScalarT240.Terminal65ThirteenEightTenSevenSmallClosed
