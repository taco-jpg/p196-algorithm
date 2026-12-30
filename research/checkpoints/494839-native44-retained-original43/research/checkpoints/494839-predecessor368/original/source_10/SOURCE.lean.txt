import P196.W20ScalarT240.Terminal57EightHighCarryProjectionAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenLowFutureClosed
import P196.W20ScalarT240.Terminal56SixSixteenNextCut

namespace W20ScalarT240.Terminal57EightHighCarryProjection
open ColumnNormalization Terminal57EightFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (u y : Fin 19) (t a b c d e f g h : Fin 2) : Prop where
  prior : Terminal57EightFifth.ActualProfile width rows base u y t a b c d e f g h
  high_history : ∃ (w x : Fin 19) (A B C D K : Fin 2),
    Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K
  eleven_sixteen : ((rows.getD (base+56) []).getD 5 0=11 ∨
      (rows.getD (base+56) []).getD 5 0=16) →
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1
  twelve : (rows.getD (base+56) []).getD 5 0=12 →
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5+
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 ∧
    (rows.getD (base+61) []).getD 3 0=16 ∧
    (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 ∨
      highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=0)
  seventeen : (rows.getD (base+56) []).getD 5 0=17 →
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 ∧
    highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=0 ∧
    (rows.getD (base+61) []).getD 3 0=16

/-- New high-future correlations at the actual57,59,60 cuts. Both complete
accepted source and actual high61 histories remain in the profile. -/
theorem caps_phase56_six_sixteen_high_carry_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16) :
    ∃ (u y : Fin 19) (t a b c d e f g h : Fin 2),
      ActualProfile width rows base u y t a b c d e f g h := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase56_six_sixteen_future_profile width rows hc base hb h56 h16
  have future := Terminal56SixSixteenLowFutureClosed.caps_phase56_six_sixteen_high_future
    width rows hc base hb h56 h16
  have values := Terminal56SixSixteenLowFutureClosed.caps_phase56_six_sixteen_high_values
    width rows hc base hb h56 h16
  have zlink := take_value _ _ 4 2 (by decide) p.q61
  have wlink := take_value _ _ 4 3 (by decide) p.q61
  have hz : (row61 y a b c d).getD 2 0=8 := zlink.symm.trans future.1
  have hw : (row61 y a b c d).getD 3 0∈[13,14,16] := by
    simpa only [wlink] using values.1
  have c1116 : ((rows.getD (base+56) []).getD 5 0=11 ∨
      (rows.getD (base+56) []).getD 5 0=16) →
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 := by
    intro hcase
    have hu : u.val=11 ∨ u.val=16 := by simpa only [p.uval] using hcase
    have port := Terminal56SixSixteenNextCut.source_eleven_sixteen
      _ _ _ _ p.sixth_port hu
    have oldCuts := Terminal56SixSixteenNextCut.caps_phase56_six_sixteen_eleven_sixteen_cuts
      width rows hc base hb h56 h16 hcase
    have cuts : b.val=1 ∨ c.val=1 := by
      simpa only [p.bcut,p.ccut] using oldCuts
    exact p.ccut.symm.trans (high_nine_fourteen y a b c d port.1 port.2 hw cuts)
  have c12 : (rows.getD (base+56) []).getD 5 0=12 →
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5+
        highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 ∧
      (rows.getD (base+61) []).getD 3 0=16 ∧
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 ∨
        highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=0) := by
    intro hcase
    have hy := source_twelve _ _ _ _ p.sixth_port (p.uval.trans hcase)
    have scalar := high_ten y a b c d hy hz hw
    exact ⟨by simpa only [p.acut,p.ccut] using scalar.1,
      wlink.trans scalar.2.1,by simpa only [p.acut,p.dcut] using scalar.2.2⟩
  have c17 : (rows.getD (base+56) []).getD 5 0=17 →
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 ∧
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 ∧
      highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=0 ∧
      (rows.getD (base+61) []).getD 3 0=16 := by
    intro hcase
    have hy := source_seventeen _ _ _ _ p.sixth_port (p.uval.trans hcase)
    have scalar := high_fifteen y a b c d hy hz hw
    exact ⟨p.acut.symm.trans scalar.1,p.ccut.symm.trans scalar.2.1,
      p.dcut.symm.trans scalar.2.2.1,wlink.trans scalar.2.2.2⟩
  exact ⟨u,y,t,a,b,c,d,e,f,g,h,{
    prior := p
    high_history := Terminal56SixSixteenLowFutureClosed.caps_phase56_six_sixteen_high_profile
      width rows hc base hb h56 h16
    eleven_sixteen := c1116
    twelve := c12
    seventeen := c17 }⟩

theorem caps_phase56_six_sixteen_eleven_sixteen_cut59
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hcase : (rows.getD (base+56) []).getD 5 0=11 ∨
      (rows.getD (base+56) []).getD 5 0=16) :
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase56_six_sixteen_high_carry_profile width rows hc base hb h56 h16
  exact p.eleven_sixteen hcase

theorem caps_phase56_six_sixteen_twelve_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hcase : (rows.getD (base+56) []).getD 5 0=12) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5+
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 ∧
    (rows.getD (base+61) []).getD 3 0=16 ∧
    (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 ∨
      highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=0) := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase56_six_sixteen_high_carry_profile width rows hc base hb h56 h16
  exact p.twelve hcase

theorem caps_phase56_six_sixteen_seventeen_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hcase : (rows.getD (base+56) []).getD 5 0=17) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 ∧
    highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=0 ∧
    (rows.getD (base+61) []).getD 3 0=16 := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase56_six_sixteen_high_carry_profile width rows hc base hb h56 h16
  exact p.seventeen hcase

#print axioms caps_phase56_six_sixteen_high_carry_profile
#print axioms caps_phase56_six_sixteen_eleven_sixteen_cut59
#print axioms caps_phase56_six_sixteen_twelve_cuts
#print axioms caps_phase56_six_sixteen_seventeen_cuts
end W20ScalarT240.Terminal57EightHighCarryProjection
