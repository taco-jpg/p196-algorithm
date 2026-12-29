import P196.W20ScalarT240.Terminal56SixSixteenSixteenSevenEighthActual
import P196.W20ScalarT240.Terminal61FourteenEightLowSixthsActual
import P196.W20ScalarT240.Terminal61FourteenEightHighSixthsActual
import P196.W20ScalarT240.Terminal61FourteenEightSixthEightActual
import P196.W20ScalarT240.Terminal56SixRemainingSevenActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSevenSmallActual

namespace W20ScalarT240.Terminal56SixSevenSixtyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def RefinedHistory (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop :=
  (∃ (w x : Fin 19) (a b c d k : Fin 2) (u r s t : Fin 19)
      (D A B C : Fin 2) (v : Fin 19) (E E65 : Fin 2),
    Terminal61FourteenEightLowSixths.RefinedProfile
      width rows base w x a b c d k u r s t D A B C v E E65) ∨
  (∃ (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2),
    Terminal61FourteenEightSixthEight.ActualProfile
      width rows base w x a b c d k u D)

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  incoming : Terminal56SixSixteenSixteenSevenEighth.OriginalProfile width rows base
  outgoing : RefinedHistory width rows base
  width_eight : 8≤width
  sixth61 : (rows.getD (base+61) []).getD 5 0=1 ∨
    (rows.getD (base+61) []).getD 5 0=5 ∨
    (rows.getD (base+61) []).getD 5 0=8
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,10,7]
  upper65 : (rows.getD (base+65) []).getD 5 0≤12

theorem profile_from_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (history : Terminal56SixSixteenSixteenSevenEighth.OriginalProfile width rows base) :
    ActualProfile width rows base := by
  obtain ⟨w,x,a,b,c,d,k,u,r,s,t,D,A,B,C,late⟩ := history.late
  obtain ⟨r55,w56,k57,u58,v59,z60,R61,a55,b56,A57,B58,C59,D60,d56,f58,h60,inc⟩ :=
    history.incoming
  have values := Terminal56SixSixteenSixteenSevenEighth.port_values
    r55.val a55.val w56.val b56.val d56.val k57.val A57.val u58.val f58.val
    v59.val C59.val z60.val D60.val h60.val R61.val
    (Nat.le_of_lt_succ C59.isLt) inc.selected
  have cover :
      (rows.getD (base+61) []).getD 5 0=1 ∨
      (rows.getD (base+61) []).getD 5 0=5 ∨
      (rows.getD (base+61) []).getD 5 0=6 ∨
      (rows.getD (base+61) []).getD 5 0=7 ∨
      (rows.getD (base+61) []).getD 5 0=8 := by
    simpa only [inc.Rval] using values.2.2.2
  by_cases low :
      (rows.getD (base+61) []).getD 5 0=1 ∨
      (rows.getD (base+61) []).getD 5 0=5 ∨
      (rows.getD (base+61) []).getD 5 0=6
  · obtain ⟨r',s',t',A',B',C',v',E',E65',refined⟩ :=
      Terminal61FourteenEightLowSixths.profile_refined
        width rows hc base hb w x a b c d k u D late.prior low
    have one_five :
        (rows.getD (base+61) []).getD 5 0=1 ∨
        (rows.getD (base+61) []).getD 5 0=5 := by
      simpa only [refined.prior.prior.rval] using refined.source_one_five
    have sixth :
        (rows.getD (base+61) []).getD 5 0=1 ∨
        (rows.getD (base+61) []).getD 5 0=5 ∨
        (rows.getD (base+61) []).getD 5 0=8 := by
      rcases one_five with one | five
      · exact Or.inl one
      · exact Or.inr (Or.inl five)
    exact {
      incoming := history,
      outgoing := Or.inl ⟨w,x,a,b,c,d,k,u,r',s',t',D,A',B',C',v',E',E65',refined⟩,
      width_eight := inc.width_eight,
      sixth61 := sixth,
      q65 := refined.q65,
      upper65 := refined.upper65 }
  · have high :
        (rows.getD (base+61) []).getD 5 0=7 ∨
        (rows.getD (base+61) []).getD 5 0=8 := by omega
    rcases high with seven | eight
    · exact False.elim
        (Terminal61FourteenEightHighSixths.profile_sixth_seven_excluded
          width rows hc base hb w x a b c d k u D late.prior seven)
    · have refined := Terminal61FourteenEightSixthEight.profile_sixth_eight_refined
        width rows hc base hb w x a b c d k u D late.prior eight
      exact {
        incoming := history,
        outgoing := Or.inr ⟨w,x,a,b,c,d,k,u,D,refined⟩,
        width_eight := inc.width_eight,
        sixth61 := Or.inr (Or.inr eight),
        q65 := refined.q65,
        upper65 := Nat.le_trans refined.upper65 (by decide : 11≤12) }

theorem caps_phase56_six_sixteen_sixteen_seven_sixtyfive_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hSeven : (rows.getD (base+55) []).getD 6 0=7) :
    ActualProfile width rows base :=
  profile_from_incoming width rows hc base hb
    (Terminal56SixSixteenSixteenSevenEighth.caps_phase56_six_sixteen_sixteen_seven_eighth_profile
      width rows hc base hb h56 h16 hSixteen hSeven)

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixRemainingSeven.OriginalProfile width rows base
  seven : ActualProfile width rows base
  future : ∃ m n l z v : Nat, ∃ b c d A B C D : Fin 2,
    Terminal65ThirteenEightTenSevenSmall.ActualProfile
      width rows base m n l z v b c d A B C D

theorem caps_phase56_six_seven_sixtyfive_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    OriginalProfile width rows base := by
  have prior := Terminal56SixRemainingSeven.caps_phase56_six_seven_profile
    width rows hc base hb h56
  have single := prior.prior.prior.prior
  have seven := caps_phase56_six_sixteen_sixteen_seven_sixtyfive_profile
    width rows hc base hb h56 single.prior.prior.fifth56 single.sixth56 prior.seventh55
  obtain ⟨m,n,l,z,v,b,c,d,A,B,C,D,future⟩ :=
    Terminal65ThirteenEightTenSevenSmall.caps_phase65_thirteen_eight_ten_seven_small_profile
      width rows hc base hb (Nat.le_trans (by decide : 6≤8) seven.width_eight)
      seven.q65 seven.upper65
  exact {
    prior := prior,
    seven := seven,
    future := ⟨m,n,l,z,v,b,c,d,A,B,C,D,future⟩ }

theorem caps_phase56_six_seven_sixtyfive_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+65) []).take 5=[5,13,8,10,7] ∧
      (rows.getD (base+65) []).getD 5 0≤12 ∧
      ((rows.getD (base+61) []).getD 5 0=1 ∨
       (rows.getD (base+61) []).getD 5 0=5 ∨
       (rows.getD (base+61) []).getD 5 0=8) := by
  have p := caps_phase56_six_seven_sixtyfive_profile width rows hc base hb h56
  exact ⟨p.seven.q65,p.seven.upper65,p.seven.sixth61⟩

theorem caps_phase56_six_seven_future69
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    ((rows.getD (base+69) []).take 4=[12,10,1,6] ∧
      9≤(rows.getD (base+69) []).getD 4 0 ∧
      (rows.getD (base+69) []).getD 4 0≤15) ∨
    ((rows.getD (base+69) []).take 4=[12,10,1,7] ∧
      6≤(rows.getD (base+69) []).getD 4 0 ∧
      (rows.getD (base+69) []).getD 4 0≤12) := by
  have p := caps_phase56_six_seven_sixtyfive_profile width rows hc base hb h56
  obtain ⟨m,n,l,z,v,b,c,d,A,B,C,D,future⟩ := p.future
  rcases future.selected with zero | one
  · have entry : (rows.getD (base+69) []).take 4=[12,10,1,6] := by
      simpa only [zero.1,Nat.add_zero] using future.q69four
    exact Or.inl ⟨entry,by simpa only [future.vval] using zero.2.1,
      by simpa only [future.vval] using zero.2.2⟩
  · have entry : (rows.getD (base+69) []).take 4=[12,10,1,7] := by
      simpa only [one.1] using future.q69four
    exact Or.inr ⟨entry,by simpa only [future.vval] using one.2.1,
      by simpa only [future.vval] using one.2.2⟩

#print axioms profile_from_incoming
#print axioms caps_phase56_six_sixteen_sixteen_seven_sixtyfive_profile
#print axioms caps_phase56_six_seven_sixtyfive_profile
#print axioms caps_phase56_six_seven_sixtyfive_values
#print axioms caps_phase56_six_seven_future69
end W20ScalarT240.Terminal56SixSevenSixtyFive
