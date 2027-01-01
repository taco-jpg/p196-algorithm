import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
Scalar consequences of the SAME I8=3 successor ports.
The eighth-row calculation fixes the next reverse ports. The outgoing
ninth calculation excludes I9=9 and I9>=15, while the incoming base-two
bound excludes I9=10. The conclusions retain all stated hypotheses.
-/
namespace Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar

open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem three_eighth_values
    (h g f e hr gr fr er : Nat)
    (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hEback : SevenColumn.carry e er=0)
    (hIH : h=SevenColumn.lowDigit 3 1+SevenColumn.lowDigit 3 1)
    (hHG : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h hr)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g gr)
    (hFE : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f fr) :
    h=8 ∧ hr=0 ∧ g=16 ∧ f=13+gr ∧ e=6+2*gr+fr := by
  have hh8 : h=8 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
  have hhMod : (8+hr)%10=8+hr := Nat.mod_eq_of_lt (by omega)
  have hgEq : g=16+hr := by
    rw [hh8] at hHG
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod,hhMod] at hHG
    omega
  have hgl : (g+1)%10+10=g+1 := by omega
  have hgrm : (g+gr)%10+10=g+gr := by omega
  have hfEq : f+20=2*g+1+gr := by
    unfold SevenColumn.lowDigit at hGF
    omega
  have hfl : f%10+10=f := by omega
  have hfrm : (f+fr)%10+10=f+fr := by omega
  have heEq : e+20=2*f+fr := by
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hFE
    omega
  have heLt : e+er<10 := by
    unfold SevenColumn.carry at hEback
    omega
  exact ⟨hh8,by omega,by omega,by omega,by omega⟩

theorem three_ninth_outgoing_bounds
    (i h g f e bi bh bg bf be p q : Nat)
    (hi : i≤18) (hbi : bi<2) (hbg : bg<2) (hbf : bf<2)
    (hIback : SevenColumn.carry i bi=1)
    (hHback : SevenColumn.carry h bh=0)
    (hGback : SevenColumn.carry g bg=p)
    (hFback : SevenColumn.carry f bf=q)
    (hEprevious : SevenColumn.carry (6+2*p+q) (SevenColumn.carry e be)=0)
    (hIH : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hHG : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (hFE : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    10≤i ∧ i≤14 := by
  have hi9 : 9≤i := by
    unfold SevenColumn.carry at hIback
    omega
  have hhLt : h+bh<10 := by
    unfold SevenColumn.carry at hHback
    omega
  have hnotNine : i≠9 := by
    intro hiNine
    subst i
    have hbi1 : bi=1 := by
      change (9+bi)/10=1 at hIback
      omega
    have hh9 : h=9 := by
      simpa only [hbi1,SevenColumn.lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using hIH
    have hbh0 : bh=0 := by omega
    have hg18 : g=18 := by
      simpa only [hh9,hbh0,SevenColumn.lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using hHG
    have hp1 : p=1 := by
      rw [hg18] at hGback
      unfold SevenColumn.carry at hGback
      omega
    have hgm : (18+bg)%10=8+bg := by omega
    have hfEq : f=17+bg := by
      rw [hg18] at hGF
      simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hgm] at hGF
      omega
    have hq1 : q=1 := by
      unfold SevenColumn.carry at hFback
      omega
    rw [hp1,hq1] at hEprevious
    change (9+SevenColumn.carry e be)/10=0 at hEprevious
    have heCarry : SevenColumn.carry e be=0 := by omega
    have heLt : e+be<10 := by
      unfold SevenColumn.carry at heCarry
      omega
    have hfl : (f+1)%10+10=f+1 := by omega
    have hfr : (f+bf)%10+10=f+bf := by omega
    unfold SevenColumn.lowDigit at hFE
    omega
  have hilo : 10≤i := by omega
  have him : i%10+10=i := by omega
  have hirm : (i+bi)%10+10=i+bi := by omega
  have hhLinear : h+20=2*i+bi := by
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hIH
    omega
  exact ⟨hilo,by omega⟩

theorem three_ninth_incoming_positive
    (u a r j s i : Nat) (hu : u<2) (hr : r<2)
    (hprevious : SevenColumn.carry (2+9*u) r=u)
    (hQJ : j=SevenColumn.lowDigit a u+SevenColumn.lowDigit (2+9*u) r)
    (hJback : SevenColumn.carry j s=0)
    (hJI : i=SevenColumn.lowDigit j 1+9)
    (hi : 10≤i) :
    11≤i := by
  have hjPositive := growing_output_bounds 2 u j a r hu hr hprevious hQJ
  have hjLt : j+s<10 := by
    unfold SevenColumn.carry at hJback
    omega
  have hj8 : j≤8 := by
    by_cases hjSmall : j≤8
    · exact hjSmall
    · have hj9 : j=9 := by omega
      have hi9 : i=9 := by
        simpa only [hj9,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,
          Nat.zero_add] using hJI
      omega
  have hrem : (j+1)%10=j+1 := Nat.mod_eq_of_lt (by omega)
  simp only [SevenColumn.lowDigit,hrem] at hJI
  omega

end Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar

#print axioms Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_eighth_values
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_ninth_outgoing_bounds
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_ninth_incoming_positive
