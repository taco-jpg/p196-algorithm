import P196.Agent104P620Witness.PrefixInverse

/-!
A paired incoming/outgoing contradiction for the SAME I8=3, I9=14 arm.
The reverse E8 equation gives I10<=4 through I-to-H-to-G-to-F.
The retained incoming two-then-four growing maps give I10>=5.
This file makes no actual-orbit, first-hit, or global-exclusion claim.
-/
namespace Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem fourteen_ninth_ports
    (h g f e p q bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (rh : carry h bh=0) (rg : carry g bg=p) (rf : carry f bf=q)
    (re : carry (6+2*p+q) (carry e be)=0)
    (ih : h=lowDigit 14 0+lowDigit 14 bi)
    (hg : g=lowDigit h 0+lowDigit h bh)
    (gf : f=lowDigit g 1+lowDigit g bg)
    (fe : e=lowDigit f 1+lowDigit f bf) :
    bi=0 ∧ bh=0 ∧ p=1 ∧ q=1 ∧ h=8 ∧ g=16 ∧
    f=13+bg ∧ e=7+2*bg+bf ∧ 2*bg+bf+be≤2 := by
  have _port_hypotheses := And.intro hbi (And.intro hbh (And.intro hbg hbf))
  have hh : h=8+bi := by
    unfold lowDigit at ih
    omega
  have hhsmall : h+bh<10 := by
    unfold carry at rh
    omega
  have hgvalue : g=2*h+bh := by
    unfold lowDigit at hg
    omega
  have hgbounds : 16≤g ∧ g≤18 := by omega
  have hp1 : p=1 := by
    unfold carry at rg
    omega
  have hfvalue : f+19=2*g+bg := by
    unfold lowDigit at gf
    omega
  have hfbounds : 13≤f ∧ f≤18 := by omega
  have hq1 : q=1 := by
    unfold carry at rf
    omega
  have hevalue : e+19=2*f+bf := by
    unfold lowDigit at fe
    omega
  have hezero : carry e be=0 := by
    change (6+2*p+q+carry e be)/10=0 at re
    rw [hp1,hq1] at re
    omega
  have hesmall : e+be≤9 := by
    unfold carry at hezero
    omega
  omega

theorem fourteen_tenth_nine_impossible
    (h g f bi bh bg bf be ci ch cg cf : Nat)
    (hci : ci<2) (hch : ch<2) (hcg : cg<2) (hcf : cf<2)
    (hbi : bi=0) (hbh : bh=0) (hports : 2*bg+bf+be≤2)
    (ri : carry 9 ci=bi) (rh : carry h ch=bh)
    (rg : carry g cg=bg) (rf : carry f cf=bf)
    (ih : h=lowDigit 9 1+lowDigit 9 ci)
    (hg : g=lowDigit h 0+lowDigit h ch)
    (gf : f=lowDigit g 1+lowDigit g cg) : False := by
  have _port_hypotheses := And.intro hci (And.intro hch (And.intro hcg hcf))
  have hci0 : ci=0 := by
    rw [hbi] at ri
    unfold carry at ri
    omega
  have hh9 : h=9 := by
    simpa only [hci0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using ih
  have hch0 : ch=0 := by
    rw [hh9,hbh] at rh
    unfold carry at rh
    omega
  have hg18 : g=18 := by
    simpa only [hh9,hch0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hg
  have hbg1 : bg=1 := by
    rw [hg18] at rg
    unfold carry at rg
    omega
  have hfvalue : f=17+cg := by
    rw [hg18] at gf
    unfold lowDigit at gf
    omega
  have hbf1 : bf=1 := by
    unfold carry at rf
    omega
  omega

theorem fourteen_tenth_at_most_four
    (i h g f bi bh bg bf be ci ch cg cf : Nat)
    (hci : ci<2) (hch : ch<2) (hcg : cg<2) (hcf : cf<2)
    (hbi : bi=0) (hbh : bh=0) (hports : 2*bg+bf+be≤2)
    (ri : carry i ci=bi) (rh : carry h ch=bh)
    (rg : carry g cg=bg) (rf : carry f cf=bf)
    (ih : h=lowDigit i 1+lowDigit i ci)
    (hg : g=lowDigit h 0+lowDigit h ch)
    (gf : f=lowDigit g 1+lowDigit g cg) : i≤4 := by
  have hi9 : i≤9 := by
    rw [hbi] at ri
    unfold carry at ri
    omega
  have hine : i≠9 := by
    intro heq
    rcases heq with rfl
    exact fourteen_tenth_nine_impossible h g f bi bh bg bf be ci ch cg cf
      hci hch hcg hcf hbi hbh hports ri rh rg rf ih hg gf
  have hi8 : i≤8 := by omega
  have hhvalue : h=2*i+1+ci := by
    unfold lowDigit at ih
    omega
  have hhsmall : h≤9 := by
    rw [hbh] at rh
    unfold carry at rh
    omega
  omega

theorem two_then_four_growing_lower
    (u a r j b s i : Nat) (hu : u<2) (hr : r<2) (hb : b<2)
    (hQJ : j=lowDigit a u+lowDigit (2+9*u) r)
    (hJback : carry j s=b)
    (hJI : i=lowDigit j 0+lowDigit 4 b) : 5≤i := by
  have hlast : 1≤lowDigit (2+9*u) r := by
    have hu01 : u=0 ∨ u=1 := by omega
    rcases hu01 with rfl | rfl <;> unfold lowDigit <;> omega
  have hj : 1≤j := by omega
  have hb01 : b=0 ∨ b=1 := by omega
  rcases hb01 with rfl | rfl
  · have hjlt : j<10 := by
      unfold carry at hJback
      omega
    unfold lowDigit at hJI
    omega
  · unfold lowDigit at hJI
    omega

end Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar

#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_ninth_ports
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_tenth_nine_impossible

#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_tenth_at_most_four
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.two_then_four_growing_lower
