import P196.Agent104P620Witness.PrefixInverse

/-!
Paired tenth-column bounds for the SAME I8=8, I9=12 branch.
The growing incoming chain forces I10>=9, while two nongrowing
successor maps and their retained reverse ports force I10<=8.
This scalar file asserts no actual occurrence or global closure.
-/
namespace Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem eight_after_thirteen_source
    (a r s : Nat) (haLower : 6≤a) (haUpper : a≤17)
    (hr : r<2) (hs : s<2)
    (hreverse : carry a s=r)
    (hem : 8=lowDigit a 1+lowDigit 13 r) :
    a=13 ∧ r=1 := by
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hr01 with rfl | rfl
  · have ha9 : a≤9 := by
      unfold carry at hreverse
      omega
    have he : 8=(a+1)%10+3 := by
      simpa only [lowDigit,Nat.add_zero,Nat.reduceMod] using hem
    omega
  · have ha9 : 9≤a := by
      unfold carry at hreverse
      omega
    have he : 8=(a+1)%10+4 := by
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
    exact ⟨by omega,rfl⟩

theorem twelve_after_thirteen_bounded_source
    (a r s : Nat) (haUpper : a≤16) (hr : r<2) (hs : s<2)
    (hreverse : carry a s=r)
    (hem : 12=lowDigit a 1+lowDigit 13 r) :
    a=8 ∧ r=0 := by
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hr01 with rfl | rfl
  · have ha9 : a≤9 := by
      unfold carry at hreverse
      omega
    have he : 12=(a+1)%10+3 := by
      simpa only [lowDigit,Nat.add_zero,Nat.reduceMod] using hem
    exact ⟨by omega,rfl⟩
  · have ha9 : 9≤a := by
      unfold carry at hreverse
      omega
    have he : 12=(a+1)%10+4 := by
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
    omega

theorem two_then_eight_growing_lower
    (u a r j b s i : Nat) (hu : u<2) (hr : r<2) (hb : b<2)
    (hQJ : j=lowDigit a u+lowDigit (2+9*u) r)
    (hJback : carry j s=b)
    (hJI : i=lowDigit j 0+lowDigit 8 b) : 9≤i := by
  have hlast : 1≤lowDigit (2+9*u) r := by
    have hu01 : u=0 ∨ u=1 := by omega
    rcases hu01 with rfl | rfl <;> unfold lowDigit <;> omega
  have hj : 1≤j := by omega
  have hb01 : b=0 ∨ b=1 := by omega
  rcases hb01 with rfl | rfl
  · have hjlt : j<10 := by
      unfold carry at hJback
      omega
    have he : i=j+8 := by
      simpa only [lowDigit,Nat.add_zero,Nat.mod_eq_of_lt hjlt,
        Nat.reduceMod] using hJI
    omega
  · have he : i=j%10+9 := by
      simpa only [lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hJI
    omega

theorem eight_twelve_ninth_ports
    (h g ir hr gr : Nat) (hir : ir<2) (hhr : hr<2)
    (hIH : h=lowDigit 12 0+lowDigit 12 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGback : carry g gr=0) :
    h=4 ∧ g=9 ∧ ir=0 ∧ hr=0 ∧ gr=0 := by
  have hh : h=4+ir := by
    have hi01 : ir=0 ∨ ir=1 := by omega
    rcases hi01 with rfl | rfl <;>
      simp only [lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hIH <;>
      omega
  have hh1 : h+1<10 := by omega
  have hhrsmall : h+hr<10 := by omega
  have hg : g=2*h+1+hr := by
    simp only [lowDigit,Nat.mod_eq_of_lt hh1,
      Nat.mod_eq_of_lt hhrsmall] at hHG
    omega
  have hsmall : g+gr<10 := by
    unfold carry at hGback
    omega
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem three_zero_reverse_tenth_upper
    (i h g ir hr gr : Nat)
    (hIback : carry i ir=0)
    (hHback : carry h hr=0)
    (hGback : carry g gr=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr) : i≤8 := by
  have hi9 : i≤9 := by
    unfold carry at hIback
    omega
  by_cases hieq : i=9
  · have hir0 : ir=0 := by
      have he := hIback
      rw [hieq] at he
      unfold carry at he
      omega
    have hh9 : h=9 := by
      simpa only [hieq,hir0,lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using hIH
    have hhr0 : hr=0 := by
      have he := hHback
      rw [hh9] at he
      unfold carry at he
      omega
    have hg18 : g=18 := by
      simpa only [hh9,hhr0,lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using hHG
    have he := hGback
    rw [hg18] at he
    unfold carry at he
    omega
  · omega

end Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar

#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.eight_after_thirteen_source
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.twelve_after_thirteen_bounded_source
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.two_then_eight_growing_lower
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.eight_twelve_ninth_ports
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.three_zero_reverse_tenth_upper
