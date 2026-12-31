import P196.Agent104P620Witness.PrefixInverse

/-!
Scalar carry bounds for the SAME I8=3,I9=11 history.
The incoming lower bound conflicts with the outgoing upper bound
only under the stated zero reverse-carry premise. The full family remains open.
-/
namespace Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar

open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem one_after_two_source_nine
    (u a r s : Nat) (hu : u<2) (ha : a≤18)
    (hr : r<2)
    (hreverse : carry a s=r)
    (hem : 1=lowDigit a u+lowDigit (2+9*u) r) :
    u=1 ∧ a=9 ∧ r=0 ∧ s=0 := by
  have hu01 : u=0 ∨ u=1 := by omega
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hu01 with rfl | rfl
  · have hlast : 2≤lowDigit (2+9*0) r := by
      unfold lowDigit
      omega
    omega
  · rcases hr01 with rfl | rfl
    · have he : 1=(a+1)%10+1 := by
        simpa only [lowDigit,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero,
          Nat.reduceMod] using hem
      have ha9 : a=9 := by omega
      have hs0 : s=0 := by
        rw [ha9] at hreverse
        unfold carry at hreverse
        omega
      exact ⟨rfl,ha9,rfl,hs0⟩
    · have hlast : lowDigit (2+9*1) 1=2 := by decide +kernel
      omega

theorem nine_then_one_growing_lower
    (a j b s i : Nat) (hb : b<2)
    (hQJ : j=lowDigit a 1+9)
    (hJback : carry j s=b)
    (hJI : i=lowDigit j 0+lowDigit 1 b) :
    2≤i := by
  have hj : 9≤j := by omega
  have hb01 : b=0 ∨ b=1 := by omega
  rcases hb01 with rfl | rfl
  · have hj9 : j=9 := by
      unfold carry at hJback
      omega
    have hi10 : i=10 := by
      simpa only [hj9,lowDigit,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd]
        using hJI
    omega
  · have he : i=j%10+2 := by
      simpa only [lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hJI
    omega

theorem eleven_ninth_zero_f_reverse
    (h g f ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hIH : h=lowDigit 11 0+lowDigit 11 ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFback : carry f fr=0) :
    ir=0 ∧ hr=0 ∧ gr=0 := by
  have hh : h=2+ir := by
    unfold lowDigit at hIH
    omega
  have hhSmall : h+hr<10 := by omega
  have hhLower : h<10 := by omega
  have hg : g=2*h+hr := by
    simp only [lowDigit,Nat.add_zero,Nat.mod_eq_of_lt hhLower,
      Nat.mod_eq_of_lt hhSmall] at hHG
    omega
  have hgSmall : g+gr<10 := by omega
  have hgOne : g+1<10 := by omega
  have hf : f=2*g+1+gr := by
    simp only [lowDigit,Nat.mod_eq_of_lt hgOne,Nat.mod_eq_of_lt hgSmall] at hGF
    omega
  have hfSmall : f<10 := by
    unfold carry at hFback
    omega
  exact ⟨by omega,by omega,by omega⟩

theorem three_zero_reverse_tenth_at_most_one
    (i h g ir hr gr : Nat)
    (hIback : carry i ir=0)
    (hHback : carry h hr=0)
    (hGback : carry g gr=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr) :
    i≤1 := by
  have hi9 : i≤9 := by
    unfold carry at hIback
    omega
  have hiNotNine : i≠9 := by
    intro hiNine
    have hir0 : ir=0 := by
      have he := hIback
      rw [hiNine] at he
      unfold carry at he
      omega
    have hh9 : h=9 := by
      simpa only [hiNine,hir0,lowDigit,Nat.reduceAdd,Nat.reduceMod]
        using hIH
    have hhr0 : hr=0 := by
      have he := hHback
      rw [hh9] at he
      unfold carry at he
      omega
    have hg18 : g=18 := by
      simpa only [hh9,hhr0,lowDigit,Nat.add_zero,Nat.reduceMod,
        Nat.reduceAdd] using hHG
    have he := hGback
    rw [hg18] at he
    unfold carry at he
    omega
  have hiOne : i+1<10 := by omega
  have hiBack : i+ir<10 := by
    unfold carry at hIback
    omega
  have hh : h=2*i+1+ir := by
    simp only [lowDigit,Nat.mod_eq_of_lt hiOne,Nat.mod_eq_of_lt hiBack] at hIH
    omega
  have hhBack : h+hr<10 := by
    unfold carry at hHback
    omega
  have hhSmall : h<10 := by omega
  have hg : g=2*h+hr := by
    simp only [lowDigit,Nat.add_zero,Nat.mod_eq_of_lt hhSmall,
      Nat.mod_eq_of_lt hhBack] at hHG
    omega
  have hgSmall : g<10 := by
    unfold carry at hGback
    omega
  omega

end Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar

#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.one_after_two_source_nine
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.nine_then_one_growing_lower
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.eleven_ninth_zero_f_reverse
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.three_zero_reverse_tenth_at_most_one
