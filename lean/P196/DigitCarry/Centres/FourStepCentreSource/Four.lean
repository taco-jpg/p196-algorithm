import P196.DigitCarry.Centres.FourStepCentreSource.Actual

/-! The shared actual central output digit makes the four physical
midpoint sources cancel modulo9 for the1010 clock. -/

namespace PaperFourStepCentreSource

open PaperCentreBoundaryFlux MovingCorridorFlux Agent120.Neutral LatticeBand PaperBulkLinearCharges

def fourAccum (f : Nat→Int) (t : Nat) : Int :=
  22*(2*f t+f (t+1))+2*f (t+2)+f (t+3)

theorem physical_four (P₀ P₁ P₂ P₃ : List Nat)
    (h01 : P₁=pairs (normalizedDigits 10 P₀))
    (h12 : P₂=pairs (normalizedDigits 10 P₁))
    (h23 : P₃=pairs (normalizedDigits 10 P₂))
    (he : P₀.length%2=0)
    (hg0 : overflow 10 P₀=1) (hg1 : overflow 10 P₁=0)
    (hg2 : overflow 10 P₂=1) (hg3 : overflow 10 P₃=0) :
    P₃.length=P₀.length+2 ∧
    Cong 9 (8*centralSource P₀+4*centralSource P₁+2*centralSource P₂+centralSource P₃) 0 := by
  have hp0 := List.length_pos_iff.mpr (overflow_nonempty P₀ hg0)
  have hn0 := half_even P₀ he
  have hh0 : 0<halfLength P₀ := by omega
  have hn1 : P₁.length=P₀.length+1 := by
    rw [h01,length_pairs,normalizedDigits_length 10 P₀ (by change overflow 10 P₀≤1; omega)]
    change P₀.length+overflow 10 P₀=P₀.length+1
    rw [hg0]
  have hn2 : P₂.length=P₁.length := by
    rw [h12,length_pairs,normalizedDigits_length 10 P₁ (by change overflow 10 P₁≤1; omega)]
    change P₁.length+overflow 10 P₁=P₁.length
    rw [hg1,Nat.add_zero]
  have hn3 : P₃.length=P₂.length+1 := by
    rw [h23,length_pairs,normalizedDigits_length 10 P₂ (by change overflow 10 P₂≤1; omega)]
    change P₂.length+overflow 10 P₂=P₂.length+1
    rw [hg2]
  have he1 : P₁.length%2≠0 := by omega
  have he2 : P₂.length%2≠0 := by omega
  have he3 : P₃.length%2=0 := by omega
  have hh1 : halfLength P₁=halfLength P₀+1 := by unfold halfLength; omega
  have hh2 : halfLength P₂=halfLength P₀+1 := by unfold halfLength; omega
  have hmid1 : coeffField P₁ (halfLength P₀)=2*outputDigit 10 P₀ (halfLength P₀) := by
    rw [h01]
    exact even_new_midpoint 10 P₀ he hg0 hh0
  have hmid2 : coeffField P₂ (halfLength P₀)=2*outputDigit 10 P₁ (halfLength P₀) := by
    have hh := odd_zero_middle P₁ he1 hg1
    rw [hh1,show halfLength P₀+1-1=halfLength P₀ by omega] at hh
    rw [h12]
    exact hh
  have hb := output_balance P₁ (halfLength P₀) (by omega)
  rw [hmid1] at hb
  have hz0 : centralSource P₀=outputDigit 10 P₀ (halfLength P₀) := by
    simp only [centralSource,he,hg0,if_true,Nat.one_ne_zero,if_false]
  have hz1 : centralSource P₁=lowCarryField 10 P₁ (halfLength P₀)-
      lowCarryField 10 P₁ (halfLength P₀+1) := by
    simp only [centralSource,he1,hg1,if_true,if_false,hh1,Nat.add_sub_cancel]
  have hz2 : centralSource P₂= -2*outputDigit 10 P₁ (halfLength P₀) := by
    simp only [centralSource,he2,hg2,if_false,Nat.one_ne_zero,hh2,Nat.add_sub_cancel,hmid2]
    rw [Int.neg_mul]
  have hz3 : centralSource P₃=0 := by
    simp only [centralSource,he3,hg3,if_true]
  have hpair : Cong 9 (2*centralSource P₀+centralSource P₁) (outputDigit 10 P₁ (halfLength P₀)) := by
    rw [hz0,hz1]
    unfold Cong
    exact ⟨lowCarryField 10 P₁ (halfLength P₀+1),by omega⟩
  refine ⟨by omega,?_⟩
  have hh := (hpair.mul_left 4).add (Cong.refl 9 (2*centralSource P₂+centralSource P₃))
  have hl : 4*(2*centralSource P₀+centralSource P₁)+(2*centralSource P₂+centralSource P₃)=
      8*centralSource P₀+4*centralSource P₁+2*centralSource P₂+centralSource P₃ := by omega
  have hr : 4*outputDigit 10 P₁ (halfLength P₀)+(2*centralSource P₂+centralSource P₃)=0 := by
    rw [hz2,hz3]
    omega
  rwa [hl,hr] at hh

theorem four_step_central (seed t : Nat)
    (he : (orbitPairs 10 seed t).length%2=0)
    (hg0 : overflow 10 (orbitPairs 10 seed t)=1)
    (hg1 : overflow 10 (orbitPairs 10 seed (t+1))=0)
    (hg2 : overflow 10 (orbitPairs 10 seed (t+2))=1)
    (hg3 : overflow 10 (orbitPairs 10 seed (t+3))=0) :
    (orbitPairs 10 seed (t+4)).length=(orbitPairs 10 seed t).length+2 ∧
    Cong 9 (8*orbitCentral seed t+4*orbitCentral seed (t+1)+
      2*orbitCentral seed (t+2)+orbitCentral seed (t+3)) 0 := by
  have hn0 := overflow_nonempty _ hg0
  have hn1 := next_nonempty seed t hn0
  have hn2 : orbitPairs 10 seed (t+2)≠[] := by simpa only [Nat.add_assoc] using next_nonempty seed (t+1) hn1
  have hn3 : orbitPairs 10 seed (t+3)≠[] := by simpa only [Nat.add_assoc] using next_nonempty seed (t+2) hn2
  have h01 := next_pair seed t hn0
  have h12 : orbitPairs 10 seed (t+2)=pairs (normalizedDigits 10 (orbitPairs 10 seed (t+1))) := by
    simpa only [Nat.add_assoc] using next_pair seed (t+1) hn1
  have h23 : orbitPairs 10 seed (t+3)=pairs (normalizedDigits 10 (orbitPairs 10 seed (t+2))) := by
    simpa only [Nat.add_assoc] using next_pair seed (t+2) hn2
  have hh := physical_four _ _ _ _ h01 h12 h23 he hg0 hg1 hg2 hg3
  have hl := next_length seed (t+3) hn3
  have h34 : (orbitPairs 10 seed (t+4)).length=(orbitPairs 10 seed (t+3)).length := by
    simpa only [hg3,Nat.add_zero,Nat.add_assoc] using hl
  exact ⟨h34.trans hh.1,hh.2⟩

theorem four_step_midpoint (seed t : Nat)
    (he : (orbitPairs 10 seed t).length%2=0)
    (hg0 : overflow 10 (orbitPairs 10 seed t)=1)
    (hg1 : overflow 10 (orbitPairs 10 seed (t+1))=0)
    (hg2 : overflow 10 (orbitPairs 10 seed (t+2))=1)
    (hg3 : overflow 10 (orbitPairs 10 seed (t+3))=0) :
    (orbitPairs 10 seed (t+4)).length=(orbitPairs 10 seed t).length+2 ∧
    Cong 9 (fourAccum (orbitMidpoint seed) t) 0 := by
  have hh := four_step_central seed t he hg0 hg1 hg2 hg3
  refine ⟨hh.1,?_⟩
  have h0 := physical_central_mod9 (orbitPairs 10 seed t)
  have h1 := physical_central_mod9 (orbitPairs 10 seed (t+1))
  have h2 := physical_central_mod9 (orbitPairs 10 seed (t+2))
  have h3 := physical_central_mod9 (orbitPairs 10 seed (t+3))
  have h22 : Cong 9 22 4 := by unfold Cong; decide
  have hp := (((h0.mul_left 2).add h1).mul_left 22).trans
    (h22.mul_right (2*orbitCentral seed t+orbitCentral seed (t+1)))
  have ht := (hp.add (h2.mul_left 2)).add h3
  change Cong 9 (fourAccum (orbitMidpoint seed) t)
    (4*(2*orbitCentral seed t+orbitCentral seed (t+1))+2*orbitCentral seed (t+2)+orbitCentral seed (t+3)) at ht
  have hr : (4*(2*orbitCentral seed t+orbitCentral seed (t+1))+2*orbitCentral seed (t+2))+
      orbitCentral seed (t+3)=8*orbitCentral seed t+4*orbitCentral seed (t+1)+
      2*orbitCentral seed (t+2)+orbitCentral seed (t+3) := by omega
  rw [hr] at ht
  exact ht.trans hh.2

end PaperFourStepCentreSource
