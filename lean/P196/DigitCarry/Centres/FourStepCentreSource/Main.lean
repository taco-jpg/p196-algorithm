import P196.DigitCarry.Centres.FourStepCentreSource.Four

/-! Arbitrarily many1010 blocks and the source's even-start rec2
classes. Cancellation requires no centre periodicity or exterior shape. -/

namespace PaperFourStepCentreSource

open PaperCentreBoundaryFlux MovingCorridorFlux Agent120.Neutral LatticeBand PaperBulkLinearCharges

theorem mixed_four_block (f : Nat→Int) (p : Nat) (hp : p%2=0) :
    mixedFlux f (p+4)=484*mixedFlux f p+fourAccum f p := by
  have hp1 : (p+1)%2≠0 := by omega
  have hp2 : (p+2)%2=0 := by omega
  have hp3 : (p+3)%2≠0 := by omega
  change clockFactor (p+3)*(clockFactor (p+2)*(clockFactor (p+1)*
    (clockFactor p*mixedFlux f p+f p)+f (p+1))+f (p+2))+f (p+3)=_
  simp only [clockFactor,hp,hp1,hp2,hp3,if_true,if_false,fourAccum]
  omega

theorem fourAccum_shift (f : Nat→Int) (a p : Nat) :
    fourAccum (fun j=>f (a+j)) p=fourAccum f (a+p) := by
  simp only [fourAccum,Nat.add_assoc]

theorem all_even_blocks (seed start k : Nat)
    (he : (orbitPairs 10 seed start).length%2=0)
    (hg : ∀ j,j<4*k → overflow 10 (orbitPairs 10 seed (start+j))=
      (if j%2=0 then 1 else 0)) :
    (orbitPairs 10 seed (start+4*k)).length=(orbitPairs 10 seed start).length+2*k ∧
    Cong 9 (mixedFlux (fun j=>orbitMidpoint seed (start+j)) (4*k)) 0 := by
  induction k with
  | zero => exact ⟨by simp,Cong.refl 9 0⟩
  | succ k ih =>
    have hp := ih (fun j hj=>hg j (by omega))
    have he' : (orbitPairs 10 seed (start+4*k)).length%2=0 := by rw [hp.1]; omega
    have h0 : overflow 10 (orbitPairs 10 seed (start+4*k))=1 := by
      simpa only [show (4*k)%2=0 by omega,if_true] using hg (4*k) (by omega)
    have h1 : overflow 10 (orbitPairs 10 seed ((start+4*k)+1))=0 := by
      simpa only [show (4*k+1)%2≠0 by omega,if_false,Nat.add_assoc] using hg (4*k+1) (by omega)
    have h2 : overflow 10 (orbitPairs 10 seed ((start+4*k)+2))=1 := by
      simpa only [show (4*k+2)%2=0 by omega,if_true,Nat.add_assoc] using hg (4*k+2) (by omega)
    have h3 : overflow 10 (orbitPairs 10 seed ((start+4*k)+3))=0 := by
      simpa only [show (4*k+3)%2≠0 by omega,if_false,Nat.add_assoc] using hg (4*k+3) (by omega)
    have hb := four_step_midpoint seed (start+4*k) he' h0 h1 h2 h3
    constructor
    · rw [show start+4*(k+1)=(start+4*k)+4 by omega,hb.1,hp.1]
      omega
    · rw [Nat.mul_succ,mixed_four_block _ _ (by omega)]
      have hf : Cong 9 (fourAccum (fun j=>orbitMidpoint seed (start+j)) (4*k)) 0 := by
        rw [fourAccum_shift]
        exact hb.2
      simpa only [Int.mul_zero,Int.zero_add] using (hp.2.mul_left 484).add hf

theorem all_even_central_sums (seed start k : Nat)
    (he : (orbitPairs 10 seed start).length%2=0)
    (hg : ∀ j,j<4*k → overflow 10 (orbitPairs 10 seed (start+j))=
      (if j%2=0 then 1 else 0)) :
    (9:Int)∣prefixSum (fun j=>(2:Int)^(4*k-1-j)*orbitCentral seed (start+j)) (4*k) := by
  have hb := (all_even_blocks seed start k he hg).2
  have hm := mixedFlux_mod9 (fun j=>orbitMidpoint seed (start+j)) (4*k)
  have hz : Cong 9 (weightedFlux (fun j=>orbitMidpoint seed (start+j)) (4*k))
      (weightedFlux (fun j=>orbitCentral seed (start+j)) (4*k)) := by
    apply weightedFlux_congr
    intro j _
    exact physical_central_mod9 (orbitPairs 10 seed (start+j))
  have hh := (hm.trans hz).symm.trans hb
  rw [weightedFlux_eq_sum] at hh
  exact (cong_zero_iff 9 _).mp hh

theorem rec2_even_return_automatic (seed L T k : Nat) (h : Rec2OrbitReturn seed L T k)
    (he : (orbitPairs 10 seed 0).length%2=0) :
    Cong 9 (mixedFlux (orbitMidpoint seed) T) 0 := by
  have hT := (rec2_central_constraint seed L T k h).1
  have ht : T=4*(48*k) := by omega
  have hh := all_even_blocks seed 0 (48*k) he (by
    intro j hj
    have hext := h.exterior j (by omega)
    have hcut := h.midpoint j (by omega)
    simpa only [Nat.zero_add] using actual_orbit_clock seed j L hext hcut)
  rw [ht]
  simpa only [Nat.zero_add] using hh.2

theorem rec2_even_length_classes (seed L T k o r : Nat) (h : Rec2OrbitReturn seed L T k)
    (ho : o=0 ∨ o=2) (hlen : (digits 10 seed).length=400+o+96*r) :
    Cong 9 (mixedFlux (orbitMidpoint seed) T) 0 := by
  apply rec2_even_return_automatic seed L T k h
  have hl : (orbitPairs 10 seed 0).length=400+o+96*r := by
    simpa only [orbitPairs,length_pairs,orbitDigits,orbit] using hlen
  rw [hl]
  rcases ho with rfl|rfl <;> omega

end PaperFourStepCentreSource

#print axioms PaperFourStepCentreSource.next_pair
#print axioms PaperFourStepCentreSource.next_length
#print axioms PaperFourStepCentreSource.next_nonempty
#print axioms PaperFourStepCentreSource.overflow_nonempty
#print axioms PaperFourStepCentreSource.output_balance
#print axioms PaperFourStepCentreSource.odd_zero_middle
#print axioms PaperFourStepCentreSource.physical_four
#print axioms PaperFourStepCentreSource.four_step_central
#print axioms PaperFourStepCentreSource.four_step_midpoint
#print axioms PaperFourStepCentreSource.mixed_four_block
#print axioms PaperFourStepCentreSource.fourAccum_shift
#print axioms PaperFourStepCentreSource.all_even_blocks
#print axioms PaperFourStepCentreSource.all_even_central_sums
#print axioms PaperFourStepCentreSource.rec2_even_return_automatic
#print axioms PaperFourStepCentreSource.rec2_even_length_classes
