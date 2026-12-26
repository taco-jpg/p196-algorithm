import P196.Periodic.Bulk.SpatialWeightsMod198.Verified
import P196.DigitCarry.Flux.CentreBoundaryFlux.Algebra
import P196.Periodic.Bulk.BulkLinearCharges.Decimal

/-! The actual period-eight rec2 exterior and its weighted source.
All carry values are the already checked unique cyclic schoolbook carries.
The finite24-step check covers every spatial residue; an exact affine
concatenation identity extends it to arbitrarily many192-step laps. -/

namespace PaperCentreBoundaryFlux

open PaperBulkLinearCharges PaperSpatialWeightsMod198 MovingCorridorFlux PaperAffineRuns

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def rec2P (t j : Nat) : Int := reference (t%8) (j%48)
def rec2A (t j : Nat) : Int := bit (witness (baseTag (t%8))).ascending (j%48)
def rec2D (t j : Nat) : Int := oldD (baseTag (t%8)) (j%48)

theorem rec2_bounds (t j : Nat) : 0≤rec2P t j ∧ rec2P t j≤18 := by
  have hh:=(validTag_bounds _ (reference_tests_valid (t%8) (Nat.mod_lt _ (by decide)))).2
    (j%48) (Nat.mod_lt _ (by decide))
  simpa only [input_base,rec2P] using hh

theorem rec2_cyclic_carries (t : Nat) :
    CyclicCarry true (rec2P t) (rec2A t) ∧ CyclicCarry false (rec2P t) (rec2D t) := by
  have hh:=actual_carry_semantics (baseTag (t%8))
    (reference_tests_valid (t%8) (Nat.mod_lt _ (by decide)))
  constructor
  · refine ⟨fun j _=>bit_binary _ _,?_⟩
    intro j hj
    simpa only [rec2A,rec2P,Nat.mod_eq_of_lt hj,
      Nat.mod_eq_of_lt (next48_bound true j),input_base] using hh.1.2 j hj
  · refine ⟨fun j _=>bit_binary _ _,?_⟩
    intro j hj
    simpa only [rec2D,rec2P,Nat.mod_eq_of_lt hj,
      Nat.mod_eq_of_lt (next48_bound false j),input_base] using hh.2.1.2 j hj

theorem rec2_carry_quotients (t j : Nat) :
    (rec2P t j+rec2A t j)/10=rec2A t (j+1) ∧
    (rec2P t j+rec2D t j)/10=rec2D t (j+47) := by
  have hc:=rec2_cyclic_carries t
  have ha:=cyclicCarry_quotient true (rec2P t) (rec2A t)
    (fun i _=>rec2_bounds t i) hc.1 (j%48) (Nat.mod_lt _ (by decide))
  have hd:=cyclicCarry_quotient false (rec2P t) (rec2D t)
    (fun i _=>rec2_bounds t i) hc.2 (j%48) (Nat.mod_lt _ (by decide))
  constructor
  · simpa only [rec2P,rec2A,next48,if_true,Nat.mod_mod,
      show (j%48+1)%48=(j+1)%48 by omega] using ha
  · simpa only [rec2P,rec2D,next48,Bool.false_eq_true,if_false,Nat.mod_mod,
      show (j%48+47)%48=(j+47)%48 by omega] using hd

theorem rec2_anchor (t : Nat) : rec2P t 0≠9 := by
  have hh:=(witnessOK_semantics _ _ (carry_data_verified _
    (reference_tests_valid (t%8) (Nat.mod_lt _ (by decide))))).1.1
  simpa only [input_base,rec2P,Nat.zero_mod] using hh

theorem rec2_carries_unique (t : Nat) (a d : Nat → Int)
    (ha : CyclicCarry true (rec2P t) a) (hd : CyclicCarry false (rec2P t) d) :
    (∀ j,j<48 → a j=rec2A t j) ∧ (∀ j,j<48 → d j=rec2D t j) := by
  have hc:=rec2_cyclic_carries t
  exact ⟨cyclicCarry_unique true _ _ _ ⟨0,by decide,rec2_anchor t⟩ ha hc.1,
    cyclicCarry_unique false _ _ _ ⟨0,by decide,rec2_anchor t⟩ hd hc.2⟩

theorem rec2_periods (t j : Nat) :
    rec2P (t+8) j=rec2P t j ∧ rec2A (t+8) j=rec2A t j ∧ rec2D (t+8) j=rec2D t j ∧
    rec2P t (j+48)=rec2P t j ∧ rec2A t (j+48)=rec2A t j ∧ rec2D t (j+48)=rec2D t j := by
  simp only [rec2P,rec2A,rec2D,Nat.add_mod_right,and_self]

theorem rec2_first_nonnine (t : Nat) : rec2P t 0≠9 := rec2_anchor t

private theorem rec2_three_anchor_data : ∀ t,t<8 → ∀ r,r<48 →
    rec2P t (r+0)≠9 ∨ rec2P t (r+1)≠9 ∨ rec2P t (r+2)≠9 := by
  decide +kernel

theorem rec2_three_anchor (t r : Nat) : ∃ k,k<3 ∧ rec2P t (r+k)≠9 := by
  have hh:=rec2_three_anchor_data (t%8) (Nat.mod_lt _ (by decide))
    (r%48) (Nat.mod_lt _ (by decide))
  have he (k : Nat) : rec2P (t%8) (r%48+k)=rec2P t (r+k) := by
    simp [rec2P,Nat.add_mod]
  rw [he 0,he 1,he 2] at hh
  rcases hh with h|h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩

private theorem ten_power_add (a b : Nat) : (10:Int)^(a+b)=(10:Int)^a*(10:Int)^b := by
  simpa only [Int.natCast_pow,Int.natCast_mul] using
    congrArg (fun n : Nat=>(n:Int)) (Nat.pow_add 10 a b)

private theorem ten_power_inverse (r : Nat) : Cong 99 ((10:Int)^r*(10:Int)^r) 1 := by
  induction r with
  | zero => exact Cong.refl 99 1
  | succ r ih =>
    have he : (10:Int)^(r+1)*(10:Int)^(r+1)=100*((10:Int)^r*(10:Int)^r) := by
      simp only [Int.pow_succ]
      change ((10:Int)^r*10)*((10:Int)^r*10)=(10*10)*((10:Int)^r*(10:Int)^r)
      ac_rfl
    rw [he]
    have hh : Cong 99 (100*((10:Int)^r*(10:Int)^r)) 100 := by
      simpa only [Int.mul_one] using ih.mul_left 100
    exact hh.trans (by unfold Cong; decide)

theorem rec2_initial_charge_zero (t : Nat) : Cong 99 (weightedWindow 10 (rec2P t) 0 48) 0 := by
  let w:=K1Charges.W2.getD (t%8) []
  have ht : t%8<K1Charges.W2.length := by
    rw [K1Charges.rec2_row_charges_zero.1]
    exact Nat.mod_lt _ (by decide)
  have hw : w∈K1Charges.W2 := by
    simpa only [w,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,Option.getD_some]
      using (List.getElem_mem ht)
  have hl : w.length=48 := K1Charges.rec2_row_charges_zero.2.1 w hw
  have hb : Cong 99 (K1Charges.charge w) 0 :=
    (cong_zero_iff 99 _).mpr (Int.dvd_of_emod_eq_zero (K1Charges.rec2_row_charges_zero.2.2 w hw))
  rw [charge_eq_dot,hl] at hb
  have he : weightedWindow 10 (rec2P t) 0 48=
      dot 48 (fun i=>(10:Int)^i) (fun i=>w.getD i 0) := by
    unfold weightedWindow window dot
    simp only [prefixSum_zero,Int.sub_zero]
    apply sum_congr
    intro i hi
    simp only [rec2P,reference,Nat.mod_eq_of_lt hi,w]
  rw [he]
  exact hb

theorem rec2_window_charge_zero (t L : Nat) :
    Cong 99 (weightedWindow 10 (rec2P t) L (L+48)) 0 := by
  have hp : Cong 99 ((10:Int)^48) 1 := by
    apply (cong_iff_emod 99 _ _).mpr
    decide +kernel
  have hcell (j : Nat) :
      Cong 99 ((10:Int)^(j+48)*rec2P t (j+48)) ((10:Int)^j*rec2P t j) := by
    rw [ten_power_add,(rec2_periods t j).2.2.2.1]
    simpa only [Int.mul_one] using (hp.mul_left ((10:Int)^j)).mul_right (rec2P t j)
  induction L with
  | zero => exact rec2_initial_charge_zero t
  | succ L ih =>
    have he : weightedWindow 10 (rec2P t) (L+1) (L+1+48)=
        weightedWindow 10 (rec2P t) L (L+48)+
        ((10:Int)^(L+48)*rec2P t (L+48)-(10:Int)^L*rec2P t L) := by
      unfold weightedWindow window
      rw [show L+1+48=(L+48)+1 by omega,
        prefixSum_succ (fun i=>(10:Int)^i*rec2P t i) (L+48),
        prefixSum_succ (fun i=>(10:Int)^i*rec2P t i) L]
      omega
    rw [he]
    simpa only [Int.sub_self,Int.zero_add] using
      ih.add ((hcell L).sub (Cong.refl 99 ((10:Int)^L*rec2P t L)))

theorem rec2_rotated_charge_zero (t r : Nat) :
    Cong 99 (weightedWindow 10 (fun j=>rec2P t (r+j)) 0 48) 0 := by
  have he : weightedWindow 10 (rec2P t) r (r+48)=
      (10:Int)^r*weightedWindow 10 (fun j=>rec2P t (r+j)) 0 48 := by
    unfold weightedWindow
    have hh:=prefixSum_shift (fun j=>(10:Int)^j*rec2P t j) r 48
    rw [Nat.add_comm 48 r] at hh
    rw [← hh,window,prefixSum_zero,Int.sub_zero,← sum_mul_left]
    apply sum_congr
    intro j _
    rw [show j+r=r+j by omega,ten_power_add,Int.mul_assoc]
  have hw:=rec2_window_charge_zero t r
  rw [he] at hw
  have hinv:=ten_power_inverse r
  have hh:=hinv.mul_right (weightedWindow 10 (fun j=>rec2P t (r+j)) 0 48)
  have hh':=hw.mul_left ((10:Int)^r)
  simp only [Int.mul_assoc,Int.one_mul,Int.mul_zero] at hh hh'
  exact hh.symm.trans hh'

def exteriorSource (t r : Nat) : Int :=
  if t%2=0 then rec2P t (r+47)+rec2A t r-10*rec2D t (r+46)
  else rec2A t r-10*rec2D t (r+47)

def exteriorAccum (r : Nat) : Nat → Int
  | 0 => 0
  | t+1 => 2*exteriorAccum r t+exteriorSource t r

theorem exterior_source_residue (t r : Nat) : exteriorSource t (r%48)=exteriorSource t r := by
  simp only [exteriorSource,rec2P,rec2A,rec2D,Nat.mod_mod,
    show (r%48+47)%48=(r+47)%48 by omega,
    show (r%48+46)%48=(r+46)%48 by omega]

theorem exterior_source_lap (r t p : Nat) (hp : p%8=0) :
    exteriorSource (p+t) r=exteriorSource t r := by
  have h2 : p%2=0 := by omega
  simp only [exteriorSource,rec2P,rec2A,rec2D,Nat.add_mod,hp,h2,Nat.zero_add,Nat.mod_mod]

theorem exterior_accum_residue (r t : Nat) : exteriorAccum (r%48) t=exteriorAccum r t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [exteriorAccum,exteriorAccum,ih,exterior_source_residue]

theorem exterior_accum_shift (r p : Nat) (hp : p%8=0) (n : Nat) :
    exteriorAccum r (p+n)=2^n*exteriorAccum r p+exteriorAccum r n := by
  induction n with
  | zero => simp only [Nat.add_zero,Int.pow_zero,Int.one_mul,exteriorAccum,Int.add_zero]
  | succ n ih =>
    change 2*exteriorAccum r (p+n)+exteriorSource (p+n) r=
      2^(n+1)*exteriorAccum r p+(2*exteriorAccum r n+exteriorSource n r)
    rw [ih,exterior_source_lap r n p hp,Int.mul_add,Int.pow_succ]
    ac_rfl

private theorem exterior_24_residues : ∀ r,r<48 → exteriorAccum r 24%9=0 := by
  decide +kernel

theorem exterior_24_zero (r : Nat) : Cong 9 (exteriorAccum r 24) 0 := by
  apply (cong_iff_emod 9 _ _).mpr
  rw [← exterior_accum_residue r 24]
  exact exterior_24_residues (r%48) (Nat.mod_lt _ (by decide))

theorem exterior_24_laps (r k : Nat) : Cong 9 (exteriorAccum r (24*k)) 0 := by
  induction k with
  | zero => exact Cong.refl 9 0
  | succ k ih =>
    rw [Nat.mul_succ,exterior_accum_shift r (24*k) (by omega)]
    simpa only [Int.mul_zero,Int.zero_add] using
      (ih.mul_left (2^24)).add (exterior_24_zero r)

theorem exterior_192_laps (r k : Nat) : Cong 9 (exteriorAccum r (192*k)) 0 := by
  have he : 192*k=24*(8*k) := by omega
  rw [he]
  exact exterior_24_laps r (8*k)

end PaperCentreBoundaryFlux

#print axioms PaperCentreBoundaryFlux.rec2_bounds
#print axioms PaperCentreBoundaryFlux.rec2_cyclic_carries
#print axioms PaperCentreBoundaryFlux.rec2_carry_quotients
#print axioms PaperCentreBoundaryFlux.rec2_anchor
#print axioms PaperCentreBoundaryFlux.rec2_carries_unique
#print axioms PaperCentreBoundaryFlux.rec2_periods
#print axioms PaperCentreBoundaryFlux.rec2_first_nonnine
#print axioms PaperCentreBoundaryFlux.rec2_three_anchor
#print axioms PaperCentreBoundaryFlux.rec2_initial_charge_zero
#print axioms PaperCentreBoundaryFlux.rec2_window_charge_zero
#print axioms PaperCentreBoundaryFlux.rec2_rotated_charge_zero
#print axioms PaperCentreBoundaryFlux.exterior_source_residue
#print axioms PaperCentreBoundaryFlux.exterior_source_lap
#print axioms PaperCentreBoundaryFlux.exterior_accum_residue
#print axioms PaperCentreBoundaryFlux.exterior_accum_shift
#print axioms PaperCentreBoundaryFlux.exterior_24_zero
#print axioms PaperCentreBoundaryFlux.exterior_24_laps
#print axioms PaperCentreBoundaryFlux.exterior_192_laps
