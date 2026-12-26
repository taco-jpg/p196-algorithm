import P196.DigitCarry.Flux.CentreBoundaryFlux.Clock

/-! The next physical coefficient row recovers the descending carry
modulo2. This removes every right-lookahead premise from the returned
orbit theorem: only the literal exterior below the cut is required. -/

namespace PaperCentreBoundaryFlux

open MovingCorridorFlux PaperBulkLinearCharges Agent120.Neutral LatticeBand

def rec2CarrySignature (t j : Nat) : Int :=
  if t%2=0 then rec2P (t+1) (j+1)-rec2P t (j+1)-rec2P t j-rec2A t (j+1)
  else rec2P (t+1) j-rec2A t j

private theorem rec2_signature_data : ∀ t,t<8 → ∀ j,j<48 →
    rec2CarrySignature t j%2=rec2D t j%2 := by
  decide +kernel

theorem rec2_carry_signature (t j : Nat) : Cong 2 (rec2CarrySignature t j) (rec2D t j) := by
  apply (cong_iff_emod 2 _ _).mpr
  have hh := rec2_signature_data (t%8) (Nat.mod_lt _ (by decide))
    (j%48) (Nat.mod_lt _ (by decide))
  have ht : (t%8)%2=t%2 := by omega
  have ht1 : (t%8+1)%8=(t+1)%8 := by omega
  have hj1 : (j%48+1)%48=(j+1)%48 := by omega
  simpa only [rec2CarrySignature,rec2P,rec2A,rec2D,ht,ht1,hj1,Nat.mod_mod] using hh

theorem physical_zero_signature (P : List Nat) (hsym : P.reverse=P)
    (hg : overflow 10 P=0) (i : Nat) (hi0 : 0<i) (hi : i<P.length) :
    Cong 2 (nextCoeffField 10 P i-lowCarryField 10 P i) (descendingCarry 10 P i) := by
  have hbound : (norm 10 P 0).2≤1 := by change overflow 10 P≤1; omega
  have hg' : (norm 10 P 0).2=0 := hg
  have hh := physical_column 10 P hsym hbound i (by rw [hg']; omega)
  simp only [hg',Nat.add_zero] at hh
  have hb1 : highCarryField 10 P (i+1)=descendingCarry 10 P i := by
    unfold highCarryField descendingCarry
    rw [show P.length-(i+1)=P.length-1-i by omega]
  have hb0 : highCarryField 10 P i=descendingCarry 10 P (i-1) := by
    unfold highCarryField descendingCarry
    rw [show P.length-i=P.length-1-(i-1) by omega]
  rw [hb1,hb0] at hh
  unfold Cong
  refine ⟨coeffField P i-5*lowCarryField 10 P (i+1)-5*descendingCarry 10 P (i-1),?_⟩
  omega

theorem physical_one_signature (P : List Nat) (hsym : P.reverse=P)
    (hg : overflow 10 P=1) (i : Nat) (hi0 : 2≤i) (hi : i<P.length) :
    Cong 2 (nextCoeffField 10 P i-coeffField P i-coeffField P (i-1)-lowCarryField 10 P i)
      (descendingCarry 10 P (i-1)) := by
  have hbound : (norm 10 P 0).2≤1 := by change overflow 10 P≤1; omega
  have hg' : (norm 10 P 0).2=1 := hg
  have hh := physical_column 10 P hsym hbound (i-1) (by rw [hg']; omega)
  have he : i-1+1=i := by omega
  simp only [hg',he] at hh
  have hb1 : highCarryField 10 P i=descendingCarry 10 P (i-1) := by
    unfold highCarryField descendingCarry
    rw [show P.length-i=P.length-1-(i-1) by omega]
  have hb0 : highCarryField 10 P (i-1)=descendingCarry 10 P (i-2) := by
    unfold highCarryField descendingCarry
    rw [show P.length-(i-1)=P.length-1-(i-2) by omega]
  rw [hb1,hb0] at hh
  unfold Cong
  refine ⟨-5*lowCarryField 10 P (i+1)-5*descendingCarry 10 P (i-2),?_⟩
  omega

theorem actual_exterior_source_next (P : List Nat) (hsym : P.reverse=P)
    (hP : ∀ x∈P,x≤18) (t L : Nat) (he : Rec2Exterior P t L)
    (hwidth : L<P.length)
    (hnext : nextCoeffField 10 P (L-1)=rec2P (t+1) (L-12)) :
    Cong 9 (lowerBoundary 10 P L) (exteriorSource t (L-11)) := by
  have hL := he.1
  have ha := physical_ascending_rec2 P hP t L (by omega) hwidth he.2.2
  have ham := physical_ascending_rec2 P hP t (L-1) (by omega) (by omega)
    (fun i hil hih=>he.2.2 i hil (by omega))
  have hm : L-1-11=L-12 := by omega
  rw [hm] at ham
  have hover := physical_outer_overflow P hsym hP (by omega) t he.2.1
  have hp1 := he.2.2 (L-1) (by omega) (by omega)
  have hp2 := he.2.2 (L-2) (by omega) (by omega)
  rw [hm] at hp1
  rw [show L-2-11=L-13 by omega] at hp2
  have hcycP : rec2P t (L-12)=rec2P t (L-11+47) := by
    rw [show L-11+47=(L-12)+48 by omega,(rec2_periods t (L-12)).2.2.2.1]
  have hpw := (decimal_power_mod9 L).mul_right (exteriorSource t (L-11))
  simp only [Int.one_mul] at hpw
  by_cases ht : t%2=0
  · have hg : overflow 10 P=1 := by simpa only [ht,if_true] using hover
    have hs := physical_one_signature P hsym hg (L-1) (by omega) (by omega)
    rw [hnext,hp1,show L-1-1=L-2 by omega,hp2,ham] at hs
    have hc := rec2_carry_signature t (L-13)
    simp only [rec2CarrySignature,ht,if_true,show L-13+1=L-12 by omega] at hc
    have heq := hs.symm.trans hc
    have hd := physical_descending_bit P hP (L-2)
    have hdr := rec2_descending_bit t (L-13)
    have hD : descendingCarry 10 P (L-2)=rec2D t (L-13) :=
      heq.eq_of_bounds (by omega) (by omega)
    have hcycD : rec2D t (L-13)=rec2D t (L-11+46) := by
      rw [show L-11+46=(L-13)+48 by omega,(rec2_periods t (L-13)).2.2.2.2.2]
    rw [lower_boundary_source 10 P L (by omega),hg,if_neg (by decide : (1:Nat)≠0),ha,hD,hp1,hcycP,hcycD]
    simpa only [exteriorSource,ht,if_true] using hpw
  · have hg : overflow 10 P=0 := by simpa only [ht,if_false] using hover
    have hs := physical_zero_signature P hsym hg (L-1) (by omega) (by omega)
    rw [hnext,ham] at hs
    have hc := rec2_carry_signature t (L-12)
    simp only [rec2CarrySignature,ht,if_false] at hc
    have heq := hs.symm.trans hc
    have hd := physical_descending_bit P hP (L-1)
    have hdr := rec2_descending_bit t (L-12)
    have hD : descendingCarry 10 P (L-1)=rec2D t (L-12) :=
      heq.eq_of_bounds (by omega) (by omega)
    have hcycD : rec2D t (L-12)=rec2D t (L-11+47) := by
      rw [show L-11+47=(L-12)+48 by omega,(rec2_periods t (L-12)).2.2.2.2.2]
    rw [lower_boundary_source 10 P L (by omega),hg,if_pos rfl,ha,hD,hcycD]
    simpa only [exteriorSource,ht,if_false] using hpw

theorem actual_orbit_exterior_source (seed t L : Nat)
    (he : Rec2Exterior (orbitPairs 10 seed t) t L)
    (he' : Rec2Exterior (orbitPairs 10 seed (t+1)) (t+1) L)
    (hcut : L<halfLength (orbitPairs 10 seed t)-1) :
    Cong 9 (orbitLower seed L t) (exteriorSource t (L-11)) := by
  have hL := he.1
  have hwidth : L<(orbitPairs 10 seed t).length := by unfold halfLength at hcut; omega
  have hnext := he'.2.2 (L-1) (by omega) (by omega)
  rw [orbit_pair_step seed t L hcut] at hnext
  have hm : L-1-11=L-12 := by omega
  rw [hm] at hnext
  exact actual_exterior_source_next _ (pairs_reverse _) (orbit_pair_bounds seed t) t L he hwidth hnext

end PaperCentreBoundaryFlux
