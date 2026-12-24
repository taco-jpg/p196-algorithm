import P196.DigitCarry.Centres.PairSourceClosure.Physical

/-! Exact, unreduced exterior-source equality. Actual successive rows
identify the descending binary carry, so the bridge requires no assumed
carry agreement or coefficient lookahead past the frozen cut. -/

namespace PaperPairSourceClosure

open PaperCentreBoundaryFlux MovingCorridorFlux PaperBulkLinearCharges Agent120.Neutral LatticeBand

theorem exact_exterior_source_next (P : List Nat) (hsym : P.reverse=P)
    (hP : ∀ x∈P,x≤18) (t L : Nat) (he : Rec2Exterior P t L)
    (hwidth : L<P.length)
    (hnext : nextCoeffField 10 P (L-1)=rec2P (t+1) (L-12)) :
    lowerBoundary 10 P L=(10:Int)^L*exteriorSource t (L-11) := by
  have hL:=he.1
  have ha:=physical_ascending_rec2 P hP t L (by omega) hwidth he.2.2
  have ham:=physical_ascending_rec2 P hP t (L-1) (by omega) (by omega)
    (fun i hil hih=>he.2.2 i hil (by omega))
  have hm : L-1-11=L-12 := by omega
  rw [hm] at ham
  have hover:=physical_outer_overflow P hsym hP (by omega) t he.2.1
  have hp1:=he.2.2 (L-1) (by omega) (by omega)
  have hp2:=he.2.2 (L-2) (by omega) (by omega)
  rw [hm] at hp1
  rw [show L-2-11=L-13 by omega] at hp2
  have hcycP : rec2P t (L-12)=rec2P t (L-11+47) := by
    rw [show L-11+47=(L-12)+48 by omega,(rec2_periods t (L-12)).2.2.2.1]
  by_cases ht : t%2=0
  · have hg : overflow 10 P=1 := by simpa only [ht,if_true] using hover
    have hs:=physical_one_signature P hsym hg (L-1) (by omega) (by omega)
    rw [hnext,hp1,show L-1-1=L-2 by omega,hp2,ham] at hs
    have hc:=rec2_carry_signature t (L-13)
    simp only [rec2CarrySignature,ht,if_true,show L-13+1=L-12 by omega] at hc
    have heq:=hs.symm.trans hc
    have hd:=physical_descending_bit P hP (L-2)
    have hdr:=rec2_descending_bit t (L-13)
    have hD : descendingCarry 10 P (L-2)=rec2D t (L-13) :=
      heq.eq_of_bounds (by omega) (by omega)
    have hcycD : rec2D t (L-13)=rec2D t (L-11+46) := by
      rw [show L-11+46=(L-13)+48 by omega,(rec2_periods t (L-13)).2.2.2.2.2]
    rw [lower_boundary_source 10 P L (by omega),hg,if_neg (by decide : (1:Nat)≠0),
      ha,hD,hp1,hcycP,hcycD]
    simp only [exteriorSource,ht,if_true]
    rfl
  · have hg : overflow 10 P=0 := by simpa only [ht,if_false] using hover
    have hs:=physical_zero_signature P hsym hg (L-1) (by omega) (by omega)
    rw [hnext,ham] at hs
    have hc:=rec2_carry_signature t (L-12)
    simp only [rec2CarrySignature,ht,if_false] at hc
    have heq:=hs.symm.trans hc
    have hd:=physical_descending_bit P hP (L-1)
    have hdr:=rec2_descending_bit t (L-12)
    have hD : descendingCarry 10 P (L-1)=rec2D t (L-12) :=
      heq.eq_of_bounds (by omega) (by omega)
    have hcycD : rec2D t (L-12)=rec2D t (L-11+47) := by
      rw [show L-11+47=(L-12)+48 by omega,(rec2_periods t (L-12)).2.2.2.2.2]
    rw [lower_boundary_source 10 P L (by omega),hg,if_pos rfl,ha,hD,hcycD]
    simp only [exteriorSource,ht,if_false]
    rfl

theorem ordinary_exterior_source_exact (seed t L : Nat)
    (he : Rec2Exterior (orbitPairs 10 seed t) t L)
    (he' : Rec2Exterior (orbitPairs 10 seed (t+1)) (t+1) L)
    (hcut : L<halfLength (orbitPairs 10 seed t)-1) :
    orbitLower seed L t=(10:Int)^L*exteriorSource t (L-11) := by
  have hL:=he.1
  have hwidth : L<(orbitPairs 10 seed t).length := by unfold halfLength at hcut; omega
  have hnext:=he'.2.2 (L-1) (by omega) (by omega)
  rw [orbit_pair_step seed t L hcut] at hnext
  rw [show L-1-11=L-12 by omega] at hnext
  exact exact_exterior_source_next _ (pairs_reverse _) (orbit_pair_bounds seed t) t L he hwidth hnext

theorem ordinary_pair_charge (seed L t : Nat) (ht : t%2=0)
    (he0 : Rec2Exterior (orbitPairs 10 seed t) t L)
    (he1 : Rec2Exterior (orbitPairs 10 seed (t+1)) (t+1) L)
    (hc0 : L<halfLength (orbitPairs 10 seed t)-1)
    (hc1 : L<halfLength (orbitPairs 10 seed (t+1))-1) :
    Cong 99 (orbitCharge seed L (t+2))
      (22*orbitCharge seed L t+2*orbitLower seed L t+orbitLower seed L (t+1)+
        2*orbitMidpoint seed t+orbitMidpoint seed (t+1)) := by
  have h0:=ordinary_rec2_recurrence seed L t he0 hc0
  have h1:=ordinary_rec2_recurrence seed L (t+1) he1 hc1
  have ht1 : (t+1)%2≠0 := by omega
  simp only [clockFactor,ht,if_true,orbitBoundary] at h0
  simp only [clockFactor,ht1,if_false,orbitBoundary,Nat.add_assoc] at h1
  have hh:=h1.trans ((h0.mul_left 2).add
    (Cong.refl 99 (orbitLower seed L (t+1)+orbitMidpoint seed (t+1))))
  have hr : 2*(11*orbitCharge seed L t+(orbitLower seed L t+orbitMidpoint seed t))+
      (orbitLower seed L (t+1)+orbitMidpoint seed (t+1))=
      22*orbitCharge seed L t+2*orbitLower seed L t+orbitLower seed L (t+1)+
        2*orbitMidpoint seed t+orbitMidpoint seed (t+1) := by omega
  rwa [hr] at hh

end PaperPairSourceClosure
