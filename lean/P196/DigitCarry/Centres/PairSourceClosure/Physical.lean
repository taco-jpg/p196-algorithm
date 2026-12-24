import P196.DigitCarry.Centres.PairSourceClosure.Alphabets
import P196.DigitCarry.Centres.FourStepCentreSource.Actual

/-! The outer alphabets are derived from two genuine ordinary additions.
The even-start value is exactly the following emitted midpoint digit.
The odd-start formula keeps the old even middle coefficient and its
actual outgoing carry correlated. -/

namespace PaperPairSourceClosure

open PaperCentreBoundaryFlux MovingCorridorFlux Agent120.Neutral LatticeBand
  PaperBulkLinearCharges PaperFourStepCentreSource

theorem output_digit_bounds (P : List Nat) (i : Nat) (hi : i<P.length) :
    0≤outputDigit 10 P i ∧ outputDigit 10 P i<10 := by
  rw [output_balance P i hi,physical_low_quotient P i hi]
  have h0:=Int.emod_nonneg (coeffField P i+lowCarryField 10 P i) (by decide : (10:Int)≠0)
  have h1:=Int.emod_lt_of_pos (coeffField P i+lowCarryField 10 P i) (by decide : (0:Int)<10)
  omega

theorem double_digit_carry (d u : Int) (hd : 0≤d ∧ d<10) (hu : u=0 ∨ u=1) :
    (2*d+u)/10=high d := by
  unfold high
  split <;> omega

private theorem even_pair_algebra (q d u v : Int) :
    2*(q*d)+q*(u-10*v)=q*(2*d+u-10*v) := by
  simp only [Int.mul_sub,Int.mul_add,Int.mul_assoc]
  have h1 : 2*(q*d)=q*(2*d) := by ac_rfl
  omega

private theorem odd_pair_algebra (q k e v : Int) :
    2*(q*(-10*(2*k)-9*e))+q*(-9*v)=q*(-40*k-18*e-9*v) := by
  simp only [Int.mul_sub,Int.mul_add,Int.mul_neg,Int.neg_mul,Int.mul_assoc]
  have h1 : 2*(q*(10*(2*k)))=q*(40*k) := by
    have hh : (2: Int)*10*2=40 := by decide
    rw [←hh]
    ac_rfl
  have h2 : 2*(q*(9*e))=q*(18*e) := by
    have hh : (2:Int)*9=18 := by decide
    rw [←hh]
    ac_rfl
  omega

theorem physical_even_pair (P Q : List Nat)
    (hQ : ∀ x∈Q,x≤18) (hstep : Q=pairs (normalizedDigits 10 P))
    (he : P.length%2=0) (hg : overflow 10 P=1) (hgQ : overflow 10 Q=0) :
    ∃ d u,0≤d ∧ d<10 ∧ (u=0 ∨ u=1) ∧
      d=outputDigit 10 P (halfLength P) ∧
      u=lowCarryField 10 Q (halfLength P) ∧
      lowCarryField 10 Q (halfLength P+1)=high d ∧
      evenSource d u=outputDigit 10 Q (halfLength P) ∧
      2*midpointBoundary 10 P+midpointBoundary 10 Q=
        (10:Int)^halfLength P*evenSource d u := by
  have hp:=List.length_pos_iff.mpr (overflow_nonempty P hg)
  have hn:=half_even P he
  have hh : 0<halfLength P := by omega
  have hlen : Q.length=P.length+1 := by
    rw [hstep,length_pairs,normalizedDigits_length 10 P (by change overflow 10 P≤1; omega)]
    change P.length+overflow 10 P=P.length+1
    rw [hg]
  have heQ : Q.length%2≠0 := by omega
  have hhalf : halfLength Q=halfLength P+1 := by unfold halfLength; omega
  have hm : coeffField Q (halfLength P)=2*outputDigit 10 P (halfLength P) := by
    rw [hstep]
    exact even_new_midpoint 10 P he hg hh
  let d:=outputDigit 10 P (halfLength P)
  let u:=lowCarryField 10 Q (halfLength P)
  have hd : 0≤d ∧ d<10 := output_digit_bounds P _ (by omega)
  have hu : u=0 ∨ u=1 := physical_low_bit Q hQ _ (by omega)
  have hv:=physical_low_quotient Q (halfLength P) (by omega)
  rw [hm,double_digit_carry d u hd hu] at hv
  have ho:=output_balance Q (halfLength P) (by omega)
  rw [hm,hv] at ho
  have hpw : (10:Int)^(halfLength P-1)*10=(10:Int)^halfLength P := by
    rw [←Int.pow_succ,show halfLength P-1+1=halfLength P by omega]
  refine ⟨d,u,hd.1,hd.2,hu,rfl,rfl,hv,ho.symm,?_⟩
  have hzP : midpointBoundary 10 P=(10:Int)^halfLength P*d := by
    simp only [midpointBoundary,he,hg,if_true,Nat.one_ne_zero,if_false]
    change (10:Int)^(halfLength P-1)*(10*d)=(10:Int)^halfLength P*d
    rw [←Int.mul_assoc,hpw]
  have hzQ : midpointBoundary 10 Q=(10:Int)^halfLength P*
      (u-10*lowCarryField 10 Q (halfLength P+1)) := by
    simp only [midpointBoundary,heQ,hgQ,if_true,if_false,hhalf,Nat.add_sub_cancel]
    rfl
  rw [hzP,hzQ,hv]
  exact even_pair_algebra ((10:Int)^halfLength P) d u (high d)

theorem physical_odd_pair (P Q : List Nat) (k : Int)
    (hP : ∀ x∈P,x≤18) (hQ : ∀ x∈Q,x≤18)
    (hstep : Q=pairs (normalizedDigits 10 P)) (he : P.length%2≠0)
    (hk : 0≤k ∧ k<10) (hm : coeffField P (halfLength P-1)=2*k)
    (hg : overflow 10 P=1) (hgQ : overflow 10 Q=0) :
    ∃ v,(v=0 ∨ v=1) ∧ v=lowCarryField 10 Q (halfLength P) ∧
      lowCarryField 10 P (halfLength P)=high k ∧
      2*midpointBoundary 10 P+midpointBoundary 10 Q=
        (10:Int)^(halfLength P-1)*oddSource k v := by
  have hn:=half_odd P he
  have hh : 0<halfLength P := by omega
  have hlen : Q.length=P.length+1 := by
    rw [hstep,length_pairs,normalizedDigits_length 10 P (by change overflow 10 P≤1; omega)]
    change P.length+overflow 10 P=P.length+1
    rw [hg]
  have heQ : Q.length%2=0 := by omega
  have hhalf : halfLength Q=halfLength P := by unfold halfLength; omega
  have hu:=physical_low_bit P hP (halfLength P-1) (by omega)
  have hv:=physical_low_bit Q hQ (halfLength P) (by omega)
  have hc:=physical_low_quotient P (halfLength P-1) (by omega)
  rw [show halfLength P-1+1=halfLength P by omega,hm,
    double_digit_carry k _ hk hu] at hc
  refine ⟨lowCarryField 10 Q (halfLength P),hv,rfl,hc,?_⟩
  simp only [midpointBoundary,he,hg,heQ,hgQ,if_true,if_false,Nat.one_ne_zero,hhalf,hm,hc]
  change 2*((10:Int)^(halfLength P-1)*((-10)*(2*k)+(-9)*high k))+
    (10:Int)^(halfLength P-1)*((-9)*lowCarryField 10 Q (halfLength P))=_
  simpa only [oddSource,Int.neg_mul,Int.sub_eq_add_neg] using
    odd_pair_algebra ((10:Int)^(halfLength P-1)) k (high k)
      (lowCarryField 10 Q (halfLength P))

theorem ordinary_odd_middle (seed t : Nat)
    (he : (orbitPairs 10 seed t).length%2≠0) :
    ∃ k : Int,0≤k ∧ k<10 ∧
      coeffField (orbitPairs 10 seed t) (halfLength (orbitPairs 10 seed t)-1)=2*k := by
  let D:=orbitDigits 10 seed t
  let h:=halfLength (orbitPairs 10 seed t)
  have hn:=half_odd (orbitPairs 10 seed t) he
  have hlen : (orbitPairs 10 seed t).length=D.length := length_pairs D
  have hi : h-1<D.length := by dsimp only [h]; omega
  have hm : D.length-1-(h-1)=h-1 := by dsimp only [h]; omega
  have hc:=MovingWall.NineWire.digits_canonical 10 (by decide) (orbit 10 seed t)
  have hd : gv D (h-1)<10 := by
    have hh:=hc.1 (D[h-1]) (List.getElem_mem hi)
    simpa only [gv,List.getElem?_eq_getElem hi,Option.getD_some] using hh
  refine ⟨gv D (h-1),by omega,by omega,?_⟩
  change (gv (pairs D) (h-1):Int)=2*(gv D (h-1):Int)
  have hp:=getElem?_pairs_gv D (h-1) hi
  rw [hm] at hp
  simp only [gv,hp,Option.getD_some,Int.natCast_add]
  omega

def pairExponent (P : List Nat) : Nat :=
  if P.length%2=0 then halfLength P else halfLength P-1

theorem ordinary_pair_alphabet (seed t : Nat)
    (hg : overflow 10 (orbitPairs 10 seed t)=1)
    (hgQ : overflow 10 (orbitPairs 10 seed (t+1))=0) :
    ∃ v,v∈(if (orbitPairs 10 seed t).length%2=0 then evenAlphabet else oddAlphabet) ∧
      Cong 99 (2*orbitMidpoint seed t+orbitMidpoint seed (t+1))
        ((10:Int)^pairExponent (orbitPairs 10 seed t)*v) := by
  have hstep:=next_pair seed t (overflow_nonempty _ hg)
  by_cases he : (orbitPairs 10 seed t).length%2=0
  · obtain ⟨d,u,hd0,hd1,hu,_,_,_,_,hh⟩:=physical_even_pair _ _
      (orbit_pair_bounds seed (t+1)) hstep he hg hgQ
    refine ⟨evenSource d u,?_,?_⟩
    · simp only [he,if_true]
      exact (even_alphabet_iff _).mpr (even_source_bounds d u ⟨hd0,hd1⟩ hu)
    · simp only [pairExponent,he,if_true]
      change Cong 99 (2*midpointBoundary 10 (orbitPairs 10 seed t)+
        midpointBoundary 10 (orbitPairs 10 seed (t+1))) _
      rw [hh]
      exact Cong.refl _ _
  · obtain ⟨k,hk0,hk1,hm⟩:=ordinary_odd_middle seed t he
    obtain ⟨v,hv,_,_,hh⟩:=physical_odd_pair _ _ k (orbit_pair_bounds seed t)
      (orbit_pair_bounds seed (t+1)) hstep he ⟨hk0,hk1⟩ hm hg hgQ
    refine ⟨oddSource k v%99,?_,?_⟩
    · simp only [he,if_false]
      exact (odd_alphabet_parameters _).mpr ⟨k,v,hk0,hk1,hv,rfl⟩
    · simp only [pairExponent,he,if_false]
      change Cong 99 (2*midpointBoundary 10 (orbitPairs 10 seed t)+
        midpointBoundary 10 (orbitPairs 10 seed (t+1))) _
      rw [hh]
      exact (cong_mod 99 (oddSource k v)).symm.mul_left _

end PaperPairSourceClosure
