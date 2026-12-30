import P196.Foundations.LychrelDigitSums

/-! A physical fifth-column obstruction to the first three phases of the
previously checked relaxed eight-pair fourth-coordinate diagnostic.
Only original carries, emissions and the SAME iterPairs history are used.
No enumeration, complete orbit witness or adjacency-growth claim is made. -/
namespace NeutralNineCap.AlternatingOverflowFifthLiftObstruction
open DecimalDigits FoldedDecimal OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem flat_fifth_bounds
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (hL : 5≤L)
    (hflat : carry q L=0)
    (hu : carry q (L-4)=0)
    (hv : carry (nextColumns q L) (L-4)=0) :
    q 4≤9 ∧ (nextColumns q L) 4≤9 ∧
      (nextColumns q L) 4+10*((q 4+carry q 4)/10)=
        2*q 4+carry q 4+carry q (L-5) := by
  let Q := nextColumns q L
  have hw : nextWidth q L=L := by
    simp only [nextWidth,hflat,ite_true]
  have hQ : Admissible L Q := by
    simpa only [hw] using NormalizationBridge.admissible_next q L hAd
  have hs4 : L-1-4=L-5 := by omega
  have hb : carry q (L-4)=(q 4+carry q (L-5))/10 := by
    simpa only [hs4] using
      (folded_carry_transition q L 4 (by omega) hAd.2.2.2.1).2
  have hB : carry Q (L-4)=(Q 4+carry Q (L-5))/10 := by
    simpa only [hs4] using
      (folded_carry_transition Q L 4 (by omega) hQ.2.2.2.1).2
  have hvQ : carry Q (L-4)=0 := hv
  rw [hu] at hb
  rw [hvQ] at hB
  have hc5 : carry q 5=(q 4+carry q 4)/10 := rfl
  have he : Q 4+10*(carry q 5+carry q (L-4))=
      2*q 4+carry q 4+carry q (L-5) := by
    simpa only [Nat.reduceAdd,hs4] using
      next_column_no_overflow q L 4 (by omega) hAd.2.2.2.1 hflat
  refine ⟨by omega,by change Q 4≤9; omega,?_⟩
  simpa only [hc5,hu,Nat.add_zero] using he

private theorem pair_fifth_after_small_fourth
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (hL : 5≤L)
    (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) L=1)
    (hu : carry q (L-4)=0)
    (hv : carry (nextColumns q L) (L-4)=0)
    (hsmall : (nextColumns q L) 3≤8) :
    (nextColumns (nextColumns q L) L) 4=
      (nextColumns q L) 4+(nextColumns q L) 3 := by
  let Q := nextColumns q L
  let R := nextColumns Q L
  have hw : nextWidth q L=L := by
    simp only [nextWidth,hflat,ite_true]
  have hQ : Admissible L Q := by
    simpa only [hw] using NormalizationBridge.admissible_next q L hAd
  have hb := flat_fifth_bounds L q hAd hL hflat hu hv
  have hQ4 : Q 4≤9 := hb.2.1
  have hQ3 : Q 3≤8 := hsmall
  have hcarry3 : carry Q 3≤1 :=
    carry_bounded Q L hQ.2.2.1 3 (by omega)
  have hc4 : carry Q 4=0 := by
    change (Q 3+carry Q 3)/10=0
    omega
  have hc5 : carry Q 5=0 := by
    change (Q 4+carry Q 4)/10=0
    rw [hc4]
    omega
  have hs3 : L-1-3=L-4 := by omega
  have he3 : carry Q (L-3)=(Q 3+carry Q (L-4))/10 := by
    simpa only [hs3] using
      (folded_carry_transition Q L 3 (by omega) hQ.2.2.2.1).2
  have hvQ : carry Q (L-4)=0 := hv
  have hb3 : carry Q (L-3)=0 := by
    rw [hvQ] at he3
    omega
  have hindex : L-4+1=L-3 := by omega
  have hg : carry Q L=1 := hgrow
  have he : R 4+10*(carry Q 5+carry Q (L-3))=
      Q 4+Q 3+carry Q 4+carry Q (L-4) := by
    simpa only [Nat.reduceAdd,Nat.reduceSub,hindex] using
      next_column_overflow_interior Q L 4 (by omega) (by omega)
        hQ.2.2.2.1 hg
  rw [hc5,hb3,hc4,hvQ] at he
  change R 4=Q 4+Q 3
  omega

private theorem first_phase_lower
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (hL : 5≤L)
    (hp : q 0=8 ∧ q 1=12 ∧ q 2=9 ∧ q 3=10)
    (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) L=1)
    (hu : carry q (L-4)=0)
    (hv : carry (nextColumns q L) (L-4)=0) :
    2≤(nextColumns (nextColumns q L) L) 4 := by
  rcases hp with ⟨h0,h1,h2,h3⟩
  let Q := nextColumns q L
  have hc3 : carry q 3=1 := by simp [carry,h0,h1,h2]
  have hc4 : carry q 4=1 := by simp [carry,h0,h1,h2,h3]
  have hs3 : L-1-3=L-4 := by omega
  have hb3 : carry q (L-3)=1 := by
    simpa only [hs3,hu,h3,Nat.add_zero] using
      (folded_carry_transition q L 3 (by omega) hAd.2.2.2.1).2
  have he3 : Q 3+10*(carry q 4+carry q (L-3))=
      2*q 3+carry q 3+carry q (L-4) := by
    simpa only [Nat.reduceAdd,hs3] using
      next_column_no_overflow q L 3 (by omega) hAd.2.2.2.1 hflat
  rw [hc4,hb3,h3,hc3,hu] at he3
  have hQ3 : Q 3=1 := by omega
  have hb := flat_fifth_bounds L q hAd hL hflat hu hv
  have hq4 : q 4≤9 := hb.1
  have he : Q 4+10*((q 4+carry q 4)/10)=
      2*q 4+carry q 4+carry q (L-5) := hb.2.2
  rw [hc4] at he
  have hQ4 : 1≤Q 4 := by omega
  have hp4 : (nextColumns Q L) 4=Q 4+Q 3 :=
    pair_fifth_after_small_fourth L q hAd hL hflat hgrow hu hv (by change Q 3≤8; omega)
  rw [hQ3] at hp4
  change 2≤(nextColumns Q L) 4
  omega

private theorem second_phase_growth
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (hL : 5≤L)
    (hp : q 0=8 ∧ q 1=13 ∧ q 2=5 ∧ q 3=1)
    (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) L=1)
    (hu : carry q (L-4)=0)
    (hv : carry (nextColumns q L) (L-4)=0) :
    2*q 4+2≤(nextColumns (nextColumns q L) L) 4 := by
  rcases hp with ⟨h0,h1,h2,h3⟩
  let Q := nextColumns q L
  have hc3 : carry q 3=0 := by simp [carry,h0,h1,h2]
  have hc4 : carry q 4=0 := by simp [carry,h0,h1,h2,h3]
  have hs3 : L-1-3=L-4 := by omega
  have hb3 : carry q (L-3)=0 := by
    simpa only [hs3,hu,h3,Nat.add_zero] using
      (folded_carry_transition q L 3 (by omega) hAd.2.2.2.1).2
  have he3 : Q 3+10*(carry q 4+carry q (L-3))=
      2*q 3+carry q 3+carry q (L-4) := by
    simpa only [Nat.reduceAdd,hs3] using
      next_column_no_overflow q L 3 (by omega) hAd.2.2.2.1 hflat
  rw [hc4,hb3,h3,hc3,hu] at he3
  have hQ3 : Q 3=2 := by omega
  have hb := flat_fifth_bounds L q hAd hL hflat hu hv
  have hq4 : q 4≤9 := hb.1
  have hd : q 4/10=0 := by omega
  have he : Q 4+10*((q 4+carry q 4)/10)=
      2*q 4+carry q 4+carry q (L-5) := hb.2.2
  simp only [hc4,Nat.add_zero,hd,Nat.mul_zero] at he
  have hQ4 : 2*q 4≤Q 4 := by omega
  have hp4 : (nextColumns Q L) 4=Q 4+Q 3 :=
    pair_fifth_after_small_fourth L q hAd hL hflat hgrow hu hv (by change Q 3≤8; omega)
  rw [hQ3] at hp4
  change 2*q 4+2≤(nextColumns Q L) 4
  omega

private theorem third_phase_upper
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (hL : 5≤L)
    (hp : q 0=8 ∧ q 1=14 ∧ q 2=8 ∧ q 3=4)
    (hflat : carry q L=0)
    (hu : carry q (L-4)=0)
    (hv : carry (nextColumns q L) (L-4)=0) :
    q 4≤4 := by
  rcases hp with ⟨h0,h1,h2,h3⟩
  have hc4 : carry q 4=0 := by simp [carry,h0,h1,h2,h3]
  have hb := flat_fifth_bounds L q hAd hL hflat hu hv
  have hq4 : q 4≤9 := hb.1
  have hQ4 : (nextColumns q L) 4≤9 := hb.2.1
  have hd : q 4/10=0 := by omega
  have he := hb.2.2
  simp only [hc4,Nat.add_zero,hd,Nat.mul_zero] at he
  omega

private theorem pair_columns (L : Nat) (q : Nat→Nat) (i : Nat)
    (hflat : carry (iterPairs q L i).2 (iterPairs q L i).1=0) :
    (iterPairs q L (i+2)).2=
      nextColumns (nextColumns (iterPairs q L i).2 (iterPairs q L i).1)
        (iterPairs q L i).1 := by
  change nextColumns (nextColumns (iterPairs q L i).2 (iterPairs q L i).1)
      (nextWidth (iterPairs q L i).2 (iterPairs q L i).1)=_
  have hw : nextWidth (iterPairs q L i).2 (iterPairs q L i).1=
      (iterPairs q L i).1 := by
    simp only [nextWidth,hflat,ite_true]
  rw [hw]

/-- The first three phases of the accepted relaxed eight-pair diagnostic
cannot occur in a SAME complete original physical history with its
specified reflected fourth ports. The contradiction is in the fifth
coefficient: the first pair gives z1>=2, the second z2>=2*z1+2,
while the third flat phase gives z2<=4.

Only five actual global clock bits01010 are assumed. No later clock,
periodicity, cap bound, outside stock, or actual196 entry is assumed. -/
theorem diagnostic_first_three_phases_no_physical_fifth_lift
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (hL : 5≤L)
    (hclock : ∀ i,i<5 →
      carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (hfirst : q 0=8 ∧ q 1=12 ∧ q 2=9 ∧ q 3=10)
    (hsecond : (iterPairs q L 2).2 0=8 ∧
      (iterPairs q L 2).2 1=13 ∧ (iterPairs q L 2).2 2=5 ∧
      (iterPairs q L 2).2 3=1)
    (hthird : (iterPairs q L 4).2 0=8 ∧
      (iterPairs q L 4).2 1=14 ∧ (iterPairs q L 4).2 2=8 ∧
      (iterPairs q L 4).2 3=4)
    (hports : ∀ i,i<3 →
      carry (iterPairs q L (2*i)).2 ((iterPairs q L (2*i)).1-4)=0 ∧
      carry (nextColumns (iterPairs q L (2*i)).2 (iterPairs q L (2*i)).1)
        ((iterPairs q L (2*i)).1-4)=0) :
    False := by
  have wide (i : Nat) : 5≤(iterPairs q L i).1 := by
    induction i with
    | zero => exact hL
    | succ i ih =>
      change 5≤nextWidth (iterPairs q L i).2 (iterPairs q L i).1
      unfold nextWidth
      split <;> omega
  have hflat0 : carry q L=0 := by
    simpa only [iterPairs,Nat.zero_mod] using hclock 0 (by omega)
  have hw0 : nextWidth q L=L := by
    simp only [nextWidth,hflat0,ite_true]
  have hgrow0 : carry (nextColumns q L) L=1 := by
    have h := hclock 1 (by omega)
    change carry (nextColumns q L) (nextWidth q L)=1 at h
    simpa only [hw0] using h
  have hflat2 : carry (iterPairs q L 2).2 (iterPairs q L 2).1=0 := by
    simpa only [Nat.reduceMod] using hclock 2 (by omega)
  have hw2 : nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1=
      (iterPairs q L 2).1 := by
    simp only [nextWidth,hflat2,ite_true]
  have hgrow2 : carry
      (nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)
      (iterPairs q L 2).1=1 := by
    have h := hclock 3 (by omega)
    change carry
      (nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)
      (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1)=1 at h
    simpa only [hw2] using h
  have hflat4 : carry (iterPairs q L 4).2 (iterPairs q L 4).1=0 := by
    simpa only [Nat.reduceMod] using hclock 4 (by omega)
  have hp0 : carry q (L-4)=0 ∧
      carry (nextColumns q L) (L-4)=0 := by
    simpa only [Nat.mul_zero,iterPairs] using hports 0 (by omega)
  have hp1 := hports 1 (by omega)
  have hp2 := hports 2 (by omega)
  have z1 := first_phase_lower L q hAd hL hfirst
    hflat0 hgrow0 hp0.1 hp0.2
  have z2 := second_phase_growth
    (iterPairs q L 2).1 (iterPairs q L 2).2
    (CarryHistory.iterPairs_admissible q L 2 hAd) (wide 2)
    hsecond hflat2 hgrow2 hp1.1 hp1.2
  have z2upper := third_phase_upper
    (iterPairs q L 4).1 (iterPairs q L 4).2
    (CarryHistory.iterPairs_admissible q L 4 hAd) (wide 4)
    hthird hflat4 hp2.1 hp2.2
  have hpair0 : (iterPairs q L 2).2 4=
      (nextColumns (nextColumns q L) L) 4 :=
    congrArg (fun f : Nat→Nat=>f 4) (pair_columns L q 0 hflat0)
  have hpair2 : (iterPairs q L 4).2 4=
      (nextColumns (nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)
        (iterPairs q L 2).1) 4 :=
    congrArg (fun f : Nat→Nat=>f 4) (pair_columns L q 2 hflat2)
  rw [←hpair0] at z1
  rw [←hpair2] at z2
  omega

#print axioms diagnostic_first_three_phases_no_physical_fifth_lift
end NeutralNineCap.AlternatingOverflowFifthLiftObstruction
