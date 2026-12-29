import P196.Actual196FourteenSourceEighteenOneGrowing
namespace P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem reverse_fifth_one_of_high
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 6 ≤ L)
    (hh : 10 ≤ q 5) : carry q (L-5) = 1 := by
  have hq := ha.2.2.1 5 (by omega : 5 < L)
  have hc := carry_bounded q L ha.2.2.1 (L-6) (Nat.sub_le L 6)
  have hr := (folded_carry_transition q L 5 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_sub,Nat.reduceAdd] at hr
  omega

/-- Version2 shared prefix; the existing impossibility contract is unchanged. -/
theorem physical_sixteen_seventeen_upper_prefix
    (b s q u : Nat → Nat) (B S Q : Nat)
    (hb : Admissible B b) (hs : Admissible S s) (hq : Admissible Q q)
    (hB : 6 ≤ B) (hS : 6 ≤ S) (hQ : 6 ≤ Q)
    (hbMode : carry b B = 1) (hsMode : carry s S = 0)
    (hqMode : carry q Q = 1)
    (hBS : nextColumns b B 5 = s 5)
    (hSQ : nextColumns s S 5 = q 5)
    (hQU : nextColumns q Q 5 = u 5)
    (hb4 : b 4 = 16) (hs4 : s 4 = 6) (hq4 : q 4 = 14)
    (hb5 : b 5 = 17) :
    s 5 = 15 ∧ q 5 = 10 + carry s (S-6) ∧
    u 5 = 6 + carry s (S-6) ∧ carry s (S-6) ≤ 1 := by
  have hbLow5 : carry b 5 = 1 := by
    have hc := carry_bounded b B hb.2.2.1 4 (by omega)
    change (b 4+carry b 4)/10 = 1
    rw [hb4]
    omega
  have hbBack5 := reverse_fifth_one_of_high b B hb hB (by omega)
  have hDelayB : extended b B (B-5) = 7 := by
    simpa only [Nat.sub_sub,Nat.reduceAdd,hb4,hbBack5,Nat.reduceMod] using
      folded_delay_update b B 4 (by omega) hb.2.2.2.1
  have hEmitB := folded_emission_overflow b B 5 (by omega) hbMode
  have hs5 : s 5 = 15 := by
    simpa only [hBS,hb5,hbLow5,hDelayB,Nat.reduceAdd,Nat.reduceMod] using hEmitB
  have hsLow5 : carry s 5 = 0 := by
    have hc := carry_bounded s S hs.2.2.1 4 (by omega)
    change (s 4+carry s 4)/10 = 0
    rw [hs4]
    omega
  have hsBack6 := carry_bounded s S hs.2.2.1 (S-6) (Nat.sub_le S 6)
  have hEmitS := folded_emission_no_overflow s S 5 (by omega) hs.2.2.2.1 hsMode
  simp only [Nat.sub_sub,Nat.reduceAdd,hSQ,hs5,hsLow5,Nat.add_zero,Nat.reduceMod] at hEmitS
  have hqRange : q 5 = 10 ∨ q 5 = 11 := by omega
  have hqBack5 := reverse_fifth_one_of_high q Q hq hQ (by omega)
  have hqLow5 : carry q 5 = 1 := by
    have hc := carry_bounded q Q hq.2.2.1 4 (by omega)
    change (q 4+carry q 4)/10 = 1
    rw [hq4]
    omega
  have hDelayQ : extended q Q (Q-5) = 5 := by
    simpa only [Nat.sub_sub,Nat.reduceAdd,hq4,hqBack5,Nat.reduceMod] using
      folded_delay_update q Q 4 (by omega) hq.2.2.2.1
  have hEmitQ := folded_emission_overflow q Q 5 (by omega) hqMode
  rw [hQU,hqLow5,hDelayQ] at hEmitQ
  have hqExact : q 5 = 10 + carry s (S-6) := by omega
  have huExact : u 5 = 6 + carry s (S-6) := by omega
  exact ⟨hs5,hqExact,huExact,hsBack6⟩

theorem physical_sixteen_seventeen_upper_impossible
    (b s q u v : Nat → Nat) (B S Q U V : Nat)
    (hb : Admissible B b) (hs : Admissible S s)
    (hq : Admissible Q q) (hu : Admissible U u) (hv : Admissible V v)
    (hB : 6 ≤ B) (hS : 6 ≤ S) (hQ : 6 ≤ Q) (hU : 6 ≤ U) (hV : 6 ≤ V)
    (hbMode : carry b B = 1) (hsMode : carry s S = 0)
    (hqMode : carry q Q = 1) (huMode : carry u U = 0)
    (hBS : nextColumns b B 5 = s 5)
    (hSQ : nextColumns s S 5 = q 5)
    (hQU : nextColumns q Q 5 = u 5)
    (hUV : nextColumns u U 5 = v 5)
    (hb4 : b 4 = 16) (hs4 : s 4 = 6) (hq4 : q 4 = 14)
    (hb5 : b 5 = 17) (huLow5 : carry u 5 = 1)
    (hvBack5 : carry v (V-5) = 0) : False := by

  obtain ⟨_hs5,_hqExact,huExact,hsBack6⟩ :=
    physical_sixteen_seventeen_upper_prefix b s q u B S Q hb hs hq hB hS hQ
      hbMode hsMode hqMode hBS hSQ hQU hb4 hs4 hq4 hb5
  have huRange : u 5 = 6 ∨ u 5 = 7 := by omega
  have huBack6 := carry_bounded u U hu.2.2.1 (U-6) (Nat.sub_le U 6)
  have hEmitU := folded_emission_no_overflow u U 5 (by omega) hu.2.2.2.1 huMode
  simp only [Nat.sub_sub,Nat.reduceAdd,hUV,huLow5] at hEmitU
  have hvLarge : 13 ≤ v 5 := by omega
  have hvReverse := (folded_carry_transition v V 5 (by omega) hv.2.2.2.1).2
  simp only [Nat.sub_sub,Nat.reduceAdd,hvBack5] at hvReverse
  omega

#print axioms physical_sixteen_seventeen_upper_prefix
#print axioms physical_sixteen_seventeen_upper_impossible
end P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperObstruction
