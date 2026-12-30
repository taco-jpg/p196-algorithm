import P196.Agent104P620Witness.ActualPrefix
import P196.GrowingZeroReverseNineTailObstruction

/-!
A SAME-word continuation of the retained b-zero emitted-nine case.
The source and every downstream word keep their original full maps and
widths. The two next reverse ports remain independent; only their joint
zero case is removed by the existing complete-word obstruction.
The four frame helpers below are exact renamed private copies from
accepted BZeroSixths source 2b3290b3666cc8465956eacbfddc98491baf2893.
Their helper novelty is zero. This source has not entered verification.
-/
namespace Actual196C2BZeroEmittedNine

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem en_prefix_four
    (q : Nat → Nat) (a b c d : Nat)
    (hp : wordPrefix q 4 = [a,b,c,d]) :
    q 2 = c ∧ q 3 = d ∧
    DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) ∧
    DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  change q 3 = d at h3
  have hc3 : DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) := by
    change (q 2+(q 1+(q 0+0)/10)/10)/10 = _
    rw [h0,h1,h2]
    rfl
  have hc4 : DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = _
    rw [h3,hc3]
  exact ⟨h2,h3,hc3,hc4⟩

private theorem en_reverse (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem en_growing (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem en_nongrowing (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem en_prefix_six
    (q : Nat → Nat) (a b c d e f : Nat)
    (hp : wordPrefix q 4=[a,b,c,d]) (he : q 4=e) (hf : q 5=f) :
    wordPrefix q 6=[a,b,c,d,e,f] := by
  have h := congrArg (fun xs : List Nat => xs++[q 4,q 5]) hp
  change wordPrefix q 6=[a,b,c,d,q 4,q 5] at h
  simpa only [he,hf] using h

structure EmittedNineFrame
    (K V J : Nat) (w z y b v u : Nat → Nat) : Prop where
  source_reverse_five : DecimalDigits.carry w (K-5)=0
  terminal_prefix : wordPrefix z 6=[1,5,9,12,10,11]
  terminal_reverse_five : DecimalDigits.carry z (V-5)=1
  terminal_reverse_six : DecimalDigits.carry z (V-6)=1
  middle_prefix : wordPrefix y 6=[2,11,9,5,2,4]
  middle_reverse_five : DecimalDigits.carry y (V-5)=0
  middle_reverse_six : DecimalDigits.carry y (V-6)=1
  earlier_prefix : wordPrefix b 6=[5,2,9,11,4,9]
  earlier_reverse_five : DecimalDigits.carry b (V-5)=1
  earlier_reverse_six : DecimalDigits.carry b (V-6)=1
  growing_prefix : wordPrefix v 6=[10,5,9,2,10,9]
  growing_lower_six : DecimalDigits.carry v 6=1
  residual : ∃ delta epsilon,
    delta<2 ∧ epsilon<2 ∧
    wordPrefix u 6=[1,6,14,11,3,delta] ∧
    DecimalDigits.carry v (V-5)=delta ∧
    DecimalDigits.carry v (V-6)=delta ∧
    DecimalDigits.carry u (J-5)=0 ∧
    DecimalDigits.carry u (J-6)=epsilon ∧
    (delta=1 ∨ epsilon=1)

theorem emitted_nine_from_same_maps
    (K V J : Nat) (hK : 9≤K) (hKV : K+1=V) (hVJ : V+1=J)
    (w z y b v u : Nat → Nat)
    (hw : Admissible K w) (hz : Admissible V z)
    (hy : Admissible V y) (hb : Admissible V b)
    (hv : Admissible V v) (hu : Admissible J u)
    (hwp : wordPrefix w 6=[10,4,5,7,12,8])
    (hzp : wordPrefix z 5=[1,5,9,12,10])
    (hyp : wordPrefix y 4=[2,11,9,5])
    (hbp : wordPrefix b 4=[5,2,9,11])
    (hvp : wordPrefix v 4=[10,5,9,2])
    (hup : wordPrefix u 4=[1,6,14,11])
    (huUpper : u 4≤8)
    (hwg : DecimalDigits.carry w K=1)
    (hzn : DecimalDigits.carry z V=0)
    (hyn : DecimalDigits.carry y V=0)
    (hbn : DecimalDigits.carry b V=0)
    (hvg : DecimalDigits.carry v V=1)
    (hwz : ∀ i, i<V → nextColumns w K i=z i)
    (hzy : ∀ i, i<V → nextColumns z V i=y i)
    (hyb : ∀ i, i<V → nextColumns y V i=b i)
    (hbv : ∀ i, i<V → nextColumns b V i=v i)
    (hvu : ∀ i, i<J → nextColumns v V i=u i) :
    EmittedNineFrame K V J w z y b v u := by
  have hwp4 : wordPrefix w 4=[10,4,5,7] := by
    have h := congrArg (fun xs : List Nat => xs.take 4) hwp
    change wordPrefix w 4=[10,4,5,7] at h
    exact h
  have hzp4 : wordPrefix z 4=[1,5,9,12] := by
    have h := congrArg (fun xs : List Nat => xs.take 4) hzp
    change wordPrefix z 4=[1,5,9,12] at h
    exact h
  have hw4 := congrArg (fun xs : List Nat => xs.getD 4 0) hwp
  have hw5 := congrArg (fun xs : List Nat => xs.getD 5 0) hwp
  have hz4 := congrArg (fun xs : List Nat => xs.getD 4 0) hzp
  change w 4=12 at hw4
  change w 5=8 at hw5
  change z 4=10 at hz4
  obtain ⟨_hw2,_hw3,_hwc3,hwc4⟩ := en_prefix_four w 10 4 5 7 hwp4
  obtain ⟨_hz2,_hz3,_hzc3,hzc4⟩ := en_prefix_four z 1 5 9 12 hzp4
  obtain ⟨_hy2,_hy3,_hyc3,hyc4⟩ := en_prefix_four y 2 11 9 5 hyp
  obtain ⟨_hb2,_hb3,_hbc3,hbc4⟩ := en_prefix_four b 5 2 9 11 hbp
  obtain ⟨_hv2,hv3,_hvc3,hvc4⟩ := en_prefix_four v 10 5 9 2 hvp
  change DecimalDigits.carry w 4=0 at hwc4
  change DecimalDigits.carry z 4=1 at hzc4
  change DecimalDigits.carry y 4=0 at hyc4
  change DecimalDigits.carry b 4=1 at hbc4
  change DecimalDigits.carry v 4=0 at hvc4
  have hwc5 : DecimalDigits.carry w 5=1 := by
    change (w 4+DecimalDigits.carry w 4)/10=1
    rw [hw4,hwc4]
  have hzc5 : DecimalDigits.carry z 5=1 := by
    change (z 4+DecimalDigits.carry z 4)/10=1
    rw [hz4,hzc4]
  have hwr6 := DecimalDigits.carry_bounded w K hw.2.2.1 (K-6) (by omega)
  have hzr6 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-6) (by omega)
  have hyr6 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-6) (by omega)
  have hbr5 := DecimalDigits.carry_bounded b V hb.2.2.1 (V-5) (by omega)
  have hbr6 := DecimalDigits.carry_bounded b V hb.2.2.1 (V-6) (by omega)
  have hvr4 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-4) (by omega)
  have hvr5 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-5) (by omega)
  have hvr6 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-6) (by omega)
  have hur6 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-6) (by omega)
  have hwt5 := en_reverse w K 5 hw (by omega)
  change SevenColumn.carry (w 5) (DecimalDigits.carry w (K-6))=
    DecimalDigits.carry w (K-5) at hwt5
  have hwrev5 : DecimalDigits.carry w (K-5)=0 := by
    rw [hw5] at hwt5
    simp only [SevenColumn.carry] at hwt5
    omega
  have hwo5 := en_growing w K 5 hw (by omega) (by decide) hwg
  change nextColumns w K 5=SevenColumn.lowDigit (w 5) (DecimalDigits.carry w 5)+
    SevenColumn.lowDigit (w 4) (DecimalDigits.carry w (K-5)) at hwo5
  rw [hwz 5 (by omega),hw5,hwc5,hw4,hwrev5] at hwo5
  have hz5 : z 5=11 := by simpa only [SevenColumn.lowDigit] using hwo5
  have hzt5 := en_reverse z V 5 hz (by omega)
  change SevenColumn.carry (z 5) (DecimalDigits.carry z (V-6))=
    DecimalDigits.carry z (V-5) at hzt5
  have hzrev5 : DecimalDigits.carry z (V-5)=1 := by
    rw [hz5] at hzt5
    simp only [SevenColumn.carry] at hzt5
    omega
  have hzo4 := en_nongrowing z V 4 hz (by omega) hzn
  change nextColumns z V 4=SevenColumn.lowDigit (z 4) (DecimalDigits.carry z 4)+
    SevenColumn.lowDigit (z 4) (DecimalDigits.carry z (V-5)) at hzo4
  rw [hzy 4 (by omega),hz4,hzc4,hzrev5] at hzo4
  have hy4 : y 4=2 := by simpa only [SevenColumn.lowDigit] using hzo4
  have hyc5 : DecimalDigits.carry y 5=0 := by
    change (y 4+DecimalDigits.carry y 4)/10=0
    rw [hy4,hyc4]
  have hzo5 := en_nongrowing z V 5 hz (by omega) hzn
  change nextColumns z V 5=SevenColumn.lowDigit (z 5) (DecimalDigits.carry z 5)+
    SevenColumn.lowDigit (z 5) (DecimalDigits.carry z (V-6)) at hzo5
  rw [hzy 5 (by omega),hz5,hzc5] at hzo5
  have hy5eq : y 5=3+DecimalDigits.carry z (V-6) := by
    simp only [SevenColumn.lowDigit] at hzo5
    omega
  have hy5bounds : 3≤y 5 ∧ y 5≤4 := by omega
  have hyt5 := en_reverse y V 5 hy (by omega)
  change SevenColumn.carry (y 5) (DecimalDigits.carry y (V-6))=
    DecimalDigits.carry y (V-5) at hyt5
  have hyrev5 : DecimalDigits.carry y (V-5)=0 := by
    simp only [SevenColumn.carry] at hyt5
    omega
  have hyo4 := en_nongrowing y V 4 hy (by omega) hyn
  change nextColumns y V 4=SevenColumn.lowDigit (y 4) (DecimalDigits.carry y 4)+
    SevenColumn.lowDigit (y 4) (DecimalDigits.carry y (V-5)) at hyo4
  rw [hyb 4 (by omega),hy4,hyc4,hyrev5] at hyo4
  have hb4 : b 4=4 := by simpa only [SevenColumn.lowDigit] using hyo4
  have hbc5 : DecimalDigits.carry b 5=0 := by
    change (b 4+DecimalDigits.carry b 4)/10=0
    rw [hb4,hbc4]
  have hyo5 := en_nongrowing y V 5 hy (by omega) hyn
  change nextColumns y V 5=SevenColumn.lowDigit (y 5) (DecimalDigits.carry y 5)+
    SevenColumn.lowDigit (y 5) (DecimalDigits.carry y (V-6)) at hyo5
  rw [hyb 5 (by omega),hyc5] at hyo5
  have hb5eq : b 5=2*y 5+DecimalDigits.carry y (V-6) := by
    simp only [SevenColumn.lowDigit] at hyo5
    omega
  have hb5upper : b 5≤9 := by omega
  have hbo4 := en_nongrowing b V 4 hb (by omega) hbn
  change nextColumns b V 4=SevenColumn.lowDigit (b 4) (DecimalDigits.carry b 4)+
    SevenColumn.lowDigit (b 4) (DecimalDigits.carry b (V-5)) at hbo4
  rw [hbv 4 (by omega),hb4,hbc4] at hbo4
  have hv4eq : v 4=9+DecimalDigits.carry b (V-5) := by
    simp only [SevenColumn.lowDigit] at hbo4
    omega
  have hvo4 := en_growing v V 4 hv (by omega) (by decide) hvg
  change nextColumns v V 4=SevenColumn.lowDigit (v 4) (DecimalDigits.carry v 4)+
    SevenColumn.lowDigit (v 3) (DecimalDigits.carry v (V-4)) at hvo4
  rw [hvu 4 (by omega),hvc4,hv3] at hvo4
  have hbrev5 : DecimalDigits.carry b (V-5)=1 := by
    by_cases hone : DecimalDigits.carry b (V-5)=1
    · exact hone
    have hzero : DecimalDigits.carry b (V-5)=0 := by omega
    have hv4nine : v 4=9 := by omega
    have hbad := hvo4
    rw [hv4nine] at hbad
    simp only [SevenColumn.lowDigit] at hbad
    omega
  have hv4 : v 4=10 := by omega
  have hbt5 := en_reverse b V 5 hb (by omega)
  change SevenColumn.carry (b 5) (DecimalDigits.carry b (V-6))=
    DecimalDigits.carry b (V-5) at hbt5
  rw [hbrev5] at hbt5
  have hb5 : b 5=9 := by
    simp only [SevenColumn.carry] at hbt5
    omega
  have hbrev6 : DecimalDigits.carry b (V-6)=1 := by
    simp only [SevenColumn.carry] at hbt5
    omega
  have hy5 : y 5=4 := by omega
  have hyrev6 : DecimalDigits.carry y (V-6)=1 := by omega
  have hzrev6 : DecimalDigits.carry z (V-6)=1 := by omega
  have hvt4 := en_reverse v V 4 hv (by omega)
  change SevenColumn.carry (v 4) (DecimalDigits.carry v (V-5))=
    DecimalDigits.carry v (V-4) at hvt4
  rw [hv4] at hvt4
  have hvrev4 : DecimalDigits.carry v (V-4)=1 := by
    simp only [SevenColumn.carry] at hvt4
    omega
  have hu4 : u 4=3 := by
    rw [hv4,hvrev4] at hvo4
    simpa only [SevenColumn.lowDigit] using hvo4
  have hvc5 : DecimalDigits.carry v 5=1 := by
    change (v 4+DecimalDigits.carry v 4)/10=1
    rw [hv4,hvc4]
  have hbo5 := en_nongrowing b V 5 hb (by omega) hbn
  change nextColumns b V 5=SevenColumn.lowDigit (b 5) (DecimalDigits.carry b 5)+
    SevenColumn.lowDigit (b 5) (DecimalDigits.carry b (V-6)) at hbo5
  rw [hbv 5 (by omega),hb5,hbc5,hbrev6] at hbo5
  have hv5 : v 5=9 := by simpa only [SevenColumn.lowDigit] using hbo5
  have hvc6 : DecimalDigits.carry v 6=1 := by
    change (v 5+DecimalDigits.carry v 5)/10=1
    rw [hv5,hvc5]
  let delta := DecimalDigits.carry v (V-6)
  let epsilon := DecimalDigits.carry u (J-6)
  have hdelta : delta<2 := by dsimp [delta]; omega
  have hepsilon : epsilon<2 := by dsimp [epsilon]; omega
  have hvt5 := en_reverse v V 5 hv (by omega)
  change SevenColumn.carry (v 5) delta=DecimalDigits.carry v (V-5) at hvt5
  rw [hv5] at hvt5
  have hvrev5 : DecimalDigits.carry v (V-5)=delta := by
    simp only [SevenColumn.carry] at hvt5
    omega
  have hvo5 := en_growing v V 5 hv (by omega) (by decide) hvg
  change nextColumns v V 5=SevenColumn.lowDigit (v 5) (DecimalDigits.carry v 5)+
    SevenColumn.lowDigit (v 4) (DecimalDigits.carry v (V-5)) at hvo5
  rw [hvu 5 (by omega),hv5,hvc5,hv4,hvrev5] at hvo5
  have hu5 : u 5=delta := by
    simp only [SevenColumn.lowDigit] at hvo5
    omega
  have hut5 := en_reverse u J 5 hu (by omega)
  change SevenColumn.carry (u 5) epsilon=DecimalDigits.carry u (J-5) at hut5
  rw [hu5] at hut5
  have hurev5 : DecimalDigits.carry u (J-5)=0 := by
    simp only [SevenColumn.carry] at hut5
    omega
  have hports : delta=1 ∨ epsilon=1 := by
    by_cases hd1 : delta=1
    · exact Or.inl hd1
    have hd0 : delta=0 := by omega
    by_cases he1 : epsilon=1
    · exact Or.inr he1
    have he0 : epsilon=0 := by omega
    exact False.elim
      (GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
        v u V J 6 hv hu hVJ hvu hvg (by decide) (by omega)
        hv5 hvc6 hd0 he0)
  refine ⟨hwrev5,en_prefix_six z 1 5 9 12 10 11 hzp4 hz4 hz5,
    hzrev5,hzrev6,en_prefix_six y 2 11 9 5 2 4 hyp hy4 hy5,
    hyrev5,hyrev6,en_prefix_six b 5 2 9 11 4 9 hbp hb4 hb5,
    hbrev5,hbrev6,en_prefix_six v 10 5 9 2 10 9 hvp hv4 hv5,hvc6,?_⟩
  exact ⟨delta,epsilon,hdelta,hepsilon,
    en_prefix_six u 1 6 14 11 3 delta hup hu4 hu5,
    hvrev5,rfl,hurev5,rfl,hports⟩

structure EmittedNineOuterFrame
    (J : Nat) (u q r h a : Nat → Nat) : Prop where
  first_fifth : q 4=7
  second_fifth : r 4=14
  third_fifth : h 4=8
  fourth_fifth : a 4=14
  first_sixth_bound : q 5≤3
  second_sixth_bound : r 5≤7
  third_sixth_bound : h 5≤16
  first_reverse_five : DecimalDigits.carry q (J-5)=0
  second_reverse_five : DecimalDigits.carry r (J-5)=0
  third_reverse_four : DecimalDigits.carry h (J-4)=0
  residual : ∃ delta epsilon kappa lam,
    delta<2 ∧ epsilon<2 ∧ kappa<2 ∧ lam<2 ∧
    (delta=1 ∨ epsilon=1) ∧
    u 5=delta ∧ DecimalDigits.carry u (J-6)=epsilon ∧
    DecimalDigits.carry q (J-6)=kappa ∧
    DecimalDigits.carry r (J-6)=lam ∧
    q 5=2*delta+epsilon ∧
    r 5=4*delta+2*epsilon+kappa ∧
    h 5=8*delta+4*epsilon+2*kappa+1+lam ∧
    a 5=(h 5)%10+8+DecimalDigits.carry h (J-5)

theorem emitted_nine_outer_from_same_maps
    (K V J L : Nat) (hJ : 7≤J) (hJL : J+1=L)
    (w z y b v u q r h a : Nat → Nat)
    (frame : EmittedNineFrame K V J w z y b v u)
    (hu : Admissible J u) (hq : Admissible J q)
    (hr : Admissible J r) (hh : Admissible J h)
    (hqp : wordPrefix q 4=[2,13,9,3])
    (hrp : wordPrefix r 4=[5,6,9,7])
    (hhp : wordPrefix h 4=[10,12,18,15])
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hrn : DecimalDigits.carry r J=0)
    (hhg : DecimalDigits.carry h J=1)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hrh : ∀ i, i<J → nextColumns r J i=h i)
    (hha : ∀ i, i<L → nextColumns h J i=a i) :
    EmittedNineOuterFrame J u q r h a := by
  obtain ⟨delta,epsilon,hdelta,hepsilon,hup,_hvr5,_hvr6,hurev5,hurev6,hports⟩ :=
    frame.residual
  have hup4 : wordPrefix u 4=[1,6,14,11] := by
    have e := congrArg (fun xs : List Nat => xs.take 4) hup
    change wordPrefix u 4=[1,6,14,11] at e
    exact e
  have hu4 := congrArg (fun xs : List Nat => xs.getD 4 0) hup
  have hu5 := congrArg (fun xs : List Nat => xs.getD 5 0) hup
  change u 4=3 at hu4
  change u 5=delta at hu5
  obtain ⟨_hu2,_hu3,_huc3,huc4⟩ := en_prefix_four u 1 6 14 11 hup4
  obtain ⟨_hq2,_hq3,_hqc3,hqc4⟩ := en_prefix_four q 2 13 9 3 hqp
  obtain ⟨_hr2,_hr3,_hrc3,hrc4⟩ := en_prefix_four r 5 6 9 7 hrp
  obtain ⟨_hh2,hh3,_hhc3,hhc4⟩ := en_prefix_four h 10 12 18 15 hhp
  change DecimalDigits.carry u 4=1 at huc4
  change DecimalDigits.carry q 4=0 at hqc4
  change DecimalDigits.carry r 4=0 at hrc4
  change DecimalDigits.carry h 4=1 at hhc4
  have huc5 : DecimalDigits.carry u 5=0 := by
    change (u 4+DecimalDigits.carry u 4)/10=0
    rw [hu4,huc4]
  have huo4 := en_nongrowing u J 4 hu (by omega) hun
  change nextColumns u J 4=SevenColumn.lowDigit (u 4) (DecimalDigits.carry u 4)+
    SevenColumn.lowDigit (u 4) (DecimalDigits.carry u (J-5)) at huo4
  rw [huq 4 (by omega),hu4,huc4,hurev5] at huo4
  have hq4 : q 4=7 := by simpa only [SevenColumn.lowDigit] using huo4
  have hqc5 : DecimalDigits.carry q 5=0 := by
    change (q 4+DecimalDigits.carry q 4)/10=0
    rw [hq4,hqc4]
  have huo5 := en_nongrowing u J 5 hu (by omega) hun
  change nextColumns u J 5=SevenColumn.lowDigit (u 5) (DecimalDigits.carry u 5)+
    SevenColumn.lowDigit (u 5) (DecimalDigits.carry u (J-6)) at huo5
  rw [huq 5 (by omega),hu5,huc5,hurev6] at huo5
  have hq5 : q 5=2*delta+epsilon := by
    simp only [SevenColumn.lowDigit] at huo5
    omega
  have hq5upper : q 5≤3 := by omega
  let kappa := DecimalDigits.carry q (J-6)
  let lam := DecimalDigits.carry r (J-6)
  have hqbit := DecimalDigits.carry_bounded q J hq.2.2.1 (J-6) (by omega)
  have hrbit := DecimalDigits.carry_bounded r J hr.2.2.1 (J-6) (by omega)
  have hhbit := DecimalDigits.carry_bounded h J hh.2.2.1 (J-5) (by omega)
  have hkappa : kappa<2 := by dsimp [kappa]; omega
  have hlam : lam<2 := by dsimp [lam]; omega
  have hqt5 := en_reverse q J 5 hq (by omega)
  change SevenColumn.carry (q 5) kappa=DecimalDigits.carry q (J-5) at hqt5
  have hqrev5 : DecimalDigits.carry q (J-5)=0 := by
    simp only [SevenColumn.carry] at hqt5
    omega
  have hqo4 := en_nongrowing q J 4 hq (by omega) hqn
  change nextColumns q J 4=SevenColumn.lowDigit (q 4) (DecimalDigits.carry q 4)+
    SevenColumn.lowDigit (q 4) (DecimalDigits.carry q (J-5)) at hqo4
  rw [hqr 4 (by omega),hq4,hqc4,hqrev5] at hqo4
  have hr4 : r 4=14 := by simpa only [SevenColumn.lowDigit] using hqo4
  have hrc5 : DecimalDigits.carry r 5=1 := by
    change (r 4+DecimalDigits.carry r 4)/10=1
    rw [hr4,hrc4]
  have hqo5 := en_nongrowing q J 5 hq (by omega) hqn
  change nextColumns q J 5=SevenColumn.lowDigit (q 5) (DecimalDigits.carry q 5)+
    SevenColumn.lowDigit (q 5) kappa at hqo5
  rw [hqr 5 (by omega),hqc5] at hqo5
  have hr5eq : r 5=2*q 5+kappa := by
    simp only [SevenColumn.lowDigit] at hqo5
    omega
  have hr5 : r 5=4*delta+2*epsilon+kappa := by omega
  have hr5upper : r 5≤7 := by omega
  have hrt5 := en_reverse r J 5 hr (by omega)
  change SevenColumn.carry (r 5) lam=DecimalDigits.carry r (J-5) at hrt5
  have hrrev5 : DecimalDigits.carry r (J-5)=0 := by
    simp only [SevenColumn.carry] at hrt5
    omega
  have hro4 := en_nongrowing r J 4 hr (by omega) hrn
  change nextColumns r J 4=SevenColumn.lowDigit (r 4) (DecimalDigits.carry r 4)+
    SevenColumn.lowDigit (r 4) (DecimalDigits.carry r (J-5)) at hro4
  rw [hrh 4 (by omega),hr4,hrc4,hrrev5] at hro4
  have hh4 : h 4=8 := by simpa only [SevenColumn.lowDigit] using hro4
  have hhc5 : DecimalDigits.carry h 5=0 := by
    change (h 4+DecimalDigits.carry h 4)/10=0
    rw [hh4,hhc4]
  have hro5 := en_nongrowing r J 5 hr (by omega) hrn
  change nextColumns r J 5=SevenColumn.lowDigit (r 5) (DecimalDigits.carry r 5)+
    SevenColumn.lowDigit (r 5) lam at hro5
  rw [hrh 5 (by omega),hrc5] at hro5
  have hh5eq : h 5=2*r 5+1+lam := by
    simp only [SevenColumn.lowDigit] at hro5
    omega
  have hh5 : h 5=8*delta+4*epsilon+2*kappa+1+lam := by omega
  have hh5upper : h 5≤16 := by omega
  have hht4 := en_reverse h J 4 hh (by omega)
  change SevenColumn.carry (h 4) (DecimalDigits.carry h (J-5))=
    DecimalDigits.carry h (J-4) at hht4
  rw [hh4] at hht4
  have hhrev4 : DecimalDigits.carry h (J-4)=0 := by
    simp only [SevenColumn.carry] at hht4
    omega
  have hho4 := en_growing h J 4 hh (by omega) (by decide) hhg
  change nextColumns h J 4=SevenColumn.lowDigit (h 4) (DecimalDigits.carry h 4)+
    SevenColumn.lowDigit (h 3) (DecimalDigits.carry h (J-4)) at hho4
  rw [hha 4 (by omega),hh4,hhc4,hh3,hhrev4] at hho4
  have ha4 : a 4=14 := by simpa only [SevenColumn.lowDigit] using hho4
  have hho5 := en_growing h J 5 hh (by omega) (by decide) hhg
  change nextColumns h J 5=SevenColumn.lowDigit (h 5) (DecimalDigits.carry h 5)+
    SevenColumn.lowDigit (h 4) (DecimalDigits.carry h (J-5)) at hho5
  rw [hha 5 (by omega),hhc5,hh4] at hho5
  have ha5 : a 5=(h 5)%10+8+DecimalDigits.carry h (J-5) := by
    simp only [SevenColumn.lowDigit] at hho5
    omega
  refine ⟨hq4,hr4,hh4,ha4,hq5upper,hr5upper,hh5upper,hqrev5,hrrev5,hhrev4,?_⟩
  exact ⟨delta,epsilon,kappa,lam,hdelta,hepsilon,hkappa,hlam,hports,
    hu5,hurev6,rfl,rfl,hq5,hr5,hh5,ha5⟩

#print axioms emitted_nine_from_same_maps
#print axioms emitted_nine_outer_from_same_maps

end Actual196C2BZeroEmittedNine
