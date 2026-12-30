import P196.Actual196C2BZeroEmittedNine

/-!
Reuse the accepted emitted-nine continuation on the same complete maps.
The source fifth, sixth, and lower-five carry are explicit; its earlier
columns are not specialized. This permits the original b-one growing
arm to use the existing downstream frame without changing any word.
The five private utilities and the downstream proof are attributed to
accepted a40f69b26d9fe0da3e6504c2ab79a538ac1c327b. Their scalar proof
content has zero new credit. Only the source interface is generalized.
-/
namespace Actual196C2BOneEmittedBridge

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BZeroEmittedNine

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

theorem emitted_nine_from_same_fifth_maps
    (K V J : Nat) (hK : 9≤K) (hKV : K+1=V) (hVJ : V+1=J)
    (w z y b v u : Nat → Nat)
    (hw : Admissible K w) (hz : Admissible V z)
    (hy : Admissible V y) (hb : Admissible V b)
    (hv : Admissible V v) (hu : Admissible J u)
    (hw4 : w 4=12) (hw5 : w 5=8)
    (hwc5 : DecimalDigits.carry w 5=1)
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
  have hzp4 : wordPrefix z 4=[1,5,9,12] := by
    have h := congrArg (fun xs : List Nat => xs.take 4) hzp
    change wordPrefix z 4=[1,5,9,12] at h
    exact h
  have hz4 := congrArg (fun xs : List Nat => xs.getD 4 0) hzp
  change z 4=10 at hz4
  obtain ⟨_hz2,_hz3,_hzc3,hzc4⟩ := en_prefix_four z 1 5 9 12 hzp4
  obtain ⟨_hy2,_hy3,_hyc3,hyc4⟩ := en_prefix_four y 2 11 9 5 hyp
  obtain ⟨_hb2,_hb3,_hbc3,hbc4⟩ := en_prefix_four b 5 2 9 11 hbp
  obtain ⟨_hv2,hv3,_hvc3,hvc4⟩ := en_prefix_four v 10 5 9 2 hvp
  change DecimalDigits.carry z 4=1 at hzc4
  change DecimalDigits.carry y 4=0 at hyc4
  change DecimalDigits.carry b 4=1 at hbc4
  change DecimalDigits.carry v 4=0 at hvc4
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

#print axioms emitted_nine_from_same_fifth_maps

end Actual196C2BOneEmittedBridge
