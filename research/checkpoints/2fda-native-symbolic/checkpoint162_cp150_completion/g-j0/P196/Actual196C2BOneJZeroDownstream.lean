import P196.Agent104P620Witness.ActualPrefix

/-!
A same-word restriction for the original B1 growing j-zero branch.
The source sixth alternatives 7 and 8 remain separate. Complete growing
and nongrowing maps are retained, and the target fifth upper bound is
used on the same q word. This module adds no actual entrance premise.

The four private frame utilities are exact renamed copies from accepted
EmittedNine source a40f69b26d9fe0da3e6504c2ab79a538ac1c327b; their
independent mathematical credit is zero.
-/
namespace Actual196C2BOneJZeroDownstream

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem jz_prefix_four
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

private theorem jz_reverse (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem jz_growing (q : Nat → Nat) (K i : Nat)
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

private theorem jz_nongrowing (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

structure BOneJZeroDownstreamFrame
    (K V J : Nat) (w z y b v u q : Nat → Nat) : Prop where
  source_sixth : w 5=7 ∨ w 5=8
  source_reverse_five : DecimalDigits.carry w (K-5)=0
  terminal_prefix : wordPrefix z 6=[1,5,9,12,9,w 5+2]
  terminal_reverse_five : DecimalDigits.carry z (V-5)=1
  middle_prefix : wordPrefix y 5=[2,11,9,5,0]
  middle_reverse_five : DecimalDigits.carry y (V-5)=0
  earlier_prefix : wordPrefix b 5=[5,2,9,11,0]
  earlier_reverse_five : DecimalDigits.carry b (V-5)=0
  growing_prefix : wordPrefix v 5=[10,5,9,2,1]
  growing_reverse_four : DecimalDigits.carry v (V-4)=0
  next_prefix : wordPrefix u 5=[1,6,14,11,3]
  seven_case : w 5=7 →
    y 5=0 ∧ b 5≤1 ∧ v 5≤3 ∧ 1≤u 5 ∧ u 5≤4 ∧
      DecimalDigits.carry u (J-5)=0 ∧ q 4=7
  eight_case : w 5=8 →
    1≤y 5 ∧ y 5≤2 ∧ 2≤b 5 ∧ b 5≤5 ∧ 4≤v 5 ∧ v 5≤11

theorem bone_jzero_downstream_from_same_maps
    (K V J : Nat) (hK : 9≤K) (hKV : K+1=V) (hVJ : V+1=J)
    (w z y b v u q : Nat → Nat)
    (hw : Admissible K w) (hz : Admissible V z)
    (hy : Admissible V y) (hb : Admissible V b)
    (hv : Admissible V v) (hu : Admissible J u)
    (hwp : wordPrefix w 5=[10,4,14,16,11])
    (hwsixth : w 5=7 ∨ w 5=8)
    (hzp : wordPrefix z 5=[1,5,9,12,9])
    (hyp : wordPrefix y 4=[2,11,9,5])
    (hbp : wordPrefix b 4=[5,2,9,11])
    (hvp : wordPrefix v 4=[10,5,9,2])
    (hup : wordPrefix u 4=[1,6,14,11])
    (hzr4 : DecimalDigits.carry z (V-4)=1)
    (hqUpper : q 4≤9)
    (hwg : DecimalDigits.carry w K=1)
    (hzn : DecimalDigits.carry z V=0)
    (hyn : DecimalDigits.carry y V=0)
    (hbn : DecimalDigits.carry b V=0)
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hwz : ∀ i, i<V → nextColumns w K i=z i)
    (hzy : ∀ i, i<V → nextColumns z V i=y i)
    (hyb : ∀ i, i<V → nextColumns y V i=b i)
    (hbv : ∀ i, i<V → nextColumns b V i=v i)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i) :
    BOneJZeroDownstreamFrame K V J w z y b v u q := by
  have hwp4 : wordPrefix w 4=[10,4,14,16] := by
    have h := congrArg (fun xs : List Nat => xs.take 4) hwp
    change wordPrefix w 4=[10,4,14,16] at h
    exact h
  have hzp4 : wordPrefix z 4=[1,5,9,12] := by
    have h := congrArg (fun xs : List Nat => xs.take 4) hzp
    change wordPrefix z 4=[1,5,9,12] at h
    exact h
  have hw4 : w 4=11 := congrArg (fun xs : List Nat => xs.getD 4 0) hwp
  have hz4 : z 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hzp
  obtain ⟨_hw2,_hw3,_hwc3,hwc4⟩ := jz_prefix_four w 10 4 14 16 hwp4
  obtain ⟨_hz2,_hz3,_hzc3,hzc4⟩ := jz_prefix_four z 1 5 9 12 hzp4
  obtain ⟨_hy2,_hy3,_hyc3,hyc4⟩ := jz_prefix_four y 2 11 9 5 hyp
  obtain ⟨_hb2,_hb3,_hbc3,hbc4⟩ := jz_prefix_four b 5 2 9 11 hbp
  obtain ⟨_hv2,hv3,_hvc3,hvc4⟩ := jz_prefix_four v 10 5 9 2 hvp
  obtain ⟨_hu2,_hu3,_huc3,huc4⟩ := jz_prefix_four u 1 6 14 11 hup
  change DecimalDigits.carry w 4=1 at hwc4
  change DecimalDigits.carry z 4=1 at hzc4
  change DecimalDigits.carry y 4=0 at hyc4
  change DecimalDigits.carry b 4=1 at hbc4
  change DecimalDigits.carry v 4=0 at hvc4
  change DecimalDigits.carry u 4=1 at huc4
  have hwc5 : DecimalDigits.carry w 5=1 := by
    change SevenColumn.carry (w 4) (DecimalDigits.carry w 4)=1
    rw [hw4,hwc4]
    rfl
  have hzc5 : DecimalDigits.carry z 5=1 := by
    change SevenColumn.carry (z 4) (DecimalDigits.carry z 4)=1
    rw [hz4,hzc4]
    rfl
  have hwr6 := DecimalDigits.carry_bounded w K hw.2.2.1 (K-6) (by omega)
  have hzr5 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-5) (by omega)
  have hzr6 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-6) (by omega)
  have hyr5 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-5) (by omega)
  have hyr6 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-6) (by omega)
  have hbr5 := DecimalDigits.carry_bounded b V hb.2.2.1 (V-5) (by omega)
  have hbr6 := DecimalDigits.carry_bounded b V hb.2.2.1 (V-6) (by omega)
  have hvr5 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-5) (by omega)
  have hvr6 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-6) (by omega)
  have hur5 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-5) (by omega)
  have hur6 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-6) (by omega)
  have hws : w 5≤8 := by omega
  have hwr5 : DecimalDigits.carry w (K-5)=0 := by
    have h := jz_reverse w K 5 hw (by omega)
    change SevenColumn.carry (w 5) (DecimalDigits.carry w (K-6))=
      DecimalDigits.carry w (K-5) at h
    simp only [SevenColumn.carry] at h
    omega
  have hz5 : z 5=w 5+2 := by
    have h := jz_growing w K 5 hw (by omega) (by decide) hwg
    rw [hwz 5 (by omega),hwc5,hw4,hwr5] at h
    change z 5=(w 5+1)%10+(11+0)%10 at h
    rw [Nat.mod_eq_of_lt (show w 5+1<10 by omega)] at h
    omega
  have hzr5one : DecimalDigits.carry z (V-5)=1 := by
    have h := jz_reverse z V 4 hz (by omega)
    change SevenColumn.carry (z 4) (DecimalDigits.carry z (V-5))=
      DecimalDigits.carry z (V-4) at h
    rw [hz4,hzr4] at h
    simp only [SevenColumn.carry] at h
    omega
  have hy4 : y 4=0 := by
    have h := jz_nongrowing z V 4 hz (by omega) hzn
    change nextColumns z V 4=lowDigit (z 4) (DecimalDigits.carry z 4)+
      lowDigit (z 4) (DecimalDigits.carry z (V-5)) at h
    rw [hzy 4 (by omega),hz4,hzc4,hzr5one] at h
    exact h
  have hb4 : b 4=DecimalDigits.carry y (V-5) := by
    have h := jz_nongrowing y V 4 hy (by omega) hyn
    change nextColumns y V 4=lowDigit (y 4) (DecimalDigits.carry y 4)+
      lowDigit (y 4) (DecimalDigits.carry y (V-5)) at h
    rw [hyb 4 (by omega),hy4,hyc4] at h
    change b 4=(0+0)%10+(0+DecimalDigits.carry y (V-5))%10 at h
    simpa only [Nat.zero_add,Nat.zero_mod,
      Nat.mod_eq_of_lt (show DecimalDigits.carry y (V-5)<10 by omega)] using h
  have hb4small : b 4≤1 := by omega
  have hv4 : v 4=1+2*(b 4)+DecimalDigits.carry b (V-5) := by
    have h := jz_nongrowing b V 4 hb (by omega) hbn
    change nextColumns b V 4=lowDigit (b 4) (DecimalDigits.carry b 4)+
      lowDigit (b 4) (DecimalDigits.carry b (V-5)) at h
    rw [hbv 4 (by omega),hbc4] at h
    change v 4=(b 4+1)%10+(b 4+DecimalDigits.carry b (V-5))%10 at h
    rw [Nat.mod_eq_of_lt (show b 4+1<10 by omega),
      Nat.mod_eq_of_lt (show b 4+DecimalDigits.carry b (V-5)<10 by omega)] at h
    omega
  have hv4small : v 4≤4 := by omega
  have hvr4 : DecimalDigits.carry v (V-4)=0 := by
    have h := jz_reverse v V 4 hv (by omega)
    change SevenColumn.carry (v 4) (DecimalDigits.carry v (V-5))=
      DecimalDigits.carry v (V-4) at h
    simp only [SevenColumn.carry] at h
    omega
  have hu4 : u 4=v 4+2 := by
    have h := jz_growing v V 4 hv (by omega) (by decide) hvg
    rw [hvu 4 (by omega),hvc4,hv3,hvr4] at h
    change u 4=(v 4+0)%10+(2+0)%10 at h
    simp only [Nat.add_zero,Nat.mod_eq_of_lt (show v 4<10 by omega)] at h
    omega
  have hu4small : u 4≤6 := by omega
  have hq4 : q 4=2*(u 4)+1+DecimalDigits.carry u (J-5) := by
    have h := jz_nongrowing u J 4 hu (by omega) hun
    change nextColumns u J 4=lowDigit (u 4) (DecimalDigits.carry u 4)+
      lowDigit (u 4) (DecimalDigits.carry u (J-5)) at h
    rw [huq 4 (by omega),huc4] at h
    change q 4=(u 4+1)%10+(u 4+DecimalDigits.carry u (J-5))%10 at h
    rw [Nat.mod_eq_of_lt (show u 4+1<10 by omega),
      Nat.mod_eq_of_lt (show u 4+DecimalDigits.carry u (J-5)<10 by omega)] at h
    omega
  have hb4zero : b 4=0 := by omega
  have hyr5zero : DecimalDigits.carry y (V-5)=0 := by omega
  have hzr5frame := jz_reverse z V 5 hz (by omega)
  change SevenColumn.carry (z 5) (DecimalDigits.carry z (V-6))=
    DecimalDigits.carry z (V-5) at hzr5frame
  rw [hzr5one] at hzr5frame
  have hy5frame := jz_nongrowing z V 5 hz (by omega) hzn
  change nextColumns z V 5=lowDigit (z 5) (DecimalDigits.carry z 5)+
    lowDigit (z 5) (DecimalDigits.carry z (V-6)) at hy5frame
  rw [hzy 5 (by omega),hzc5] at hy5frame
  have hy5seven : w 5=7 → y 5=0 := by
    intro hw7
    have hz9 : z 5=9 := by omega
    have hznext : DecimalDigits.carry z (V-6)=1 := by
      rw [hz9] at hzr5frame
      simp only [SevenColumn.carry] at hzr5frame
      omega
    rw [hz9,hznext] at hy5frame
    exact hy5frame
  have hy5eight : w 5=8 → 1≤y 5 ∧ y 5≤2 := by
    intro hw8
    have hz10 : z 5=10 := by omega
    rw [hz10] at hy5frame
    change y 5=(10+1)%10+(10+DecimalDigits.carry z (V-6))%10 at hy5frame
    have hnext : DecimalDigits.carry z (V-6)=0 ∨
        DecimalDigits.carry z (V-6)=1 := by omega
    rcases hnext with hnext0 | hnext1
    · rw [hnext0] at hy5frame
      constructor <;> omega
    · rw [hnext1] at hy5frame
      constructor <;> omega
  have hy5small : y 5≤2 := by
    rcases hwsixth with hw7 | hw8
    · have h := hy5seven hw7
      omega
    · exact (hy5eight hw8).2
  have hyc5 : DecimalDigits.carry y 5=0 := by
    change SevenColumn.carry (y 4) (DecimalDigits.carry y 4)=0
    rw [hy4,hyc4]
    rfl
  have hb5 : b 5=2*(y 5)+DecimalDigits.carry y (V-6) := by
    have h := jz_nongrowing y V 5 hy (by omega) hyn
    change nextColumns y V 5=lowDigit (y 5) (DecimalDigits.carry y 5)+
      lowDigit (y 5) (DecimalDigits.carry y (V-6)) at h
    rw [hyb 5 (by omega),hyc5] at h
    change b 5=(y 5+0)%10+(y 5+DecimalDigits.carry y (V-6))%10 at h
    rw [Nat.add_zero,Nat.mod_eq_of_lt (show y 5<10 by omega),
      Nat.mod_eq_of_lt (show y 5+DecimalDigits.carry y (V-6)<10 by omega)] at h
    omega
  have hb5small : b 5≤5 := by omega
  have hbr5zero : DecimalDigits.carry b (V-5)=0 := by
    have h := jz_reverse b V 5 hb (by omega)
    change SevenColumn.carry (b 5) (DecimalDigits.carry b (V-6))=
      DecimalDigits.carry b (V-5) at h
    simp only [SevenColumn.carry] at h
    omega
  have hv4one : v 4=1 := by omega
  have hu4three : u 4=3 := by omega
  have hbc5 : DecimalDigits.carry b 5=0 := by
    change SevenColumn.carry (b 4) (DecimalDigits.carry b 4)=0
    rw [hb4zero,hbc4]
    rfl
  have hv5 : v 5=2*(b 5)+DecimalDigits.carry b (V-6) := by
    have h := jz_nongrowing b V 5 hb (by omega) hbn
    change nextColumns b V 5=lowDigit (b 5) (DecimalDigits.carry b 5)+
      lowDigit (b 5) (DecimalDigits.carry b (V-6)) at h
    rw [hbv 5 (by omega),hbc5] at h
    change v 5=(b 5+0)%10+(b 5+DecimalDigits.carry b (V-6))%10 at h
    rw [Nat.add_zero,Nat.mod_eq_of_lt (show b 5<10 by omega),
      Nat.mod_eq_of_lt (show b 5+DecimalDigits.carry b (V-6)<10 by omega)] at h
    omega
  have hv5small : v 5≤11 := by omega
  have hzprefix : wordPrefix z 6=[1,5,9,12,9,w 5+2] := by
    have h := congrArg (fun xs : List Nat => xs++[z 5]) hzp
    change wordPrefix z 6=[1,5,9,12,9,z 5] at h
    simpa only [hz5] using h
  have hyprefix : wordPrefix y 5=[2,11,9,5,0] := by
    have h := congrArg (fun xs : List Nat => xs++[y 4]) hyp
    change wordPrefix y 5=[2,11,9,5,y 4] at h
    simpa only [hy4] using h
  have hbprefix : wordPrefix b 5=[5,2,9,11,0] := by
    have h := congrArg (fun xs : List Nat => xs++[b 4]) hbp
    change wordPrefix b 5=[5,2,9,11,b 4] at h
    simpa only [hb4zero] using h
  have hvprefix : wordPrefix v 5=[10,5,9,2,1] := by
    have h := congrArg (fun xs : List Nat => xs++[v 4]) hvp
    change wordPrefix v 5=[10,5,9,2,v 4] at h
    simpa only [hv4one] using h
  have huprefix : wordPrefix u 5=[1,6,14,11,3] := by
    have h := congrArg (fun xs : List Nat => xs++[u 4]) hup
    change wordPrefix u 5=[1,6,14,11,u 4] at h
    simpa only [hu4three] using h
  refine ⟨hwsixth,hwr5,hzprefix,hzr5one,hyprefix,hyr5zero,
    hbprefix,hbr5zero,hvprefix,hvr4,huprefix,?_,?_⟩
  · intro hw7
    have hyzero := hy5seven hw7
    have hbsmall : b 5≤1 := by omega
    have hvsmall : v 5≤3 := by omega
    have hvr5zero : DecimalDigits.carry v (V-5)=0 := by
      have h := jz_reverse v V 5 hv (by omega)
      change SevenColumn.carry (v 5) (DecimalDigits.carry v (V-6))=
        DecimalDigits.carry v (V-5) at h
      simp only [SevenColumn.carry] at h
      omega
    have hvc5 : DecimalDigits.carry v 5=0 := by
      change SevenColumn.carry (v 4) (DecimalDigits.carry v 4)=0
      rw [hv4one,hvc4]
      rfl
    have hu5 : u 5=v 5+1 := by
      have h := jz_growing v V 5 hv (by omega) (by decide) hvg
      rw [hvu 5 (by omega),hvc5,hv4one,hvr5zero] at h
      change u 5=(v 5+0)%10+(1+0)%10 at h
      simp only [Nat.add_zero,Nat.mod_eq_of_lt (show v 5<10 by omega)] at h
      omega
    have hur5zero : DecimalDigits.carry u (J-5)=0 := by
      have h := jz_reverse u J 5 hu (by omega)
      change SevenColumn.carry (u 5) (DecimalDigits.carry u (J-6))=
        DecimalDigits.carry u (J-5) at h
      simp only [SevenColumn.carry] at h
      omega
    exact ⟨hyzero,hbsmall,hvsmall,by omega,by omega,hur5zero,by omega⟩
  · intro hw8
    have hyeight := hy5eight hw8
    exact ⟨hyeight.1,hyeight.2,by omega,hb5small,by omega,hv5small⟩

#print axioms bone_jzero_downstream_from_same_maps

end Actual196C2BOneJZeroDownstream
