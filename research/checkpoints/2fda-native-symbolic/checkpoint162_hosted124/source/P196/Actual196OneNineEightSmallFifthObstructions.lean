import P196.Actual196OneNineEightEightGrowingRestriction
import P196.GrowingZeroReverseNineTailObstruction

/-!
Four guarded actual continuations of the retained first-C route.
The two emitted-nine cases use BOTH genuine reverse-fifth carry guards
on the SAME full growing map. The last case retains source0 and source9.
No inverse or scalar search is performed.
-/
namespace Actual196OneNineEightSmallFifthObstructions

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_fifth_sixth_frame
    (p q : Nat → Nat) (K L c : Nat)
    (hK : 6≤K) (hc : c<2) (hp : Admissible K p)
    (hKL : K+1=L) (hg : DecimalDigits.carry p K=1)
    (hcols : ∀ i, i<L → nextColumns p K i=q i)
    (hpre : wordPrefix p 4=[10,17,0,16+c]) :
    DecimalDigits.carry p (K-4)<2 ∧
    DecimalDigits.carry p (K-5)<2 ∧ p 4<19 ∧
    DecimalDigits.carry p 4=1 ∧
    q 4=lowDigit (p 4) 1+lowDigit (16+c) (DecimalDigits.carry p (K-4)) ∧
    SevenColumn.carry (p 4) (DecimalDigits.carry p (K-5))=
      DecimalDigits.carry p (K-4) ∧
    q 5=lowDigit (p 5) (DecimalDigits.carry p 5)+
      lowDigit (p 4) (DecimalDigits.carry p (K-5)) := by
  have h0 : p 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hpre
  have h1 : p 1=17 := congrArg (fun xs : List Nat => xs.getD 1 0) hpre
  have h2 : p 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) hpre
  have h3 : p 3=16+c := congrArg (fun xs : List Nat => xs.getD 3 0) hpre
  have hlo3 : DecimalDigits.carry p 3=0 := by
    simp only [DecimalDigits.carry,h0,h1,h2,Nat.reduceAdd,Nat.reduceDiv]
  have hlo4 : DecimalDigits.carry p 4=1 := by
    change (p 3+DecimalDigits.carry p 3)/10=1
    rw [h3,hlo3]
    omega
  have hz := DecimalDigits.carry_bounded p K hp.2.2.1 (K-4) (by omega)
  have hn := DecimalDigits.carry_bounded p K hp.2.2.1 (K-5) (by omega)
  have hA := hp.2.2.1 4 (by omega)
  have hi3 : K-1-3=K-4 := by omega
  have hi4 : K-1-4=K-5 := by omega
  have delay3 := folded_delay_update p K 3 (by omega) hp.2.2.2.1
  simp only [Nat.reduceAdd,hi3] at delay3
  have emit4 := folded_emission_overflow p K 4 (by omega) hg
  rw [hcols 4 (by omega),hlo4,delay3,h3] at emit4
  change q 4=lowDigit (p 4) 1+
    lowDigit (16+c) (DecimalDigits.carry p (K-4)) at emit4
  have reverse4 := (folded_carry_transition p K 4
    (by omega) hp.2.2.2.1).2
  rw [hi4] at reverse4
  have rev : SevenColumn.carry (p 4) (DecimalDigits.carry p (K-5))=
      DecimalDigits.carry p (K-4) := reverse4.symm
  have delay4 := folded_delay_update p K 4 (by omega) hp.2.2.2.1
  simp only [Nat.reduceAdd,hi4] at delay4
  have emit5 := folded_emission_overflow p K 5 (by omega) hg
  rw [hcols 5 (by omega),delay4] at emit5
  change q 5=lowDigit (p 5) (DecimalDigits.carry p 5)+
    lowDigit (p 4) (DecimalDigits.carry p (K-5)) at emit5
  exact ⟨by omega,by omega,by omega,hlo4,emit4,rev,emit5⟩

private theorem low_edge_fifth_ports (c A z n : Nat)
    (hc : c<2) (hA : A<19) (hz : z<2) (hn : n<2)
    (he : 6+c=lowDigit A 1+lowDigit (16+c) z)
    (hr : SevenColumn.carry A n=z) :
    A=9 ∧ z=0 ∧ n=0 := by
  have hdelay : lowDigit (16+c) z=6+c+z := by
    simp only [SevenColumn.lowDigit]
    omega
  rw [hdelay] at he
  have hzero : lowDigit A 1=0 ∧ z=0 := by omega
  have hA9 : A=9 := by
    have hh := hzero.1
    simp only [SevenColumn.lowDigit] at hh
    omega
  have hn0 : n=0 := by
    rw [hA9,hzero.2] at hr
    simp only [SevenColumn.carry] at hr
    omega
  exact ⟨hA9,hzero.2,hn0⟩

private theorem growing_low_edge_reverse_zero_impossible
    (p q : Nat → Nat) (K L c : Nat)
    (hK : 6≤K) (hc : c<2) (hp : Admissible K p) (hq : Admissible L q)
    (hKL : K+1=L) (hg : DecimalDigits.carry p K=1)
    (hcols : ∀ i, i<L → nextColumns p K i=q i)
    (hpre : wordPrefix p 4=[10,17,0,16+c])
    (hq4 : q 4=6+c) (hqr : DecimalDigits.carry q (L-5)=0) : False := by
  obtain ⟨hz,hn,hA,hlo4,he,hr,_he5⟩ :=
    growing_fifth_sixth_frame p q K L c hK hc hp hKL hg hcols hpre
  rw [hq4] at he
  obtain ⟨hA9,_hz0,hn0⟩ := low_edge_fifth_ports c (p 4)
    (DecimalDigits.carry p (K-4)) (DecimalDigits.carry p (K-5))
    hc hA hz hn he hr
  have hlo5 : DecimalDigits.carry p 5=1 := by
    change (p 4+DecimalDigits.carry p 4)/10=1
    rw [hA9,hlo4]
  exact GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
    p q K L 5 hp hq hKL hcols hg (by decide) (by omega)
    (by change p 4=9; exact hA9) hlo5 hn0 hqr

theorem actual_one_nine_eight_seven_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,8,7,4]) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[1,9,8,7] at hp4
  obtain ⟨e,K,he,_hK,_ht,hKL,_hw,hcols,hg,hpre⟩ :=
    Actual196OneNineEightSevenGrowingRestriction.actual_one_nine_eight_seven_growing_source
      t L d (by omega) hd hp4
  have hpre' : wordPrefix (columnSum e K) 4=[10,17,0,16+0] := hpre
  obtain ⟨hz,_hn,_hA,_hlo,he4,_hr,_he5⟩ :=
    growing_fifth_sixth_frame (columnSum e K) (columnSum d L) K L 0
      (by omega) (by decide) (canonical_admissible _ _ _ he) hKL hg hcols hpre'
  have h4 : columnSum d L 4=4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  rw [h4] at he4
  have hdelay : lowDigit (16+0) (DecimalDigits.carry (columnSum e K) (K-4))=
      6+DecimalDigits.carry (columnSum e K) (K-4) := by
    simp only [SevenColumn.lowDigit,Nat.add_zero]
    omega
  rw [hdelay] at he4
  omega

theorem actual_one_nine_eight_seven_six_reverse_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,8,7,6])
    (hr : DecimalDigits.carry (columnSum d L) (L-5)=0) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[1,9,8,7] at hp4
  obtain ⟨e,K,he,_hK,_ht,hKL,_hw,hcols,hg,hpre⟩ :=
    Actual196OneNineEightSevenGrowingRestriction.actual_one_nine_eight_seven_growing_source
      t L d (by omega) hd hp4
  have h4 : columnSum d L 4=6 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  exact growing_low_edge_reverse_zero_impossible
    (columnSum e K) (columnSum d L) K L 0 (by omega) (by decide)
    (canonical_admissible _ _ _ he) (canonical_admissible _ _ _ hd)
    hKL hg hcols hpre h4 hr

theorem actual_one_nine_eight_eight_seven_reverse_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,8,8,7])
    (hr : DecimalDigits.carry (columnSum d L) (L-5)=0) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[1,9,8,8] at hp4
  obtain ⟨e,K,he,_hK,_ht,hKL,_hw,hcols,hg,hpre⟩ :=
    Actual196OneNineEightEightGrowingRestriction.actual_one_nine_eight_eight_growing_source
      t L d (by omega) hd hp4
  have h4 : columnSum d L 4=7 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  exact growing_low_edge_reverse_zero_impossible
    (columnSum e K) (columnSum d L) K L 1 (by omega) (by decide)
    (canonical_admissible _ _ _ he) (canonical_admissible _ _ _ hd)
    hKL hg hcols hpre h4 hr

theorem actual_one_nine_eight_eight_eight_eleven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,9,8,8,8,11]) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[1,9,8,8] at hp4
  obtain ⟨e,K,he,_hK,_ht,hKL,_hw,hcols,hg,hpre⟩ :=
    Actual196OneNineEightEightGrowingRestriction.actual_one_nine_eight_eight_growing_source
      t L d (by omega) hd hp4
  let p := columnSum e K
  let z := DecimalDigits.carry p (K-4)
  let n := DecimalDigits.carry p (K-5)
  obtain ⟨hz,hn,hA,hlo4,hf,hr,hs⟩ :=
    growing_fifth_sixth_frame p (columnSum d L) K L 1
      (by omega) (by decide) (canonical_admissible _ _ _ he) hKL hg hcols hpre
  have hz' : z<2 := hz
  have hn' : n<2 := hn
  have h4 : columnSum d L 4=8 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 : columnSum d L 5=11 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hy : SevenColumn.carry (8+9*1) z=1 := by
    simp only [SevenColumn.carry]
    omega
  have hv : 8=lowDigit (p 4) 1+lowDigit (8+9*1) z := by
    simpa only [h4,Nat.reduceMul,Nat.reduceAdd] using hf
  obtain ⟨hsource,hnext,_horder⟩ :=
    growing_equal_balance 8 1 (p 4) z n (by decide) hA hz' hn' hy hv hr
  have hlo5 : DecimalDigits.carry p 5=z := by
    change SevenColumn.carry (p 4) (DecimalDigits.carry p 4)=z
    rw [hlo4]
    exact hnext
  have hr' : SevenColumn.carry (0+9*z) n=z := by
    simpa only [hsource,Nat.zero_add] using hr
  have hs' : 11=lowDigit (p 5) z+lowDigit (0+9*z) n := by
    simpa only [h5,hlo5,hsource,Nat.zero_add] using hs
  have hb := growing_output_bounds 0 z 11 (p 5) n hz' hn' hr' hs'
  omega

#print axioms actual_one_nine_eight_seven_four_impossible
#print axioms actual_one_nine_eight_seven_six_reverse_zero_impossible
#print axioms actual_one_nine_eight_eight_seven_reverse_zero_impossible
#print axioms actual_one_nine_eight_eight_eight_eleven_impossible

end Actual196OneNineEightSmallFifthObstructions
