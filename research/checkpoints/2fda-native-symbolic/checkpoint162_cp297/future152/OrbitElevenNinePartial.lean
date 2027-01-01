import Lean
import P196.Actual196FifteenZeroSixteenSixNineObstruction

/-!
Partial connected guard development for actual [11,9,0,10,9].
The accepted growing-source balance and actual predecessor interfaces are reused.
This draft has no public export and has never entered a native gate.
-/
namespace Actual196ElevenNineZeroTenNineObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FifteenZeroSixteenSixNineObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem low_digit_lt_ten (A z : Nat) :
    SevenColumn.lowDigit A z<10 := by
  exact Nat.mod_lt _ (by decide)

private theorem low_digit_affine_bounds
    (b p z : Nat) (hb1 : 1≤b) (hb8 : b≤8) (hp : p<2) (hz : z<2) :
    b-1≤SevenColumn.lowDigit (b+9*p) z ∧
      SevenColumn.lowDigit (b+9*p) z≤b+1 := by
  have hp01 : p=0 ∨ p=1 := by omega
  rcases hp01 with rfl | rfl
  · simp only [Nat.mul_zero,Nat.add_zero,SevenColumn.lowDigit]
    omega
  · simp only [Nat.mul_one,SevenColumn.lowDigit]
    omega

private theorem one_eight_nine_high_growing_false
    (V : Nat) (hV : 13≤V) (s : List Nat)
    (h : OverflowTail [8,9,V] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,_s3,_hs2,_hC,hw,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have hp0 : SevenColumn.carry (1+9*1) u=1 := by
    change (10+u)/10=1
    omega
  obtain ⟨hAvalue,hlA⟩ := growing_source_balance 1 7 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hp0 he0 hy1
  rw [hAvalue] at hy1
  rw [hlA,hAvalue] at he1
  obtain ⟨hBvalue,hlB⟩ := growing_source_balance 7 2 u B v w
    (by decide) (by decide) hu hB hv hw hy1 he1 hy2
  rw [hlA,hlB,hBvalue] at he2
  have hc := low_digit_lt_ten C v
  have hb := (low_digit_affine_bounds 2 v w (by decide) (by decide) hv hw).2
  omega

private theorem actual_one_eight_nine_high_impossible
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : 13≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,8,9,V]) : False := by
  exact (kOneMainReturn% actual_one_four_dead) 8 9 V
    (fun s h => one_eight_nine_high_growing_false V hV s h)
    t L d hL hd hp

private theorem one_eight_twelve_low_growing_false
    (V : Nat) (hV : V≤3) (s : List Nat)
    (h : OverflowTail [8,12,V] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨_C,w,_s3,_hs2,_hC,hw,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have hp0 : SevenColumn.carry (1+9*1) u=1 := by
    change (10+u)/10=1
    omega
  obtain ⟨hAvalue,hlA⟩ := growing_source_balance 1 7 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hp0 he0 hy1
  rw [hAvalue] at hy1
  rw [hlA,hAvalue] at he1
  obtain ⟨hBvalue,hlB⟩ := growing_source_balance 7 5 u B v w
    (by decide) (by decide) hu hB hv hw hy1 he1 hy2
  rw [hlA,hlB,hBvalue] at he2
  have hb := (low_digit_affine_bounds 5 v w (by decide) (by decide) hv hw).1
  omega

private theorem actual_one_eight_twelve_low_impossible
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : V≤3)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,8,12,V]) : False := by
  exact (kOneMainReturn% actual_one_four_dead) 8 12 V
    (fun s h => one_eight_twelve_low_growing_false V hV s h)
    t L d hL hd hp

private theorem one_four_seventeen_growing_false
    (V : Nat) (s : List Nat)
    (h : OverflowTail [4,17,V] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hp0 : SevenColumn.carry (1+9*1) u=1 := by
    change (10+u)/10=1
    omega
  obtain ⟨hAvalue,hlA⟩ := growing_source_balance 1 3 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hp0 he0 hy1
  rw [hlA,hAvalue] at he1
  have hb := low_digit_lt_ten B u
  have ha := (low_digit_affine_bounds 3 u v (by decide) (by decide) hu hv).2
  omega

private theorem actual_one_four_seventeen_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,4,17,10]) : False := by
  exact (kOneMainReturn% actual_one_four_dead) 4 17 10
    (fun s h => one_four_seventeen_growing_false 10 s h)
    t L d hL hd hp

private theorem one_seven_seven_five_high_growing_false
    (V : Nat) (hV : 15≤V) (s : List Nat)
    (h : OverflowTail [7,7,5,V] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,_hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,_s4,_hs3,_hD,hz,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hp0 : SevenColumn.carry (1+9*1) u=1 := by
    change (10+u)/10=1
    omega
  obtain ⟨hAvalue,hlA⟩ := growing_source_balance 1 6 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hp0 he0 hy1
  rw [hAvalue] at hy1
  rw [hlA,hAvalue] at he1
  obtain ⟨hBvalue,hlB⟩ := growing_source_balance 6 1 u B v w
    (by decide) (by decide) hu hB hv hw hy1 he1 hy2
  rw [hBvalue] at hy2
  rw [hlA,hlB,hBvalue] at he2
  obtain ⟨hCvalue,hlC⟩ := growing_source_balance 1 4 v C w z
    (by decide) (by decide) hv hC hw hz hy2 he2 hy3
  rw [hlA,hlB,hlC,hCvalue] at he3
  have hd := low_digit_lt_ten D w
  have hc := (low_digit_affine_bounds 4 w z (by decide) (by decide) hw hz).2
  omega

private theorem one_eight_fourteen_twelve_high_growing_false
    (V : Nat) (hV : 16≤V) (s : List Nat)
    (h : OverflowTail [8,14,12,V] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,_hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,_s4,_hs3,_hD,hz,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hp0 : SevenColumn.carry (1+9*1) u=1 := by
    change (10+u)/10=1
    omega
  obtain ⟨hAvalue,hlA⟩ := growing_source_balance 1 7 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hp0 he0 hy1
  rw [hAvalue] at hy1
  rw [hlA,hAvalue] at he1
  obtain ⟨hBvalue,hlB⟩ := growing_source_balance 7 7 u B v w
    (by decide) (by decide) hu hB hv hw hy1 he1 hy2
  rw [hBvalue] at hy2
  rw [hlA,hlB,hBvalue] at he2
  obtain ⟨hCvalue,hlC⟩ := growing_source_balance 7 5 v C w z
    (by decide) (by decide) hv hC hw hz hy2 he2 hy3
  rw [hlA,hlB,hlC,hCvalue] at he3
  have hd := low_digit_lt_ten D w
  have hc := (low_digit_affine_bounds 5 w z (by decide) (by decide) hw hz).2
  omega

private theorem actual_one_five_dead
    (a b c v : Nat)
    (hdead : ∀ s, OverflowTail [a,b,c,v] s 10 1 1 → False)
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,a,b,c,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead : columnSum d L 0=1 := congrArg (fun xs : List Nat => xs.headD 0) hp
  obtain ⟨e,K,he,hw,hmap,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at ho
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hip : wordPrefix (nextColumns q K) 5=[1,a,b,c,v] := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4]=[1,a,b,c,v]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega)]
    exact hp
  have hip4 : wordPrefix (nextColumns q K) 4=[1,a,b,c] :=
    congrArg (fun xs : List Nat => xs.take 4) hip
  have hzero := (growing_four_frame 1 a b c (by decide) (by decide)
    q K ha (by omega) ho hip4).1
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 4=[a,b,c,v] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [a,b,c,v] (segment q 1 4) 10 1 1 at htail
  exact hdead _ htail

private theorem actual_one_seven_seven_five_high_impossible
    (t L V : Nat) (d : Nat → Nat) (hL : 6≤L) (hV : 15≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,7,7,5,V]) : False := by
  exact actual_one_five_dead 7 7 5 V
    (fun s h => one_seven_seven_five_high_growing_false V hV s h)
    t L d hL hd hp

private theorem actual_one_eight_fourteen_twelve_high_impossible
    (t L V : Nat) (d : Nat → Nat) (hL : 6≤L) (hV : 16≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,8,14,12,V]) : False := by
  exact actual_one_five_dead 8 14 12 V
    (fun s h => one_eight_fourteen_twelve_high_growing_false V hV s h)
    t L d hL hd hp

end Actual196ElevenNineZeroTenNineObstruction
