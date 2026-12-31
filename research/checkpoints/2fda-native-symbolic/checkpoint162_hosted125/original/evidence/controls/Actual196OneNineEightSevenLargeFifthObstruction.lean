import P196.Actual196OneNineEightSevenFifthObstruction

/-!
The existing fifth-column argument extends from the two original
coefficients 9 and14 to the exact range 9 through15.
The SAME growing predecessor and its independent next reverse carry
are retained; no finite inverse calculation is performed.
-/
namespace Actual196OneNineEightSevenLargeFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem one_nine_eight_seven_large_fifth_source_guards
    (B A : Nat) (hB2 : 2≤B) (hB8 : B≤8)
    (h : OverflowTail [9,8,7,7+B] [17,0,16,A] 10 1 1) :
    2≤A ∧ A≠9 := by
  obtain ⟨a,p,s1,hs0,_ha,_hp,_hy0,_hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have ha17 : a=17 := (congrArg (fun xs : List Nat => xs.getD 0 0) hs0).symm
  have hs1 : s1=[0,16,A] := (congrArg List.tail hs0).symm
  rw [ha17,hs1] at tail0
  change OverflowTail [8,7,7+B] [0,16,A] 17 1 p at tail0
  obtain ⟨b,q,s2,hs2,_hb,_hq,_hy1,_hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  have hb0 : b=0 := (congrArg (fun xs : List Nat => xs.getD 0 0) hs2).symm
  have hs2' : s2=[16,A] := (congrArg List.tail hs2).symm
  rw [hb0,hs2'] at tail1
  change OverflowTail [7,7+B] [16,A] 0 0 q at tail1
  obtain ⟨c,r,s3,hs3,_hc,hr,_hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  have hc16 : c=16 := (congrArg (fun xs : List Nat => xs.getD 0 0) hs3).symm
  have hs3' : s3=[A] := (congrArg List.tail hs3).symm
  have hr1 : r=1 := by
    rw [hc16] at hv2
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.zero_add,Nat.reduceMod] at hv2
    omega
  rw [hc16,hr1,hs3'] at tail2
  change OverflowTail [7+B] [A] 16 1 1 at tail2
  obtain ⟨a4,m,_s4,hs4,ha4,hm,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  have ha4A : a4=A := (congrArg (fun xs : List Nat => xs.getD 0 0) hs4).symm
  rw [ha4A] at ha4 hv3 tail3
  obtain ⟨n,hn,hreverse⟩ := tail3.outer_carry
  have hv3' : 7+(B)=lowDigit A 1+lowDigit (7+9*1) m := by
    change 7+(B)=lowDigit A 1+lowDigit 16 m
    exact hv3
  obtain ⟨hAeq,_hlower⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      7 (B) 1 A m n (by omega) (by omega) (by decide)
      ha4 hm hn hy3 hv3' hreverse
  constructor
  · omega
  · intro hA9
    omega

theorem actual_one_nine_eight_seven_large_fifth_impossible
    (t L B : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hB2 : 2≤B) (hB8 : B≤8) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,8,7,7+B]) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[1,9,8,7] at hp4
  obtain ⟨e,K,he,_hK,_ht,hKL,_hwidth,hcols,hg,hpre4⟩ :=
    Actual196OneNineEightSevenGrowingRestriction.actual_one_nine_eight_seven_growing_source
      t L d (by omega) hd hp4
  have h0 : columnSum e K 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hpre4
  have h1 : columnSum e K 1=17 := congrArg (fun xs : List Nat => xs.getD 1 0) hpre4
  have h2 : columnSum e K 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) hpre4
  have h3 : columnSum e K 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) hpre4
  have hpre5 : wordPrefix (columnSum e K) 5=[10,17,0,16,columnSum e K 4] := by
    change [columnSum e K 0,columnSum e K 1,columnSum e K 2,columnSum e K 3,
      columnSum e K 4]=[10,17,0,16,columnSum e K 4]
    rw [h0,h1,h2,h3]
  have hip : wordPrefix (nextColumns (columnSum e K) K) 5=[1,9,8,7,7+B] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 5=wordPrefix (columnSum d L) 5 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
          nextColumns (columnSum e K) K 4]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega)]
      _ = [1,9,8,7,7+B] := hp
  have frame := growing_prefix_frame 1 [9,8,7,7+B] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 5≤K; omega) hg hip
  have hsegment : segment (columnSum e K) 1 4=[17,0,16,columnSum e K 4] := by
    change [columnSum e K 1,columnSum e K 2,columnSum e K 3,columnSum e K 4]=
      [17,0,16,columnSum e K 4]
    rw [h1,h2,h3]
  have rel := frame.2
  change OverflowTail [9,8,7,7+B] (segment (columnSum e K) 1 4)
    (overflowFirst 1) (SevenColumn.carry (overflowFirst 1) 0) 1 at rel
  rw [hsegment] at rel
  obtain ⟨hA,hA9⟩ := one_nine_eight_seven_large_fifth_source_guards B _ hB2 hB8 rel
  exact Actual196OneNineEightSevenFifthObstruction.actual_ten_seventeen_zero_sixteen_fifth_impossible
    (t-1) K (columnSum e K 4) e (by omega) hA hA9 he hpre5

#print axioms actual_one_nine_eight_seven_large_fifth_impossible

end Actual196OneNineEightSevenLargeFifthObstruction
