import Lean
import P196.Actual196NongrowthAdjacency.SixteenNineLowFourNongrowing

/-! SOURCE_ONLY_UNCOMPILED.
The arbitrary-fourth actual [1,0,11] row has a SAME growing [10,9,1]
predecessor. The head10 row's own incoming mode is not restricted here.
The second endpoint retains the complete uniform169 four-NG history.
-/

namespace P196.Actual196NongrowthAdjacency.OneZeroElevenGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Agent107.FoldedTransducer
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
  (actual_width_five_three)
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.SixteenNineLowFourNongrowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

macro "oneZeroAccepted[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem zero_eleven_source_prefix
    (w : Nat) (s : List Nat)
    (h : SevenColumn.OverflowTail [0,11,w] s 10 1 1) :
    s.getD 0 0=9 ∧ s.getD 1 0=1 := by
  obtain ⟨A,p,_s1,hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  have hdivA := Nat.mod_add_div (A+1) 10
  change 0=(A+1)%10+(10+p)%10 at hv0
  have hp0 : p=0 := by omega
  have hA9 : A=9 := by omega
  change (A+q)/10=p at hy1
  have hq0 : q=0 := by omega
  rw [hA9,hq0] at hv1 tail1
  change 11=(B+1)%10+9 at hv1
  obtain ⟨_C,r,_s3,_hs2,_hC,_hr,hy2,_hv2,_tail2⟩ := overflow_uncons tail1
  change (B+r)/10=0 at hy2
  have hdivB := Nat.mod_add_div (B+1) 10
  have hB1 : B=1 := by omega
  rw [hs0,hs1]
  exact ⟨hA9,hB1⟩

private theorem ten_nine_one_room
    (q : Nat → Nat) (K : Nat) (hK : 4≤K)
    (ad : Admissible K q) (second : q 1=9) (third : q 2=1) : 6≤K := by
  by_cases wide : 6≤K
  · exact wide
  · exfalso
    have casesK : K=4 ∨ K=5 := by omega
    rcases casesK with K4 | K5
    · have raw := ad.2.2.2.1 1 (by omega)
      have same : q 1=q 2 := by
        simpa only [K4,Nat.reduceSub] using raw
      have impossible : (9 : Nat)=1 := second.symm.trans (same.trans third)
      omega
    · have even := ad.2.2.2.2 2 (by omega)
        (by simp only [K5,Nat.reduceSub])
      have impossible : (1 : Nat)=0 := by
        simpa only [third,Nat.reduceMod] using even
      exact Nat.one_ne_zero impossible

private theorem ten_nine_one_ports
    (q : Nat → Nat) (K : Nat) (hK : 4≤K)
    (ad : Admissible K q) (one : DecimalDigits.carry q K=1)
    (head : q 0=10) (second : q 1=9) (third : q 2=1)
    (em1 : nextColumns q K 1=0) :
    DecimalDigits.carry q 1=1 ∧ DecimalDigits.carry q 2=1 ∧
      DecimalDigits.carry q 3=0 ∧
      DecimalDigits.carry q (K-1)=0 ∧ DecimalDigits.carry q (K-2)=0 := by
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head]
  have low2 : DecimalDigits.carry q 2=1 := by
    change (q 1+DecimalDigits.carry q 1)/10=1
    rw [second,low1]
  have low3 : DecimalDigits.carry q 3=0 := by
    change (q 2+DecimalDigits.carry q 2)/10=0
    rw [third,low2]
  have high1 : DecimalDigits.carry q (K-1)=0 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le K 1)
    have raw := oneZeroAccepted[growing_emission]
      q K 1 ad (by decide) (by omega) one
    have emission : 0=(10+DecimalDigits.carry q (K-1))%10 := by
      simpa only [em1,low1,head,second,Nat.reduceSub,
        Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using raw
    omega
  have high2 : DecimalDigits.carry q (K-2)=0 := by
    have raw := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
    have idx : K-1-1=K-2 := by omega
    have reverse : 0=(9+DecimalDigits.carry q (K-2))/10 := by
      simpa only [idx,high1,second] using raw
    omega
  exact ⟨low1,low2,low3,high1,high2⟩

private theorem fourth_interval (x C g : Nat) (hg : g≤1)
    (he : x=C%10+(1+g)%10) : 1≤x ∧ x≤11 := by
  have small : 1+g<10 := by omega
  have digit : (1+g)%10=1+g := Nat.mod_eq_of_lt small
  have bound := Nat.mod_lt C (by decide : 0<10)
  rw [digit] at he
  constructor <;> omega

private theorem room_and_clock (k W K : Nat)
    (clock : 3≤k-1) (room : 6≤K) (width : K+1=W) : 4≤k ∧ 7≤W := by
  constructor <;> omega

private theorem six_middle_fourth
    (q : Nat → Nat) (K g n x : Nat)
    (ad : Admissible K q) (K6 : K=6) (third : q 2=1)
    (hn : n≤1) (reverse : g=(q 3+n)/10)
    (emission : x=q 3%10+(1+g)%10) :
    q 3=1 ∧ g=0 ∧ x=2 := by
  have raw := ad.2.2.2.1 2 (by omega)
  have same : q 2=q 3 := by
    simpa only [K6,Nat.reduceSub] using raw
  have fourth : q 3=1 := same.symm.trans third
  have g0 : g=0 := by omega
  have x2 : x=2 := by
    simpa only [fourth,g0,Nat.reduceAdd,Nat.reduceMod] using emission
  exact ⟨fourth,g0,x2⟩

private theorem four_more_clock (k : Nat) (h : 4≤k-4) : 8≤k := by omega

theorem actual196_one_zero_eleven_growing_history
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[1,0,11]) :
    4≤k ∧ 7≤W ∧ 1≤columnSum d W 3 ∧ columnSum d W 3≤11 ∧
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 6≤K ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 3=[10,9,1] ∧
      SevenColumn.OverflowTail [0,11,columnSum d W 3]
        (segment (columnSum e K) 1 3) 10 1 1 ∧
      ∃ g n : Nat, g≤1 ∧ n≤1 ∧
        g=DecimalDigits.carry (columnSum e K) (K-3) ∧
        n=DecimalDigits.carry (columnSum e K) (K-4) ∧
        [DecimalDigits.carry (columnSum e K) 0,DecimalDigits.carry (columnSum e K) 1,
         DecimalDigits.carry (columnSum e K) 2,DecimalDigits.carry (columnSum e K) 3,
         DecimalDigits.carry (columnSum e K) 4]=[0,1,1,0,columnSum e K 3/10] ∧
        [DecimalDigits.carry (columnSum e K) K,DecimalDigits.carry (columnSum e K) (K-1),
         DecimalDigits.carry (columnSum e K) (K-2),DecimalDigits.carry (columnSum e K) (K-3),
         DecimalDigits.carry (columnSum e K) (K-4)]=[1,0,0,g,n] ∧
        actualState K (columnSum e K) 1=⟨1,1,0,0,true⟩ ∧
        actualState K (columnSum e K) 2=⟨1,1,0,9,true⟩ ∧
        actualState K (columnSum e K) 3=⟨1,0,g,Int.ofNat (1+g),true⟩ ∧
        actualState K (columnSum e K) 4=
          ⟨1,columnSum e K 3/10,n,Int.ofNat ((columnSum e K 3+n)%10),true⟩ ∧
        DecimalDigits.carry (columnSum e K) 4=columnSum e K 3/10 ∧
        g=(columnSum e K 3+n)/10 ∧
        columnSum d W 3=columnSum e K 3%10+(1+g)%10 ∧
        (K=6 → columnSum e K 3=1 ∧ g=0 ∧ columnSum d W 3=2) := by
  have cur0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have cur1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have cur2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  change columnSum d W 0=1 at cur0
  change columnSum d W 1=0 at cur1
  change columnSum d W 2=11 at cur2
  have four : wordPrefix (columnSum d W) 4=[1,0,11,columnSum d W 3] := by
    rw [prefix_four,cur0,cur1,cur2]
  have clockPositive := actual_width_four_positive k W d
    (Nat.le_trans (by decide : 4≤5) hW) hcanon
  obtain ⟨e,K,canE,nextE,joinE,one⟩ :=
    actual_head_one_growing_predecessor k W d clockPositive
      (Nat.le_trans (by decide : 2≤5) hW) hcanon cur0
  have adE : Admissible K (columnSum e K) := canonical_admissible _ _ _ canE
  have width : K+1=W := by simpa [nextWidth,one] using nextE
  have room4 : 4≤K := by omega
  have image := (image_four (columnSum e K) K W d
    (Nat.le_trans (by decide : 4≤5) hW) joinE).trans four
  obtain ⟨headRaw,relationRaw⟩ := growing_four_frame 1 0 11 (columnSum d W 3)
    (by decide) (by decide) (columnSum e K) K adE room4 one image
  have head : columnSum e K 0=10 := by simpa only [Nat.reduceAdd] using headRaw
  have relation : SevenColumn.OverflowTail [0,11,columnSum d W 3]
      (segment (columnSum e K) 1 3) 10 1 1 := by
    simpa only [Nat.reduceAdd] using relationRaw
  obtain ⟨second,third⟩ := zero_eleven_source_prefix (columnSum d W 3)
    (segment (columnSum e K) 1 3) relation
  change columnSum e K 1=9 at second
  change columnSum e K 2=1 at third
  have room6 := ten_nine_one_room (columnSum e K) K room4 adE second third
  have word : wordPrefix (columnSum e K) 3=[10,9,1] := by
    rw [prefix_three,head,second,third]
  obtain ⟨low1,low2,low3,high1,high2⟩ :=
    ten_nine_one_ports (columnSum e K) K room4 adE one head second third
      ((joinE 1 (Nat.lt_of_lt_of_le (by decide : 1<5) hW)).trans cur1)
  obtain ⟨g,hg⟩ : ∃ g : Nat, DecimalDigits.carry (columnSum e K) (K-3)=g := ⟨_,rfl⟩
  obtain ⟨n,hn⟩ : ∃ n : Nat, DecimalDigits.carry (columnSum e K) (K-4)=n := ⟨_,rfl⟩
  have gBit : g≤1 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K adE.2.2.1
      (K-3) (Nat.sub_le K 3)
    simpa only [hg] using bound
  have nBit : n≤1 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K adE.2.2.1
      (K-4) (Nat.sub_le K 4)
    simpa only [hn] using bound
  have low4 : DecimalDigits.carry (columnSum e K) 4=columnSum e K 3/10 := by
    have raw : DecimalDigits.carry (columnSum e K) 4=
        (columnSum e K 3+DecimalDigits.carry (columnSum e K) 3)/10 := rfl
    simpa only [low3,Nat.add_zero] using raw
  have high4 : g=(columnSum e K 3+n)/10 := by
    have raw := (folded_carry_transition (columnSum e K) K 3
      (Nat.lt_of_lt_of_le (by decide : 3<4) room4) adE.2.2.2.1).2
    have idx : K-1-3=K-4 := by omega
    simpa only [idx,hg,hn] using raw
  have emission : columnSum d W 3=columnSum e K 3%10+(1+g)%10 := by
    have raw := oneZeroAccepted[growing_emission]
      (columnSum e K) K 3 adE (by decide)
      (Nat.lt_of_lt_of_le (by decide : 3<4) room4) one
    simpa only [joinE 3 (Nat.lt_of_lt_of_le (by decide : 3<5) hW),
      low3,Nat.add_zero,Nat.reduceSub,third,hg] using raw
  obtain ⟨fourthLower,fourthUpper⟩ :=
    fourth_interval (columnSum d W 3) (columnSum e K 3) g gBit emission
  have lower :
      [DecimalDigits.carry (columnSum e K) 0,DecimalDigits.carry (columnSum e K) 1,
       DecimalDigits.carry (columnSum e K) 2,DecimalDigits.carry (columnSum e K) 3,
       DecimalDigits.carry (columnSum e K) 4]=[0,1,1,0,columnSum e K 3/10] := by
    change [0,DecimalDigits.carry (columnSum e K) 1,
      DecimalDigits.carry (columnSum e K) 2,DecimalDigits.carry (columnSum e K) 3,
      DecimalDigits.carry (columnSum e K) 4]=[0,1,1,0,columnSum e K 3/10]
    rw [low1,low2,low3,low4]
  have upper :
      [DecimalDigits.carry (columnSum e K) K,DecimalDigits.carry (columnSum e K) (K-1),
       DecimalDigits.carry (columnSum e K) (K-2),DecimalDigits.carry (columnSum e K) (K-3),
       DecimalDigits.carry (columnSum e K) (K-4)]=[1,0,0,g,n] := by
    rw [one,high1,high2,hg,hn]
  have state1 : actualState K (columnSum e K) 1=⟨1,1,0,0,true⟩ :=
    oneZeroAccepted[growing_next_cut] (columnSum e K) K 0 1 0 0 adE
      (Nat.lt_of_lt_of_le (by decide : 0<4) room4) one low1 high1
      (by simp only [head,Nat.add_zero,Nat.reduceMod])
  have state2 : actualState K (columnSum e K) 2=⟨1,1,0,9,true⟩ :=
    oneZeroAccepted[growing_next_cut] (columnSum e K) K 1 1 0 9 adE
      (Nat.lt_of_lt_of_le (by decide : 1<4) room4) one low2 high2
      (by simp only [second,Nat.add_zero,Nat.reduceMod])
  have state3 : actualState K (columnSum e K) 3=⟨1,0,g,Int.ofNat (1+g),true⟩ :=
    oneZeroAccepted[growing_next_cut] (columnSum e K) K 2 0 g (1+g) adE
      (Nat.lt_of_lt_of_le (by decide : 2<4) room4) one low3 hg
      (by rw [third]; exact Nat.mod_eq_of_lt (by omega))
  have state4 : actualState K (columnSum e K) 4=
      ⟨1,columnSum e K 3/10,n,Int.ofNat ((columnSum e K 3+n)%10),true⟩ :=
    oneZeroAccepted[growing_next_cut] (columnSum e K) K 3
      (columnSum e K 3/10) n ((columnSum e K 3+n)%10) adE
      (Nat.lt_of_lt_of_le (by decide : 3<4) room4) one low4 hn rfl
  have corner : K=6 → columnSum e K 3=1 ∧ g=0 ∧ columnSum d W 3=2 := by
    intro K6
    exact six_middle_fourth (columnSum e K) K g n (columnSum d W 3)
      adE K6 third nBit high4 emission
  have earlierClock := actual_width_five_three (k-1) K e
    (Nat.le_trans (by decide : 5≤6) room6) canE
  obtain ⟨clock4,width7⟩ := room_and_clock k W K earlierClock room6 width
  exact ⟨clock4,width7,fourthLower,fourthUpper,e,K,canE,adE,width,room6,nextE,
    joinE,one,word,relation,g,n,gBit,nBit,hg.symm,hn.symm,lower,upper,
    state1,state2,state3,state4,low4,high4,emission,corner⟩

theorem actual196_sixteen_nine_low_five_step_history
    (k W u : Nat) (d : Nat → Nat) (hW : 5≤W) (hu : u≤9)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[16,9,u]) :
    7≤k ∧
    ∃ (p : Nat → Nat) (L v : Nat),
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      L=W ∧ 5≤L ∧ nextWidth (columnSum p L) L=W ∧
      (∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum p L) L=0 ∧
      wordPrefix (columnSum p L) 3=[8,4,v] ∧
      9≤v ∧ v≤14 ∧
      SevenColumn.NoOverflow [16,9,u,columnSum d W 3]
        (wordPrefix (columnSum p L) 4) 0 0 ∧
      ∃ aP bP fP : Nat,
        (aP≤1 ∧ bP≤1 ∧ fP≤1 ∧
        aP=DecimalDigits.carry (columnSum p L) 3 ∧
        bP=DecimalDigits.carry (columnSum p L) (L-3) ∧
        fP=DecimalDigits.carry (columnSum p L) (L-4) ∧
        [DecimalDigits.carry (columnSum p L) 0,DecimalDigits.carry (columnSum p L) 1,
         DecimalDigits.carry (columnSum p L) 2,DecimalDigits.carry (columnSum p L) 3,
         DecimalDigits.carry (columnSum p L) 4]=[0,0,0,aP,(columnSum p L 3+aP)/10] ∧
        [DecimalDigits.carry (columnSum p L) L,DecimalDigits.carry (columnSum p L) (L-1),
         DecimalDigits.carry (columnSum p L) (L-2),DecimalDigits.carry (columnSum p L) (L-3),
         DecimalDigits.carry (columnSum p L) (L-4)]=[0,0,1,bP,fP] ∧
        actualState L (columnSum p L) 1=⟨0,0,0,-1,true⟩ ∧
        actualState L (columnSum p L) 2=⟨0,0,1,-1,true⟩ ∧
        actualState L (columnSum p L) 3=⟨0,aP,bP,-1,true⟩ ∧
        actualState L (columnSum p L) 4=⟨0,(columnSum p L 3+aP)/10,fP,-1,true⟩ ∧
        aP=(columnSum p L 2)/10 ∧ 1=(columnSum p L 2+bP)/10 ∧
        columnSum d W 2+10*(aP+1)=2*columnSum p L 2+bP ∧
        bP=(columnSum p L 3+fP)/10 ∧
        columnSum d W 3+10*(DecimalDigits.carry (columnSum p L) 4+bP)=
          2*columnSum p L 3+aP+fP) ∧
    ∃ (q : Nat → Nat) (M w : Nat),
      Canonical (orbit 196 ((k-1)-1)) q M ∧ Admissible M (columnSum q M) ∧
      M=L ∧ 5≤M ∧ nextWidth (columnSum q M) M=L ∧
      (∀ i, i<L → nextColumns (columnSum q M) M i=columnSum p L i) ∧
      DecimalDigits.carry (columnSum q M) M=0 ∧
      wordPrefix (columnSum q M) 3=[4,2,w] ∧
      4≤w ∧ w≤7 ∧ w=v/2 ∧
      SevenColumn.NoOverflow [8,4,v,columnSum p L 3]
        (wordPrefix (columnSum q M) 4) 0 0 ∧
      ∃ aQ bQ fQ : Nat,
        (aQ≤1 ∧ bQ≤1 ∧ fQ≤1 ∧
        aQ=DecimalDigits.carry (columnSum q M) 3 ∧
        bQ=DecimalDigits.carry (columnSum q M) (M-3) ∧
        fQ=DecimalDigits.carry (columnSum q M) (M-4) ∧
        [DecimalDigits.carry (columnSum q M) 0,DecimalDigits.carry (columnSum q M) 1,
         DecimalDigits.carry (columnSum q M) 2,DecimalDigits.carry (columnSum q M) 3,
         DecimalDigits.carry (columnSum q M) 4]=[0,0,0,aQ,(columnSum q M 3+aQ)/10] ∧
        [DecimalDigits.carry (columnSum q M) M,DecimalDigits.carry (columnSum q M) (M-1),
         DecimalDigits.carry (columnSum q M) (M-2),DecimalDigits.carry (columnSum q M) (M-3),
         DecimalDigits.carry (columnSum q M) (M-4)]=[0,0,0,bQ,fQ] ∧
        actualState M (columnSum q M) 1=⟨0,0,0,-1,true⟩ ∧
        actualState M (columnSum q M) 2=⟨0,0,0,-1,true⟩ ∧
        actualState M (columnSum q M) 3=⟨0,aQ,bQ,-1,true⟩ ∧
        actualState M (columnSum q M) 4=⟨0,(columnSum q M 3+aQ)/10,fQ,-1,true⟩ ∧
        aQ=(columnSum q M 2)/10 ∧ 0=(columnSum q M 2+bQ)/10 ∧
        columnSum p L 2+10*(aQ+0)=2*columnSum q M 2+bQ ∧
        bQ=(columnSum q M 3+fQ)/10 ∧
        columnSum p L 3+10*(DecimalDigits.carry (columnSum q M) 4+bQ)=
          2*columnSum q M 3+aQ+fQ) ∧
    ∃ (r : Nat → Nat) (N z : Nat),
      Canonical (orbit 196 (((k-1)-1)-1)) r N ∧ Admissible N (columnSum r N) ∧
      N=M ∧ 5≤N ∧ nextWidth (columnSum r N) N=M ∧
      (∀ i, i<M → nextColumns (columnSum r N) N i=columnSum q M i) ∧
      DecimalDigits.carry (columnSum r N) N=0 ∧
      wordPrefix (columnSum r N) 3=[2,1,z] ∧
      2≤z ∧ z≤3 ∧ z=w/2 ∧
      SevenColumn.NoOverflow [4,2,w,columnSum q M 3]
        (wordPrefix (columnSum r N) 4) 0 0 ∧
      ∃ aR bR fR : Nat,
        (aR≤1 ∧ bR≤1 ∧ fR≤1 ∧
        aR=DecimalDigits.carry (columnSum r N) 3 ∧
        bR=DecimalDigits.carry (columnSum r N) (N-3) ∧
        fR=DecimalDigits.carry (columnSum r N) (N-4) ∧
        [DecimalDigits.carry (columnSum r N) 0,DecimalDigits.carry (columnSum r N) 1,
         DecimalDigits.carry (columnSum r N) 2,DecimalDigits.carry (columnSum r N) 3,
         DecimalDigits.carry (columnSum r N) 4]=[0,0,0,aR,(columnSum r N 3+aR)/10] ∧
        [DecimalDigits.carry (columnSum r N) N,DecimalDigits.carry (columnSum r N) (N-1),
         DecimalDigits.carry (columnSum r N) (N-2),DecimalDigits.carry (columnSum r N) (N-3),
         DecimalDigits.carry (columnSum r N) (N-4)]=[0,0,0,bR,fR] ∧
        actualState N (columnSum r N) 1=⟨0,0,0,-1,true⟩ ∧
        actualState N (columnSum r N) 2=⟨0,0,0,-1,true⟩ ∧
        actualState N (columnSum r N) 3=⟨0,aR,bR,-1,true⟩ ∧
        actualState N (columnSum r N) 4=⟨0,(columnSum r N 3+aR)/10,fR,-1,true⟩ ∧
        aR=(columnSum r N 2)/10 ∧ 0=(columnSum r N 2+bR)/10 ∧
        columnSum q M 2+10*(aR+0)=2*columnSum r N 2+bR ∧
        bR=(columnSum r N 3+fR)/10 ∧
        columnSum q M 3+10*(DecimalDigits.carry (columnSum r N) 4+bR)=
          2*columnSum r N 3+aR+fR) ∧
    ∃ (s : Nat → Nat) (R : Nat),
      Canonical (orbit 196 ((((k-1)-1)-1)-1)) s R ∧ Admissible R (columnSum s R) ∧
      R=N ∧ 5≤R ∧ nextWidth (columnSum s R) R=N ∧
      (∀ i, i<N → nextColumns (columnSum s R) R i=columnSum r N i) ∧
      DecimalDigits.carry (columnSum s R) R=0 ∧
      wordPrefix (columnSum s R) 3=[1,0,11] ∧
      SevenColumn.NoOverflow [2,1,z,columnSum r N 3]
        (wordPrefix (columnSum s R) 4) 0 0 ∧
      ∃ aS bS fS : Nat,
        (aS≤1 ∧ bS≤1 ∧ fS≤1 ∧
        aS=DecimalDigits.carry (columnSum s R) 3 ∧
        bS=DecimalDigits.carry (columnSum s R) (R-3) ∧
        fS=DecimalDigits.carry (columnSum s R) (R-4) ∧
        [DecimalDigits.carry (columnSum s R) 0,DecimalDigits.carry (columnSum s R) 1,
         DecimalDigits.carry (columnSum s R) 2,DecimalDigits.carry (columnSum s R) 3,
         DecimalDigits.carry (columnSum s R) 4]=[0,0,0,aS,(columnSum s R 3+aS)/10] ∧
        [DecimalDigits.carry (columnSum s R) R,DecimalDigits.carry (columnSum s R) (R-1),
         DecimalDigits.carry (columnSum s R) (R-2),DecimalDigits.carry (columnSum s R) (R-3),
         DecimalDigits.carry (columnSum s R) (R-4)]=[0,0,1,bS,fS] ∧
        actualState R (columnSum s R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum s R) 2=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum s R) 3=⟨0,aS,bS,-1,true⟩ ∧
        actualState R (columnSum s R) 4=⟨0,(columnSum s R 3+aS)/10,fS,-1,true⟩ ∧
        aS=(columnSum s R 2)/10 ∧ 1=(columnSum s R 2+bS)/10 ∧
        columnSum r N 2+10*(aS+1)=2*columnSum s R 2+bS ∧
        bS=(columnSum s R 3+fS)/10 ∧
        columnSum r N 3+10*(DecimalDigits.carry (columnSum s R) 4+bS)=
          2*columnSum s R 3+aS+fS) ∧
      Canonical (orbit 196 (k-4)) s R ∧ R=W ∧
    8≤k ∧ 7≤W ∧
    4≤(k-4) ∧ 7≤R ∧ 1≤columnSum s R 3 ∧ columnSum s R 3≤11 ∧
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 ((k-4)-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=R ∧ 6≤K ∧ nextWidth (columnSum e K) K=R ∧
      (∀ i, i<R → nextColumns (columnSum e K) K i=columnSum s R i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 3=[10,9,1] ∧
      SevenColumn.OverflowTail [0,11,columnSum s R 3]
        (segment (columnSum e K) 1 3) 10 1 1 ∧
      ∃ g n : Nat, g≤1 ∧ n≤1 ∧
        g=DecimalDigits.carry (columnSum e K) (K-3) ∧
        n=DecimalDigits.carry (columnSum e K) (K-4) ∧
        [DecimalDigits.carry (columnSum e K) 0,DecimalDigits.carry (columnSum e K) 1,
         DecimalDigits.carry (columnSum e K) 2,DecimalDigits.carry (columnSum e K) 3,
         DecimalDigits.carry (columnSum e K) 4]=[0,1,1,0,columnSum e K 3/10] ∧
        [DecimalDigits.carry (columnSum e K) K,DecimalDigits.carry (columnSum e K) (K-1),
         DecimalDigits.carry (columnSum e K) (K-2),DecimalDigits.carry (columnSum e K) (K-3),
         DecimalDigits.carry (columnSum e K) (K-4)]=[1,0,0,g,n] ∧
        actualState K (columnSum e K) 1=⟨1,1,0,0,true⟩ ∧
        actualState K (columnSum e K) 2=⟨1,1,0,9,true⟩ ∧
        actualState K (columnSum e K) 3=⟨1,0,g,Int.ofNat (1+g),true⟩ ∧
        actualState K (columnSum e K) 4=
          ⟨1,columnSum e K 3/10,n,Int.ofNat ((columnSum e K 3+n)%10),true⟩ ∧
        DecimalDigits.carry (columnSum e K) 4=columnSum e K 3/10 ∧
        g=(columnSum e K 3+n)/10 ∧
        columnSum s R 3=columnSum e K 3%10+(1+g)%10 ∧
        (K=6 → columnSum e K 3=1 ∧ g=0 ∧ columnSum s R 3=2) ∧
        Canonical (orbit 196 (k-5)) e K ∧ K+1=W := by
  obtain ⟨entryClock,p,L,v,canP,adP,eqP,roomP,nextP,joinP,zeroP,wordP,vLower,vUpper,rawP,aP,bP,fP,currentPortsP,q,M,w,canQ,adQ,eqQ,roomQ,nextQ,joinQ,zeroQ,wordQ,wLower,wUpper,formulaQ,rawQ,aQ,bQ,fQ,currentPortsQ,r,N,z,canR,adR,eqR,roomR,nextR,joinR,zeroR,wordR,zLower,zUpper,formulaR,rawR,aR,bR,fR,currentPortsR,s,R,canS,adS,eqS,roomS,nextS,joinS,zeroS,wordS,rawS,aS,bS,fS,currentPortsS,flatClock,lastWidth⟩ :=
    actual196_sixteen_nine_low_four_nongrowing_history k W u d hW hu hcanon hprefix
  obtain ⟨clock4,width7,fourthLower,fourthUpper,e,K,canE,adE,width,room6,nextE,joinE,one,word,relation,g,n,gBit,nBit,gPhysical,nPhysical,lower,upper,state1,state2,state3,state4,low4,high4,emission,corner⟩ :=
    actual196_one_zero_eleven_growing_history (k-4) R s roomS flatClock wordS
  have clock8 : 8≤k := four_more_clock k clock4
  have wideCurrent : 7≤W := by simpa only [lastWidth] using width7
  have flatFifth : Canonical (orbit 196 (k-5)) e K := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using canE
  have fifthWidth : K+1=W := width.trans lastWidth
  exact ⟨entryClock,p,L,v,canP,adP,eqP,roomP,nextP,joinP,zeroP,wordP,vLower,vUpper,rawP,aP,bP,fP,currentPortsP,q,M,w,canQ,adQ,eqQ,roomQ,nextQ,joinQ,zeroQ,wordQ,wLower,wUpper,formulaQ,rawQ,aQ,bQ,fQ,currentPortsQ,r,N,z,canR,adR,eqR,roomR,nextR,joinR,zeroR,wordR,zLower,zUpper,formulaR,rawR,aR,bR,fR,currentPortsR,s,R,canS,adS,eqS,roomS,nextS,joinS,zeroS,wordS,rawS,aS,bS,fS,currentPortsS,flatClock,lastWidth,clock8,wideCurrent,clock4,width7,fourthLower,fourthUpper,e,K,canE,adE,width,room6,nextE,joinE,one,word,relation,g,n,gBit,nBit,gPhysical,nPhysical,lower,upper,state1,state2,state3,state4,low4,high4,emission,corner,flatFifth,fifthWidth⟩

#print axioms P196.Actual196NongrowthAdjacency.OneZeroElevenGrowingHistory.actual196_one_zero_eleven_growing_history
#print axioms P196.Actual196NongrowthAdjacency.OneZeroElevenGrowingHistory.actual196_sixteen_nine_low_five_step_history
end P196.Actual196NongrowthAdjacency.OneZeroElevenGrowingHistory
