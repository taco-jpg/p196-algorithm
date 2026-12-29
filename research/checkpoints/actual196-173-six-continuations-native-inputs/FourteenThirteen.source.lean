import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196TwoFourteenPZeroAOneFiveNineEleven

/-! SOURCE_ONLY_UNCOMPILED.
The surviving actual [14,13,0] / [14,13,9] rows retain their SAME
nongrowing [7,6,v] predecessor and its accepted generic growing predecessor.
The complete carry ports, clocks, widths, full joins and fourth equations
are retained. No terminal family is excluded by this module.
-/

namespace P196.Actual196NongrowthAdjacency.FourteenThirteenZeroNineIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Actual196FourteenSourceEighteenZeroReturn
  (prefix_four actual_nongrowing_four_relation forward_head_gt_ten_nongrowing)
open Actual196FourteenSourceNineReturnSlice (prefix_three actual_width_five_three)
open Actual196BSecondNongrowingRootOneLowReturnObstruction
  (growing_minus_one_balance)
open Actual196TwoFourteenPZeroAOne (actual_seven_six_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

macro "fourteenThirteenAccepted[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem nongrowing_fourteen_thirteen_ports
    (q : Nat → Nat) (L z : Nat) (hL : 5≤L) (hz : z<2)
    (ad : Admissible L q) (zero : carry q L=0)
    (em0 : nextColumns q L 0=14)
    (em1 : nextColumns q L 1=13)
    (em2 : nextColumns q L 2=9*z) :
    q 0=7 ∧ q 1=6 ∧ carry q 1=0 ∧ carry q 2=0 ∧
      carry q (L-1)=0 ∧ carry q (L-2)=1 ∧
      ((z=0 ∧ q 2=10 ∧ carry q 3=1 ∧ carry q (L-3)=0) ∨
       (z=1 ∧ q 2=9 ∧ carry q 3=0 ∧ carry q (L-3)=1) ∨
       (z=1 ∧ q 2=14 ∧ carry q 3=1 ∧ carry q (L-3)=1)) := by
  have cell0 := fourteenThirteenAccepted[ng_cell]
    q L 0 0 0 14 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) em0
  obtain ⟨headRaw,high1Raw,low1Raw⟩ := fourteenThirteenAccepted[ng_old_inverse]
    (q 0) 0 0 14 (carry q 1) (carry q (L-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  have head : q 0=7 := by
    simpa only [Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd] using headRaw
  have low1 : carry q 1=0 := low1Raw
  have high1 : carry q (L-1)=0 := by
    simpa only [Nat.reduceSub,Nat.reduceMod] using high1Raw
  have cell1 := fourteenThirteenAccepted[ng_cell]
    q L 1 0 0 13 ad (by omega) zero low1 high1 em1
  obtain ⟨secondRaw,high2Raw,low2Raw⟩ := fourteenThirteenAccepted[ng_old_inverse]
    (q 1) 0 0 13 (carry q 2) (carry q (L-2)) cell1
    (by decide) (by decide) (by decide) (by decide)
  have second : q 1=6 := by
    simpa only [Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd] using secondRaw
  have low2 : carry q 2=0 := low2Raw
  have high2 : carry q (L-2)=1 := by
    simpa only [Nat.reduceSub,Nat.reduceMod] using high2Raw
  have cell2 := fourteenThirteenAccepted[ng_cell]
    q L 2 0 1 (9*z) ad (by omega) zero low2 high2 em2
  refine ⟨head,second,low1,low2,high1,high2,?_⟩
  by_cases z0 : z=0
  · have fixed : fourteenThirteenAccepted[NgCell] (q 2) 0 1 0
        (carry q 3) (carry q (L-3)) := by
      simpa only [z0,Nat.mul_zero] using cell2
    obtain ⟨third,low3,high3⟩ := fourteenThirteenAccepted[ng_zero_one_zero]
      (q 2) (carry q 3) (carry q (L-3)) fixed
    exact Or.inl ⟨z0,third,low3,high3⟩
  · have z1 : z=1 := by omega
    have fixed : fourteenThirteenAccepted[NgCell] (q 2) 0 1 9
        (carry q 3) (carry q (L-3)) := by
      simpa only [z1,Nat.mul_one] using cell2
    rcases fourteenThirteenAccepted[ng_0_1_9]
      (q 2) (carry q 3) (carry q (L-3)) fixed with
      ⟨third,low3,high3⟩ | ⟨third,low3,high3⟩
    · exact Or.inr (Or.inl ⟨z1,third,low3,high3⟩)
    · exact Or.inr (Or.inr ⟨z1,third,low3,high3⟩)

private theorem growing_seven_six_ports
    (q : Nat → Nat) (K v : Nat) (hK : 4≤K)
    (ad : Admissible K q) (one : carry q K=1)
    (head : q 0=16) (em1 : nextColumns q K 1=6)
    (em2 : nextColumns q K 2=v) :
    5≤K ∧ q 1=9 ∧ carry q 1=1 ∧ carry q 2=1 ∧
      carry q (K-1)=0 ∧ carry q (K-2)=0 ∧
      q 2≤9 ∧ q 2+carry q (K-3)<10 ∧
      v=(q 2+1)%10+9 := by
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head]
    decide
  have far1Bit : carry q (K-1)<2 := by
    have bound := carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le K 1)
    omega
  have reverse0 : SevenColumn.carry (7+9*1) (carry q (K-1))=1 := by
    have raw := (folded_carry_transition q K 0 (by omega) ad.2.2.2.1).2
    simpa only [Nat.sub_zero,head,one,SevenColumn.carry,
      Nat.reduceMul,Nat.reduceAdd] using raw.symm
  have emitted := fourteenThirteenAccepted[growing_emission]
    q K 1 ad (by decide) (by omega) one
  rw [em1,low1,head] at emitted
  change 7-1=SevenColumn.lowDigit (q 1) 1+
    SevenColumn.lowDigit (7+9*1) (carry q (K-1)) at emitted
  obtain ⟨_one,high1,second,nextLow⟩ := growing_minus_one_balance
    7 1 (q 1) (carry q (K-1))
    (by decide) (by decide) (by have h := ad.2.2.1 1 (by omega); omega)
    far1Bit reverse0 emitted
  have low2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [low1]
    exact nextLow
  have high2 : carry q (K-2)=0 := by
    have raw := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
    have idx : K-1-1=K-2 := by omega
    rw [idx] at raw
    have reverse : 0=(9+carry q (K-2))/10 := by
      simpa only [high1,second] using raw
    omega
  have sumSmall : q 2+carry q (K-3)<10 := by
    have raw := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
    have idx : K-1-2=K-3 := by omega
    rw [idx] at raw
    have reverse : 0=(q 2+carry q (K-3))/10 := by
      simpa only [high2] using raw
    omega
  have emitted2 : v=(q 2+1)%10+9 := by
    have raw := fourteenThirteenAccepted[growing_emission]
      q K 2 ad (by decide) (by omega) one
    simpa only [em2,low2,second,high2,Nat.reduceSub,Nat.add_zero,
      Nat.reduceMod] using raw
  have room5 : 5≤K := by
    apply Classical.byContradiction
    intro small
    have K4 : K=4 := by omega
    have reflected := ad.2.2.2.1 1 (by omega)
    have same : q 1=q 2 := by
      simpa only [K4,Nat.reduceSub] using reflected
    have third9 : q 2=9 := same.symm.trans second
    have lower : carry q 3=1 := by
      change (q 2+carry q 2)/10=1
      rw [third9,low2]
      decide
    have upper : carry q 3=0 := by
      simpa only [K4,Nat.reduceSub] using high1
    omega
  exact ⟨room5,second,low1,low2,high1,high2,by omega,sumSmall,emitted2⟩

private theorem correlated_third_cases
    (z v a b u c : Nat)
    (hcases :
      (z=0 ∧ v=10 ∧ a=1 ∧ b=0) ∨
      (z=1 ∧ v=9 ∧ a=0 ∧ b=1) ∨
      (z=1 ∧ v=14 ∧ a=1 ∧ b=1))
    (hu : u≤9) (hem : v=(u+1)%10+9) (hc : c=(u+1)/10) :
    (z=0 ∧ v=10 ∧ a=1 ∧ b=0 ∧ u=0 ∧ c=0) ∨
    (z=1 ∧ v=9 ∧ a=0 ∧ b=1 ∧ u=9 ∧ c=1) ∨
    (z=1 ∧ v=14 ∧ a=1 ∧ b=1 ∧ u=4 ∧ c=0) := by
  rcases hcases with ⟨z0,v10,a1,b0⟩ | ⟨z1,v9,a0,b1⟩ | ⟨z1,v14,a1,b1⟩
  · have u0 : u=0 := by omega
    have c0 : c=0 := by omega
    exact Or.inl ⟨z0,v10,a1,b0,u0,c0⟩
  · have u9 : u=9 := by omega
    have c1 : c=1 := by omega
    exact Or.inr (Or.inl ⟨z1,v9,a0,b1,u9,c1⟩)
  · have u4 : u=4 := by omega
    have c0 : c=0 := by omega
    exact Or.inr (Or.inr ⟨z1,v14,a1,b1,u4,c0⟩)

private theorem equal_third_ports_select
    (z v a b u c : Nat) (same : a=b)
    (choices :
      (z=0 ∧ v=10 ∧ a=1 ∧ b=0 ∧ u=0 ∧ c=0) ∨
      (z=1 ∧ v=9 ∧ a=0 ∧ b=1 ∧ u=9 ∧ c=1) ∨
      (z=1 ∧ v=14 ∧ a=1 ∧ b=1 ∧ u=4 ∧ c=0)) :
    z=1 ∧ v=14 ∧ a=1 ∧ b=1 ∧ u=4 ∧ c=0 := by
  rcases choices with h | h | h
  · rcases h with ⟨_z,_v,a1,b0,_u,_c⟩
    omega
  · rcases h with ⟨_z,_v,a0,b1,_u,_c⟩
    omega
  · exact h

theorem actual196_fourteen_thirteen_zero_nine_incoming_history
    (k W z : Nat) (d : Nat → Nat) (hz : z<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[14,13,9*z]) :
    5≤k ∧ 6≤W ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      L=W ∧ nextWidth (columnSum p L) L=W ∧
      (∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i) ∧
      carry (columnSum p L) L=0 ∧
      SevenColumn.NoOverflow [14,13,9*z,columnSum d W 3]
        (wordPrefix (columnSum p L) 4) 0 0 ∧
      ∃ (v a b f : Nat), a≤1 ∧ b≤1 ∧ f≤1 ∧
        wordPrefix (columnSum p L) 3=[7,6,v] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3]=[0,0,0,a] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)]=[0,0,1,b] ∧
        actualState L (columnSum p L) 1=⟨0,0,0,-1,true⟩ ∧
        actualState L (columnSum p L) 2=⟨0,0,1,-1,true⟩ ∧
        actualState L (columnSum p L) 3=⟨0,a,b,-1,true⟩ ∧
        f=carry (columnSum p L) (L-4) ∧
        carry (columnSum p L) 4=(columnSum p L 3+a)/10 ∧
        b=(columnSum p L 3+f)/10 ∧
        columnSum d W 3+10*(carry (columnSum p L) 4+b)=
          2*columnSum p L 3+a+f ∧
        ∃ (e : Nat → Nat) (K : Nat),
          Canonical (orbit 196 ((k-1)-1)) e K ∧ Admissible K (columnSum e K) ∧
          K+1=L ∧ 5≤K ∧ nextWidth (columnSum e K) K=L ∧
          (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum p L i) ∧
          carry (columnSum e K) K=1 ∧
          SevenColumn.OverflowTail [6,v,columnSum p L 3]
            (segment (columnSum e K) 1 3) 16 1 1 ∧
          ∃ (u c n g : Nat), c≤1 ∧ n≤1 ∧ g≤1 ∧ u≤9 ∧ u+n<10 ∧
            wordPrefix (columnSum e K) 3=[16,9,u] ∧
            [carry (columnSum e K) 0,carry (columnSum e K) 1,
             carry (columnSum e K) 2,carry (columnSum e K) 3]=[0,1,1,c] ∧
            [carry (columnSum e K) K,carry (columnSum e K) (K-1),
             carry (columnSum e K) (K-2),carry (columnSum e K) (K-3)]=[1,0,0,n] ∧
            actualState K (columnSum e K) 1=⟨1,1,0,6,true⟩ ∧
            actualState K (columnSum e K) 2=⟨1,1,0,9,true⟩ ∧
            actualState K (columnSum e K) 3=⟨1,c,n,Int.ofNat (u+n),true⟩ ∧
            c=(u+1)/10 ∧ g=carry (columnSum e K) (K-4) ∧
            carry (columnSum e K) 4=(columnSum e K 3+c)/10 ∧
            n=(columnSum e K 3+g)/10 ∧
            columnSum p L 3=(columnSum e K 3+c)%10+(u+n)%10 ∧
            ((z=0 ∧ v=10 ∧ a=1 ∧ b=0 ∧ u=0 ∧ c=0) ∨
             (z=1 ∧ v=9 ∧ a=0 ∧ b=1 ∧ u=9 ∧ c=1) ∨
             (z=1 ∧ v=14 ∧ a=1 ∧ b=1 ∧ u=4 ∧ c=0)) ∧
            (W=6 → z=1 ∧ v=14 ∧ a=1 ∧ b=1 ∧ u=4 ∧ c=0) := by
  have room : 5≤W := fourteenThirteenAccepted[actual_room_five_of_three]
    k W 14 13 (9*z) d hcanon hprefix (by omega) (by omega)
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change columnSum d W 0=14 at h0
  change columnSum d W 1=13 at h1
  change columnSum d W 2=9*z at h2
  have word4 : wordPrefix (columnSum d W) 4=
      [14,13,9*z,columnSum d W 3] := by
    rw [prefix_four,h0,h1,h2]
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[14,13,9*z,columnSum d W 3] →
      carry q K=0 := by
    intro q K ad _room image
    have head := congrArg (fun s : List Nat => s.getD 0 0) image
    change nextColumns q K 0=14 at head
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨p,L,canP,LW,nextP,joinP,zero,rawNG⟩ :=
    actual_nongrowing_four_relation k W 14 13 (9*z)
      (columnSum d W 3) d room hcanon word4 mode
  have adP : Admissible L (columnSum p L) := canonical_admissible _ _ _ canP
  have roomP : 5≤L := by omega
  obtain ⟨first,second,low1,low2,high1,high2,ngCasesRaw⟩ :=
    nongrowing_fourteen_thirteen_ports (columnSum p L) L z roomP hz adP zero
      ((joinP 0 (by omega)).trans h0)
      ((joinP 1 (by omega)).trans h1)
      ((joinP 2 (by omega)).trans h2)
  obtain ⟨v,hv⟩ : ∃ v : Nat, columnSum p L 2=v := ⟨_,rfl⟩
  obtain ⟨a,ha⟩ : ∃ a : Nat, carry (columnSum p L) 3=a := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b : Nat, carry (columnSum p L) (L-3)=b := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f : Nat, carry (columnSum p L) (L-4)=f := ⟨_,rfl⟩
  have aBit : a≤1 := by
    have bound := carry_bounded (columnSum p L) L adP.2.2.1 3 (by omega)
    simpa only [ha] using bound
  have bBit : b≤1 := by
    have bound := carry_bounded (columnSum p L) L adP.2.2.1 (L-3) (Nat.sub_le L 3)
    simpa only [hb] using bound
  have ngCases :
      (z=0 ∧ v=10 ∧ a=1 ∧ b=0) ∨
      (z=1 ∧ v=9 ∧ a=0 ∧ b=1) ∨
      (z=1 ∧ v=14 ∧ a=1 ∧ b=1) := by
    simpa only [hv,ha,hb] using ngCasesRaw
  have ngWord3 : wordPrefix (columnSum p L) 3=[7,6,v] := by
    rw [prefix_three,first,second,hv]
  have ngWord4 : wordPrefix (columnSum p L) 4=[7,6,v,columnSum p L 3] := by
    rw [prefix_four,first,second,hv]
  have cell3 := fourteenThirteenAccepted[ng_cell]
    (columnSum p L) L 3 a b (columnSum d W 3) adP (by omega)
    zero ha hb (joinP 3 (by omega))
  obtain ⟨_fourthBound,_low4Bit,fBitRaw,low4Raw,high4Raw,balance4Raw⟩ := cell3
  have fBit : f≤1 := by
    simpa only [Nat.reduceAdd,hf] using fBitRaw
  have low4 : carry (columnSum p L) 4=(columnSum p L 3+a)/10 := by
    simpa only [Nat.reduceAdd] using low4Raw
  have high4 : b=(columnSum p L 3+f)/10 := by
    simpa only [Nat.reduceAdd,hf] using high4Raw
  have balance4 : columnSum d W 3+10*(carry (columnSum p L) 4+b)=
      2*columnSum p L 3+a+f := by
    simpa only [Nat.reduceAdd,hf] using balance4Raw
  obtain ⟨e,K,canE,nextE,joinE,one,KL,headE,rawG⟩ :=
    actual_seven_six_growing_predecessor (k-1) L v
      (columnSum p L 3) p roomP canP ngWord4
  have adE : Admissible K (columnSum e K) := canonical_admissible _ _ _ canE
  have roomE4 : 4≤K := by omega
  obtain ⟨roomE5,secondE,lowE1,lowE2,highE1,highE2,thirdBound,thirdSum,emittedThird⟩ :=
    growing_seven_six_ports (columnSum e K) K v roomE4 adE one headE
      ((joinE 1 (by omega)).trans second)
      ((joinE 2 (by omega)).trans hv)
  obtain ⟨u,hu⟩ : ∃ u : Nat, columnSum e K 2=u := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c : Nat, carry (columnSum e K) 3=c := ⟨_,rfl⟩
  obtain ⟨n,hn⟩ : ∃ n : Nat, carry (columnSum e K) (K-3)=n := ⟨_,rfl⟩
  obtain ⟨g,hg⟩ : ∃ g : Nat, carry (columnSum e K) (K-4)=g := ⟨_,rfl⟩
  have cBit : c≤1 := by
    have bound := carry_bounded (columnSum e K) K adE.2.2.1 3 (by omega)
    simpa only [hc] using bound
  have nBit : n≤1 := by
    have bound := carry_bounded (columnSum e K) K adE.2.2.1 (K-3) (Nat.sub_le K 3)
    simpa only [hn] using bound
  have gBit : g≤1 := by
    have bound := carry_bounded (columnSum e K) K adE.2.2.1 (K-4) (Nat.sub_le K 4)
    simpa only [hg] using bound
  have uBound : u≤9 := by simpa only [hu] using thirdBound
  have sumSmall : u+n<10 := by simpa only [hu,hn] using thirdSum
  have emitted : v=(u+1)%10+9 := by simpa only [hu] using emittedThird
  have cFormula : c=(u+1)/10 := by
    have step : carry (columnSum e K) 3=
        (columnSum e K 2+carry (columnSum e K) 2)/10 := rfl
    simpa only [hc,hu,lowE2] using step
  have choices := correlated_third_cases z v a b u c ngCases uBound emitted cFormula
  have gWord3 : wordPrefix (columnSum e K) 3=[16,9,u] := by
    rw [prefix_three,headE,secondE,hu]
  have gLow4 : carry (columnSum e K) 4=(columnSum e K 3+c)/10 := by
    have step : carry (columnSum e K) 4=
        (columnSum e K 3+carry (columnSum e K) 3)/10 := rfl
    simpa only [hc] using step
  have gHigh4 : n=(columnSum e K 3+g)/10 := by
    have raw := (folded_carry_transition (columnSum e K) K 3
      (by omega) adE.2.2.2.1).2
    have idx : K-1-3=K-4 := by omega
    simpa only [idx,hn,hg] using raw
  have gEmission4 : columnSum p L 3=
      (columnSum e K 3+c)%10+(u+n)%10 := by
    have raw := fourteenThirteenAccepted[growing_emission]
      (columnSum e K) K 3 adE (by decide) (by omega) one
    simpa only [joinE 3 (by omega),hc,hu,hn,Nat.reduceSub] using raw
  have ngLow :
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3]=[0,0,0,a] := by
    change [0,carry (columnSum p L) 1,carry (columnSum p L) 2,
      carry (columnSum p L) 3]=[0,0,0,a]
    rw [low1,low2,ha]
  have ngHigh :
      [carry (columnSum p L) L,carry (columnSum p L) (L-1),
       carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)]=[0,0,1,b] := by
    rw [zero,high1,high2,hb]
  have ngState1 : actualState L (columnSum p L) 1=⟨0,0,0,-1,true⟩ :=
    fourteenThirteenAccepted[nongrowing_next_cut]
      (columnSum p L) L 0 0 0 zero low1 high1
  have ngState2 : actualState L (columnSum p L) 2=⟨0,0,1,-1,true⟩ :=
    fourteenThirteenAccepted[nongrowing_next_cut]
      (columnSum p L) L 1 0 1 zero low2 high2
  have ngState3 : actualState L (columnSum p L) 3=⟨0,a,b,-1,true⟩ :=
    fourteenThirteenAccepted[nongrowing_next_cut]
      (columnSum p L) L 2 a b zero ha hb
  have gLow :
      [carry (columnSum e K) 0,carry (columnSum e K) 1,
       carry (columnSum e K) 2,carry (columnSum e K) 3]=[0,1,1,c] := by
    change [0,carry (columnSum e K) 1,carry (columnSum e K) 2,
      carry (columnSum e K) 3]=[0,1,1,c]
    rw [lowE1,lowE2,hc]
  have gHigh :
      [carry (columnSum e K) K,carry (columnSum e K) (K-1),
       carry (columnSum e K) (K-2),carry (columnSum e K) (K-3)]=[1,0,0,n] := by
    rw [one,highE1,highE2,hn]
  have gState1 : actualState K (columnSum e K) 1=⟨1,1,0,6,true⟩ :=
    fourteenThirteenAccepted[growing_next_cut]
      (columnSum e K) K 0 1 0 6 adE (by omega) one lowE1 highE1
      (by simp only [headE,Nat.add_zero,Nat.reduceMod])
  have gState2 : actualState K (columnSum e K) 2=⟨1,1,0,9,true⟩ :=
    fourteenThirteenAccepted[growing_next_cut]
      (columnSum e K) K 1 1 0 9 adE (by omega) one lowE2 highE2
      (by simp only [secondE,Nat.add_zero,Nat.reduceMod])
  have gState3 : actualState K (columnSum e K) 3=⟨1,c,n,Int.ofNat (u+n),true⟩ :=
    fourteenThirteenAccepted[growing_next_cut]
      (columnSum e K) K 2 c n (u+n) adE (by omega) one hc hn
      (by rw [hu]; exact Nat.mod_eq_of_lt sumSmall)
  have corner : W=6 → z=1 ∧ v=14 ∧ a=1 ∧ b=1 ∧ u=4 ∧ c=0 := by
    intro W6
    have L6 : L=6 := LW.trans W6
    have same : a=b := by
      have high3 : carry (columnSum p L) 3=b := by
        simpa only [L6,Nat.reduceSub] using hb
      exact ha.symm.trans high3
    exact equal_third_ports_select z v a b u c same choices
  have clock := actual_width_five_three ((k-1)-1) K e roomE5 canE
  exact ⟨by omega,by omega,p,L,canP,adP,LW,nextP,joinP,zero,rawNG,
    v,a,b,f,aBit,bBit,fBit,ngWord3,ngLow,ngHigh,ngState1,ngState2,ngState3,
    hf.symm,low4,high4,balance4,
    e,K,canE,adE,KL,roomE5,nextE,joinE,one,rawG,
    u,c,n,g,cBit,nBit,gBit,uBound,sumSmall,gWord3,gLow,gHigh,
    gState1,gState2,gState3,cFormula,hg.symm,gLow4,gHigh4,gEmission4,
    choices,corner⟩

#print axioms P196.Actual196NongrowthAdjacency.FourteenThirteenZeroNineIncoming.actual196_fourteen_thirteen_zero_nine_incoming_history
end P196.Actual196NongrowthAdjacency.FourteenThirteenZeroNineIncoming
