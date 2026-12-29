import P196.Direct196Nongrowth.Earlier000SevenElevenNineGrowing
import P196.Actual196FourteenSourceEighteenOneGrowing

namespace P196.Direct196Nongrowth.Earlier000SevenElevenNineDeltaOneGrowing
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open Actual196FourteenSourceEighteenOneGrowing
open P196.Direct196Nongrowth.Earlier000SevenElevenNineGrowing
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn (SixteenThirteenEarlierAt)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def TenEightGrowingPorts (q : Nat → Nat) (L : Nat) : Prop :=
  SevenElevenNineGrowingPorts q L ∧
  q 3 = 5+9*carry q (L-3) ∧ q 4 = 3+9*carry q (L-4) ∧
  carry q 4 = carry q (L-3) ∧ carry q 5 = carry q (L-4)

def FourteenEighteenGrowingPorts (q : Nat → Nat) (L : Nat) : Prop :=
  SevenElevenNineGrowingPorts q L ∧
  ((carry q (L-2) = 0 ∧ q 3 = 9 ∧ q 4 = 9 ∧
    carry q (L-3) = 0 ∧ carry q 4 = 0 ∧
    carry q (L-4) = 0 ∧ carry q 5 = 0 ∧ carry q (L-5) = 0) ∨
   (q 3 = 18 ∧ q 4 = 18 ∧ carry q (L-3) = 1 ∧ carry q 4 = 1 ∧
    carry q (L-4) = 1 ∧ carry q 5 = 1))

private theorem prefix_three_of_five
    (f : Nat → Nat) (x y : Nat)
    (h : wordPrefix f 5 = [7,11,9,x,y]) :
    wordPrefix f 3 = [7,11,9] := by
  have hs := congrArg (fun xs : List Nat => xs.take 3) h
  change wordPrefix f 3 = [7,11,9] at hs
  exact hs

theorem growing_seven_eleven_nine_ten_eight_ports
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 5 ≤ L)
    (ho : carry q L = 1)
    (hpref : wordPrefix (nextColumns q L) 5 = [7,11,9,10,8]) :
    TenEightGrowingPorts q L := by
  have hBase := growing_seven_eleven_nine_ports q L ha (by omega) ho
    (prefix_three_of_five (nextColumns q L) 10 8 hpref)
  have hKeep := hBase
  rcases hBase with ⟨hP3,_hl1,_hb1,hb2,_hl2,hl3⟩
  have hq2 := congrArg (fun xs : List Nat => xs.getD 2 0) hP3
  change q 2 = 5+9*carry q (L-2) at hq2
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hpref
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hpref
  change nextColumns q L 3 = 10 at h3
  change nextColumns q L 4 = 8 at h4
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hu3 : carry q (L-3+1) = carry q (L-2) := by
    rw [show L-3+1 = L-2 by omega]
  have hu4 : carry q (L-4+1) = carry q (L-3) := by
    rw [show L-4+1 = L-3 by omega]
  have hFourth := growing_actual_interior_balance q L 3 5 5
    (carry q (L-2)) ha (by decide) (by omega) ho
    (by decide) (by decide) (by omega) hq2 hl3 hu3 h3
  have hFifth := growing_actual_interior_balance q L 4 5 3
    (carry q (L-3)) ha (by decide) (by omega) ho
    (by decide) (by decide) (by omega) hFourth.1 hFourth.2 hu4 h4
  exact ⟨hKeep,hFourth.1,hFifth.1,hFourth.2,hFifth.2⟩

private theorem fourteen_eighteen_corner
    (b A B c d x y n : Nat)
    (hb : b ≤ 1) (hA : A ≤ 18) (hB : B ≤ 18)
    (hc : c ≤ 1) (hd : d ≤ 1) (hn : n ≤ 1)
    (h3 : 14 = (A+b)%10 + (5+9*b+c)%10)
    (hx : x = (A+b)/10) (hr3 : (A+d)/10 = c)
    (h4 : 18 = (B+x)%10 + (A+d)%10)
    (hy : y = (B+x)/10) (hr4 : (B+n)/10 = d) :
    ((b = 0 ∧ A = 9 ∧ B = 9 ∧ c = 0 ∧ x = 0 ∧
        d = 0 ∧ y = 0 ∧ n = 0) ∨
     (A = 18 ∧ B = 18 ∧ c = 1 ∧ x = 1 ∧ d = 1 ∧ y = 1)) := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv] at * <;> omega


#print axioms growing_seven_eleven_nine_ten_eight_ports
end P196.Direct196Nongrowth.Earlier000SevenElevenNineDeltaOneGrowing
