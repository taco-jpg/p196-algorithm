import P196.Actual196FourteenSourceEighteenOneGrowing
import P196.Actual196FourteenSourceNineReturnSlice05
import P196.Direct196Overflow.BForbiddenEightTwoPair
import P196.Direct196Overflow.BSixteenThirteenTripleReturn

namespace P196.Direct196Nongrowth.Earlier000SevenElevenNineGrowing
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open Actual196FourteenSourceNineReturnSlice
open Actual196FourteenSourceEighteenOneGrowing
open _root_.Direct196Overflow.BForbiddenEightTwoPair (actual_sixteen_family_first_bit_one)
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn
  (SixteenThirteenEarlierAt previous_sixteen_thirteen_five_plus)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def SevenElevenNineGrowingPorts (q : Nat → Nat) (L : Nat) : Prop :=
  wordPrefix q 3 = [16,4+9*carry q (L-1),5+9*carry q (L-2)] ∧
  carry q 1 = 1 ∧ carry q (L-1) ≤ 1 ∧ carry q (L-2) ≤ 1 ∧
  carry q 2 = carry q (L-1) ∧ carry q 3 = carry q (L-2)

theorem growing_seven_eleven_nine_ports
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (ho : carry q L = 1)
    (hpref : wordPrefix (nextColumns q L) 3 = [7,11,9]) :
    SevenElevenNineGrowingPorts q L := by
  obtain ⟨hFirst,_hTail⟩ := growing_prefix_frame 7 [11,9] q L ha
    (by change 3 ≤ L; exact hL) ho hpref
  have hhead : q 0 = 16 := by simpa [SevenColumn.overflowFirst] using hFirst
  have hl1 : carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [hhead]
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hpref
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hpref
  change nextColumns q L 1 = 11 at h1
  change nextColumns q L 2 = 9 at h2
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hu1 : carry q (L-1+1) = 1 := by
    simpa only [show L-1+1=L by omega] using ho
  have hu2 : carry q (L-2+1) = carry q (L-1) := by
    rw [show L-2+1=L-1 by omega]
  have hsecond := growing_actual_interior_balance q L 1 7 4 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa only [Nat.reduceSub,Nat.mul_one,Nat.reduceAdd] using hhead)
    hl1 hu1 h1
  have hthird := growing_actual_interior_balance q L 2 4 5 (carry q (L-1)) ha
    (by decide) (by omega) ho (by decide) (by decide) (Nat.lt_succ_of_le hb1)
    hsecond.1 hsecond.2 hu2 h2
  have hPrefix : wordPrefix q 3 =
      [16,4+9*carry q (L-1),5+9*carry q (L-2)] := by
    change [q 0,q 1,q 2] = _
    rw [hhead,hsecond.1,hthird.1]
  exact ⟨hPrefix,hl1,hb1,hb2,hsecond.2,hthird.2⟩

theorem actual_seven_eleven_nine_growing_ancestry
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hpref : wordPrefix (columnSum d L) 3 = [7,11,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      Admissible K (columnSum e K) ∧ K+1 = L ∧
      6 ≤ K ∧ 7 ≤ L ∧ 8 ≤ t ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      carry (columnSum e K) K = 1 ∧
      SevenElevenNineGrowingPorts (columnSum e K) K ∧
      carry (columnSum e K) (K-1) = 1 ∧ carry (columnSum e K) 2 = 1 ∧
      wordPrefix (columnSum e K) 3 =
        [16,13,5+9*carry (columnSum e K) (K-2)] ∧
      SixteenThirteenEarlierAt (t-1) K (carry (columnSum e K) (K-2)) e := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hpref
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hpref
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 11 at h1
  obtain ⟨e,K,he,hwidth,hcols,ho,hKL⟩ :=
    actual_seven_high_growing_predecessor t L 11 d hL hd h0 h1 (Or.inl rfl)
  let p := columnSum e K
  have hp : Admissible K p := canonical_admissible _ _ _ he
  have himage : wordPrefix (nextColumns p K) 3 = [7,11,9] := by
    change [nextColumns p K 0,nextColumns p K 1,nextColumns p K 2] = _
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
    exact hpref
  have hPorts := growing_seven_eleven_nine_ports p K hp (by omega) ho himage
  have hKeep := hPorts
  obtain ⟨hP3,_hLow1,hb1,hb2,hLow2,_hLow3⟩ := hPorts
  have hK5 : 5 ≤ K := by
    by_cases hn : 5 ≤ K
    · exact hn
    · have hK4 : K = 4 := by omega
      have hP1 := congrArg (fun xs : List Nat => xs.getD 1 0) hP3
      have hP2 := congrArg (fun xs : List Nat => xs.getD 2 0) hP3
      change p 1 = 4+9*carry p (K-1) at hP1
      change p 2 = 5+9*carry p (K-2) at hP2
      have hs := hp.2.2.2.1 1 (by omega)
      rw [show K-1-1=2 by omega,hP1,hP2] at hs
      omega
  have hFirst : carry p (K-1) = 1 :=
    actual_sixteen_family_first_bit_one
      (t-1) K (carry p (K-1)) (5+9*carry p (K-2)) e
      (by omega) (by omega) he hP3
  have hSelected : wordPrefix p 3 = [16,13,5+9*carry p (K-2)] := by
    simpa only [hFirst,Nat.mul_one] using hP3
  have hOlder := previous_sixteen_thirteen_five_plus
    (t-1) K (carry p (K-2)) e (by omega) he hSelected
  have hK6 : 6 ≤ K := hOlder.2.2.2.1
  have hClock : 7 ≤ t-1 := hOlder.2.2.2.2.1
  exact ⟨e,K,he,hp,hKL,hK6,by omega,by omega,hwidth,hcols,ho,
    hKeep,hFirst,hLow2.trans hFirst,hSelected,hOlder⟩

#print axioms growing_seven_eleven_nine_ports
#print axioms actual_seven_eleven_nine_growing_ancestry
end P196.Direct196Nongrowth.Earlier000SevenElevenNineGrowing
