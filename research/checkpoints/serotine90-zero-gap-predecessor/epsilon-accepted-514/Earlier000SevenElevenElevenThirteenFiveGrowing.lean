import P196.Actual196FourteenSourceEighteenOneGrowing
import P196.Actual196FourteenSourceNineReturnSlice05

/-! SOURCE_ONLY_UNCOMPILED.
Exact actual growing parent of H[7,11,11,13,5]. All source bits are the
original reflected carries, rather than independent existential choices. -/
namespace P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open Actual196FourteenSourceNineReturnSlice
open Actual196FourteenSourceEighteenOneGrowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def SevenElevenElevenThirteenFiveGrowingPorts (q : Nat → Nat) (L : Nat) : Prop :=
  wordPrefix q 5 = [16,4+9*carry q (L-1),7+9*carry q (L-2),15,9] ∧
  carry q 1 = 1 ∧ carry q (L-1) ≤ 1 ∧ carry q (L-2) ≤ 1 ∧
  carry q 2 = carry q (L-1) ∧ carry q 3 = carry q (L-2) ∧
  carry q (L-3) = 1 ∧ carry q 4 = 1 ∧
  carry q (L-4) = 0 ∧ carry q 5 = 1 ∧ carry q (L-5) = 0

private theorem active_five (L i : Nat) (hL : 5 ≤ L) (hi : i ≤ 4) :
    i < L := by omega

private theorem five_after_six_corner (p a z : Nat)
    (hp : p ≤ 1) (ha : a ≤ 18) (hz : z ≤ 1)
    (he : 5 = (a+p)%10 + (6+9*p+z)%10) :
    p = 1 ∧ z = 0 ∧ a = 9 := by
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he <;>
    omega

/-- Physical prefix and exact original ports; only the final equality corner is new. -/
theorem growing_seven_eleven_eleven_thirteen_five_ports
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 5 ≤ L)
    (ho : carry q L = 1)
    (hpref : wordPrefix (nextColumns q L) 5 = [7,11,11,13,5]) :
    SevenElevenElevenThirteenFiveGrowingPorts q L := by
  obtain ⟨hFirst,_hTail⟩ := growing_prefix_frame 7 [11,11,13,5] q L ha
    (by change 5 ≤ L; exact hL) ho hpref
  have hhead : q 0 = 16 := by simpa [SevenColumn.overflowFirst] using hFirst
  have hl1 : carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [hhead]
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hpref
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hpref
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hpref
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hpref
  change nextColumns q L 1 = 11 at h1
  change nextColumns q L 2 = 11 at h2
  change nextColumns q L 3 = 13 at h3
  change nextColumns q L 4 = 5 at h4
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hb4 := carry_bounded q L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have hb5 := carry_bounded q L ha.2.2.1 (L-5) (Nat.sub_le L 5)
  have hidx1 : L-1+1 = L := by omega
  have hidx2 : L-2+1 = L-1 := by omega
  have hidx3 : L-3+1 = L-2 := by omega
  have hu1 : carry q (L-1+1) = 1 := by simpa only [hidx1] using ho
  have hu2 : carry q (L-2+1) = carry q (L-1) := by rw [hidx2]
  have hu3 : carry q (L-3+1) = carry q (L-2) := by rw [hidx3]
  have hsecond := growing_actual_interior_balance q L 1 7 4 1 ha
    (by decide) (active_five L 1 hL (by decide)) ho
    (by decide) (by decide) (by decide)
    (by simpa only [Nat.reduceSub,Nat.mul_one,Nat.reduceAdd] using hhead)
    hl1 hu1 h1
  have hthird := growing_actual_interior_balance q L 2 4 7 (carry q (L-1)) ha
    (by decide) (active_five L 2 hL (by decide)) ho
    (by decide) (by decide) (Nat.lt_succ_of_le hb1)
    hsecond.1 hsecond.2 hu2 h2
  have hfourth := growing_actual_interior_balance q L 3 7 6 (carry q (L-2)) ha
    (by decide) (active_five L 3 hL (by decide)) ho
    (by decide) (by decide) (Nat.lt_succ_of_le hb2)
    hthird.1 hthird.2 hu3 h3
  have hDelay : extended q L (L-4) =
      (6+9*carry q (L-3)+carry q (L-4))%10 := by
    simpa only [Nat.reduceAdd,Nat.sub_sub,hfourth.1] using
      folded_delay_update q L 3 (active_five L 3 hL (by decide)) ha.2.2.2.1
  have hEmit := folded_emission_overflow q L 4
    (active_five L 4 hL (by decide)) ho
  rw [h4,hfourth.2,hDelay] at hEmit
  have hq4Bound := ha.2.2.1 4 (active_five L 4 hL (by decide))
  obtain ⟨hBack3,hBack4,hq4⟩ := five_after_six_corner
    (carry q (L-3)) (q 4) (carry q (L-4)) hb3 hq4Bound hb4 hEmit
  have hq3 : q 3 = 15 := by
    simpa only [hBack3,Nat.mul_one] using hfourth.1
  have hLow4 : carry q 4 = 1 := hfourth.2.trans hBack3
  have hLow5 : carry q 5 = 1 := by
    change (q 4+carry q 4)/10 = 1
    rw [hq4,hLow4]
  have hReverse : (q 4+carry q (L-5))/10 = carry q (L-4) := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using
      (folded_carry_transition q L 4
        (active_five L 4 hL (by decide)) ha.2.2.2.1).2.symm
  have hBack5 : carry q (L-5) = 0 := by
    rw [hq4,hBack4] at hReverse
    omega
  have hPrefix : wordPrefix q 5 =
      [16,4+9*carry q (L-1),7+9*carry q (L-2),15,9] := by
    change [q 0,q 1,q 2,q 3,q 4] = _
    rw [hhead,hsecond.1,hthird.1,hq3,hq4]
  exact ⟨hPrefix,hl1,hb1,hb2,hsecond.2,hthird.2,hBack3,hLow4,hBack4,hLow5,hBack5⟩

/-- The SAME growing predecessor retains canonicality, widths, maps, and ports. -/
theorem actual_seven_eleven_eleven_thirteen_five_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hpref : wordPrefix (columnSum d L) 5 = [7,11,11,13,5]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      Admissible K (columnSum e K) ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      carry (columnSum e K) K = 1 ∧
      SevenElevenElevenThirteenFiveGrowingPorts (columnSum e K) K := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hpref
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hpref
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 11 at h1
  obtain ⟨e,K,he,hwidth,hcols,ho,hKL⟩ :=
    actual_seven_high_growing_predecessor t L 11 d (by omega) hd h0 h1 (Or.inl rfl)
  have ha : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have himage : wordPrefix (nextColumns (columnSum e K) K) 5 =
      wordPrefix (columnSum d L) 5 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  have hPorts := growing_seven_eleven_eleven_thirteen_five_ports
    (columnSum e K) K ha (by omega) ho (himage.trans hpref)
  exact ⟨e,K,he,ha,hKL,by omega,hwidth,hcols,ho,hPorts⟩

#print axioms growing_seven_eleven_eleven_thirteen_five_ports
#print axioms actual_seven_eleven_eleven_thirteen_five_growing_predecessor
end P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing
