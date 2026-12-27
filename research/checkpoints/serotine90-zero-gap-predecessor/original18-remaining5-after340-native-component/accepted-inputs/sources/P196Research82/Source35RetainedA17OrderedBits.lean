import P196Research82.Source35OriginalRowIdentification

/-!
SOURCE_ONLY_UNCOMPILED.
Exclude only the exact incoming prefix [10,13,6,0] and append u<=v
to the SAME retained Source35 donor. All thirty-eight old fields remain.
Thirteen private declarations are copied literally from ReturnedFourth
source c5f18d5d4642cebf22f7f141820db22627b51027. Its public fourth3/12
theorems are not used for fourth0. No scalar search or old-history producer
is invoked. The actual cut chooses one genuine predecessor of the supplied row.
No u=0 selection, Source35 occurrence, or whole-original196 claim is made.
-/
namespace P196Research82.Source35RetainedA17OrderedBits

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open DecimalWidthGrowth NormalizationBridge
open P196Research82.Source35OriginalRowIdentification

set_option autoImplicit false
set_option Elab.async false

private def NgCell (x lo hi y a b : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b

private theorem ng_cell
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  have hind : L-1-i = L-(i+1) := by omega
  have ht := folded_carry_transition p L i hfit ha.2.2.2.1
  have he := next_column_no_overflow p L i hfit ha.2.2.2.1 hng
  refine ⟨ha.2.2.1 i hfit,
    carry_bounded p L ha.2.2.1 (i+1) (by omega),
    carry_bounded p L ha.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1)), ?_, ?_, ?_⟩
  · simpa only [hl] using ht.1
  · simpa only [hind, hh] using ht.2
  · simpa only [hind, hl, hh, hy] using he

private theorem ng_0_0_10
    (x a b : Nat) (h : NgCell x 0 0 10 a b) :
    x = 5 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_13
    (x a b : Nat) (h : NgCell x 0 0 13 a b) :
    x = 6 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_6
    (x a b : Nat) (h : NgCell x 0 1 6 a b) :
    x = 13 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private def GrowingHead (x a b y : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  y + 10*a = x+1 ∧ 1 = (x+b)/10

private theorem growing_head
    (p : Nat → Nat) (L y : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) (hy : nextColumns p L 0 = y) :
    GrowingHead (p 0) (carry p 1) (carry p (L-1)) y := by
  have ht := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  have he := next_column_overflow_outer p L ha.1 hg
  refine ⟨ha.2.2.1 0 ha.1,
    carry_bounded p L ha.2.2.1 1 ha.1,
    carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1), ?_, ?_⟩
  · simpa only [hy] using he
  · simpa only [Nat.sub_zero, hg] using ht

private theorem growing_head_ten (x a b : Nat) (h : GrowingHead x a b 10) :
    x = 9 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_emission
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p)
    (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) :
    nextColumns p L i =
      (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10 := by
  have hprev : i-1 < L := by omega
  have hdelay := folded_delay_update p L (i-1) hprev ha.2.2.2.1
  have hi1 : i-1+1 = i := by omega
  have hi2 : L-1-(i-1) = L-i := by omega
  rw [hi1, hi2] at hdelay
  have he := folded_emission_overflow p L i hfit hg
  rw [hdelay] at he
  exact he

private theorem growing_ten_thirteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13) : False := by
  obtain ⟨hp0, hc1, hh1⟩ := growing_head_ten
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 10 ha hg h0)
  have he := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he
  rw [h1, hp0, hc1, hh1] at he
  have hm := Nat.mod_lt (p 1 + 0) (by decide : 0 < 10)
  omega

private theorem nongrowing_zero_fourth_cuts_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hng : carry p L = 0) (hl3 : carry p 3 = 1)
    (hh3 : carry p (L-3) = 0)
    (h3 : nextColumns p L 3 = 0) : False := by
  obtain ⟨hzlow, hzback⟩ :=
    DecimalZeroGap.next_zero_no_overflow p L 3 hng h3
  have hswap := DecimalZeroGap.simultaneous_zero_carries
    p L 3 ha (by omega) hzlow hzback
  have hlow4 : carry p 4 = 0 := by
    simpa only [DecimalZeroGap.backCarry, hh3] using hswap.1
  have hcolumn := column_equation p 3
  rw [hzlow, hlow4, hl3] at hcolumn
  omega

private theorem same_canonical_columns
    (n : Nat) (d e : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (he : Canonical n e L) :
    ∀ i : Nat, i < L → columnSum d L i = columnSum e L i := by
  have heq := value_injective d e L hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)
  intro i hi
  have hm : L - 1 - i < L := by omega
  simp only [columnSum, reflected, heq i hi, heq (L - 1 - i) hm]

private theorem actual_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      ∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨a, L, hprev⟩ := canonical_exists (orbit 196 k)
      (DecimalDigits.orbit_positive 196 (by decide) k)
    have ha : Admissible L (columnSum a L) :=
      NormalizationBridge.canonical_admissible (orbit 196 k) a L hprev
    obtain ⟨f, hf, hcols⟩ :=
      representation_next (orbit 196 k) a (columnSum a L) L hprev (fun _ _ => rfl)
    have hcur : Canonical (step (orbit 196 k)) d W := hc
    have hwidth : W = nextWidth (columnSum a L) L :=
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) d W hcur).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) f (nextWidth (columnSum a L) L) hf)
    have hmax : nextWidth (columnSum a L) L ≤ L+1 := by
      unfold nextWidth
      split <;> omega
    have hL : 4 ≤ L := by omega
    subst W
    refine ⟨a, L, hprev, ha, hL, rfl, ?_⟩
    intro i hi
    have heq := same_canonical_columns (step (orbit 196 k)) d f
      (nextWidth (columnSum a L) L) hcur hf i hi
    exact (hcols i hi).symm.trans heq.symm

theorem incoming_ten_thirteen_six_zero_false
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns a K) 4 = [10,13,6,0]) : False := by
  have hpList : [nextColumns a K 0,nextColumns a K 1,
      nextColumns a K 2,nextColumns a K 3] = [10,13,6,0] := hp
  have h0 := (List.cons.inj hpList).1
  have h1 := (List.cons.inj (List.cons.inj hpList).2).1
  have h2 := (List.cons.inj (List.cons.inj (List.cons.inj hpList).2).2).1
  have h3 := (List.cons.inj (List.cons.inj
    (List.cons.inj (List.cons.inj hpList).2).2).2).1
  have hcBound := carry_bounded a K ha.2.2.1 K (Nat.le_refl K)
  have hCases : carry a K=0 ∨ carry a K=1 := by omega
  rcases hCases with hc | hc
  · have hHigh0 : carry a (K-0)=0 := by
      simpa only [Nat.sub_zero] using hc
    obtain ⟨_ha0,hl1,hh1⟩ := ng_0_0_10
      (a 0) (carry a 1) (carry a (K-1))
      (ng_cell a K 0 0 0 10 ha (by omega) hc rfl hHigh0 h0)
    obtain ⟨_ha1,hl2,hh2⟩ := ng_0_0_13
      (a 1) (carry a 2) (carry a (K-2))
      (ng_cell a K 1 0 0 13 ha (by omega) hc hl1 hh1 h1)
    obtain ⟨_ha2,hl3,hh3⟩ := ng_0_1_6
      (a 2) (carry a 3) (carry a (K-3))
      (ng_cell a K 2 0 1 6 ha (by omega) hc hl2 hh2 h2)
    exact nongrowing_zero_fourth_cuts_impossible a K ha hK hc hl3 hh3 h3
  · exact growing_ten_thirteen_impossible a K ha hK hc h0 h1

theorem actual_ten_thirteen_six_zero_false
    (s W : Nat) (r : Nat → Nat) (hs : 0 < s) (hW : 5 ≤ W)
    (hr : Canonical (orbit 196 s) r W)
    (hp : wordPrefix (columnSum r W) 4 = [10,13,6,0]) : False := by
  obtain ⟨d,K,_hd,ha,hK,_hWidth,hColumns⟩ :=
    actual_predecessor s W r hs hr hW
  have hpNext : wordPrefix (nextColumns (columnSum d K) K) 4 =
      [10,13,6,0] := by
    have hEq : wordPrefix (nextColumns (columnSum d K) K) 4 =
        wordPrefix (columnSum r W) 4 := by
      change [nextColumns (columnSum d K) K 0,nextColumns (columnSum d K) K 1,
        nextColumns (columnSum d K) K 2,nextColumns (columnSum d K) K 3] =
        [columnSum r W 0,columnSum r W 1,columnSum r W 2,columnSum r W 3]
      rw [hColumns 0 (by omega),hColumns 1 (by omega),
        hColumns 2 (by omega),hColumns 3 (by omega)]
    exact hEq.trans hp
  exact incoming_ten_thirteen_six_zero_false (columnSum d K) K ha hK hpNext

theorem same_retained_source35_ordered_bits
    (t L : Nat) (q z dy dx r : Nat → Nat) (u v w H : Nat)
    (ht : 110 ≤ t)
    (hOld : DonorNongrowingRows t L q z dy dx r u v w H) :
    DonorNongrowingRows t L q z dy dx r u v w H ∧
      (u=1 → v=1) ∧ u ≤ v := by
  refine ⟨hOld,?_⟩
  have hCopy := hOld
  obtain ⟨_hz,_hzNG,_hzWidth,_hzHead,_hzLow,_hzHigh,_hzDigits,_hzColumns,
    _hdy,_hdyNG,_hdyWidth,_hdyHead,_hdyLow,_hdyHigh,_hdyDigits,_hdyColumns,
    _hdx,_hdxNG,_hdxWidth,_hdxHead,_hdxLow,_hdxHigh,_hdxDigits,_hdxColumns,
    hr,_hrG,_hrWidth,hrHead,_hrLow,_hrHigh,_hrDigits,_hrColumns,
    huBound,hvBound,_hwBound,_hHBound,hwv,_hwH⟩ := hCopy
  obtain ⟨e,Wbound,hBound,hLower,_hUpper⟩ := numeric196_width_bounds (t-17)
  have hWidth := (SevenColumnKernel.PalindromeBridge.canonical_unique hBound hr).1
  have hW : 26 ≤ L-1 := by omega
  have hImp : u=1 → v=1 := by
    intro hu
    have hVCases : v=0 ∨ v=1 := by omega
    rcases hVCases with hv | hv
    · exfalso
      have hw : w=0 := by omega
      have hp : wordPrefix (columnSum r (L-1)) 4 = [10,13,6,0] := by
        simpa only [hu,hv,hw,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hrHead
      exact actual_ten_thirteen_six_zero_false
        (t-17) (L-1) r (by omega) (by omega) hr hp
    · exact hv
  refine ⟨hImp,?_⟩
  have hUCases : u=0 ∨ u=1 := by omega
  rcases hUCases with hu | hu
  · omega
  · have hv := hImp hu
    omega

#print axioms incoming_ten_thirteen_six_zero_false
#print axioms actual_ten_thirteen_six_zero_false
#print axioms same_retained_source35_ordered_bits

end P196Research82.Source35RetainedA17OrderedBits
