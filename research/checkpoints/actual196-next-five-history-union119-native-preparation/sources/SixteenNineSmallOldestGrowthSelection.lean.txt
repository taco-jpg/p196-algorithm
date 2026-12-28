import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile
import P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile
import P196.Direct196Nongrowth.FiveSmallIncoming
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Prefix10171.Branch1279.PhysicalTransport

/-!
SOURCE_ONLY_UNCOMPILED.

Preserve the complete clock-completed five-row history. Only under u = 2,
use its retained fourth-column carry correlations and the accepted
TenNineOne cover to select the SAME sixth growing predecessor.

The actual FiveFourTen fourth cap is a private composition of the accepted
FiveSmall cover, accepted numeric_after_two_no_prefix and physical APIs.
The two third-cell scalar declarations are literal c202 donor reuse;
that source's native status is not promoted here. No actual occurrence,
unconditional FiveFourTen obstruction or closed-cycle claim is made.
-/
namespace P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestGrowthSelection
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2

private theorem nongrowing_third_scalar
    (N C H : Nat) (hH : H ≤ 1)
    (low : C = (N + 1) / 10) (high : (N + H) / 10 = 0)
    (emitted : 10 + 10 * C = 2 * N + 1 + H) :
    N = 4 ∧ C = 0 ∧ H = 1 := by
  omega

private theorem growing_third_scalar
    (N C H : Nat) (high : (N + H) / 10 = 0)
    (emitted : 10 + 10 * C = N + 10) :
    N = 0 ∧ C = 0 := by
  omega

private theorem canonical_clock_width_upper
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) :
    2*W ≤ k+7 := by
  obtain ⟨e,L,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hwidth : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) e L he)
  omega

private theorem retained_last_fourth_lower
    (W : Nat) (t v z : Nat → Nat) (hW : 7 ≤ W)
    (ht : Admissible W t) (hv : Admissible W v)
    (hz : Admissible (W-1) z)
    (hngV : carry v W = 0) (hgZ : carry z (W-1) = 1)
    (hmapV : nextColumns v W 3 = t 3)
    (hmapZ : nextColumns z (W-1) 3 = v 3)
    (htH3 : carry t (W-3) = 1)
    (hvL3 : carry v 3 = 1) (hvH3 : carry v (W-3) = 0)
    (hz2 : z 2 = 1) (hzL3 : carry z 3 = 0)
    (hzH2 : carry z ((W-1)-2) = 0) : 3 ≤ z 3 := by
  apply Decidable.byContradiction
  intro hsmall
  have hzsmall : z 3 ≤ 2 := by omega
  have hzH4 := carry_bounded z (W-1) hz.2.2.1 ((W-1)-4)
    (Nat.sub_le (W-1) 4)
  have hzback := high_transition z (W-1) 3 hz (by omega)
  simp only [Nat.reduceAdd] at hzback
  have hzH3 : carry z ((W-1)-3) = 0 := by omega
  have hzlow := (folded_carry_transition z (W-1) 3
    (by omega) hz.2.2.2.1).1
  simp only [Nat.reduceAdd, hzL3, Nat.add_zero] at hzlow
  have hzL4 : carry z 4 = 0 := by omega
  have hzindex : (W-1)-3+1 = (W-1)-2 := by omega
  have heZ := next_column_overflow_interior z (W-1) 3
    (by omega) (by omega) hz.2.2.2.1 hgZ
  simp only [Nat.reduceAdd, Nat.reduceSub, hzindex, hmapZ,
    hzL4, hzH2, hz2, hzL3, hzH3,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero] at heZ
  have hvsmall : v 3 ≤ 3 := by omega
  have hvH4 := carry_bounded v W hv.2.2.1 (W-4) (Nat.sub_le W 4)
  have hvindex : W-1-3 = W-4 := by omega
  have heV := next_column_no_overflow v W 3
    (by omega) hv.2.2.2.1 hngV
  simp only [Nat.reduceAdd, hvindex, hmapV, hvL3, hvH3,
    Nat.add_zero] at heV
  have htH4 := carry_bounded t W ht.2.2.1 (W-4) (Nat.sub_le W 4)
  have htback := high_transition t W 3 ht (by omega)
  simp only [Nat.reduceAdd, htH3] at htback
  omega

private theorem actual_five_four_ten_fourth_upper
    (k W : Nat) (d : Nat → Nat) (hk : 3 ≤ k)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 10) : columnSum d W 3 ≤ 10 := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨p,L,hp⟩ := canonical_exists (orbit 196 k)
      (DecimalDigits.orbit_positive 196 (by decide) k)
    let q := columnSum p L
    have ha : Admissible L q :=
      NormalizationBridge.canonical_admissible (orbit 196 k) p L hp
    have hs : P196.Prefix10171.Branch1279Transport.PhysicalStep
        q (columnSum d W) L W :=
      P196.Prefix10171.Branch1279Transport.physical_step_of_orbit
        196 k p d L W hp hcanon
    have hmax : nextWidth q L ≤ L+1 := by
      unfold nextWidth
      split <;> omega
    have hwidth := hs.1
    have hL : 4 ≤ L := by omega
    have hmap : ∀ i : Nat, i < W →
        nextColumns q L i = columnSum d W i := by
      intro i hi
      exact (hs.2 i hi).symm
    have e0 : nextColumns q L 0 = 5 := (hmap 0 (by omega)).trans h0
    have e1 : nextColumns q L 1 = 4 := (hmap 1 (by omega)).trans h1
    have e2 : nextColumns q L 2 = 10 := (hmap 2 (by omega)).trans h2
    have hc := Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover
      q L ha (by omega) e0 (Or.inr (Or.inr (Or.inl e1)))
    rcases hc with ⟨_hzero,hh2Bound,_hout,hcases⟩
    rcases hcases with hng | hg
    · rcases hng with ⟨hng,_hwidth,q0,_hl1,_hh1,hl2,hsecond⟩
      have hpair : q 1 = 12 ∧ carry q (L-2) = 0 := by
        rcases hsecond with ⟨_hq1,he⟩ | ⟨hq1,he⟩
        · omega
        · exact ⟨hq1,by omega⟩
      rcases hpair with ⟨q1,hh2⟩
      have hH := carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le L 3)
      have low := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).1
      simp only [Nat.reduceAdd, hl2] at low
      have high := high_transition q L 2 ha (by omega)
      simp only [Nat.reduceAdd, hh2] at high
      have hind : L-1-2 = L-3 := by omega
      have emitted := next_column_no_overflow q L 2
        (by omega) ha.2.2.2.1 hng
      simp only [Nat.reduceAdd, hind, e2, hh2, hl2,
        Nat.add_zero] at emitted
      obtain ⟨q2,_hl3,_hh3⟩ := nongrowing_third_scalar
        (q 2) (carry q 3) (carry q (L-3)) hH low high.symm emitted
      have forbidden := DecimalPrefixObstruction.numeric_after_two_no_prefix
        196 k (by decide) (by omega) p L hp
      exact False.elim (forbidden ⟨by omega,q0,q1,q2⟩)
    · rcases hg with ⟨hg,_hwidth,_q0,_hl1,hsecond⟩
      have hpair : q 1 = 9 ∧ carry q 2 = 1 ∧
          carry q (L-1) = 0 ∧ carry q (L-2) = 0 := by
        rcases hsecond with ⟨_hq1,_hl2,_hh1,he⟩ | ⟨hq1,hl2,hcorr,he⟩
        · omega
        · exact ⟨hq1,hl2,by omega,by omega⟩
      rcases hpair with ⟨q1,hl2,hh1,hh2⟩
      have high := high_transition q L 2 ha (by omega)
      simp only [Nat.reduceAdd, hh2] at high
      have hind : L-2+1 = L-1 := by omega
      have emitted := next_column_overflow_interior q L 2
        (by omega) (by omega) ha.2.2.2.1 hg
      simp only [Nat.reduceAdd, Nat.reduceSub, hind, e2,
        q1, hl2, hh1, hh2, Nat.add_zero] at emitted
      have esum : 10 + 10 * carry q 3 = q 2 + 10 := by omega
      obtain ⟨q2,hl3⟩ := growing_third_scalar
        (q 2) (carry q 3) (carry q (L-3)) high.symm esum
      have hH := carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le L 3)
      have e3 := P196.Prefix10171.Branch1279Transport.physical_fourth_growth
        q (columnSum d W) L W hs ha hg (by omega)
      simp only [q2, hl3, Nat.add_zero, Nat.zero_add] at e3
      omega

theorem actual196_sixteen_nine_small_oldest_growth_selection
    (k W u : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hu : u ≤ 7) (h0 : columnSum d W 0 = 16)
    (h1 : columnSum d W 1 = 9) (h2 : columnSum d W 2 = u) :
    10 ≤ k ∧ 7 ≤ W ∧ ∃ r s t v z : Nat → Nat, ∃ h : Nat, h ≤ 1 ∧
        Canonical (orbit 196 (k-1)) r W ∧
        Admissible W (columnSum r W) ∧
        carry (columnSum r W) W = 0 ∧
        nextWidth (columnSum r W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum r W) W i = columnSum d W i) ∧
        [(columnSum r W) 0,(columnSum r W) 1,(columnSum r W) 2] = [8,4,10+u/2] ∧
        [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,0,1] ∧
        [carry (columnSum r W) W,carry (columnSum r W) (W-1),carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,0,1,u%2] ∧
        Canonical (orbit 196 (k-2)) s W ∧
        Admissible W (columnSum s W) ∧
        carry (columnSum s W) W = 0 ∧
        nextWidth (columnSum s W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum s W) W i = columnSum r W i) ∧
        [(columnSum s W) 0,(columnSum s W) 1,(columnSum s W) 2] = [4,2,5+u/4] ∧
        [carry (columnSum s W) 0,carry (columnSum s W) 1,carry (columnSum s W) 2,carry (columnSum s W) 3] = [0,0,0,0] ∧
        [carry (columnSum s W) W,carry (columnSum s W) (W-1),carry (columnSum s W) (W-2),carry (columnSum s W) (W-3)] = [0,0,0,(u/2)%2] ∧
        Canonical (orbit 196 (k-3)) t W ∧
        Admissible W (columnSum t W) ∧
        carry (columnSum t W) W = 0 ∧
        nextWidth (columnSum t W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum t W) W i = columnSum s W i) ∧
        [(columnSum t W) 0,(columnSum t W) 1,(columnSum t W) 2] = [2,1,2+u/4] ∧
        [carry (columnSum t W) 0,carry (columnSum t W) 1,carry (columnSum t W) 2,carry (columnSum t W) 3] = [0,0,0,0] ∧
        [carry (columnSum t W) W,carry (columnSum t W) (W-1),carry (columnSum t W) (W-2),carry (columnSum t W) (W-3)] = [0,0,0,1-u/4] ∧
        Canonical (orbit 196 (k-4)) v W ∧
        Admissible W (columnSum v W) ∧
        carry (columnSum v W) W = 0 ∧
        nextWidth (columnSum v W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum v W) W i = columnSum t W i) ∧
        [(columnSum v W) 0,(columnSum v W) 1,(columnSum v W) 2] = [1,0,11] ∧
        [carry (columnSum v W) 0,carry (columnSum v W) 1,carry (columnSum v W) 2,carry (columnSum v W) 3] = [0,0,0,1] ∧
        [carry (columnSum v W) W,carry (columnSum v W) (W-1),carry (columnSum v W) (W-2),carry (columnSum v W) (W-3)] = [0,0,1,u/4] ∧
        Canonical (orbit 196 (k-5)) z (W-1) ∧
        Admissible (W-1) (columnSum z (W-1)) ∧
        carry (columnSum z (W-1)) (W-1) = 1 ∧
        nextWidth (columnSum z (W-1)) (W-1) = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum z (W-1)) (W-1) i = columnSum v W i) ∧
        [(columnSum z (W-1)) 0,(columnSum z (W-1)) 1,(columnSum z (W-1)) 2] = [10,9,1] ∧
        [carry (columnSum z (W-1)) 0,carry (columnSum z (W-1)) 1,carry (columnSum z (W-1)) 2,carry (columnSum z (W-1)) 3] = [0,1,1,0] ∧
        [carry (columnSum z (W-1)) (W-1),carry (columnSum z (W-1)) ((W-1)-1),carry (columnSum z (W-1)) ((W-1)-2),carry (columnSum z (W-1)) ((W-1)-3)] = [1,0,0,h] ∧
        (u = 2 → 11 ≤ k ∧ 8 ≤ W ∧ 3 ≤ columnSum z (W-1) 3 ∧
          ∃ a : Nat → Nat, ∃ L : Nat,
            Canonical (orbit 196 (k-6)) a L ∧
            Admissible L (columnSum a L) ∧ 6 ≤ L ∧
            carry (columnSum a L) L = 1 ∧
            nextWidth (columnSum a L) L = W-1 ∧ L+1 = W-1 ∧
            (∀ i : Nat, i < W-1 →
              nextColumns (columnSum a L) L i = columnSum z (W-1) i) ∧
            ∃ b : Nat, b ≤ 1 ∧
              [columnSum a L 0,columnSum a L 1,columnSum a L 2] = [9,9,11] ∧
              [carry (columnSum a L) 0,carry (columnSum a L) 1,
               carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,0,0,1] ∧
              [carry (columnSum a L) L,carry (columnSum a L) (L-1),
               carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [1,1,1,b] ∧
              (L = 6 → b = 1)) := by
  obtain ⟨hk10,hW7,r,s,t,v,z,h,hh,
    hcanR,haR,hngR,hwidthR,hmapR,hprefixR,hlowR,hhighR,
    hcanS,haS,hngS,hwidthS,hmapS,hprefixS,hlowS,hhighS,
    hcanT,haT,hngT,hwidthT,hmapT,hprefixT,hlowT,hhighT,
    hcanV,haV,hngV,hwidthV,hmapV,hprefixV,hlowV,hhighV,
    hcanZ,haZ,hgZ,hwidthZ,hmapZ,hprefixZ,hlowZ,hhighZ⟩ :=
    SixteenNineSmallClockCompleteProfile.actual196_sixteen_nine_small_clock_complete_profile
      k W u d hcanon hW hu h0 h1 h2
  refine ⟨hk10,hW7,r,s,t,v,z,h,hh,
    hcanR,haR,hngR,hwidthR,hmapR,hprefixR,hlowR,hhighR,
    hcanS,haS,hngS,hwidthS,hmapS,hprefixS,hlowS,hhighS,
    hcanT,haT,hngT,hwidthT,hmapT,hprefixT,hlowT,hhighT,
    hcanV,haV,hngV,hwidthV,hmapV,hprefixV,hlowV,hhighV,
    hcanZ,haZ,hgZ,hwidthZ,hmapZ,hprefixZ,hlowZ,hhighZ,?_⟩
  intro hu2
  rcases hu2 with rfl
  simp only [List.cons.injEq, and_true, Nat.reduceDiv,
    Nat.reduceSub] at hhighT hlowV hhighV hprefixZ hlowZ hhighZ
  have hz3 : 3 ≤ columnSum z (W-1) 3 :=
    retained_last_fourth_lower W (columnSum t W) (columnSum v W)
      (columnSum z (W-1)) hW7 haT haV haZ hngV hgZ
      (hmapV 3 (by omega)) (hmapZ 3 (by omega))
      hhighT.2.2.2 hlowV.2.2.2 hhighV.2.2.2
      hprefixZ.2.2 hlowZ.2.2.2 hhighZ.2.2.1
  obtain ⟨_hZW,a,L,hcanA0,haA,hL6,hwidthA,hmapA,hmode⟩ :=
    TenNineOneIncomingProfile.actual196_ten_nine_one_incoming_profile
      (k-5) (W-1) z (by omega) hcanZ (by omega)
      hprefixZ.1 hprefixZ.2.1 hprefixZ.2.2
  have hclock : (k-5)-1 = k-6 := by omega
  have hcanA : Canonical (orbit 196 (k-6)) a L := by
    simpa only [hclock] using hcanA0
  rcases hmode with hngA | hgA
  · rcases hngA with ⟨hngA,_hLW,hprefixA,hlowA,hhighA⟩
    simp only [List.cons.injEq, and_true] at hprefixA hlowA hhighA
    have hcap := actual_five_four_ten_fourth_upper
      (k-6) L a (by omega) hcanA (by omega)
      hprefixA.1 hprefixA.2.1 hprefixA.2.2
    have hH4 := carry_bounded (columnSum a L) L haA.2.2.1
      (L-4) (Nat.sub_le L 4)
    have hback := high_transition (columnSum a L) L 3 haA (by omega)
    simp only [Nat.reduceAdd, hhighA.2.2.2] at hback
    have hlow := (folded_carry_transition (columnSum a L) L 3
      (by omega) haA.2.2.2.1).1
    simp only [Nat.reduceAdd, hlowA.2.2.2] at hlow
    have hlow4 : carry (columnSum a L) 4 = 1 := by omega
    have hind : L-1-3 = L-4 := by omega
    have emitted := next_column_no_overflow (columnSum a L) L 3
      (by omega) haA.2.2.2.1 hngA
    have hjoined := hmapA 3 (by omega)
    simp only [Nat.reduceAdd, hind, hlow4, hlowA.2.2.2,
      hhighA.2.2.2, Nat.reduceMul] at emitted
    exfalso
    omega
  · rcases hgA with ⟨hgA,hLW,b,hb,hprefixA,hlowA,hhighA,hcorner⟩
    have hW8 : 8 ≤ W := by omega
    have hkupper := canonical_clock_width_upper (k-6) L a hcanA
    have hk11 : 11 ≤ k := by omega
    exact ⟨hk11,hW8,hz3,a,L,hcanA,haA,hL6,hgA,hwidthA,hLW,
      hmapA,b,hb,hprefixA,hlowA,hhighA,hcorner⟩

#print axioms P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestGrowthSelection.actual196_sixteen_nine_small_oldest_growth_selection

end P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestGrowthSelection
