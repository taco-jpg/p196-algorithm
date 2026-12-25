import P196.Direct196Nongrowth.FourteenAncestorNongrowthChains
import P196.Direct196Nongrowth.PrefixOneFourFourthLowerBounds
import P196.Direct196Nongrowth.Prefix10695Ancestry

/-!
Composition on SAME canonical rows of the symbolic fourth14 ancestor chains
with the physical [1,4,10/11] fourth-coordinate lower bound.
The raw-chain and physical-leaf imports require their original acceptance.
The actual196 endpoint preserves the complete accepted10695 history.
This source is UNCOMPILED; no inverse, orbit, or native query is performed.
-/
namespace P196.Direct196Nongrowth.FourteenAncestorThirdGrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Prefix10690Ancestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem orbit_step (n t : Nat) (ht : 1 ≤ t) :
    step (orbit n (t-1)) = orbit n t := by
  change orbit n (t-1+1) = orbit n t
  rw [show t-1+1 = t by omega]

private theorem canonical_prefix_pullback
    (a b c d a' b' c' d' : Nat)
    (hraw : ∀ (q : Nat → Nat) (W : Nat), Admissible W q →
      PrefixFour (nextColumns q W) (nextWidth q W) a b c d →
      PrefixFour q W a' b' c' d')
    (n : Nat) (e f : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hf : Canonical (step n) f L)
    (hp : PrefixFour (columnSum f L) L a b c d) :
    PrefixFour (columnSum e W) W a' b' c' d' := by
  exact (FourteenAncestorNongrowthChains.numeric_pullback a b c d
    (fun q W => PrefixFour q W a' b' c' d') hraw
    n e f W L he hf hp).2

theorem numeric_after_three_no_4180
    (n t r : Nat) (hn : 0 < n) (ht : 3 ≤ t) (hr : r ≤ 1)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFour (columnSum d L) L 4 18 0 (11+5*r) := by
  intro hp
  obtain ⟨e1,W1,he1⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  obtain ⟨e2,W2,he2⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn _)
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [orbit_step n t (by omega)]
    exact hd
  have hp1 : PrefixFour (columnSum e1 W1) W1 2 9 0 (5+3*r) :=
    canonical_prefix_pullback 4 18 0 (11+5*r) 2 9 0 (5+3*r)
      (fun q W had hpr =>
        (FourteenAncestorNongrowthChains.prefix_4180_inverse q W r hr had hpr).2.2.1)
      (orbit n (t-1)) e1 d W1 L he1 hdStep hp
  have htime2 : (t-1)-1 = t-2 := by omega
  have hstep2 := orbit_step n (t-1) (by omega)
  rw [htime2] at hstep2
  have he1Step : Canonical (step (orbit n (t-2))) e1 W1 := by
    rw [hstep2]
    exact he1
  have hp2 : PrefixFour (columnSum e2 W2) W2 1 4 10 (2+r) :=
    canonical_prefix_pullback 2 9 0 (5+3*r) 1 4 10 (2+r)
      (fun q W had hpr =>
        (FourteenAncestorNongrowthChains.prefix_290_inverse q W r hr had hpr).2.2.1)
      (orbit n (t-2)) e2 e1 W2 W1 he2 he1Step hp1
  obtain ⟨hW2,h0,h1,h2,h3⟩ := hp2
  have hbound := PrefixOneFourFourthLowerBounds.numeric_after_one_fourth_lower
    n (t-2) 10 hn (by omega) e2 W2 he2 hW2 h0 h1 h2 (by decide) (by decide)
  omega

theorem numeric_after_three_no_4185
    (n t r : Nat) (hn : 0 < n) (ht : 3 ≤ t) (hr : r ≤ 1)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFour (columnSum d L) L 4 18 5 (1+5*r) := by
  intro hp
  obtain ⟨e1,W1,he1⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  obtain ⟨e2,W2,he2⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn _)
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [orbit_step n t (by omega)]
    exact hd
  have hp1 : PrefixFour (columnSum e1 W1) W1 2 9 2 (10+3*r) :=
    canonical_prefix_pullback 4 18 5 (1+5*r) 2 9 2 (10+3*r)
      (fun q W had hpr =>
        (FourteenAncestorNongrowthChains.prefix_4185_inverse q W r hr had hpr).2.2.1)
      (orbit n (t-1)) e1 d W1 L he1 hdStep hp
  have htime2 : (t-1)-1 = t-2 := by omega
  have hstep2 := orbit_step n (t-1) (by omega)
  rw [htime2] at hstep2
  have he1Step : Canonical (step (orbit n (t-2))) e1 W1 := by
    rw [hstep2]
    exact he1
  have hp2 : PrefixFour (columnSum e2 W2) W2 1 4 11 (4+2*r) :=
    canonical_prefix_pullback 2 9 2 (10+3*r) 1 4 11 (4+2*r)
      (fun q W had hpr =>
        (FourteenAncestorNongrowthChains.prefix_292_inverse q W r hr had hpr).2.2.1)
      (orbit n (t-2)) e2 e1 W2 W1 he2 he1Step hp1
  obtain ⟨hW2,h0,h1,h2,h3⟩ := hp2
  have hbound := PrefixOneFourFourthLowerBounds.numeric_after_one_fourth_lower
    n (t-2) 11 hn (by omega) e2 W2 he2 hW2 h0 h1 h2 (by decide) (by decide)
  omega

theorem numeric_after_four_no_9162
    (n t r : Nat) (hn : 0 < n) (ht : 4 ≤ t) (hr : r ≤ 1)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFour (columnSum d L) L 9 16 2 (3+9*r) := by
  intro hp
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [orbit_step n t (by omega)]
    exact hd
  have hp1 : PrefixFour (columnSum e W) W 4 18 0 (11+5*r) :=
    canonical_prefix_pullback 9 16 2 (3+9*r) 4 18 0 (11+5*r)
      (fun q W had hpr =>
        (FourteenAncestorNongrowthChains.prefix_9162_inverse q W r hr had hpr).2.2.1)
      (orbit n (t-1)) e d W L he hdStep hp
  exact numeric_after_three_no_4180 n (t-1) r hn (by omega) hr e W he hp1

theorem numeric_after_four_91611_growth
    (n t r : Nat) (hn : 0 < n) (ht : 4 ≤ t) (hr : r ≤ 1)
    (f a : Nat → Nat) (U V : Nat)
    (hf : Canonical (orbit n (t-1)) f U)
    (ha : Canonical (orbit n t) a V)
    (hp : PrefixFour (columnSum a V) V 9 16 11 (3+9*r)) :
    carry (columnSum f U) U = 1 ∧ V = U+1 ∧ columnSum f U 0 = 18 := by
  have haStep : Canonical (step (orbit n (t-1))) a V := by
    rw [orbit_step n t (by omega)]
    exact ha
  obtain ⟨hnext,hraw⟩ := FourteenAncestorNongrowthChains.numeric_pullback
    9 16 11 (3+9*r)
    (fun q W => PrefixFour (nextColumns q W) (nextWidth q W) 9 16 11 (3+9*r))
    (fun _q _W _had hpr => hpr) (orbit n (t-1)) f a U V hf haStep hp
  let q := columnSum f U
  change nextWidth q U = V at hnext
  change PrefixFour (nextColumns q U) (nextWidth q U) 9 16 11 (3+9*r) at hraw
  have had : Admissible U q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) f U hf
  have hb := carry_bounded q U had.2.2.1 U (Nat.le_refl U)
  have hg : carry q U = 1 := by
    by_cases hz : carry q U = 0
    · have hsource := FourteenAncestorNongrowthChains.nongrowing_91611_inverse
        q U r hr had hz hraw
      have hpF : PrefixFour (columnSum f U) U 4 18 5 (1+5*r) :=
        hsource.2.2.1
      exact False.elim
        (numeric_after_three_no_4185 n (t-1) r hn (by omega) hr f U hf hpF)
    · omega
  have hUpos : 0 < U := had.1
  have hfirst : nextColumns q U 0 = 9 := hraw.2.1
  have houter := next_column_overflow_outer q U hUpos hg
  have hq0 : q 0 ≤ 18 := had.2.2.1 0 hUpos
  have hlow : carry q 1 = q 0 / 10 := rfl
  have hc1 := carry_bounded q U had.2.2.1 1 (by omega)
  have hback := carry_bounded q U had.2.2.1 (U-1) (Nat.sub_le U 1)
  have hhigh := (folded_carry_transition q U 0 hUpos had.2.2.2.1).2
  simp only [Nat.sub_zero] at hhigh
  have h18 : q 0 = 18 := by
    rw [hfirst] at houter
    omega
  have hnwidth : nextWidth q U = U+1 := by
    simp only [nextWidth,hg,Nat.one_ne_zero,if_false]
  exact ⟨hg,hnext.symm.trans hnwidth,h18⟩

theorem actual196_fourteen_third_growth
    (t : Nat) (f a e d : Nat → Nat) (U V W L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = 14) :
    Prefix1715SamePredecessor.Incoming (columnSum e W) W L 14 ∧
      columnSum e W 3 = 5 ∧
      Prefix10695Ancestry.GrowthIncoming (columnSum a V) V W ∧ L = V+2 ∧
      columnSum a V 2 = 11 ∧
      carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) (V-2) = 1 ∧
      6 ≤ U ∧ carry (columnSum f U) U = 1 ∧ V = U+1 ∧
      columnSum f U 0 = 18 ∧ L = U+3 := by
  obtain ⟨hFirst,he3,hA,hLV⟩ := Prefix10695Ancestry.actual196_fourteen_history
    t a e d V W L ha he hd hL h0 h1 h2 h3
  have hAKeep := hA
  obtain ⟨hV7,hWV,_hcA,ha0,ha1,_hcA1,_hcA2,_hbA1,hThirdCases,hFourthCases⟩ := hA
  obtain ⟨z,N,hz,_hLower,hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-2)
  have hVN : V = N :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t-2)) a z V N ha hz).1
  have htAge : 4 ≤ t-2 := by omega
  have hThird : columnSum a V 2 = 11 ∧
      carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) (V-2) = 1 := by
    rcases hThirdCases with hsmall | hlarge
    · rcases hFourthCases with ⟨ha3,_hc4,_hb3⟩ | ⟨ha3,_hc4,_hb3⟩
      · have hp : PrefixFour (columnSum a V) V 9 16 2 (3+9*0) :=
          ⟨by omega,ha0,ha1,hsmall.1,ha3⟩
        exact False.elim
          (numeric_after_four_no_9162 196 (t-2) 0 (by decide)
            htAge (by decide) a V ha hp)
      · have hp : PrefixFour (columnSum a V) V 9 16 2 (3+9*1) :=
          ⟨by omega,ha0,ha1,hsmall.1,ha3⟩
        exact False.elim
          (numeric_after_four_no_9162 196 (t-2) 1 (by decide)
            htAge (by decide) a V ha hp)
    · exact hlarge
  have hFPrev : Canonical (orbit 196 ((t-2)-1)) f U := by
    have htime : (t-2)-1 = t-3 := by omega
    rw [htime]
    exact hf
  have hGrowth : carry (columnSum f U) U = 1 ∧ V = U+1 ∧
      columnSum f U 0 = 18 := by
    rcases hFourthCases with ⟨ha3,_hc4,_hb3⟩ | ⟨ha3,_hc4,_hb3⟩
    · have hp : PrefixFour (columnSum a V) V 9 16 11 (3+9*0) :=
        ⟨by omega,ha0,ha1,hThird.1,ha3⟩
      exact numeric_after_four_91611_growth 196 (t-2) 0 (by decide)
        htAge (by decide) f a U V hFPrev ha hp
    · have hp : PrefixFour (columnSum a V) V 9 16 11 (3+9*1) :=
        ⟨by omega,ha0,ha1,hThird.1,ha3⟩
      exact numeric_after_four_91611_growth 196 (t-2) 1 (by decide)
        htAge (by decide) f a U V hFPrev ha hp
  have hVU : V = U+1 := hGrowth.2.1
  exact ⟨hFirst,he3,hAKeep,hLV,hThird.1,hThird.2.1,hThird.2.2,
    by omega,hGrowth.1,hVU,hGrowth.2.2,by omega⟩

#print axioms numeric_after_three_no_4180
#print axioms numeric_after_three_no_4185
#print axioms numeric_after_four_no_9162
#print axioms numeric_after_four_91611_growth
#print axioms actual196_fourteen_third_growth
end P196.Direct196Nongrowth.FourteenAncestorThirdGrowth
