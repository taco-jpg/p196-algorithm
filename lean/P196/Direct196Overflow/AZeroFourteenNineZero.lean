import P196.Direct196Overflow.AZeroFourteenNineForced
import P196.Direct196Overflow.AZeroFourteenPhysicalCover
import P196.Direct196Overflow.AZeroUpperChainDelay

/-!
The second original column already retained by ForcedNine excludes
the eta1 fork. Its P balance5 bounds delay by6, while L01/K11/J.high1
requires delay at least8 by the separate upper-chain theorem.
No further column, binary-tail premise, width, or centre bound is added.
-/
namespace Direct196Overflow.AZeroFourteenNineZero
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroFourteenFourNext
open Direct196Overflow.AZeroFourteenNineNext
open Direct196Overflow.AZeroFourteenNineForced
open Direct196Overflow.AZeroFourteenPhysicalCover
open Direct196Overflow.AZeroZeroDelayFourteen
open Direct196Overflow.AZeroUpperChainDelay
set_option autoImplicit false
set_option Elab.async false

def FourteenZeroContinuation
    (s t u : Nat → State) (a b : Nat → Nat) : Prop :=
  ((s 6).high = 1 ∧ FourteenFourColumn s a ∧ FourteenFourSurvivor t) ∨
  ((s 6).high = 0 ∧ FourteenNineColumn s a ∧ FourteenNineSurvivor t ∧
    (t 6).high = 0 ∧ FourteenNineForcedColumn t b ∧ FourteenNineFork u 0)

theorem fourteen_nine_survivor_two_columns_zero :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : FourteenNineSurvivor s)
    (_hb : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    (s 6).high = 0 ∧ FourteenNineForcedColumn s a ∧ FourteenNineFork t 0 := by
  intro s t u a b ht0 he0 ht1 he1 hs hb hb1
  have z := fourteen_nine_survivor_two_columns
    s t u a b ht0 he0 ht1 he1 hs hb hb1
  have hzero : (s 6).high = 0 := by
    have etaBound := z.2.1
    by_cases hn : (s 6).high = 0
    · exact hn
    · exfalso
      have etaOne : (s 6).high = 1 := by omega
      rcases z.2 with ⟨_eta,p,l,k,j,_i,_h,_g,_f,_e⟩
      have hdelay : (t 1).delay.toNat ≤ 7 := by
        have ph := p.2.2.1
        have pb := p.2.2.2
        omega
      have hlhigh : (t 2).high = 1 := l.2.2.trans etaOne
      exact delay_seven_upper_chain_impossible
        (t 1) (t 2) (t 3) (t 4) (u 1) (u 2) (u 3) (u 4)
        (b 1) (b 2) (b 3) (b 4)
        (ht1 1 (by decide) (by decide)) (ht1 2 (by decide) (by decide))
        (ht1 3 (by decide) (by decide)) (ht1 4 (by decide) (by decide))
        (he1 1 (by decide) (by decide)) (he1 2 (by decide) (by decide))
        (he1 3 (by decide) (by decide))
        p.1 hdelay l.1 l.2.1 hlhigh k.1 k.2.1 k.2.2 j.2.2
  exact ⟨hzero,z.1,by simpa only [hzero] using z.2⟩

theorem physical_fourteen_nine_survivor_two_columns_zero :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : FourteenNineSurvivor (fun r => actualState (W r) (q r) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    (actualState (W 6) (q 6) j).high = 0 ∧
    FourteenNineForcedColumn (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    FourteenNineFork (fun r => actualState (W r) (q r) (j+1)) 0 := by
  intro W q j ha hcols hfit hs hb hb1
  apply fourteen_nine_survivor_two_columns_zero
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => q r j) (fun r => q r (j+1))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) j
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) j
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl j
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) (j+1)
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) (j+1)
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl (j+1)
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    hs hb hb1

theorem physical_fourteen_three_columns_zero_cover :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hwidthPL : W 1 ≤ W 2) (_hwidthHG : W 6 ≤ W 7)
    (_hs : FourteenSurvivor (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11)
    (_hb2 : q 10 (j+2) = 0 ∨ q 10 (j+2) = 11),
    FourteenZeroContinuation
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1))
      (fun r => actualState (W r) (q r) (j+2))
      (fun r => q r j) (fun r => q r (j+1)) := by
  intro W q j ha hcols hfit hwidthPL hwidthHG hs hb0 hb1 hb2
  have cover := physical_fourteen_two_columns_cover W q j ha hcols
    (by intro r hr hl; have hh := hfit r hr hl; omega)
    hwidthPL hwidthHG hs hb0 hb1
  rcases cover with four | nine
  · exact Or.inl four
  · have forced := physical_fourteen_nine_survivor_two_columns_zero
      W q (j+1) ha hcols
      (by
        intro r hr hl
        simpa only [Nat.add_assoc,Nat.reduceAdd] using hfit r hr hl)
      nine.2.2 hb1
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hb2)
    refine Or.inr ⟨nine.1,nine.2.1,nine.2.2,forced.1,forced.2.1,?_⟩
    simpa only [Nat.add_assoc,Nat.reduceAdd] using forced.2.2

#print axioms fourteen_nine_survivor_two_columns_zero
#print axioms physical_fourteen_nine_survivor_two_columns_zero
#print axioms physical_fourteen_three_columns_zero_cover
end Direct196Overflow.AZeroFourteenNineZero
