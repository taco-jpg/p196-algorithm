import P196.Direct196Overflow.AZeroFourteenNineForkNext

/-!
The eta1 successor of the Fork0/G9 exit cannot consume even one
original binary-tail column. P balance3 forces L input at least2;
the SAME L00/K10/J10/I00 chain forces H input18 and G input14.
The existing G10/F110/E00 binary-tail theorem excludes14.
Consequently the already-retained second binary column fixes
the first H carry to0, without adding any column or room premise.
-/
namespace Direct196Overflow.AZeroFourteenNineForkZero
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroFourteenNineForced
open Direct196Overflow.AZeroFourteenNineForkFour
open Direct196Overflow.AZeroFourteenNineForkNext
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroFullHighTrap
set_option autoImplicit false
set_option Elab.async false

def ForkZeroFixedContinuation (s t : Nat → State) (a : Nat → Nat) : Prop :=
  (s 6).high = 0 ∧
    ((ForkZeroFourColumn s a ∧ ForkZeroFourSurvivor t) ∨
     (ForkZeroNineColumn s a ∧ ForkZeroNineSurvivor t 0))

theorem fork_nine_one_binary_impossible :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hs : ForkZeroNineSurvivor s 1)
    (_hb : a 10 = 0 ∨ a 10 = 11), False := by
  intro s t a ht he hs hb
  rcases hs with ⟨_eta,p,l,k,j,i,h,g,f,e⟩
  have pbal : (s 1).delay.toNat+(s 1).low = 3+(s 1).high := by
    simpa only [Nat.reduceAdd] using p.2.2.2
  have plow := p.2.1
  have d2 : 2 ≤ (s 1).delay.toNat := by omega
  have ep : a 2 = (a 1+(s 1).low)%10+(s 1).delay.toNat := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false]
      using (he 1 (by decide) (by decide)).symm
  have l2 : 2 ≤ a 2 := by omega
  have ql : (a 2+(t 2).high)/10 = 0 :=
    (ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2
  have qk : (a 3+(t 3).high)/10 = 0 := by
    simpa only [Nat.reduceSub] using
      (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2
  have qj : (a 4+(t 4).high)/10 = 0 := by
    simpa only [Nat.reduceSub] using
      (ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2
  have qi : (a 5+(t 5).high)/10 = 0 := by
    simpa only [Nat.reduceSub] using
      (ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2
  have bk := (ht 3 (by decide) (by decide)).2.2.1
  have bj := (ht 4 (by decide) (by decide)).2.2.1
  have bi := (ht 5 (by decide) (by decide)).2.2.1
  have el : a 3 = a 2%10+(a 2+(t 2).high)%10 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using (he 2 (by decide) (by decide)).symm
  have ls : a 2 < 10 := by omega
  have lbs : a 2+(t 2).high < 10 := by omega
  rw [Nat.mod_eq_of_lt ls,Nat.mod_eq_of_lt lbs] at el
  have k4 : 4 ≤ a 3 := by omega
  have ek : a 4 = (a 3+1)%10+(a 3+(t 3).high)%10 := by
    simpa only [emit,k.1,if_true,k.2.1]
      using (he 3 (by decide) (by decide)).symm
  have j9 : a 4 = 9 := by
    by_cases k9 : a 3 = 9
    · have bk0 : (t 3).high = 0 := by omega
      simpa only [k9,bk0,Nat.reduceAdd,Nat.reduceMod] using ek
    · have ks : a 3+1 < 10 := by omega
      have kbs : a 3+(t 3).high < 10 := by omega
      rw [Nat.mod_eq_of_lt ks,Nat.mod_eq_of_lt kbs] at ek
      omega
  have bj0 : (t 4).high = 0 := by omega
  have i9 : a 5 = 9 := by
    simpa only [emit,j.1,if_true,j.2.1,j9,bj0,Nat.reduceAdd,Nat.reduceMod]
      using (he 4 (by decide) (by decide)).symm
  have bi0 : (t 5).high = 0 := by omega
  have h18 : a 6 = 18 := by
    simpa only [emit,i.1,if_true,i.2.1,i9,bi0,Nat.reduceAdd,Nat.reduceMod]
      using (he 5 (by decide) (by decide)).symm
  have qh := (ht 6 (by decide) (by decide)).2.2.2.1
  have bh := (ht 6 (by decide) (by decide)).2.2.1
  have hh1 : (s 6).high = 1 := by omega
  have hbal := h.2.2.2
  have hlo := h.2.1
  have hd5 : (s 6).delay.toNat = 5 := by omega
  have g14 : a 7 = 14 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h18,hd5,
      Nat.reduceAdd,Nat.reduceMod]
      using (he 6 (by decide) (by decide)).symm
  have z := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
    (fun r => a (r+7))
    (by intro r hr; exact ht (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he (r+7) (by omega) (by omega))
    g f e hb
  rcases z with four | six | nine
  · have g4 : a 7=4 := four.1
    omega
  · have g6 : a 7=6 := six.1
    omega
  · have g9 : a 7=9 := nine.1
    omega

theorem fork_zero_two_columns_zero_cover :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : FourteenNineFork s 0)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    HighTrapped (u 6) (u 7) ∨ ForkZeroFixedContinuation s t a := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hb1
  have z := fork_zero_two_columns_cover s t u a b ht0 he0 ht1 he1 hs hb0 hb1
  rcases z with trapped | kept
  · exact Or.inl trapped
  · rcases kept with four | nine
    · exact Or.inr ⟨four.1,Or.inl four.2⟩
    · have hzero : (s 6).high = 0 := by
        have etaBound := nine.2.1
        by_cases hz : (s 6).high = 0
        · exact hz
        · have hone : (s 6).high = 1 := by omega
          exact (fork_nine_one_binary_impossible t u b ht1 he1
            (by simpa only [hone] using nine.2) hb1).elim
      exact Or.inr ⟨hzero,Or.inr ⟨nine.1,by simpa only [hzero] using nine.2⟩⟩

theorem physical_fork_zero_two_columns_zero_cover :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidthHG : W 6 ≤ W 7)
    (_hs : FourteenNineFork (fun r => actualState (W r) (q r) j) 0)
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    ForkZeroFixedContinuation
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1)) (fun r => q r j) := by
  intro W q j ha hcols hfit hwidthHG hs hb0 hb1
  have z := fork_zero_two_columns_zero_cover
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
    hs hb0 hb1
  have mapHG : ∀ i, i < W 6 → nextColumns (q 6) (W 6) i = q 7 i := by
    intro i hi
    exact (hcols 6 (by decide) i
      (by change i < W 7; exact Nat.lt_of_lt_of_le hi hwidthHG)).symm
  rcases z with trappedHG | kept
  · exact ((physical_successor_avoids_high_trap_full
      (q 6) (q 7) (W 6) (W 7) (j+2)
      (ha 6 (by decide)) (ha 7 (by decide)) hwidthHG mapHG) trappedHG).elim
  · exact kept

#print axioms Direct196Overflow.AZeroFourteenNineForkZero.fork_nine_one_binary_impossible
#print axioms Direct196Overflow.AZeroFourteenNineForkZero.fork_zero_two_columns_zero_cover
#print axioms Direct196Overflow.AZeroFourteenNineForkZero.physical_fork_zero_two_columns_zero_cover
end Direct196Overflow.AZeroFourteenNineForkZero
