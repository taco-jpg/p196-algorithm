import P196.Actual196TwoFourteenOuterGrowingRows

/-!
The exact R25 four-way growing-source classification and complete SAME-row
history refiners. Three existing balance utilities are copied with private
visibility from 794b0190 / d133cfd4; every proof body is retained.
This module retains all p=0, p=1/z=0 and p=1/z=1 alternatives.
-/
namespace Actual196TwoFourteenOuterAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice
  (growing_actual_interior_balance first_three_of_four FiveTwelveGrowingPorts)
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_plus_nine_balance (A p a z r : Nat)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A+9 = lowDigit a p + lowDigit (A+9*p) z)
    (hreverse : SevenColumn.carry a r = z) :
    a = 9+9*z ∧ SevenColumn.carry a p = z ∧
      (z = 0 → p = 0 ∧ r = 0) := by
  have hprev := Nat.mod_add_div (A+9*p+z) 10
  have hsource := Nat.mod_add_div (a+p) 10
  have hrev := Nat.mod_add_div (a+r) 10
  have hrem : (a+p)%10 < 10 := Nat.mod_lt _ (by decide)
  simp only [SevenColumn.carry] at hy hreverse
  simp only [SevenColumn.lowDigit] at hv
  rw [hy] at hprev
  rw [hreverse] at hrev
  have hpz : p ≤ z := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  rcases hz' with hz0 | hz1
  · have hp0 : p = 0 := by omega
    have ha9 : a = 9 := by omega
    have hr0 : r = 0 := by omega
    refine ⟨by omega,?_,?_⟩
    · simp only [SevenColumn.carry]
      omega
    · intro _hz
      exact ⟨hp0,hr0⟩
  · have ha18 : a = 18 := by omega
    refine ⟨by omega,?_,?_⟩
    · simp only [SevenColumn.carry]
      omega
    · intro hz0
      omega

private theorem growing_actual_plus_nine_balance
    (q : Nat → Nat) (K i A p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A+9) :
    q i = 9+9*DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (i+1) = DecimalDigits.carry q (K-i) ∧
      (DecimalDigits.carry q (K-i) = 0 →
        p = 0 ∧ DecimalDigits.carry q (K-1-i) = 0) := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A+9 = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p :=
    hprevious.symm
  have hreverse := (folded_carry_transition q K i hKi ha.2.2.2.1).2
  have hr : SevenColumn.carry (q i) (DecimalDigits.carry q (K-1-i)) =
      DecimalDigits.carry q (K-i) := hreverse.symm
  have hbound := ha.2.2.1 i hKi
  have hzbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  have hrbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-i) (by omega)
  obtain ⟨hsource,hnext,hterminal⟩ := growing_plus_nine_balance A p (q i)
    (DecimalDigits.carry q (K-i)) (DecimalDigits.carry q (K-1-i))
    hp (by omega) (by omega) (by omega) hy hemit hr
  refine ⟨hsource,?_,hterminal⟩
  change SevenColumn.carry (q i) (DecimalDigits.carry q i) =
    DecimalDigits.carry q (K-i)
  rw [hlow]
  exact hnext

private theorem growing_actual_minus_one_balance
    (q : Nat → Nat) (K i A p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1)
    (hA : 1 ≤ A) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A-1) :
    p = 1 ∧ DecimalDigits.carry q (K-i) = 0 ∧ q i = 9 ∧
      DecimalDigits.carry q (i+1) = 1 ∧
      DecimalDigits.carry q (K-1-i) = 0 := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A-1 = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p :=
    hprevious.symm
  have hbound := ha.2.2.1 i hKi
  have hzbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  obtain ⟨hpone,hzero,hsource,hnext⟩ := growing_minus_one_balance A p (q i)
    (DecimalDigits.carry q (K-i)) hA hp (by omega) (by omega) hy hemit
  have hlowone : DecimalDigits.carry q (i+1) = 1 := by
    change SevenColumn.carry (q i) (DecimalDigits.carry q i) = 1
    rw [hlow]
    exact hnext
  have hreverse := (folded_carry_transition q K i hKi ha.2.2.2.1).2
  have hrbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-i) (by omega)
  rw [hsource,hzero] at hreverse
  have hterminal : DecimalDigits.carry q (K-1-i) = 0 := by omega
  exact ⟨hpone,hzero,hsource,hlowone,hterminal⟩

def ThreeTenPlusGrowingCases
    (q : Nat → Nat) (p z r a b c n : Nat) : Prop :=
  (p = 0 ∧ wordPrefix q 4 =
      [12,7+9*a,4+2*z+9*b,2+3*z+2*r+9*c] ∧ DecimalDigits.carry q 4 = c) ∨
  (p = 1 ∧ z = 0 ∧ r = 0 ∧ a = 1 ∧ b = 1 ∧ c = 0 ∧ n = 0 ∧
    wordPrefix q 4 = [12,18,16,9] ∧ DecimalDigits.carry q 4 = 1) ∨
  (p = 1 ∧ z = 0 ∧ r = 1 ∧ a = 1 ∧
    wordPrefix q 4 = [12,18,7+9*b,1+9*c] ∧ DecimalDigits.carry q 4 = c) ∨
  (p = 1 ∧ z = 1 ∧ a = 1 ∧ b = 1 ∧
    wordPrefix q 4 = [12,18,18,2+2*r+9*c] ∧ DecimalDigits.carry q 4 = c)

theorem three_ten_plus_growing_source
    (q : Nat → Nat) (K p z r : Nat)
    (hadm : Admissible K q) (hK : 4 ≤ K)
    (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 =
      [3,10+2*p,11+5*p+2*z,6+5*z+2*r]) :
    ∃ a b c n, FiveTwelveGrowingPorts q K a b c n ∧
      ThreeTenPlusGrowingCases q p z r a b c n := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 3 (10+2*p) (11+5*p+2*z)
    (6+5*z+2*r) (by decide) (by decide) q K hadm hK ho hp
  change q 0 = 12 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have ha : a < 2 := by
    have h := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
    change DecimalDigits.carry q (K-1) < 2
    omega
  have hb : b < 2 := by
    have h := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
    change DecimalDigits.carry q (K-2) < 2
    omega
  have hc : c < 2 := by
    have h := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
    change DecimalDigits.carry q (K-3) < 2
    omega
  have hn : n < 2 := by
    have h := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4) < 2
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 10+2*p at he1
  change nextColumns q K 2 = 11+5*p+2*z at he2
  change nextColumns q K 3 = 6+5*z+2*r at he3
  have hi1 : K-1+1 = K := by omega
  have hi2 : K-2+1 = K-1 := by omega
  have hi3 : K-3+1 = K-2 := by omega
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by rw [hi1]; exact ho
  have hu2 : DecimalDigits.carry q (K-2+1) = a := by rw [hi2]
  have hu3 : DecimalDigits.carry q (K-3+1) = b := by rw [hi3]
  have hfirst : q 1 = 7+2*p+9*a ∧ DecimalDigits.carry q 2 = a ∧
      (p = 1 → a = 1) := by
    by_cases hpzero : p = 0
    · have hout : nextColumns q K 1 = 3+7 := by omega
      obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 3 7 1 hadm
        (by decide) (by omega) ho (by decide) (by decide) (by decide)
        (by simpa using h0) hc1 hu1 hout
      change q 1 = 7+9*a at h1
      change DecimalDigits.carry q 2 = a at hc2
      exact ⟨by simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using h1,hc2,by intro h; omega⟩
    · have hpone : p = 1 := by omega
      have hout : nextColumns q K 1 = 3+9 := by omega
      obtain ⟨h1,hc2,hterminal⟩ := growing_actual_plus_nine_balance q K 1 3 1 hadm
        (by decide) (by omega) ho (by decide) (by simpa using h0) hc1 hu1 hout
      change q 1 = 9+9*a at h1
      change DecimalDigits.carry q 2 = a at hc2
      have haone : a = 1 := by
        by_cases hazero : a = 0
        · have hbad := hterminal hazero
          omega
        · omega
      exact ⟨by simpa only [hpone,Nat.mul_one] using h1,hc2,by intro _h; exact haone⟩
  have hthird : DecimalDigits.carry q 3 = b ∧
      (p = 0 → q 2 = 4+2*z+9*b) ∧
      (p = 1 ∧ z = 0 → q 2 = 7+9*b) ∧
      (p = 1 ∧ z = 1 → q 2 = 18 ∧ b = 1) := by
    by_cases hpzero : p = 0
    · have hprev : q 1 = 7+9*a := by simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using hfirst.1
      have hout : nextColumns q K 2 = 7+(4+2*z) := by omega
      obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 7 (4+2*z) a hadm
        (by decide) (by omega) ho (by omega) (by omega) ha hprev hfirst.2.1 hu2 hout
      change q 2 = 4+2*z+9*b at h2
      change DecimalDigits.carry q 3 = b at hc3
      exact ⟨hc3,by intro _h; exact h2,by intro h; omega,by intro h; omega⟩
    · have hpone : p = 1 := by omega
      have haone := hfirst.2.2 hpone
      have hprev : q 1 = 9+9*a := by simpa only [hpone,Nat.mul_one] using hfirst.1
      by_cases hzzero : z = 0
      · have hout : nextColumns q K 2 = 9+7 := by omega
        obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 9 7 a hadm
          (by decide) (by omega) ho (by decide) (by decide) ha hprev hfirst.2.1 hu2 hout
        change q 2 = 7+9*b at h2
        change DecimalDigits.carry q 3 = b at hc3
        exact ⟨hc3,by intro h; omega,by intro _h; exact h2,by intro h; omega⟩
      · have hzone : z = 1 := by omega
        have hout : nextColumns q K 2 = 9+9 := by omega
        obtain ⟨h2,hc3,hterminal⟩ := growing_actual_plus_nine_balance q K 2 9 a hadm
          (by decide) (by omega) ho ha hprev hfirst.2.1 hu2 hout
        change q 2 = 9+9*b at h2
        change DecimalDigits.carry q 3 = b at hc3
        have hbone : b = 1 := by
          by_cases hbzero : b = 0
          · have hbad := hterminal hbzero
            omega
          · omega
        have h2' : q 2 = 18 := by omega
        exact ⟨hc3,by intro h; omega,by intro h; omega,by intro _h; exact ⟨h2',hbone⟩⟩
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hreverse2 := (folded_carry_transition q K 2 (by omega) hadm.2.2.2.1).2
  rw [hi23] at hreverse2
  have hport2 : SevenColumn.carry (q 2) c = b := hreverse2.symm
  have hreverse3 := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi34] at hreverse3
  have hterminal : SevenColumn.carry (q 3) n = c := hreverse3.symm
  have hports : FiveTwelveGrowingPorts q K a b c n :=
    ⟨ha,hb,hc,hn,rfl,rfl,rfl,rfl,hc1,hfirst.2.1,hthird.1,hport2,hterminal⟩
  refine ⟨a,b,c,n,hports,?_⟩
  by_cases hpzero : p = 0
  · have hq1 : q 1 = 7+9*a := by simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using hfirst.1
    have hq2 := hthird.2.1 hpzero
    have hout : nextColumns q K 3 = (4+2*z)+(2+3*z+2*r) := by omega
    obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 (4+2*z) (2+3*z+2*r) b hadm
      (by decide) (by omega) ho (by omega) (by omega) hb hq2 hthird.1 hu3 hout
    change q 3 = 2+3*z+2*r+9*c at h3
    change DecimalDigits.carry q 4 = c at hc4
    have hs : wordPrefix q 4 = [12,7+9*a,4+2*z+9*b,2+3*z+2*r+9*c] := by
      rw [prefix_four,h0,hq1,hq2,h3]
    exact Or.inl ⟨hpzero,hs,hc4⟩
  · have hpone : p = 1 := by omega
    have haone := hfirst.2.2 hpone
    have hq1 : q 1 = 18 := by have h := hfirst.1; omega
    by_cases hzzero : z = 0
    · have hq2 := hthird.2.2.1 ⟨hpone,hzzero⟩
      by_cases hrzero : r = 0
      · have hout : nextColumns q K 3 = 7-1 := by omega
        obtain ⟨hbone,hczero,h3,hc4,hnzero⟩ :=
          growing_actual_minus_one_balance q K 3 7 b hadm
            (by decide) (by omega) ho (by decide) hb hq2 hthird.1 hu3 hout
        change c = 0 at hczero
        rw [hi34] at hnzero
        change n = 0 at hnzero
        have hq2' : q 2 = 16 := by omega
        have hs : wordPrefix q 4 = [12,18,16,9] := by rw [prefix_four,h0,hq1,hq2',h3]
        exact Or.inr (Or.inl ⟨hpone,hzzero,hrzero,haone,hbone,hczero,hnzero,hs,hc4⟩)
      · have hrone : r = 1 := by omega
        have hout : nextColumns q K 3 = 7+1 := by omega
        obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 7 1 b hadm
          (by decide) (by omega) ho (by decide) (by decide) hb hq2 hthird.1 hu3 hout
        change q 3 = 1+9*c at h3
        change DecimalDigits.carry q 4 = c at hc4
        have hs : wordPrefix q 4 = [12,18,7+9*b,1+9*c] := by rw [prefix_four,h0,hq1,hq2,h3]
        exact Or.inr (Or.inr (Or.inl ⟨hpone,hzzero,hrone,haone,hs,hc4⟩))
    · have hzone : z = 1 := by omega
      obtain ⟨hq2,hbone⟩ := hthird.2.2.2 ⟨hpone,hzone⟩
      have hprev : q 2 = 9+9*b := by simpa only [hbone] using hq2
      have hout : nextColumns q K 3 = 9+(2+2*r) := by omega
      obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 9 (2+2*r) b hadm
        (by decide) (by omega) ho (by omega) (by omega) hb hprev hthird.1 hu3 hout
      change q 3 = 2+2*r+9*c at h3
      change DecimalDigits.carry q 4 = c at hc4
      have hs : wordPrefix q 4 = [12,18,18,2+2*r+9*c] := by rw [prefix_four,h0,hq1,hq2,h3]
      exact Or.inr (Or.inr (Or.inr ⟨hpone,hzone,haone,hbone,hs,hc4⟩))

def ThreeTenPlusGrowingHistory
    (t L p z r : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [3,10+2*p,11+5*p+2*z,6+5*z+2*r] ∧
    6 ≤ L ∧ p < 2 ∧ z < 2 ∧ r < 2 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ a b c n, FiveTwelveGrowingPorts (columnSum e K) K a b c n ∧
        ThreeTenPlusGrowingCases (columnSum e K) p z r a b c n

theorem actual_three_ten_plus_growing_history
    (t L p z r : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [3,10+2*p,11+5*p+2*z,6+5*z+2*r]) :
    ThreeTenPlusGrowingHistory t L p z r d := by
  obtain ⟨e,K,he,hKL,hK,hwidth,hcols,ho⟩ :=
    actual_three_ten_plus_growing_predecessor t L p z r d hL hpbit hd hp
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨a,b,c,n,hports,hcases⟩ := three_ten_plus_growing_source q K p z r
    hadm (by omega) hpbit hzbit hrbit ho hip
  exact ⟨hp,hL,hpbit,hzbit,hrbit,e,K,he,hKL,hK,hwidth,hcols,ho,a,b,c,n,hports,hcases⟩

def SevenOnePlusEarlierHistory
    (t L p z r : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 =
    [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r] ∧
    6 ≤ L ∧ p < 2 ∧ z < 2 ∧ r < 2 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [3,10+2*p,11+5*p+2*z,6+5*z+2*r] ∧
      SevenOnePlusNongrowingPorts (columnSum e K) K p z r ∧
      ThreeTenPlusGrowingHistory (t-1) K p z r e

theorem actual_seven_one_plus_earlier_history
    (t L p z r : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r]) :
    SevenOnePlusEarlierHistory t L p z r d := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho,hsource,hports⟩ :=
    actual_seven_one_plus_nongrowing_predecessor t L p z r d
      hL hpbit hzbit hrbit hd hp
  have hnext := actual_three_ten_plus_growing_history (t-1) K p z r e
    (by omega) hpbit hzbit hrbit he hsource
  exact ⟨hp,hL,hpbit,hzbit,hrbit,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩

def FourteenTwoEarlierHistory
    (t L p z r : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [14,2+9*p,7+9*z,7+9*r] ∧
    6 ≤ L ∧ p < 2 ∧ z < 2 ∧ r < 2 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 =
        [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r] ∧
      FourteenTwoNongrowingPorts (columnSum e K) K p z r ∧
      SevenOnePlusEarlierHistory (t-1) K p z r e

theorem actual_fourteen_two_earlier_history
    (t L p z r : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,2+9*p,7+9*z,7+9*r]) :
    FourteenTwoEarlierHistory t L p z r d := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho,hsource,hports⟩ :=
    actual_fourteen_two_nongrowing_predecessor t L p z r d
      hL hpbit hzbit hrbit hd hp
  have hnext := actual_seven_one_plus_earlier_history (t-1) K p z r e
    (by omega) hpbit hzbit hrbit he hsource
  exact ⟨hp,hL,hpbit,hzbit,hrbit,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩

theorem fourteen_two_earlier_width_six
    (t L p z r : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (history : FourteenTwoEarlierHistory t L p z r d)
    (hL : L = 6) : p = 0 ∧ z = 1 ∧ r = 1 := by
  obtain ⟨hp,_hwidth,hpbit,hzbit,hrbit,e,K,_he,hKL,_hw,_hc,_ho,_hs,_hports,hnext⟩ := history
  obtain ⟨_ep,_eL,_epbit,_ezbit,_erbit,f,J,hf,hJK,_fw,_fc,_fo,fsource,_fports,_fnext⟩ := hnext
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change columnSum d L 2 = 7+9*z at h2
  change columnSum d L 3 = 7+9*r at h3
  have hadm := canonical_admissible _ _ _ hd
  have hreflect := hadm.2.2.2.1 2 (by omega)
  have houter : columnSum d L 2 = columnSum d L 3 := by
    simpa only [hL] using hreflect
  have hzr : z = r := by omega
  have hJ : J = 6 := by omega
  have hf2 := congrArg (fun s : List Nat => s.getD 2 0) fsource
  have hf3 := congrArg (fun s : List Nat => s.getD 3 0) fsource
  change columnSum f J 2 = 11+5*p+2*z at hf2
  change columnSum f J 3 = 6+5*z+2*r at hf3
  have hfadm := canonical_admissible _ _ _ hf
  have hfreflect := hfadm.2.2.2.1 2 (by omega)
  have hinner : columnSum f J 2 = columnSum f J 3 := by
    simpa only [hJ] using hfreflect
  omega

def FiveSevenNineFourteenEarlierHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [5,7,9,14] ∧ 7 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 6 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ p z r n, FiveTwelveGrowingPorts (columnSum e K) K p z r n ∧
        DecimalDigits.carry (columnSum e K) 4 = r ∧
        wordPrefix (columnSum e K) 4 = [14,2+9*p,7+9*z,7+9*r] ∧
        (K = 6 → z = r ∧ n = p) ∧ (K = 7 → r = 1 ∧ n = z) ∧
        FourteenTwoEarlierHistory (t-1) K p z r e ∧
        (K = 6 → p = 0 ∧ z = 1 ∧ r = 1 ∧ n = 0)

theorem refine_five_seven_nine_fourteen_earlier_history
    (t L : Nat) (d : Nat → Nat)
    (history : FiveSevenNineFourteenGrowingHistory t L d) :
    FiveSevenNineFourteenEarlierHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,h6,h7⟩ := history
  have hearlier := actual_fourteen_two_earlier_history (t-1) K p z r e hK
    hports.1 hports.2.1 hports.2.2.1 he hsource
  have hsmall : K = 6 → p = 0 ∧ z = 1 ∧ r = 1 ∧ n = 0 := by
    intro hk6
    obtain ⟨hpzero,hzone,hrone⟩ := fourteen_two_earlier_width_six (t-1) K p z r e he hearlier hk6
    have hn := (h6 hk6).2
    exact ⟨hpzero,hzone,hrone,by omega⟩
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,h6,h7,hearlier,hsmall⟩

theorem five_seven_nine_fourteen_earlier_preserves_growing_history
    (t L : Nat) (d : Nat → Nat)
    (history : FiveSevenNineFourteenEarlierHistory t L d) :
    FiveSevenNineFourteenGrowingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,h6,h7,_hearlier,_hsmall⟩ := history
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,h6,h7⟩

theorem actual_five_seven_nine_fourteen_earlier_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,7,9,14]) :
    FiveSevenNineFourteenEarlierHistory t L d := by
  exact refine_five_seven_nine_fourteen_earlier_history t L d
    (actual_five_seven_nine_fourteen_growing_history t L d hL hd hp)

def TenFifteenNineEarlierHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [10,15,9,8] ∧ 7 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,7,9,14] ∧
      FiveSevenNineNongrowingPorts (columnSum e K) K ∧
      FiveSevenNineFourteenEarlierHistory (t-1) K e

theorem refine_ten_fifteen_nine_earlier_history
    (t L : Nat) (d : Nat → Nat)
    (history : TenFifteenNineFurtherHistory t L d) :
    TenFifteenNineEarlierHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := refine_five_seven_nine_fourteen_earlier_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem ten_fifteen_nine_earlier_preserves_further_history
    (t L : Nat) (d : Nat → Nat)
    (history : TenFifteenNineEarlierHistory t L d) :
    TenFifteenNineFurtherHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := five_seven_nine_fourteen_earlier_preserves_growing_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem actual_ten_fifteen_nine_earlier_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,15,9,8]) :
    TenFifteenNineEarlierHistory t L d := by
  exact refine_ten_fifteen_nine_earlier_history t L d
    (actual_ten_fifteen_nine_further_history t L d hL hd hp)

def OneSevenFiveEighteenEarlierHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [1,7,5,18] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ n, OneSevenFiveGrowingPorts (columnSum e K) K n ∧
        wordPrefix (columnSum e K) 4 = [10,15,9,8] ∧ (K = 7 → n = 1) ∧
        TenFifteenNineEarlierHistory (t-1) K e

theorem refine_one_seven_five_eighteen_earlier_history
    (t L : Nat) (d : Nat → Nat)
    (history : OneSevenFiveEighteenFurtherHistory t L d) :
    OneSevenFiveEighteenEarlierHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter,hnext⟩ := history
  have hnext' := refine_ten_fifteen_nine_earlier_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter,hnext'⟩

theorem one_seven_five_eighteen_earlier_preserves_further_history
    (t L : Nat) (d : Nat → Nat)
    (history : OneSevenFiveEighteenEarlierHistory t L d) :
    OneSevenFiveEighteenFurtherHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter,hnext⟩ := history
  have hnext' := ten_fifteen_nine_earlier_preserves_further_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter,hnext'⟩

theorem actual_one_seven_five_eighteen_earlier_history
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,7,5,18]) :
    OneSevenFiveEighteenEarlierHistory t L d := by
  exact refine_one_seven_five_eighteen_earlier_history t L d
    (actual_one_seven_five_eighteen_further_history t L d hL hd hp)

def TwoFourteenEarlierIncomingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,14,11,17] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [1,7,5,18] ∧
      TwoFourteenNongrowingPorts (columnSum e K) K ∧
      OneSevenFiveEighteenEarlierHistory (t-1) K e

theorem refine_two_fourteen_earlier_incoming_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoFourteenFurtherIncomingHistory t L d) :
    TwoFourteenEarlierIncomingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := refine_one_seven_five_eighteen_earlier_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem two_fourteen_earlier_incoming_preserves_further_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoFourteenEarlierIncomingHistory t L d) :
    TwoFourteenFurtherIncomingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := one_seven_five_eighteen_earlier_preserves_further_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem actual_two_fourteen_earlier_incoming_history
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    TwoFourteenEarlierIncomingHistory t L d := by
  exact refine_two_fourteen_earlier_incoming_history t L d
    (actual_two_fourteen_further_incoming_history t L d hL hd hp)

#print axioms three_ten_plus_growing_source
#print axioms actual_three_ten_plus_growing_history
#print axioms actual_seven_one_plus_earlier_history
#print axioms actual_fourteen_two_earlier_history
#print axioms fourteen_two_earlier_width_six
#print axioms refine_five_seven_nine_fourteen_earlier_history
#print axioms five_seven_nine_fourteen_earlier_preserves_growing_history
#print axioms actual_five_seven_nine_fourteen_earlier_history
#print axioms refine_ten_fifteen_nine_earlier_history
#print axioms ten_fifteen_nine_earlier_preserves_further_history
#print axioms actual_ten_fifteen_nine_earlier_history
#print axioms refine_one_seven_five_eighteen_earlier_history
#print axioms one_seven_five_eighteen_earlier_preserves_further_history
#print axioms actual_one_seven_five_eighteen_earlier_history
#print axioms refine_two_fourteen_earlier_incoming_history
#print axioms two_fourteen_earlier_incoming_preserves_further_history
#print axioms actual_two_fourteen_earlier_incoming_history

end Actual196TwoFourteenOuterAncestry
