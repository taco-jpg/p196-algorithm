import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstRestrictions

/-!
The complete four-column shapes of the same growing predecessor of the
seven-family row. Original ports remain attached to that single actual source.
The ordinary interior cases and both source-nine/source-eighteen boundaries
are separate. Two private prefix utilities are exact attributed parent copies.
This source adds necessary shapes only; it makes no whole-branch exclusion
or realizability claim and invokes no inverse enumeration.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstShape

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingFirstPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortContinuation
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortBitRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingFirstBitRestriction
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortNongrowingFirstExclusion
open Actual196SevenHighIncomingGrowth
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstRestrictions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_four
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 4 = wordPrefix (columnSum d L) 4 := by
  rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega)]

/-- The plus-nine boundary on a supplied actual growing source retains
both the current reverse port and its genuine next reverse port. -/
theorem growing_actual_plus_nine_balance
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

/-- The minus-one boundary forces the source-nine arm and its actual
next reverse carry zero; the low outgoing carry remains one. -/
theorem growing_actual_minus_one_balance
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

/-- Complete four-column alternatives on the supplied growing source.
The source-nine boundary in the middle branch and the source-eighteen
boundary in the last branch retain their distinct low and reverse carries. -/
def SevenGrowingFullSource
    (u a b c : Nat) (q : Nat → Nat) (K x y z r : Nat) : Prop :=
  (a = 0 ∧ b = 1 ∧ (u = 14 ∨ c = 1) ∧
    wordPrefix q 4 =
      [16,4+9*x,3+9*y,(u-6+9*c)/2-3+9*z] ∧
    DecimalDigits.carry q 3 = y ∧ DecimalDigits.carry q 4 = z) ∨
  (a = 1 ∧ b = 0 ∧ c = 0 ∧
    ((u = 9 ∧ wordPrefix q 4 = [16,8+9*x,4+9*y,7+9*z] ∧
      DecimalDigits.carry q 3 = y ∧ DecimalDigits.carry q 4 = z) ∨
     (u = 14 ∧ wordPrefix q 4 = [16,8+9*x,4+9*y,9+9*z] ∧
      DecimalDigits.carry q 3 = y ∧ DecimalDigits.carry q 4 = z ∧
      (z = 0 → y = 0 ∧ r = 0)))) ∨
  (a = 1 ∧ b = 1 ∧ u = 14 ∧ c = 1 ∧
    y = 1 ∧ z = 0 ∧ r = 0 ∧
    wordPrefix q 4 = [16,8+9*x,18,9] ∧
    DecimalDigits.carry q 3 = 1 ∧ DecimalDigits.carry q 4 = 1)

/-- All three surviving original-bit cases are refined on the SAME q.
No free reverse carry is introduced at either terminal-nine boundary. -/
theorem seven_family_growing_source_shape
    (u a b c : Nat) (hu : u = 9 ∨ u = 14) (hc : c < 2)
    (q : Nat → Nat) (K x y z r : Nat)
    (hq : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (hrestr : SevenFamilyRestrictions u a b c)
    (hports : SevenGrowingActualPorts q K x y z r)
    (hzero : q 0 = 16) (hsecond : q 1 = 4+4*a+9*x) :
    SevenGrowingFullSource u a b c q K x y z r := by
  obtain ⟨hx,hy,_hz,_hr,_hlow1,hlow2,hhigh1,hhigh2,hhigh3,hhigh4,
    _hrev1,_hrev2,_hrev3⟩ := hports
  have hi2 : K-2+1 = K-1 := by omega
  have hi3 : K-3+1 = K-2 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = x := by
    simpa only [hi2] using hhigh1
  have hupper3 : DecimalDigits.carry q (K-3+1) = y := by
    simpa only [hi3] using hhigh2
  have hout2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have hout3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 2 = 10*a+2+5*b at hout2
  change nextColumns q K 3 = 10*(1-b)+(u-6+9*c-a)/2 at hout3
  rcases hrestr with ⟨ha0,hb1,huc⟩ | ⟨ha1,hrest⟩
  · subst a
    subst b
    obtain ⟨hsource2,hlow3⟩ := growing_actual_interior_balance q K 2 4 3 x
      hq (by decide) (by omega) ho (by decide) (by decide) hx
      (by change q 1 = 4+9*x; omega)
      hlow2 hupper2 (by omega)
    rw [hhigh2] at hsource2 hlow3
    have hD : 4 ≤ (u-6+9*c)/2 ∧ (u-6+9*c)/2 ≤ 8 := by
      rcases hu with hu9 | hu14 <;> omega
    obtain ⟨hsource3,hlow4⟩ := growing_actual_interior_balance q K 3 3
      ((u-6+9*c)/2-3) y hq (by decide) (by omega) ho
      (by omega) (by omega) hy hsource2 hlow3 hupper3 (by omega)
    rw [hhigh3] at hsource3 hlow4
    apply Or.inl
    refine ⟨rfl,rfl,huc,?_,hlow3,hlow4⟩
    rw [prefix_four,hzero,hsecond,hsource2,hsource3]
  · subst a
    rcases hrest with ⟨hb0,hc0⟩ | ⟨hb1,hu14,hc1⟩
    · subst b
      subst c
      obtain ⟨hsource2,hlow3⟩ := growing_actual_interior_balance q K 2 8 4 x
        hq (by decide) (by omega) ho (by decide) (by decide) hx
        (by change q 1 = 8+9*x; omega)
        hlow2 hupper2 (by omega)
      rw [hhigh2] at hsource2 hlow3
      apply Or.inr
      apply Or.inl
      refine ⟨rfl,rfl,rfl,?_⟩
      rcases hu with hu9 | hu14
      · subst u
        obtain ⟨hsource3,hlow4⟩ := growing_actual_interior_balance q K 3 4 7 y
          hq (by decide) (by omega) ho (by decide) (by decide) hy
          hsource2 hlow3 hupper3 (by omega)
        rw [hhigh3] at hsource3 hlow4
        apply Or.inl
        refine ⟨rfl,?_,hlow3,hlow4⟩
        rw [prefix_four,hzero,hsecond,hsource2,hsource3]
      · subst u
        obtain ⟨hsource3,hlow4,hterminal⟩ := growing_actual_plus_nine_balance
          q K 3 4 y hq (by decide) (by omega) ho hy
          hsource2 hlow3 hupper3 (by omega)
        rw [hhigh3] at hsource3 hlow4
        have hlast : z = 0 → y = 0 ∧ r = 0 := by
          simpa only [hhigh3,hi4,hhigh4] using hterminal
        apply Or.inr
        refine ⟨rfl,?_,hlow3,hlow4,hlast⟩
        rw [prefix_four,hzero,hsecond,hsource2,hsource3]
    · subst b
      subst u
      subst c
      obtain ⟨hsource2,hlow3,_hterminal2⟩ := growing_actual_plus_nine_balance
        q K 2 8 x hq (by decide) (by omega) ho hx
        (by change q 1 = 8+9*x; omega)
        hlow2 hupper2 (by omega)
      rw [hhigh2] at hsource2 hlow3
      obtain ⟨hyone,hzactual,hsource3,hlow4,hractual⟩ :=
        growing_actual_minus_one_balance q K 3 9 y hq
          (by decide) (by omega) ho (by decide) hy
          hsource2 hlow3 hupper3 (by omega)
      have hzzero : z = 0 := by simpa only [hhigh3] using hzactual
      have hrzero : r = 0 := by simpa only [hi4,hhigh4] using hractual
      have hsource2' : q 2 = 18 := by omega
      have hlow3' : DecimalDigits.carry q 3 = 1 := by omega
      apply Or.inr
      apply Or.inr
      refine ⟨rfl,rfl,rfl,rfl,hyone,hzzero,hrzero,?_,hlow3',hlow4⟩
      rw [prefix_four,hzero,hsecond,hsource2',hsource3]

/-- Strengthening retains the existing growing witness, every original
port and the identical older nongrowing witness. -/
def SevenFamilyFullGrowingTwoStepHistory
    (u a b c t L : Nat) (d : Nat → Nat) : Prop :=
  SevenFamilyRestrictions u a b c ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      ∃ x y z r, SevenGrowingActualPorts (columnSum e K) K x y z r ∧
        columnSum e K 0 = 16 ∧ columnSum e K 1 = 4+4*a+9*x ∧
        SevenGrowingFullSource u a b c (columnSum e K) K x y z r ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0

/-- No predecessor is chosen again in this refinement. -/
theorem refine_seven_family_full_growing_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyFullGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,
    f,H,hf,hH,hfwidth,hfcols,hfo⟩ := history
  have hLfive := seven_family_width L u a b c (columnSum d L)
    hL hu ha hb hc (canonical_admissible _ _ _ hd) hp
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d hL hcols).trans hp
  have hshape := seven_family_growing_source_shape u a b c hu hc q K x y z r
    hq (by omega) ho hip hrestr hports hzero hsecond
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    f,H,hf,hH,hfwidth,hfcols,hfo⟩

/-- The complete prior history is a direct projection of the strengthened one. -/
theorem full_family_growing_history_preserves_previous
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyFullGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,_hshape,
    f,H,hf,hH,hfwidth,hfcols,hfo⟩ := history
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,
    f,H,hf,hH,hfwidth,hfcols,hfo⟩

/-- The actual family inherits the fully constrained growing source. -/
theorem actual_seven_family_full_growing_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyFullGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_full_growing_history t L u a b c d hL hu ha hb hc hd hp
  exact actual_seven_family_growing_two_step_history t L u a b c d ht hL
    hu ha hb hc hd hp


def FullGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
  (u = 9 ∨ u = 14) ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      ∃ a b c r, FourColumnGrowingPorts (columnSum e K) K a b c r (u-6) ∧
        wordPrefix (columnSum e K) 4 = [15,2+9*a,6+9*b,u-6+9*c] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          wordPrefix (columnSum f H) 4 =
            [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2] ∧
          SevenFamilyFullGrowingTwoStepHistory u a b c (t-2) H f

/-- The same f,H in the retained two-step history receives the shape constraint. -/
theorem refine_six_eight_eight_full_growing_history
    (t L u : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (history : RestrictedGrowingFirstSixEightEightHistory u t L d) :
    FullGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_full_growing_history (t-2) H u a b c f
    (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

/-- Projection preserves both u alternatives and their complete same-row histories. -/
theorem full_six_eight_eight_history_preserves_previous
    (u t L : Nat) (d : Nat → Nat)
    (history : FullGrowingFirstSixEightEightHistory u t L d) :
    RestrictedGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := full_family_growing_history_preserves_previous
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

/-- No additional age is needed to strengthen the established actual history. -/
theorem actual_six_eight_eight_full_growing_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    FullGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_full_growing_history t L u d hLfive
  exact actual_six_eight_eight_growing_restricted_history t L u d ht hL hu hd hp


def FullGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 4 = [7,1,11,15+w] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      wordPrefix (columnSum f H) 4 = [3,10,15,7] ∧
      ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J+1 = H ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        DecimalDigits.carry (columnSum g J) J = 1 ∧
        ∃ p, p < 2 ∧ wordPrefix (columnSum g J) 4 = [12,7+9*p,17,9] ∧
          DecimalDigits.carry (columnSum g J) 3 = 1 ∧
          DecimalDigits.carry (columnSum g J) 4 = 1 ∧
          DecimalDigits.carry (columnSum g J) (J-3) = 0 ∧
          DecimalDigits.carry (columnSum g J) (J-4) = 0 ∧ p = 1 ∧
          ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
            nextWidth (columnSum h N) N = J ∧
            (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
            DecimalDigits.carry (columnSum h N) N = 0 ∧
            ∃ u, (u = 9 ∨ u = 14) ∧
              wordPrefix (columnSum h N) 4 = [6,8,8,u] ∧
              DecimalDigits.carry (columnSum h N) 3 = 0 ∧
              DecimalDigits.carry (columnSum h N) (N-3) = 1 ∧
              DecimalDigits.carry (columnSum h N) (N-4) = 1 ∧
              ((u = 9 ∧ DecimalDigits.carry (columnSum h N) 4 = 0) ∨
               (u = 14 ∧ DecimalDigits.carry (columnSum h N) 4 = 1)) ∧
              FullGrowingFirstSixEightEightHistory u (t-4) N h

theorem refine_terminal_full_growing_history
    (w t L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (history : RestrictedGrowingFirstTerminalEightStepHistory w t L d) :
    FullGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_full_growing_history (t-4) N u h
    hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_full_growing_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    FullGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_full_growing_history w t L d hLfive
  exact actual_terminal_growing_restricted_history t L w d ht hL hw hd hp

def FullGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ FullGrowingFirstTerminalEightStepHistory w t L d

theorem refine_terminal_branch_full_growing_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : RestrictedGrowingFirstTerminalBranchHistory v w c t L d) :
    FullGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_full_growing_history w t L d hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_full_growing_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    FullGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_full_growing_history v w c t L d hw hL hd
  exact actual_both_ports_growing_restricted_terminal_history v w c t L d
    hw ht hL hd hs

def FullGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      a+b+c+v+w ≤ 4 ∧
      wordPrefix (columnSum e K) 4 =
        [2,11+3*a,15*(1-a)+2*b,
          10*((10*(1-a)+(3+v+9*b)/2-1)%2)+
            (10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2-(1-a))/2]) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 1 ∧ b = 1 ∧ FullGrowingFirstTerminalBranchHistory v w c (t-1) K e))

theorem refine_nongrowing_branch_full_growing_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (hL : 5 ≤ L)
    (history : RestrictedGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    FullGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_full_growing_history v w c (t-1) K e
      hw (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_full_growing_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 11 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    FullGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_full_growing_history a b c v w t L d hw hLfive
  exact actual_five_three_plus_growing_restricted_history a b c v w t L d
    ha hb hc hv hw ht hL hd hp

def FullGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      FullGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

theorem refine_next_full_growing_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (hL : 4 ≤ L)
    (history : RestrictedGrowingFirstTerminalNextHistory a b c v w t L d) :
    FullGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_full_growing_history a b c v w (t-1) K e
      hw hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

def FullGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 5 = [5,1,10,3+5*r,12+5*z-10*r] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      wordPrefix (columnSum f H) 5 = [2,10,14,11+2*r,5+5*r+3*z] ∧
      ∃ g J, Canonical (orbit 196 (t-3)) g J ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        ((DecimalDigits.carry (columnSum g J) J = 1 ∧ J+1 = H ∧
          ∃ v w k, v < 2 ∧ w < 2 ∧ k < 2 ∧
            wordPrefix (columnSum g J) 5 =
              [11,8,6+9*v,5+2*r+9*w,3*r+3*z+9*k] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 0 ∧
              wordPrefix (columnSum h N) 4 = [5,14,2+5*v,12+r+5*w-10*v] ∧
              r+w ≤ 1+v ∧
              ∃ i P, Canonical (orbit 196 (t-5)) i P ∧ P = N ∧
                nextWidth (columnSum i P) P = N ∧
                (∀ a, a < N → nextColumns (columnSum i P) P a = columnSum h N a) ∧
                DecimalDigits.carry (columnSum i P) P = 0 ∧
                wordPrefix (columnSum i P) 4 =
                  [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2] ∧
                ∃ j Q, Canonical (orbit 196 (t-6)) j Q ∧ Q = P ∧
                  nextWidth (columnSum j Q) Q = P ∧
                  (∀ a, a < P → nextColumns (columnSum j Q) Q a = columnSum i P a) ∧
                  DecimalDigits.carry (columnSum j Q) Q = 0 ∧
                  wordPrefix (columnSum j Q) 4 = [1,8,10+v,7+3*v+w] ∧
                  ∃ l R, Canonical (orbit 196 (t-7)) l R ∧ R+1 = Q ∧
                    nextWidth (columnSum l R) R = Q ∧
                    (∀ a, a < Q → nextColumns (columnSum l R) R a = columnSum j Q a) ∧
                    DecimalDigits.carry (columnSum l R) R = 1 ∧
                    ∃ a b c, a < 2 ∧ b < 2 ∧ c < 2 ∧
                      wordPrefix (columnSum l R) 4 =
                        [10,7+9*a,3+v+9*b,4+2*v+w+9*c] ∧
                      FullGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_third_full_growing_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (hL : 6 ≤ L)
    (history : RestrictedGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    FullGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · obtain ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hprevious⟩ := hG
    have hR : 4 ≤ R := by omega
    have hnext := refine_next_full_growing_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_full_growing_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 19 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    FullGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_full_growing_history t L d r z hL
  exact actual_zero_ports_third_growing_restricted_history t L d r z
    ht hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_full_growing_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 23 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,13,8,10,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1 ∧
        GrowingSources 0 (wordPrefix (columnSum e K) 5)) ∨
       (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        wordPrefix (columnSum e K) 5 = [4,16,13,14,14] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          wordPrefix (columnSum f H) 5 = [2,8,6,17,6] ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
            nextWidth (columnSum g J) J = H ∧
            (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
            DecimalDigits.carry (columnSum g J) J = 0 ∧
            wordPrefix (columnSum g J) 5 = [1,4,3,8,13] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N+1 = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 1 ∧
              (∃ r z, r ≤ 1 ∧ z ≤ 1 ∧
                wordPrefix (columnSum h N) 5 = [10,3,0,8+9*r,5+9*z] ∧
                FullGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_restricted_history t L d
      ht hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_full_growing_history (t-4) N h r z
      (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms growing_actual_plus_nine_balance
#print axioms growing_actual_minus_one_balance
#print axioms seven_family_growing_source_shape
#print axioms refine_seven_family_full_growing_history
#print axioms full_family_growing_history_preserves_previous
#print axioms actual_seven_family_full_growing_history
#print axioms refine_six_eight_eight_full_growing_history
#print axioms full_six_eight_eight_history_preserves_previous
#print axioms actual_six_eight_eight_full_growing_history
#print axioms refine_terminal_full_growing_history
#print axioms actual_terminal_full_growing_history
#print axioms refine_terminal_branch_full_growing_history
#print axioms actual_both_ports_full_growing_terminal_history
#print axioms refine_nongrowing_branch_full_growing_history
#print axioms actual_five_three_plus_full_growing_history
#print axioms refine_next_full_growing_history
#print axioms refine_third_full_growing_history
#print axioms actual_zero_ports_third_full_growing_history
#print axioms actual_nine_thirteen_bzero_third_full_growing_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstShape
