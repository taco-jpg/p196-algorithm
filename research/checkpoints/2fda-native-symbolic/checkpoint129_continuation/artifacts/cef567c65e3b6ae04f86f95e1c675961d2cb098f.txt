import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortNongrowingFirstExclusion
import P196.Actual196SevenHighIncomingGrowth

/-!
Necessary restrictions on the growing predecessor of the surviving seven-column
head family. Every source bit, genuine reverse port, canonical row and full
pointwise forward map is retained until an explicit theorem restricts it.
Four private structural utilities are exact attributed parent copies.
The scalar plus-nine boundary uses the complete ordinary Nat division identity.
No finite inverse evaluation or proof execution is part of this source package.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstRestrictions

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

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

private theorem growing_four_frame
    (v a b c : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [v,a,b,c]) :
    q 0 = v+9 ∧
      OverflowTail [a,b,c] (segment q 1 3) (v+9) 1 1 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = v+9 := by
    simpa only [overflowFirst,if_pos hv9] using heq.symm
  have hport : SevenColumn.carry (v+9) 0 = 1 := by
    simp only [SevenColumn.carry]
    omega
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [a,b,c] at hrest
  rw [hrest,hzero,hport] at htail
  exact ⟨hzero,htail⟩



/-- A plus-nine output retains the genuine next reverse carry, including source nine. -/
theorem growing_plus_nine_balance (A p a z r : Nat)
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

/-- Only the listed original source-bit combinations survive this growing step. -/
def SevenFamilyRestrictions (u a b c : Nat) : Prop :=
  (a = 0 ∧ b = 1 ∧ (u = 14 ∨ c = 1)) ∨
    (a = 1 ∧ ((b = 0 ∧ c = 0) ∨
      (b = 1 ∧ u = 14 ∧ c = 1)))

theorem seven_family_growing_restrictions
    (u a b c : Nat) (hu : u = 9 ∨ u = 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (s : List Nat)
    (h : OverflowTail
      [11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2] s 16 1 1) :
    SevenFamilyRestrictions u a b c := by
  obtain ⟨s1,z1,r1,_hs1,hs1,hz1,hy1,hv1,ht1⟩ := overflow_uncons h
  obtain ⟨s2,z2,r2,_hs2,hs2,hz2,hy2,hv2,ht2⟩ := overflow_uncons ht1
  obtain ⟨s3,z3,_r3,_hs3,_hs3bound,hz3,hy3,hv3,_ht3⟩ := overflow_uncons ht2
  have hv1' : 7+(4+4*a) =
      lowDigit s1 1 + lowDigit (7+9*1) z1 := by
    omega
  obtain ⟨he1,hl1⟩ := growing_source_balance 7 (4+4*a) 1 s1 z1 z2
    (by omega) (by omega) (by decide) hs1 hz1 hz2 hy1 hv1' hy2
  rw [hl1] at hv2 hv3
  rw [he1] at hy2 hv2
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl
  · have hbound := growing_output_bounds 4 z1 (2+5*b) s2 z2
      hz1 hz2 hy2 hv2
    have hb1 : b = 1 := by omega
    subst b
    obtain ⟨he2,hl2⟩ := growing_source_balance 4 3 z1 s2 z2 z3
      (by decide) (by decide) hz1 hs2 hz2 hz3 hy2 hv2 hy3
    rw [hl2,he2] at hv3
    rw [he2] at hy3
    have hlast := growing_output_bounds 3 z2
      (10*(1-1)+(u-6+9*c-0)/2) s3 z3 hz2 hz3 hy3 hv3
    apply Or.inl
    refine ⟨rfl,rfl,?_⟩
    rcases hu with hu9 | hu14
    · have hc1 : c = 1 := by omega
      exact Or.inr hc1
    · exact Or.inl hu14
  · have hb' : b = 0 ∨ b = 1 := by omega
    rcases hb' with rfl | rfl
    · obtain ⟨he2,hl2⟩ := growing_source_balance 8 4 z1 s2 z2 z3
        (by decide) (by decide) hz1 hs2 hz2 hz3 hy2 hv2 hy3
      rw [hl2,he2] at hv3
      rw [he2] at hy3
      have hlast := growing_output_bounds 4 z2
        (10*(1-0)+(u-6+9*c-1)/2) s3 z3 hz2 hz3 hy3 hv3
      have hc0 : c = 0 := by
        rcases hu with hu9 | hu14 <;> omega
      exact Or.inr ⟨rfl,Or.inl ⟨rfl,hc0⟩⟩
    · obtain ⟨he2,hl2,_hterminal⟩ :=
        growing_plus_nine_balance 8 z1 s2 z2 z3 hz1 hs2 hz2 hz3 hy2 hv2 hy3
      rw [hl2,he2] at hv3
      rw [he2] at hy3
      have hlast := growing_output_bounds 9 z2
        (10*(1-1)+(u-6+9*c-1)/2) s3 z3 hz2 hz3 hy3 hv3
      have hu14 : u = 14 := by
        rcases hu with hu9 | hu14 <;> omega
      have hc1 : c = 1 := by omega
      exact Or.inr ⟨rfl,Or.inr ⟨rfl,hu14,hc1⟩⟩

theorem seven_family_fourth_not_seven
    (u a b c : Nat) (hu : u = 9 ∨ u = 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    10*(1-b)+(u-6+9*c-a)/2 ≠ 7 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hu with hu9 | hu14 <;>
    rcases hb' with hb0 | hb1 <;> omega

theorem seven_family_width
    (L u a b c : Nat) (q : Nat → Nat)
    (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hq : Admissible L q)
    (hp : wordPrefix q 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    5 ≤ L := by
  have h0 := congrArg (fun s : List Nat => s.headD 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = 7 at h0
  change q 3 = 10*(1-b)+(u-6+9*c-a)/2 at h3
  have hneq := seven_family_fourth_not_seven u a b c hu ha hb hc
  by_cases hfour : L = 4
  · have hsym := hq.2.2.2.1 0 (by omega)
    rw [hfour] at hsym
    change q 0 = q 3 at hsym
    rw [h0,h3] at hsym
    omega
  · omega


/-- These are actual ports of one supplied source row, not independent binary choices. -/
def SevenGrowingActualPorts
    (q : Nat → Nat) (K x y z r : Nat) : Prop :=
  x < 2 ∧ y < 2 ∧ z < 2 ∧ r < 2 ∧
    DecimalDigits.carry q 1 = 1 ∧
    DecimalDigits.carry q 2 = x ∧
    DecimalDigits.carry q (K-1) = x ∧
    DecimalDigits.carry q (K-2) = y ∧
    DecimalDigits.carry q (K-3) = z ∧
    DecimalDigits.carry q (K-4) = r ∧
    SevenColumn.carry (q 1) y = x ∧
    SevenColumn.carry (q 2) z = y ∧
    SevenColumn.carry (q 3) r = z

theorem seven_family_growing_actual_ports
    (u a b c : Nat) (hu : u = 9 ∨ u = 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (q : Nat → Nat) (K : Nat)
    (hq : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyRestrictions u a b c ∧
      ∃ x y z r, SevenGrowingActualPorts q K x y z r ∧
        q 0 = 16 ∧ q 1 = 4+4*a+9*x := by
  obtain ⟨hzero,htail⟩ := growing_four_frame 7 (11+4*a) (10*a+2+5*b)
    (10*(1-b)+(u-6+9*c-a)/2) (by decide) (by decide) q K hq hK ho hp
  have hrestr := seven_family_growing_restrictions u a b c hu ha hb hc _ htail
  have hx := DecimalDigits.carry_bounded q K hq.2.2.1 (K-1) (by omega)
  have hy := DecimalDigits.carry_bounded q K hq.2.2.1 (K-2) (by omega)
  have hz := DecimalDigits.carry_bounded q K hq.2.2.1 (K-3) (by omega)
  have hr := DecimalDigits.carry_bounded q K hq.2.2.1 (K-4) (by omega)
  have hlow1 : DecimalDigits.carry q 1 = 1 := by
    change SevenColumn.carry (q 0) 0 = 1
    rw [hzero]
    decide
  have hprev : q (1-1) = 7+9*1 := hzero
  have hindex : K-1+1 = K := by omega
  have hupper : DecimalDigits.carry q (K-1+1) = 1 := by
    simpa only [hindex] using ho
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change nextColumns q K 1 = 11+4*a at h1
  have hout : nextColumns q K 1 = 7+(4+4*a) := by omega
  obtain ⟨hsource1,hlow2⟩ := growing_actual_interior_balance q K 1 7 (4+4*a) 1
    hq (by decide) (by omega) ho (by omega) (by omega) (by decide)
    hprev hlow1 hupper hout
  have hrev1 := (folded_carry_transition q K 1 (by omega) hq.2.2.2.1).2
  have hrev2 := (folded_carry_transition q K 2 (by omega) hq.2.2.2.1).2
  have hrev3 := (folded_carry_transition q K 3 (by omega) hq.2.2.2.1).2
  have hindex1 : K-1-1 = K-2 := by omega
  have hindex2 : K-1-2 = K-3 := by omega
  have hindex3 : K-1-3 = K-4 := by omega
  have hr1 : SevenColumn.carry (q 1) (DecimalDigits.carry q (K-2)) =
      DecimalDigits.carry q (K-1) := by
    simpa only [hindex1] using hrev1.symm
  have hr2 : SevenColumn.carry (q 2) (DecimalDigits.carry q (K-3)) =
      DecimalDigits.carry q (K-2) := by
    simpa only [hindex2] using hrev2.symm
  have hr3 : SevenColumn.carry (q 3) (DecimalDigits.carry q (K-4)) =
      DecimalDigits.carry q (K-3) := by
    simpa only [hindex3] using hrev3.symm
  refine ⟨hrestr,DecimalDigits.carry q (K-1),DecimalDigits.carry q (K-2),
    DecimalDigits.carry q (K-3),DecimalDigits.carry q (K-4),?_,hzero,hsource1⟩
  exact ⟨by omega,by omega,by omega,by omega,hlow1,hlow2,
    rfl,rfl,rfl,rfl,hr1,hr2,hr3⟩

/-- The next two genuine rows retain their full maps; head sixteen forces the second mode. -/
def SevenFamilyGrowingTwoStepHistory
    (u a b c t L : Nat) (d : Nat → Nat) : Prop :=
  SevenFamilyRestrictions u a b c ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      ∃ x y z r, SevenGrowingActualPorts (columnSum e K) K x y z r ∧
        columnSum e K 0 = 16 ∧ columnSum e K 1 = 4+4*a+9*x ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0

theorem actual_seven_family_growing_two_step_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyGrowingTwoStepHistory u a b c t L d := by
  have hLfive := seven_family_width L u a b c (columnSum d L)
    hL hu ha hb hc (canonical_admissible _ _ _ hd) hp
  have h0 := congrArg (fun s : List Nat => s.headD 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 11+4*a at h1
  obtain ⟨e,K,he,hwidth,hcols,ho,hKeq⟩ :=
    actual_seven_high_growing_predecessor t L d ht (by omega) hd h0 (by omega)
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K = 1 at ho
  have hip := (image_four q K L d hL hcols).trans hp
  obtain ⟨hrestr,x,y,z,r,hports,hzero,hsecond⟩ :=
    seven_family_growing_actual_ports u a b c hu ha hb hc q K hq (by omega) ho hip
  obtain ⟨f,H,hf,hfwidth,hfcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-1) K e (by omega) he
  have htime : t-1-1 = t-2 := by omega
  rw [htime] at hf
  let qf := columnSum f H
  have hfa : Admissible H qf := canonical_admissible _ _ _ hf
  change nextWidth qf H = K at hfwidth
  have hfhead := hfcols 0 (by omega)
  change nextColumns qf H 0 = q 0 at hfhead
  have hfo : DecimalDigits.carry qf H = 0 :=
    forward_head_gt_ten_nongrowing qf H hfa (by omega)
  have hHeq : H = K := by simpa [nextWidth,hfo] using hfwidth
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hKeq,
    x,y,z,r,hports,hzero,hsecond,f,H,hf,hHeq,hfwidth,hfcols,hfo⟩

theorem actual_seven_family_bit_restrictions
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyRestrictions u a b c :=
  (actual_seven_family_growing_two_step_history t L u a b c d
    ht hL hu ha hb hc hd hp).1

def RestrictedGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyGrowingTwoStepHistory u a b c (t-2) H f

theorem refine_six_eight_eight_growing_restricted_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 5 ≤ L)
    (history : GrowingFirstSixEightEightTwoStepHistory u t L d) :
    RestrictedGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF⟩ := history
  have hnext := actual_seven_family_growing_two_step_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem growing_restricted_history_preserves_original
    (u t L : Nat) (d : Nat → Nat)
    (history : RestrictedGrowingFirstSixEightEightHistory u t L d) :
    GrowingFirstSixEightEightTwoStepHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,_hnext⟩ := history
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF⟩

theorem actual_six_eight_eight_growing_restricted_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    RestrictedGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_growing_restricted_history t L u d ht hLfive
  exact actual_six_eight_eight_growing_first_history t L u d ht hL hu hd hp


def RestrictedGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              RestrictedGrowingFirstSixEightEightHistory u (t-4) N h


/-- Every earlier witness and both original carry4 alternatives survive the mode restriction. -/
theorem refine_terminal_growing_restricted_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 5 ≤ L)
    (history : GrowingFirstTerminalSixStepHistory w t L d) :
    RestrictedGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_growing_restricted_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_growing_restricted_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    RestrictedGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_growing_restricted_history w t L d ht hLfive
  exact actual_terminal_growing_first_history t L w d (by omega) hL hw hd hp

def RestrictedGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ RestrictedGrowingFirstTerminalEightStepHistory w t L d

theorem refine_terminal_branch_growing_restricted_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : GrowingFirstTerminalBranchGrowingHistory v w c t L d) :
    RestrictedGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_growing_restricted_history w t L d
    ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_growing_restricted_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    RestrictedGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_growing_restricted_history v w c t L d hw ht hL hd
  exact actual_both_ports_growing_first_terminal_history v w c t L d
    hw (by omega) hL hd hs

def RestrictedGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ RestrictedGrowingFirstTerminalBranchHistory v w c (t-1) K e))

theorem refine_nongrowing_branch_growing_restricted_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 11 ≤ t) (hL : 5 ≤ L)
    (history : GrowingFirstTerminalNongrowingBranchHistory a b c v w t L d) :
    RestrictedGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_growing_restricted_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_growing_restricted_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 11 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    RestrictedGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_growing_restricted_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_growing_first_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

def RestrictedGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      RestrictedGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

theorem refine_next_growing_restricted_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 12 ≤ t) (hL : 4 ≤ L)
    (history : GrowingFirstTerminalRefinedNextPredecessorHistory a b c v w t L d) :
    RestrictedGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_growing_restricted_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

def RestrictedGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      RestrictedGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))


theorem refine_third_growing_restricted_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 19 ≤ t) (hL : 6 ≤ L)
    (history : GrowingFirstTerminalZeroPortThirdGrowingNongrowingHistory t L d r z) :
    RestrictedGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_growing_restricted_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_growing_restricted_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 19 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    RestrictedGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_growing_restricted_history t L d r z ht hL
  exact actual_zero_ports_third_growing_growing_first_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_growing_restricted_history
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
                RestrictedGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_growing_first_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_restricted_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩


#print axioms growing_plus_nine_balance
#print axioms seven_family_growing_restrictions
#print axioms seven_family_fourth_not_seven
#print axioms seven_family_width
#print axioms seven_family_growing_actual_ports
#print axioms actual_seven_family_growing_two_step_history
#print axioms actual_seven_family_bit_restrictions
#print axioms refine_six_eight_eight_growing_restricted_history
#print axioms growing_restricted_history_preserves_original
#print axioms actual_six_eight_eight_growing_restricted_history
#print axioms refine_terminal_growing_restricted_history
#print axioms actual_terminal_growing_restricted_history
#print axioms refine_terminal_branch_growing_restricted_history
#print axioms actual_both_ports_growing_restricted_terminal_history
#print axioms refine_nongrowing_branch_growing_restricted_history
#print axioms actual_five_three_plus_growing_restricted_history
#print axioms refine_next_growing_restricted_history
#print axioms refine_third_growing_restricted_history
#print axioms actual_zero_ports_third_growing_restricted_history
#print axioms actual_nine_thirteen_bzero_third_growing_restricted_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstRestrictions
