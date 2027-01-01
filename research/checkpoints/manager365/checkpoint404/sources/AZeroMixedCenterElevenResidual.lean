import P196.Direct196Overflow.AZeroMixedCenterActualClockObstruction
import P196.Foundations.LychrelDigitSums

/-!
Exact modulo11 consequence for the SAME original A mixed-center predecessor.
The universal eventual-divisibility theorem is reused. No new orbit, row model,
or invariant is constructed. Every term before the true center remains in the
residual, split into the known outer8/4, the complete neutral interval, and the
complete mixed interval. Residue2 is the retained center18 obligation.
-/
namespace Direct196Overflow.AZeroMixedCenterElevenResidual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow.AZeroFirstHighHeadEightRoute
open Direct196Overflow.AZeroFirstHighHPredecessor
open Direct196Overflow.AZeroMixedCenterActualClockObstruction

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroUniformFirstHigh
open Direct196Overflow.AZeroFirstHighCenterBoundary
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroHighZeroControl
open Direct196Overflow.AZeroTwelveHighTransfer
open Direct196Overflow.AZeroOneLowTransfer
open Direct196Overflow.AZeroInitialZeroFirstHit

set_option autoImplicit false
set_option Elab.async false

/-- The decimal alternating weight modulo11: 10 is -1. -/
def elevenWeight (i : Nat) : Nat := if i%2=0 then 1 else 10

private theorem ten_power_eleven (i : Nat) :
    10^i%11=elevenWeight i := by
  have raw := congrArg (fun x : Nat => x%11) (AstraModular.ten_pow_mod99 i)
  have reduced : 10^i%11=(if i%2=0 then 1 else 10)%11 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] using raw
  by_cases even : i%2=0 <;> simpa [elevenWeight,even] using reduced

/-- Exact split of the existing decimal value; no digit restriction is needed. -/
private theorem value_split_at (q : Nat → Nat) (a b : Nat) :
    value q (a+b)=value q a+10^a*value (fun i => q (a+i)) b := by
  induction b with
  | zero => simp [value]
  | succ b ih =>
    rw [show a+(b+1)=(a+b)+1 by omega]
    simp only [value,ih,Nat.pow_add,Nat.mul_add]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_assoc]

/-- All reflected digits are included. At odd width each reflected pair has
the same alternating sign; the true center contributes only its single digit. -/
private theorem odd_folded_value_eleven (p : Nat → Nat) (k : Nat) :
    value p (2*k+1)%11=
      (value (columnSum p (2*k+1)) k+p k*10^k)%11 := by
  have tailEq :
      value (fun i => p (k+1+i)) k=
        value (reflected (reflected p (2*k+1)) k) k := by
    apply value_congr
    intro i hi
    simp only [reflected]
    congr 1
    omega
  have tailMod :
      value (fun i => p (k+1+i)) k%11=
        ((if k%2=0 then 10 else 1)*value (reflected p (2*k+1)) k)%11 := by
    rw [tailEq]
    have raw := congrArg (fun x : Nat => x%11)
      (AstraModular.reflected_mod99 (reflected p (2*k+1)) k)
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] using raw
  have split := value_split_at p (k+1) k
  rw [show k+1+k=2*k+1 by omega] at split
  have paired : value (columnSum p (2*k+1)) k=
      value p k+value (reflected p (2*k+1)) k :=
    value_add p (reflected p (2*k+1)) k
  have low : value p (k+1)=value p k+p k*10^k := rfl
  rw [split,low,paired]
  by_cases even : k%2=0
  · have nextOdd : (k+1)%2≠0 := by omega
    simp only [Nat.add_mod,Nat.mul_mod,tailMod,ten_power_eleven,
      elevenWeight,even,nextOdd,if_pos,if_neg,Nat.reduceMod,
      Nat.one_mul,Nat.mul_one,Nat.mod_mod]
    omega
  · have nextEven : (k+1)%2=0 := by omega
    simp only [Nat.add_mod,Nat.mul_mod,tailMod,ten_power_eleven,
      elevenWeight,even,nextEven,if_pos,if_neg,Nat.reduceMod,
      Nat.one_mul,Nat.mul_one,Nat.mod_mod]
    omega

/-- The complete left-half alternating residue, oriented toward the center. -/
def CenterElevenResidue (q : Nat → Nat) (k : Nat) : Nat :=
  (elevenWeight k*value q k)%11

/-- Every neutral and mixed coefficient is retained. The constant4 is
the exact outer8/4 contribution 8-4 modulo11. -/
def SplitElevenResidue (q : Nat → Nat) (m k : Nat) : Nat :=
  (elevenWeight k*
    (4+value (fun i => q (2+i)) (m+1)+
      elevenWeight (m+3)*
        value (fun i => q (m+3+i)) (k-(m+3))))%11

private theorem exact_split_residue
    (q : Nat → Nat) (m k : Nat) (room : m+3≤k)
    (head : q 0=8) (second : q 1=4) :
    CenterElevenResidue q k=SplitElevenResidue q m k := by
  have boundary := value_split_at q 2 (m+1)
  rw [show 2+(m+1)=m+3 by omega] at boundary
  have firstTwo : value q 2=48 := by simp [value,head,second]
  rw [firstTwo] at boundary
  change value q (m+3)=48+100*value (fun i => q (2+i)) (m+1) at boundary
  have tail := value_split_at q (m+3) (k-(m+3))
  rw [show m+3+(k-(m+3))=k by omega] at tail
  rw [boundary] at tail
  unfold CenterElevenResidue SplitElevenResidue
  rw [tail]
  by_cases outerParity : k%2=0 <;>
    by_cases splitParity : (m+3)%2=0 <;>
    simp only [Nat.add_mod,Nat.mul_mod,ten_power_eleven,elevenWeight,
      outerParity,splitParity,if_pos,if_neg,Nat.reduceMod,
      Nat.one_mul,Nat.mul_one,Nat.mod_mod] <;> omega

private theorem center_residue_modes
    (a k bit : Nat) (bounded : bit≤1)
    (zero : (a+(4+5*bit)*10^k)%11=0) :
    (bit=0 ∧ (elevenWeight k*a)%11=7) ∨
    (bit=1 ∧ (elevenWeight k*a)%11=2) := by
  have bits : bit=0 ∨ bit=1 := by omega
  rcases bits with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    change (a+4*10^k)%11=0 at zero
    by_cases even : k%2=0 <;>
      simp only [Nat.add_mod,Nat.mul_mod,ten_power_eleven,elevenWeight,
        even,if_pos,if_neg,Nat.reduceMod,
        Nat.one_mul,Nat.mul_one,Nat.mod_mod] at zero ⊢ <;> omega
  · right
    refine ⟨rfl,?_⟩
    change (a+9*10^k)%11=0 at zero
    by_cases even : k%2=0 <;>
      simp only [Nat.add_mod,Nat.mul_mod,ten_power_eleven,elevenWeight,
        even,if_pos,if_neg,Nat.reduceMod,
        Nat.one_mul,Nat.mul_one,Nat.mod_mod] at zero ⊢ <;> omega

/-- Complete actual-premise result. The two residues retain the original
center alternatives; neither residue is assumed impossible. -/
def OriginalMixedElevenAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  ClockedMixedCenterAt t L m k d e f g h p ∧
  orbit 196 (t-5)%11=0 ∧
  (L-1)-1=2*k+1 ∧
  p k=4+5*carry (columnSum p ((L-1)-1)) (k+1) ∧
  CenterElevenResidue (columnSum p ((L-1)-1)) k=
    SplitElevenResidue (columnSum p ((L-1)-1)) m k ∧
  (carry (columnSum p ((L-1)-1)) (k+1)=0 ↔
    SplitElevenResidue (columnSum p ((L-1)-1)) m k=7) ∧
  (carry (columnSum p ((L-1)-1)) (k+1)=1 ↔
    SplitElevenResidue (columnSum p ((L-1)-1)) m k=2) ∧
  ((carry (columnSum p ((L-1)-1)) (k+1)=0 ∧
    columnSum p ((L-1)-1) k=8 ∧
    SplitElevenResidue (columnSum p ((L-1)-1)) m k=7) ∨
   (carry (columnSum p ((L-1)-1)) (k+1)=1 ∧
    columnSum p ((L-1)-1) k=18 ∧
    SplitElevenResidue (columnSum p ((L-1)-1)) m k=2))

theorem actual_mixed_center_eleven
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedElevenAt t L m k d e f g h p := by
  have clocked := actual_mixed_center_clocks t L m k d e f g h p given
  have late : 100≤t-5 := clocked.2.2.1
  have actualMod := AstraModular.orbit_mod11_eq_zero_of_six_le
    196 (t-5) (by decide) (by omega)
  have pCan : Canonical (orbit 196 (t-5)) p ((L-1)-1) := given.older.1
  obtain ⟨centerWidth,pAd,pEnd,pMap,pAccept,pTerminal,inlet,bitBound,
    centerValue,rest⟩ := given.gap.1
  have width : (L-1)-1=2*k+1 := by omega
  have reflectedCenter : ((L-1)-1)-1-k=k := by omega
  have digitCenter : p k=4+5*carry (columnSum p ((L-1)-1)) (k+1) := by
    have sameCenter := centerValue
    change p k+p (((L-1)-1)-1-k)=
      8+10*carry (columnSum p ((L-1)-1)) (k+1) at sameCenter
    rw [reflectedCenter] at sameCenter
    omega
  have fullValue : value p ((L-1)-1)%11=0 := by
    rw [pCan.2.2.2]
    exact actualMod
  have fold := odd_folded_value_eleven p k
  rw [←width] at fold
  rw [fold,digitCenter] at fullValue
  have modes := center_residue_modes
    (value (columnSum p ((L-1)-1)) k) k
    (carry (columnSum p ((L-1)-1)) (k+1)) bitBound fullValue
  have startRoom : m+6≤k := given.gap.2.1
  have head : columnSum p ((L-1)-1) 0=8 := given.neutral.2.1
  have second : columnSum p ((L-1)-1) 1=4 := given.neutral.2.2.1
  have split := exact_split_residue (columnSum p ((L-1)-1))
    m k (by omega) head second
  change
    (carry (columnSum p ((L-1)-1)) (k+1)=0 ∧
      CenterElevenResidue (columnSum p ((L-1)-1)) k=7) ∨
    (carry (columnSum p ((L-1)-1)) (k+1)=1 ∧
      CenterElevenResidue (columnSum p ((L-1)-1)) k=2) at modes
  rw [split] at modes
  refine ⟨clocked,actualMod,width,digitCenter,split,?_,?_,?_⟩
  · rcases modes with ⟨bit,residue⟩ | ⟨bit,residue⟩ <;>
      constructor <;> intro h <;> omega
  · rcases modes with ⟨bit,residue⟩ | ⟨bit,residue⟩ <;>
      constructor <;> intro h <;> omega
  · rcases modes with ⟨bit,residue⟩ | ⟨bit,residue⟩
    · left
      exact ⟨bit,by omega,residue⟩
    · right
      exact ⟨bit,by omega,residue⟩


/-- Literal original seven inputs and the whole 23c endpoint remain first.
The additional modulo11 test consumes only the supplied original witness. -/
theorem actual_first_hit_mixed_center_eleven
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    (((((((((((((((AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
      (∀ (m : Nat) (e f : Nat → Nat), L = 2*m+13 →
        Canonical (orbit 196 (t-1)) e L →
        Canonical (orbit 196 (t-2)) f (L-1) →
        carry (columnSum e L) L = 0 →
        carry (columnSum f (L-1)) (L-1) = 1 →
        wordPrefix (columnSum e L) (m+5) = ZeroGapA.source m 10 →
        wordPrefix (columnSum f (L-1)) (m+5) =
          ZeroGapASecond.join [14,14,0] m 0 [14,14] →
        AZeroThirteenSameHistory.ThirteenBoundaryData t m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat), 2*m+13≤L →
      Canonical (orbit 196 (t-1)) e L →
      Canonical (orbit 196 (t-2)) f (L-1) →
      carry (columnSum e L) L=0 →
      carry (columnSum f (L-1)) (L-1)=1 →
      wordPrefix (columnSum e L) (m+5)=ZeroGapA.source m 10 →
      wordPrefix (columnSum f (L-1)) (m+5)=
        ZeroGapASecond.join [14,14,0] m 0 [14,14] →
      ActualResetSuffixData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      ActualResetSuffixData t L m d e f → ResolvedResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      ResolvedResetData t L m d e f → HighCenterResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighCenterResetData t L m d e f → CompletedLowNineData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      CompletedLowNineData t L m d e f → HighSevenResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighSevenResetData t L m d e f → HighZeroResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighZeroResetData t L m d e f → TwelveResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      TwelveResetData t L m d e f → OneResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      OneResetData t L m d e f → FirstHitOneResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      FirstHitOneResetData t L m d e f → FirstHighResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      FirstHighResetData t L m d e f → FirstHighPostResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      FirstHighPostResetData t L m d e f → FirstHighHPreviousData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      FirstHighHPreviousData t L m d e f → FirstHighHRouteData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat), 2*m+13≤L →
      Canonical (orbit 196 (t-1)) e L →
      Canonical (orbit 196 (t-2)) f (L-1) →
      carry (columnSum e L) L=0 →
      carry (columnSum f (L-1)) (L-1)=1 →
      wordPrefix (columnSum e L) (m+5)=ZeroGapA.source m 10 →
      wordPrefix (columnSum f (L-1)) (m+5)=
        ZeroGapASecond.join [14,14,0] m 0 [14,14] →
      FirstHighHRouteData t L m d e f ∧
      ∃ g h p : Nat → Nat,
        SelectedResetHistory t (L-1) m f g h ∧
        SuffixOutcome (L-1) (m+5) (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
        FirstHighPostAt (L-1) (m+6) (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
        HPreviousHistory t (L-1) h p ∧
        HeadEightRouteAt (L-1) m (columnSum p ((L-1)-1)) ∧
        columnSum h ((L-1)-1) (m+3)=16 ∧
        (∀ k : Nat,
          FirstHighEvenCenterAt (L-1) k (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L) →
          ClockedMixedCenterAt t L m k d e f g h p ∧
          ¬ EarlierSameImageAt t ((L-1)-1) p))) ∧
    (∀ (m k : Nat) (e f g h p : Nat → Nat),
      OriginalMixedCenterAt t L m k d e f g h p →
      OriginalMixedElevenAt t L m k d e f g h p) := by
  have old := actual_first_hit_mixed_clock_obstruction t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m k e f g h p given
  exact actual_mixed_center_eleven t L m k d e f g h p given

end Direct196Overflow.AZeroMixedCenterElevenResidual
