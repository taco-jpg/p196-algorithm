import P196.UniformSixRelaxationProbe.First228Fields
import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

/-! The actual odd column step includes the source origin when the
same column remains at or above the next origin. At that boundary the
checked edge has zero growth, so its accepted digit formula applies at
index zero. Normalization is a separate bounded readout identity. -/
namespace UniformSixRelaxationProbe.First228OddBoundary
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem complemented_remainder (a b : Nat)
    (ha : a≤18) (hb : b≤1) :
    ((18-a)+(1-b))%10=9-(a+b)%10 := by
  have total : a+b≤19 := by omega
  have balance : ((18-a)+(1-b))+(a+b)=19 := by omega
  by_cases small : a+b<10
  · have first : ((18-a)+(1-b))%10+10=(18-a)+(1-b) := by omega
    have second : (a+b)%10=a+b := Nat.mod_eq_of_lt small
    omega
  · have first : ((18-a)+(1-b))%10=(18-a)+(1-b) :=
      Nat.mod_eq_of_lt (by omega)
    have second : (a+b)%10+10=a+b := by omega
    omega

private theorem normalized_odd_step (rotation a l h next : Nat)
    (ha : a≤18) (hl : l≤1) (hh : h≤1)
    (step : next=(a+l)%10+(a+h)%10) :
    normalizeCoefficient rotation next =
      (normalizeCoefficient rotation a+normalizeInlet rotation l)%10+
      (normalizeCoefficient rotation a+normalizeInlet rotation h)%10 := by
  by_cases even : rotation%2=0
  · simpa only [normalizeCoefficient,normalizeInlet,if_pos even] using step
  · simp only [normalizeCoefficient,normalizeInlet,if_neg even]
    rw [complemented_remainder a l ha hl,complemented_remainder a h ha hh]
    have lowRem : (a+l)%10<10 := Nat.mod_lt _ (by decide)
    have highRem : (a+h)%10<10 := Nat.mod_lt _ (by decide)
    omega

/-- The odd step on the actual First228 fields, including the source
origin provided the same column is still in the next actual junction. -/
theorem first228_odd_column_step
    (Q : Nat → List Nat) (hQ : First228 Q) (t k : Nat)
    (hodd : t%2=1) (hsource : origin t≤k)
    (htarget : origin (t+1)≤k) (hk : k<(Q 0).length) :
    Fields.column (edge228 Q) (t+1) k =
      (Fields.column (edge228 Q) t k+Fields.inlet (edge228 Q) t k)%10+
      (Fields.column (edge228 Q) t k+Fields.high (edge228 Q) t (k+1))%10 := by
  let E := edge228 Q
  let M := (Q 0).length
  have laws : Fields.Laws E M (t+2) :=
    First228Fields.first228_column_laws Q hQ (t+2)
  have ht0 : t<t+2 := by omega
  have ht1 : t+1<t+2 := by omega
  have hg : growth t=0 := by unfold growth; omega
  by_cases boundary : k=origin t
  · subst k
    have monotone : origin t≤origin (t+1) := by
      unfold origin displacement
      omega
    have same : origin (t+1)=origin t := by omega
    have checked : mwedgeOK 10 (E t)=true := all_time_original Q hQ t
    have actualGrowth :
        mwGam 10 (E t).B (E t).U (E t).J (E t).V (E t).C=0 := by
      have actual := N76CycleLift.actual_growth t (Q (t%228))
        (mwedgeOK_sound checked).1.boundJ
      exact actual.trans hg
    have trim : (E t).pJL=1 := by
      have shift := origin_step t
      rw [same] at shift
      change origin t+20*(E t).pJL=20+origin t at shift
      omega
    have sameOuterWidth : (E t).U2.length=(E t).U.length := by
      change (pieces (t+1)).U.length=(pieces t).U.length
      rw [outer_length,outer_length]
    have sourceNonempty : 0<(E t).J.length := by
      have width := laws.width t ht0
      dsimp only [M] at width
      omega
    have targetNonempty : 0<(E t).J2.length := by
      change 0<(E (t+1)).J.length
      have width := laws.width (t+1) ht1
      dsimp only [M] at width
      omega
    have digit := N76PhysicalBridge.checked_nextJ_digit checked trim sameOuterWidth
      0 sourceNonempty targetNonempty (by omega)
    have next : Fields.column E (t+1) (origin t)=(E t).J2.getD 0 0 := by
      change (E t).J2.getD (origin t-origin (t+1)) 0=(E t).J2.getD 0 0
      rw [same,Nat.sub_self]
    have highIndex : origin t+1-origin t=1 := by omega
    change Fields.column E (t+1) (origin t) =
      (Fields.column E t (origin t)+Fields.inlet E t (origin t))%10+
      (Fields.column E t (origin t)+Fields.high E t (origin t+1))%10
    rw [next]
    simpa only [actualGrowth,Nat.sub_self,lowDigit,highDigit,
      Fields.column,Fields.inlet,Fields.high,highIndex,Nat.zero_add] using digit
  · have interior : origin t+1≤k := by omega
    have step := Physical.column_step E laws t k ht0 hk interior htarget
    simpa only [hg,Nat.sub_zero] using step

/-- Fixed-rotation readout of the same actual odd step. No complemented
physical stream or additional origin margin is supplied or constructed. -/
theorem first228_normalized_odd_column_step
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t k : Nat)
    (hodd : t%2=1) (hsource : origin t≤k)
    (htarget : origin (t+1)≤k) (hk : k<(Q 0).length) :
    normalizeCoefficient rotation (Fields.column (edge228 Q) (t+1) k) =
      (normalizeCoefficient rotation (Fields.column (edge228 Q) t k)+
        normalizeInlet rotation (Fields.inlet (edge228 Q) t k))%10+
      (normalizeCoefficient rotation (Fields.column (edge228 Q) t k)+
        normalizeInlet rotation (Fields.high (edge228 Q) t (k+1)))%10 := by
  have step := first228_odd_column_step Q hQ t k hodd hsource htarget hk
  have laws := First228Fields.first228_column_laws Q hQ (t+1)
  have sourceBound := Physical.column_bound (edge228 Q) laws t k (by omega)
  have lowBound := Physical.inlet_bound (edge228 Q) laws t k (by omega)
  have highBound := Physical.high_bound (edge228 Q) laws t (k+1) (by omega)
  exact normalized_odd_step rotation _ _ _ _ sourceBound lowBound highBound step

#print axioms UniformSixRelaxationProbe.First228OddBoundary.first228_odd_column_step
#print axioms UniformSixRelaxationProbe.First228OddBoundary.first228_normalized_odd_column_step
end UniformSixRelaxationProbe.First228OddBoundary
