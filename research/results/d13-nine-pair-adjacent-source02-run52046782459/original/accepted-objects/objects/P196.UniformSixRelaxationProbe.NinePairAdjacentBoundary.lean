import P196.UniformSixRelaxationProbe.NinePairDualBoundary
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

/-! An actual adjacent-port obstruction, including the moving origin.
The next nine coefficient is derived in the strict interior; at the
origin the checked first-cell transition uses the actual outer band.
The original physical laws and outer data are never complemented. -/
namespace UniformSixRelaxationProbe.NinePairAdjacentBoundary
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The accepted first-cell formula, attached to the actual even-time
First228 edge with its actual inlet and reverse carry. -/
theorem first228_even_boundary_formula
    (Q : Nat → List Nat) (hQ : First228 Q) (t : Nat)
    (heven : t%2=0) (hb : origin t<(Q 0).length) :
    Fields.column (edge228 Q) (t+1) (origin t) =
      (Fields.column (edge228 Q) t (origin t)+
        Fields.inlet (edge228 Q) t (origin t))%10 +
      (((edge228 Q) t).U.getD (((edge228 Q) t).U.length-1) 0+
        Fields.high (edge228 Q) t (origin t))%10 := by
  let E := edge228 Q
  let M := (Q 0).length
  have laws : Fields.Laws E M (t+2) :=
    First228Fields.first228_column_laws Q hQ (t+2)
  have ht0 : t<t+2 := by omega
  have ht1 : t+1<t+2 := by omega
  have hg : growth t=1 := by unfold growth; omega
  have hsame : origin (t+1)=origin t := NinePairBoundary.origin_even_next t heven
  have hE : mwedgeOK 10 (E t)=true := all_time_original Q hQ t
  have hgam : mwGam 10 (E t).B (E t).U (E t).J (E t).V (E t).C=1 := by
    have actual := N76CycleLift.actual_growth t (Q (t%228))
      (mwedgeOK_sound hE).1.boundJ
    exact actual.trans hg
  have hp : (E t).pJL=1 := by
    have shift := origin_step t
    rw [hsame] at shift
    change origin t+20*(E t).pJL=20+origin t at shift
    omega
  have hU : (E t).U2.length=(E t).U.length := by
    change (pieces (t+1)).U.length=(pieces t).U.length
    rw [outer_length,outer_length]
  have hJ : 0<(E t).J.length := by
    have width := laws.width t ht0
    dsimp [M] at width
    omega
  have hJ2 : 0<(E t).J2.length := by
    change 0<(E (t+1)).J.length
    have width := laws.width (t+1) ht1
    dsimp [M] at width
    omega
  have step := FirstCellTransition.checked_first_cell hE hgam hp hU hJ hJ2
  have next : Fields.column E (t+1) (origin t)=(E t).J2.getD 0 0 := by
    change (E t).J2.getD (origin t-origin (t+1)) 0=(E t).J2.getD 0 0
    rw [hsame,Nat.sub_self]
  change Fields.column E (t+1) (origin t) =
    (Fields.column E t (origin t)+Fields.inlet E t (origin t))%10+
      ((E t).U.getD ((E t).U.length-1) 0+Fields.high E t (origin t))%10
  rw [next]
  simpa only [Fields.column,Fields.inlet,Fields.high,Nat.sub_self,lowDigit] using step

/-- Five normalized actual observations already contradict First228.
The carry observations are at k+1, while the nine coefficient is at k.
Only origin(t)<=k is required; k may equal the moving origin. -/
theorem first228_no_normalized_adjacent_ports
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t k : Nat)
    (heven : t%2=0) (ho : origin t≤k) (hk : k<(Q 0).length)
    (a0 : normalizeCoefficient rotation (Fields.column (edge228 Q) t k)=9)
    (l0 : normalizeInlet rotation (Fields.inlet (edge228 Q) t (k+1))=0)
    (h0 : normalizeInlet rotation (Fields.high (edge228 Q) t (k+1))=1)
    (l1 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) (k+1))=0)
    (h1 : normalizeInlet rotation (Fields.high (edge228 Q) (t+1) (k+1))=0) :
    False := by
  let E := edge228 Q
  let M := (Q 0).length
  have laws : Fields.Laws E M (t+2) :=
    First228Fields.first228_column_laws Q hQ (t+2)
  have ht0 : t<t+2 := by omega
  have ht1 : t+1<t+2 := by omega
  have hsame : origin (t+1)=origin t := NinePairBoundary.origin_even_next t heven
  have hn : origin (t+1)≤k := by rw [hsame]; exact ho
  have hg : growth t=1 := by unfold growth; omega
  have lowNow := Physical.inlet_step E laws t k ht0 hk ho
  have highNow := Physical.high_step E laws t k ht0 hk ho
  have lowNext := Physical.inlet_step E laws (t+1) k ht1 hk hn
  have highNext := Physical.high_step E laws (t+1) k ht1 hk hn
  have lowBound := Physical.inlet_bound E laws t k ht0
  have nextLowBound := Physical.inlet_bound E laws (t+1) k ht1
  by_cases even : rotation%2=0
  · simp only [normalizeCoefficient,normalizeInlet,if_pos even] at a0 l0 h0 l1 h1
    change Fields.column E t k=9 at a0
    change Fields.inlet E t (k+1)=0 at l0
    change Fields.high E t (k+1)=1 at h0
    change Fields.inlet E (t+1) (k+1)=0 at l1
    change Fields.high E (t+1) (k+1)=0 at h1
    rw [a0,l0] at lowNow
    rw [a0,h0] at highNow
    rw [l1] at lowNext
    rw [h1] at highNext
    have rawLow : Fields.inlet E t k=0 := by omega
    have rawHigh : Fields.high E t k=1 := by omega
    have nextBound : Fields.column E (t+1) k≤9 := by omega
    by_cases atOrigin : k=origin t
    · subst k
      have output : Fields.column E (t+1) (origin t)=11 ∨
          Fields.column E (t+1) (origin t)=13 ∨
          Fields.column E (t+1) (origin t)=14 :=
        NinePairDualBoundary.first228_boundary_output
          Q hQ t heven hk a0 rawLow rawHigh
      rcases output with eleven | thirteen | fourteen <;> omega
    · have margin : origin t+1≤k := by omega
      have previous : k-1+1=k := by omega
      have step := Physical.column_step E laws t k ht0 hk margin hn
      simp only [hg,previous,a0,rawLow,rawHigh,Nat.add_zero] at step
      have nextNine : Fields.column E (t+1) k=9 := by omega
      have nextLow : Fields.inlet E (t+1) k=0 := by omega
      have nextHigh : Fields.high E (t+1) k=0 := by omega
      have seed : NinePairDualPropagation.Seed E t k :=
        ⟨a0,nextNine,rawLow,nextLow,rawHigh,nextHigh⟩
      exact NinePairDualBoundary.first228_no_seed Q hQ t k heven margin hk seed
  · simp only [normalizeCoefficient,normalizeInlet,if_neg even] at a0 l0 h0 l1 h1
    change 18-Fields.column E t k=9 at a0
    change 1-Fields.inlet E t (k+1)=0 at l0
    change 1-Fields.high E t (k+1)=1 at h0
    change 1-Fields.inlet E (t+1) (k+1)=0 at l1
    change 1-Fields.high E (t+1) (k+1)=0 at h1
    have upperLowBound := Physical.inlet_bound E laws t (k+1) ht0
    have upperNextLowBound := Physical.inlet_bound E laws (t+1) (k+1) ht1
    have upperNextHighBound := Physical.high_bound E laws (t+1) (k+1) ht1
    have rawNine : Fields.column E t k=9 := by omega
    have upperLow : Fields.inlet E t (k+1)=1 := by omega
    have upperHigh : Fields.high E t (k+1)=0 := by omega
    have upperNextLow : Fields.inlet E (t+1) (k+1)=1 := by omega
    have upperNextHigh : Fields.high E (t+1) (k+1)=1 := by omega
    rw [rawNine,upperLow] at lowNow
    rw [rawNine,upperHigh] at highNow
    rw [upperNextLow] at lowNext
    rw [upperNextHigh] at highNext
    have rawLow : Fields.inlet E t k=1 := by omega
    have rawHigh : Fields.high E t k=0 := by omega
    have nextBound : 9≤Fields.column E (t+1) k := by omega
    by_cases atOrigin : k=origin t
    · subst k
      have output : Fields.column E (t+1) (origin t)=
          (Fields.column E t (origin t)+Fields.inlet E t (origin t))%10+
          ((E t).U.getD ((E t).U.length-1) 0+Fields.high E t (origin t))%10 :=
        first228_even_boundary_formula Q hQ t heven hk
      have outer : ((E t).U.getD ((E t).U.length-1) 0+1)%10=2 ∨
          ((E t).U.getD ((E t).U.length-1) 0+1)%10=4 ∨
          ((E t).U.getD ((E t).U.length-1) 0+1)%10=5 :=
        NinePairDualBoundary.even_outer_residue t heven
      simp only [rawNine,rawLow,rawHigh,Nat.add_zero] at output
      rcases outer with two | four | five <;> omega
    · have margin : origin t+1≤k := by omega
      have previous : k-1+1=k := by omega
      have step := Physical.column_step E laws t k ht0 hk margin hn
      simp only [hg,previous,rawNine,rawLow,rawHigh,Nat.add_zero] at step
      have nextNine : Fields.column E (t+1) k=9 := by omega
      have nextLow : Fields.inlet E (t+1) k=1 := by omega
      have nextHigh : Fields.high E (t+1) k=1 := by omega
      have seed : NinePairPropagation.Seed E t k :=
        ⟨rawNine,nextNine,rawLow,nextLow,rawHigh,nextHigh⟩
      exact NinePairBoundary.first228_no_seed Q hQ t k heven margin hk seed

#print axioms UniformSixRelaxationProbe.NinePairAdjacentBoundary.first228_even_boundary_formula
#print axioms UniformSixRelaxationProbe.NinePairAdjacentBoundary.first228_no_normalized_adjacent_ports
end UniformSixRelaxationProbe.NinePairAdjacentBoundary
