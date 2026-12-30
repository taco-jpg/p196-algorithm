import P196.Direct196Nongrowth.FourteenEightEighteenNineTwoOlderIncoming

/-!
SOURCE_ONLY_NOT_NATIVE_ACCEPTED.

The supplied actual [3,12,9,1] row has a growing SAME predecessor.
The accepted Slice01 nongrowing-prefix and actual-one-large obstructions
exclude nongrowth. The remaining scalar equations give exactly
[12,18,0,1], [12,18,0,10], or [12,18,9,10], with correlated carry ports.
The CP162 [12,18,18,...] bit-zero return theorems are not used here.

The final endpoint extends the stored two-older carrier on its SAME da row;
it does not select replacements for either of the two stored predecessors.
-/

namespace ThreeTwelveNineOneGrowingIncoming

open DecimalDigits FoldedDecimal NormalizationBridge Lychrel196
  SevenColumnProjection Actual196FourteenSourceNineReturnSlice
  P196.Prefix10171.Branch1279Transport
  FourteenEightEighteenNineTwoOlderIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

def ThreeTwelveNineOneGrowingData
    (q p : Nat → Nat) (L K : Nat) : Prop :=
  Admissible K p ∧ PhysicalStep p q K L ∧ 5 ≤ L ∧
  wordPrefix q 4 = [3,12,9,1] ∧ carry p K = 1 ∧
  K+1 = L ∧ 7 ≤ K ∧
  ∃ B D E : Nat, B ≤ 1 ∧ D ≤ 1 ∧ E ≤ 1 ∧ B ≤ D ∧
    (K = 7 → D = 1) ∧
    wordPrefix p 4 = [12,18,9*B,1+9*D] ∧
    carry p 1 = 1 ∧ carry p 2 = 1 ∧
    carry p 3 = B ∧ carry p 4 = D ∧
    carry p (K-1) = 1 ∧ carry p (K-2) = B ∧
    carry p (K-3) = D ∧ carry p (K-4) = E

def ActualThreeTwelveNineOneGrowingData
    (t L : Nat) (d : Nat → Nat) : Prop :=
  5 ≤ L ∧ Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 4 = [3,12,9,1] ∧ 0 < t ∧
  ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧
    Admissible K (columnSum e K) ∧
    PhysicalStep (columnSum e K) (columnSum d L) K L ∧
    ThreeTwelveNineOneGrowingData (columnSum d L) (columnSum e K) L K

/-- The complete old two-older carrier is copied literally through its last
stored field, then enriched on the SAME da with one actual predecessor. -/
def ActualFourteenEightEighteenNineThreeOlderData
    (t L : Nat) (d : Nat → Nat) : Prop :=
  5 ≤ L ∧ Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 4 = [14,8,18,9] ∧ 3 ≤ t ∧
  ∃ (dz da : Nat → Nat) (Lz La : Nat),
    Canonical (orbit 196 (t-1)) dz Lz ∧
    Canonical (orbit 196 (t-2)) da La ∧
    Admissible Lz (columnSum dz Lz) ∧
    Admissible La (columnSum da La) ∧
    PhysicalStep (columnSum dz Lz) (columnSum d L) Lz L ∧
    PhysicalStep (columnSum da La) (columnSum dz Lz) La Lz ∧
    FourteenEightEighteenNineIncomingData
      (columnSum d L) (columnSum dz Lz) L Lz ∧
    SevenFourNineFourIncomingData
      (columnSum dz Lz) (columnSum da La) Lz La ∧
    ActualThreeTwelveNineOneGrowingData (t-2) La da

private theorem second_twelve
    (X P H : Nat) (boundX : X ≤ 18) (bitP : P ≤ 1) (bitH : H ≤ 1)
    (high : P = (X+H)/10)
    (emit : 12 = (X+1)%10 + (12+P)%10) :
    P = 1 ∧ X = 18 ∧ (X+1)/10 = 1 := by
  have casesP : P = 0 ∨ P = 1 := by omega
  rcases casesP with rfl | rfl
  · have residue := Nat.mod_lt (X+1) (by decide : 0 < 10)
    simp only [Nat.reduceAdd, Nat.reduceMod] at emit
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod] at emit
    have division := Nat.mod_add_div (X+1) 10
    exact ⟨rfl, by omega, by omega⟩

private theorem third_nine
    (X B D : Nat) (boundX : X ≤ 18) (bitB : B ≤ 1) (bitD : D ≤ 1)
    (high : B = (X+D)/10)
    (emit : 9 = (X+1)%10 + (18+B)%10) :
    X = 9*B ∧ (X+1)/10 = B ∧ B ≤ D := by
  have casesB : B = 0 ∨ B = 1 := by omega
  rcases casesB with rfl | rfl
  · simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod] at emit ⊢
    have division := Nat.mod_add_div (X+1) 10
    exact ⟨by omega, by omega, by omega⟩
  · simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod] at emit ⊢
    have division := Nat.mod_add_div (X+1) 10
    exact ⟨by omega, by omega, by omega⟩

private theorem fourth_one
    (X B D E : Nat) (boundX : X ≤ 18)
    (bitB : B ≤ 1) (bitD : D ≤ 1) (bitE : E ≤ 1)
    (order : B ≤ D) (high : D = (X+E)/10)
    (emit : 1 = (X+B)%10 + (9*B+D)%10) :
    X = 1+9*D ∧ (X+B)/10 = D := by
  have casesB : B = 0 ∨ B = 1 := by omega
  have casesD : D = 0 ∨ D = 1 := by omega
  rcases casesB with rfl | rfl <;> rcases casesD with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.add_zero] at emit ⊢
  all_goals
    constructor <;> omega

private theorem center_bit_of_fourth
    (D : Nat) (bitD : D ≤ 1)
    (parity : (1+9*D)%2 = 0) : D = 1 := by
  have casesD : D = 0 ∨ D = 1 := by omega
  rcases casesD with zero | one
  · have impossible : (1+9*D)%2 = 1 := by
      simp only [zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod]
    omega
  · exact one

private theorem four_prefix_width_and_center
    (p : Nat → Nat) (K B D : Nat)
    (ha : Admissible K p) (fit : 4 ≤ K)
    (p0 : p 0 = 12) (p1 : p 1 = 18)
    (p2 : p 2 = 9*B) (p3 : p 3 = 1+9*D)
    (bitD : D ≤ 1) :
    7 ≤ K ∧ (K = 7 → D = 1) := by
  have fitSeven : 7 ≤ K := by
    by_cases small : 7 ≤ K
    · exact small
    · exfalso
      have casesK : K = 4 ∨ K = 5 ∨ K = 6 := by omega
      rcases casesK with k4 | k5 | k6
      · have reflection := ha.2.2.2.1 0 (by omega)
        have index : K-1-0 = 3 := by omega
        rw [index,p0,p3] at reflection
        omega
      · have reflection := ha.2.2.2.1 1 (by omega)
        have index : K-1-1 = 3 := by omega
        rw [index,p1,p3] at reflection
        omega
      · have reflection := ha.2.2.2.1 2 (by omega)
        have index : K-1-2 = 3 := by omega
        rw [index,p2,p3] at reflection
        omega
  have center : K = 7 → D = 1 := by
    intro k7
    have parity := ha.2.2.2.2 3 (by omega) (by omega)
    rw [p3] at parity
    exact center_bit_of_fourth D bitD parity
  exact ⟨fitSeven,center⟩

/-- Complete physical classification of the supplied growing edge, including
the width-seven center boundary and every first-four carry port. -/
theorem physical_three_twelve_nine_one_growing
    (q p : Nat → Nat) (L K : Nat)
    (ha : Admissible K p) (edge : PhysicalStep p q K L)
    (width : 5 ≤ L) (front : wordPrefix q 4 = [3,12,9,1])
    (growing : carry p K = 1) :
    ThreeTwelveNineOneGrowingData q p L K := by
  have next : K+1 = L := by
    simpa only [nextWidth, growing, Nat.one_ne_zero, if_false] using edge.1.symm
  have fit : 4 ≤ K := by omega
  have digits : q 0 = 3 ∧ q 1 = 12 ∧ q 2 = 9 ∧ q 3 = 1 := by
    simpa only [prefix_four, List.cons.injEq, and_true] using front
  rcases digits with ⟨q0,q1,q2,q3⟩
  have image : wordPrefix (nextColumns p K) 4 = [3,12,9,1] := by
    rw [prefix_four, ← edge.2 0 (by omega), ← edge.2 1 (by omega),
      ← edge.2 2 (by omega), ← edge.2 3 (by omega), q0,q1,q2,q3]
  have frame := growing_four_frame 3 12 9 1 (by decide) (by decide)
    p K ha fit growing image
  have p0 : p 0 = 12 := by simpa only [Nat.reduceAdd] using frame.1
  have low0 : carry p 0 = 0 := rfl
  have low1 : carry p 1 = 1 := by
    change (p 0 + carry p 0)/10 = 1
    rw [p0,low0]
  have bits := carry_bounded p K ha.2.2.1
  have high1 : carry p (K-1) = (p 1 + carry p (K-2))/10 := by
    have h := (folded_carry_transition p K 1 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub, Nat.reduceAdd] using h
  have emit1 : 12 = (p 1+1)%10 + (12+carry p (K-1))%10 := by
    simpa only [Nat.reduceAdd, Nat.sub_zero, q1, p0, low1] using
      physical_growth_shifted p q K L 0 edge ha growing (by omega)
  have second := second_twelve (p 1) (carry p (K-1)) (carry p (K-2))
    (ha.2.2.1 1 (by omega)) (bits (K-1) (by omega))
    (bits (K-2) (by omega)) high1 emit1
  have low2 : carry p 2 = 1 := by
    change (p 1 + carry p 1)/10 = 1
    simpa only [low1] using second.2.2
  have high2 : carry p (K-2) = (p 2 + carry p (K-3))/10 := by
    have h := (folded_carry_transition p K 2 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub, Nat.reduceAdd] using h
  have emit2 : 9 = (p 2+1)%10 + (18+carry p (K-2))%10 := by
    simpa only [Nat.reduceAdd, Nat.sub_sub, q2, second.2.1, low2] using
      physical_growth_shifted p q K L 1 edge ha growing (by omega)
  have third := third_nine (p 2) (carry p (K-2)) (carry p (K-3))
    (ha.2.2.1 2 (by omega)) (bits (K-2) (by omega))
    (bits (K-3) (by omega)) high2 emit2
  have low3 : carry p 3 = carry p (K-2) := by
    change (p 2 + carry p 2)/10 = carry p (K-2)
    simpa only [low2] using third.2.1
  have high3 : carry p (K-3) = (p 3 + carry p (K-4))/10 := by
    have h := (folded_carry_transition p K 3 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub, Nat.reduceAdd] using h
  have emit3 : 1 = (p 3+carry p (K-2))%10 +
      (9*carry p (K-2)+carry p (K-3))%10 := by
    simpa only [q3, low3, third.1] using
      physical_fourth_growth p q K L edge ha growing (by omega)
  have fourth := fourth_one (p 3) (carry p (K-2)) (carry p (K-3))
    (carry p (K-4)) (ha.2.2.1 3 (by omega))
    (bits (K-2) (by omega)) (bits (K-3) (by omega))
    (bits (K-4) (by omega)) third.2.2 high3 emit3
  have low4 : carry p 4 = carry p (K-3) := by
    change (p 3 + carry p 3)/10 = carry p (K-3)
    simpa only [low3] using fourth.2
  have widthData := four_prefix_width_and_center p K
    (carry p (K-2)) (carry p (K-3)) ha fit
    p0 second.2.1 third.1 fourth.1 (bits (K-3) (by omega))
  have fitSeven : 7 ≤ K := widthData.1
  have center : K = 7 → carry p (K-3) = 1 := widthData.2
  refine ⟨ha,edge,width,front,growing,next,fitSeven,
    carry p (K-2),carry p (K-3),carry p (K-4),
    bits (K-2) (by omega),bits (K-3) (by omega),bits (K-4) (by omega),
    third.2.2,center,?_,low1,low2,low3,low4,second.1,rfl,rfl,rfl⟩
  rw [prefix_four,p0,second.2.1,third.1,fourth.1]

/-- No new time or ancestry hypothesis: the width gives positive time and
the existing actual-one-large obstruction excludes the SAME nongrowing row. -/
theorem actual_three_twelve_nine_one_growing
    (t L : Nat) (d : Nat → Nat) (width : 5 ≤ L)
    (can : Canonical (orbit 196 t) d L)
    (front : wordPrefix (columnSum d L) 4 = [3,12,9,1]) :
    ActualThreeTwelveNineOneGrowingData t L d := by
  have age : 0 < t := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,canE⟩ :=
    canonical_exists (orbit 196 (t-1))
      (DecimalDigits.orbit_positive 196 (by decide) (t-1))
  have timeE : t-1+1 = t := by omega
  have edge : PhysicalStep (columnSum e K) (columnSum d L) K L :=
    physical_step_of_orbit 196 (t-1) e d K L canE
      (by simpa only [timeE] using can)
  have adm : Admissible K (columnSum e K) := canonical_admissible _ _ _ canE
  have growing : carry (columnSum e K) K = 1 := by
    by_cases ng : carry (columnSum e K) K = 0
    · have sameWidth : K = L := by
        simpa only [nextWidth,ng,if_pos rfl] using edge.1.symm
      have target3 : wordPrefix (columnSum d L) 3 = [3,12,9] :=
        first_three_of_four (columnSum d L) 3 12 9 1 front
      have image3 : wordPrefix (nextColumns (columnSum e K) K) 3 = [3,12,9] := by
        rw [prefix_three, ← edge.2 0 (by omega), ← edge.2 1 (by omega),
          ← edge.2 2 (by omega)]
        exact (prefix_three (columnSum d L)).symm.trans target3
      have no := nongrowing_prefix (columnSum e K) K 3 [3,12,9]
        adm (by omega) ng image3
      obtain ⟨u,source3⟩ := three_twelve_nongrowing_prefix 9 _ no
      have digits : columnSum e K 0 = 1 ∧ columnSum e K 1 = 16 ∧
          columnSum e K 2 = u := by
        simpa only [prefix_three, List.cons.injEq, and_true] using source3
      have olderPositive : 0 < t-1 :=
        actual_width_four_positive (t-1) K e (by omega) canE
      exact (actual_one_large_impossible (t-1) K e olderPositive (by omega)
        canE digits.1 (by omega)).elim
    · have bit := carry_bounded (columnSum e K) K adm.2.2.1 K (Nat.le_refl K)
      omega
  have incoming := physical_three_twelve_nine_one_growing
    (columnSum d L) (columnSum e K) L K adm edge width front growing
  exact ⟨width,can,front,age,e,K,canE,adm,edge,incoming⟩

/-- Extend the original stored history on its SAME da. The two old choices,
all canonical proofs, both maps and both complete physical packets survive. -/
theorem supplied_fourteen_eight_eighteen_nine_three_older
    (t L : Nat) (d : Nat → Nat)
    (data : ActualFourteenEightEighteenNineTwoOlderData t L d) :
    ActualFourteenEightEighteenNineTwoOlderData t L d ∧
      ActualFourteenEightEighteenNineThreeOlderData t L d := by
  have whole := data
  rcases data with ⟨width,can,front,age,dz,da,Lz,La,
    canZ,canA,admZ,admA,edgeZ,edgeA,dataZ,dataA⟩
  have sameZ : Lz = L := dataZ.2.2.2.2.2.1
  have sameA : La = Lz := dataA.1.2.2.2.2.2.1
  have frontA : wordPrefix (columnSum da La) 4 = [3,12,9,1] := dataA.2.1
  have incoming := actual_three_twelve_nine_one_growing
    (t-2) La da (by omega) canA frontA
  exact ⟨whole,width,can,front,age,dz,da,Lz,La,
    canZ,canA,admZ,admA,edgeZ,edgeA,dataZ,dataA,incoming⟩

end ThreeTwelveNineOneGrowingIncoming
