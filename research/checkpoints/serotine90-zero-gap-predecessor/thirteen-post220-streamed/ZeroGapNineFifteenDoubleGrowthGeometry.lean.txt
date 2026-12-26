import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne

/-! SOURCE_ONLY_NATIVE_PENDING. Five SAME rows with clocks G/G/NG/NG/NG.
The necessary outer heads are 9/10/1/2/4. The rNG branch is not excluded. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthGeometry
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

structure DoubleGrowthState where
  rPrevious : Nat
  qPrevious : Nat
  rLow : Nat
  rHigh : Nat
  qLow : Nat
  qHigh : Nat
  aLow : Nat
  aHigh : Nat
  bLow : Nat
  bHigh : Nat
  pLow : Nat
  pHigh : Nat
  deriving DecidableEq, Repr

def actualDouble (r q a b p : Nat → Nat) (L i : Nat) : DoubleGrowthState :=
  ⟨r (i-1), q (i-1),
   carry r i, carry r (L-i), carry q i, carry q ((L+1)-i),
   carry a i, carry a ((L+2)-i), carry b i, carry b ((L+2)-i),
   carry p i, carry p ((L+2)-i)⟩

def doubleQ (s : DoubleGrowthState) (x : Nat) : Nat :=
  (x+s.rLow)%10+(s.rPrevious+s.rHigh)%10
def doubleA (s : DoubleGrowthState) (x : Nat) : Nat :=
  (doubleQ s x+s.qLow)%10+(s.qPrevious+s.qHigh)%10
def doubleB (s : DoubleGrowthState) (x an : Nat) : Nat :=
  (doubleA s x+s.aLow)%10+(doubleA s x+an)%10
def doubleP (s : DoubleGrowthState) (x an bn : Nat) : Nat :=
  (doubleB s x an+s.bLow)%10+(doubleB s x an+bn)%10

def nextDouble (s : DoubleGrowthState) (x rn qn an bn pn : Nat) : DoubleGrowthState :=
  ⟨x, doubleQ s x,
   (x+s.rLow)/10, rn, (doubleQ s x+s.qLow)/10, qn,
   (doubleA s x+s.aLow)/10, an, (doubleB s x an+s.bLow)/10, bn,
   (doubleP s x an bn+s.pLow)/10, pn⟩

def ValidDoubleCell (out : Nat) (s : DoubleGrowthState)
    (x rn qn an bn pn : Nat) : Prop :=
  x ≤ 18 ∧ rn ≤ 1 ∧ qn ≤ 1 ∧ an ≤ 1 ∧ bn ≤ 1 ∧ pn ≤ 1 ∧
  s.rHigh = (x+rn)/10 ∧ s.qHigh = (doubleQ s x+qn)/10 ∧
  s.aHigh = (doubleA s x+an)/10 ∧
  s.bHigh = (doubleB s x an+bn)/10 ∧
  s.pHigh = (doubleP s x an bn+pn)/10 ∧
  (doubleP s x an bn+s.pLow)%10+(doubleP s x an bn+pn)%10 = out

instance validDoubleCellDecidable (out : Nat) (s : DoubleGrowthState)
    (x rn qn an bn pn : Nat) :
    Decidable (ValidDoubleCell out s x rn qn an bn pn) := by
  unfold ValidDoubleCell
  infer_instance

def initialTwo : List DoubleGrowthState := [
  ⟨9, 10, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1⟩,
  ⟨9, 10, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1⟩
]

/-- The four local model coefficients are the four actual successor
coefficients. Both growing steps retain their own delayed coefficient. -/
theorem actual_double_columns
    (r q a b p : Nat → Nat) (L i : Nat)
    (hr : Admissible L r) (hq : Admissible (L+1) q)
    (ha : Admissible (L+2) a) (hb : Admissible (L+2) b)
    (hrG : carry r L = 1) (hqG : carry q (L+1) = 1)
    (haNG : carry a (L+2) = 0) (hbNG : carry b (L+2) = 0)
    (hrq : ∀ k, k < L+1 → nextColumns r L k = q k)
    (hqa : ∀ k, k < L+2 → nextColumns q (L+1) k = a k)
    (hab : ∀ k, k < L+2 → nextColumns a (L+2) k = b k)
    (hbp : ∀ k, k < L+2 → nextColumns b (L+2) k = p k)
    (hi0 : 1 ≤ i) (hi : i < L) :
    doubleQ (actualDouble r q a b p L i) (r i) = q i ∧
    doubleA (actualDouble r q a b p L i) (r i) = a i ∧
    doubleB (actualDouble r q a b p L i) (r i)
      (carry a ((L+2)-(i+1))) = b i ∧
    doubleP (actualDouble r q a b p L i) (r i)
      (carry a ((L+2)-(i+1))) (carry b ((L+2)-(i+1))) = p i := by
  have hrEmit :=
    P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.growing_interior_emission
      r L i hr hi0 hi hrG
  have hQ : doubleQ (actualDouble r q a b p L i) (r i) = q i := by
    change (r i+carry r i)%10+(r (i-1)+carry r (L-i))%10 = q i
    exact hrEmit.symm.trans (hrq i (by omega))
  have hqEmit :=
    P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.growing_interior_emission
      q (L+1) i hq hi0 (by omega) hqG
  have hA : doubleA (actualDouble r q a b p L i) (r i) = a i := by
    unfold doubleA
    rw [hQ]
    change (q i+carry q i)%10+(q (i-1)+carry q ((L+1)-i))%10 = a i
    exact hqEmit.symm.trans (hqa i (by omega))
  have hNext : (L+2)-1-i = (L+2)-(i+1) := by omega
  have haEmit := folded_emission_no_overflow a (L+2) i
    (by omega) ha.2.2.2.1 haNG
  rw [hNext] at haEmit
  have hB : doubleB (actualDouble r q a b p L i) (r i)
      (carry a ((L+2)-(i+1))) = b i := by
    unfold doubleB
    rw [hA]
    change (a i+carry a i)%10+(a i+carry a ((L+2)-(i+1)))%10 = b i
    exact haEmit.symm.trans (hab i (by omega))
  have hbEmit := folded_emission_no_overflow b (L+2) i
    (by omega) hb.2.2.2.1 hbNG
  rw [hNext] at hbEmit
  have hP : doubleP (actualDouble r q a b p L i) (r i)
      (carry a ((L+2)-(i+1))) (carry b ((L+2)-(i+1))) = p i := by
    unfold doubleP
    rw [hB]
    change (b i+carry b i)%10+(b i+carry b ((L+2)-(i+1)))%10 = p i
    exact hbEmit.symm.trans (hbp i (by omega))
  exact ⟨hQ, hA, hB, hP⟩

/-- Every actual interior column satisfies the double-growth cell equations,
and its model successor is the actual next carry state. -/
theorem actual_double_cell_and_next
    (r q a b p : Nat → Nat) (L i : Nat)
    (hr : Admissible L r) (hq : Admissible (L+1) q)
    (ha : Admissible (L+2) a) (hb : Admissible (L+2) b)
    (hp : Admissible (L+2) p)
    (hrG : carry r L = 1) (hqG : carry q (L+1) = 1)
    (haNG : carry a (L+2) = 0) (hbNG : carry b (L+2) = 0)
    (hpNG : carry p (L+2) = 0)
    (hrq : ∀ k, k < L+1 → nextColumns r L k = q k)
    (hqa : ∀ k, k < L+2 → nextColumns q (L+1) k = a k)
    (hab : ∀ k, k < L+2 → nextColumns a (L+2) k = b k)
    (hbp : ∀ k, k < L+2 → nextColumns b (L+2) k = p k)
    (hi0 : 1 ≤ i) (hi : i < L) :
    ValidDoubleCell (nextColumns p (L+2) i) (actualDouble r q a b p L i)
      (r i) (carry r (L-(i+1)))
      (carry q ((L+1)-(i+1))) (carry a ((L+2)-(i+1)))
      (carry b ((L+2)-(i+1))) (carry p ((L+2)-(i+1))) ∧
    nextDouble (actualDouble r q a b p L i) (r i) (carry r (L-(i+1)))
      (carry q ((L+1)-(i+1))) (carry a ((L+2)-(i+1)))
      (carry b ((L+2)-(i+1))) (carry p ((L+2)-(i+1))) =
      actualDouble r q a b p L (i+1) := by
  obtain ⟨hQ, hA, hB, hP⟩ :=
    actual_double_columns r q a b p L i hr hq ha hb
      hrG hqG haNG hbNG hrq hqa hab hbp hi0 hi
  have hRcut : L-1-i = L-(i+1) := by omega
  have hQcut : (L+1)-1-i = (L+1)-(i+1) := by omega
  have hNext : (L+2)-1-i = (L+2)-(i+1) := by omega
  constructor
  · unfold ValidDoubleCell
    refine ⟨hr.2.2.1 i hi,
      carry_bounded r L hr.2.2.1 _ (by omega),
      carry_bounded q (L+1) hq.2.2.1 _ (by omega),
      carry_bounded a (L+2) ha.2.2.1 _ (by omega),
      carry_bounded b (L+2) hb.2.2.1 _ (by omega),
      carry_bounded p (L+2) hp.2.2.1 _ (by omega),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change carry r (L-i) = (r i+carry r (L-(i+1)))/10
      simpa only [hRcut] using
        (folded_carry_transition r L i hi hr.2.2.2.1).2
    · change carry q ((L+1)-i) =
        (doubleQ (actualDouble r q a b p L i) (r i)+carry q ((L+1)-(i+1)))/10
      rw [hQ]
      simpa only [hQcut] using
        (folded_carry_transition q (L+1) i (by omega) hq.2.2.2.1).2
    · change carry a ((L+2)-i) =
        (doubleA (actualDouble r q a b p L i) (r i)+carry a ((L+2)-(i+1)))/10
      rw [hA]
      simpa only [hNext] using
        (folded_carry_transition a (L+2) i (by omega) ha.2.2.2.1).2
    · change carry b ((L+2)-i) =
        (doubleB (actualDouble r q a b p L i) (r i)
          (carry a ((L+2)-(i+1)))+carry b ((L+2)-(i+1)))/10
      rw [hB]
      simpa only [hNext] using
        (folded_carry_transition b (L+2) i (by omega) hb.2.2.2.1).2
    · change carry p ((L+2)-i) =
        (doubleP (actualDouble r q a b p L i) (r i)
          (carry a ((L+2)-(i+1))) (carry b ((L+2)-(i+1)))+
          carry p ((L+2)-(i+1)))/10
      rw [hP]
      simpa only [hNext] using
        (folded_carry_transition p (L+2) i (by omega) hp.2.2.2.1).2
    · change
        (doubleP (actualDouble r q a b p L i) (r i)
          (carry a ((L+2)-(i+1))) (carry b ((L+2)-(i+1)))+carry p i)%10+
        (doubleP (actualDouble r q a b p L i) (r i)
          (carry a ((L+2)-(i+1))) (carry b ((L+2)-(i+1)))+
          carry p ((L+2)-(i+1)))%10 = nextColumns p (L+2) i
      rw [hP]
      simpa only [hNext] using
        (folded_emission_no_overflow p (L+2) i (by omega) hp.2.2.2.1 hpNG).symm
  · simp only [nextDouble, hQ, hA, hB, hP] <;>
      simp only [actualDouble, Nat.add_sub_cancel, carry]

private theorem bit_cases (n : Nat) (hn : n ≤ 1) : n = 0 ∨ n = 1 := by
  omega

/-- The six outer values force the actual first cut into the two frozen
states. The reflected q carry is the only remaining free initial bit. -/
theorem actual_double_initial
    (r q a b p : Nat → Nat) (L : Nat)
    (hr : Admissible L r) (hq : Admissible (L+1) q)
    (ha : Admissible (L+2) a) (hb : Admissible (L+2) b)
    (hp : Admissible (L+2) p)
    (hrG : carry r L = 1) (hqG : carry q (L+1) = 1)
    (haNG : carry a (L+2) = 0) (hbNG : carry b (L+2) = 0)
    (hpNG : carry p (L+2) = 0)
    (hrq : ∀ k, k < L+1 → nextColumns r L k = q k)
    (hqa : ∀ k, k < L+2 → nextColumns q (L+1) k = a k)
    (hab : ∀ k, k < L+2 → nextColumns a (L+2) k = b k)
    (hbp : ∀ k, k < L+2 → nextColumns b (L+2) k = p k)
    (hr0 : r 0 = 9) (hq0 : q 0 = 10)
    (ha0 : a 0 = 1) (hb0 : b 0 = 2) (hp0 : p 0 = 4)
    (hT0 : nextColumns p (L+2) 0 = 9) :
    actualDouble r q a b p L 1 ∈ initialTwo := by
  have hrBit := carry_bounded r L hr.2.2.1 (L-1) (by omega)
  have hrTop := (folded_carry_transition r L 0 hr.1 hr.2.2.2.1).2
  change carry r L = (r 0+carry r (L-1))/10 at hrTop
  rw [hrG, hr0] at hrTop
  have hRhigh : carry r (L-1) = 1 := by omega
  have haBit := carry_bounded a (L+2) ha.2.2.1 (L+1) (by omega)
  have haEmit := folded_emission_no_overflow a (L+2) 0
    (by omega) ha.2.2.2.1 haNG
  rw [hab 0 (by omega), ha0, hb0] at haEmit
  change 2 = 1+(1+carry a (L+1))%10 at haEmit
  have hAhigh : carry a (L+1) = 0 := by omega
  have hbBit := carry_bounded b (L+2) hb.2.2.1 (L+1) (by omega)
  have hbEmit := folded_emission_no_overflow b (L+2) 0
    (by omega) hb.2.2.2.1 hbNG
  rw [hbp 0 (by omega), hb0, hp0] at hbEmit
  change 4 = 2+(2+carry b (L+1))%10 at hbEmit
  have hBhigh : carry b (L+1) = 0 := by omega
  have hpBit := carry_bounded p (L+2) hp.2.2.1 (L+1) (by omega)
  have hpEmit := folded_emission_no_overflow p (L+2) 0
    (by omega) hp.2.2.2.1 hpNG
  rw [hT0, hp0] at hpEmit
  change 9 = 4+(4+carry p (L+1))%10 at hpEmit
  have hPhigh : carry p (L+1) = 1 := by omega
  have hqBit := carry_bounded q (L+1) hq.2.2.1 L (by omega)
  rcases bit_cases _ hqBit with hQ | hQ <;>
    simp [actualDouble, initialTwo, carry,
      hr0, hq0, ha0, hb0, hp0, hRhigh, hAhigh, hBhigh, hPhigh, hQ]

#print axioms actual_double_columns
#print axioms actual_double_cell_and_next
#print axioms actual_double_initial

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthGeometry
