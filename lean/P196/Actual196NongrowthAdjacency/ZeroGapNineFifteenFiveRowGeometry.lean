import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne

/-! SOURCE_ONLY_NATIVE_PENDING. Ordinary five-row G/NG/NG/G/NG cell contract. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

structure FiveState where
  rPrevious : Nat
  rPreviousLow : Nat
  bPrevious : Nat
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

def actualFive (r q a b p : Nat → Nat) (L i : Nat) : FiveState :=
  ⟨r (i-1), carry r (i-1), b (i-1),
   carry r i, carry r (L-i),
   carry q i, carry q ((L+1)-i),
   carry a i, carry a ((L+1)-i),
   carry b i, carry b ((L+1)-i),
   carry p i, carry p ((L+2)-i)⟩

def fiveQ (s : FiveState) (x : Nat) : Nat :=
  (x+s.rLow)%10+(s.rPrevious+s.rHigh)%10
def fiveA (s : FiveState) (x qn : Nat) : Nat :=
  (fiveQ s x+s.qLow)%10+(fiveQ s x+qn)%10
def fiveB (s : FiveState) (x qn an : Nat) : Nat :=
  (fiveA s x qn+s.aLow)%10+(fiveA s x qn+an)%10
def fiveP (s : FiveState) (x qn an : Nat) : Nat :=
  (fiveB s x qn an+s.bLow)%10+(s.bPrevious+s.bHigh)%10

def nextFive (s : FiveState) (x rn qn an bn pn : Nat) : FiveState :=
  ⟨x, s.rLow, fiveB s x qn an,
   (x+s.rLow)/10, rn,
   (fiveQ s x+s.qLow)/10, qn,
   (fiveA s x qn+s.aLow)/10, an,
   (fiveB s x qn an+s.bLow)/10, bn,
   (fiveP s x qn an+s.pLow)/10, pn⟩

def ValidFiveCell (out : Nat) (s : FiveState)
    (x rn qn an bn pn : Nat) : Prop :=
  x ≤ 18 ∧ rn ≤ 1 ∧ qn ≤ 1 ∧ an ≤ 1 ∧ bn ≤ 1 ∧ pn ≤ 1 ∧
  s.rHigh = (x+rn)/10 ∧ s.qHigh = (fiveQ s x+qn)/10 ∧
  s.aHigh = (fiveA s x qn+an)/10 ∧
  s.bHigh = (fiveB s x qn an+bn)/10 ∧
  s.pHigh = (fiveP s x qn an+pn)/10 ∧
  (fiveP s x qn an+s.pLow)%10+(fiveP s x qn an+pn)%10 = out

instance validFiveCellDecidable (out : Nat) (s : FiveState)
    (x rn qn an bn pn : Nat) :
    Decidable (ValidFiveCell out s x rn qn an bn pn) := by
  unfold ValidFiveCell
  infer_instance

def CenterCompatible (s : FiveState) (x rn qn an bn pn : Nat) : Prop :=
  x = s.rPrevious ∧ s.rLow = s.rHigh ∧ rn = s.rPreviousLow ∧
  fiveQ s x % 2 = 0 ∧ fiveA s x qn % 2 = 0 ∧
  fiveB s x qn an % 2 = 0 ∧ qn = s.qLow ∧ an = s.aLow ∧ bn = s.bLow ∧
  (nextFive s x rn qn an bn pn).pLow = pn

instance centerCompatibleDecidable (s : FiveState) (x rn qn an bn pn : Nat) :
    Decidable (CenterCompatible s x rn qn an bn pn) := by
  unfold CenterCompatible
  infer_instance


/-- The four model coefficients are the actual coefficients of the four
successive rows. The two growing steps retain their previous high digit. -/
theorem actual_five_columns
    (r q a b p : Nat → Nat) (L i : Nat)
    (hr : Admissible L r) (hq : Admissible (L+1) q)
    (ha : Admissible (L+1) a) (hb : Admissible (L+1) b)
    (hrG : carry r L = 1) (hqNG : carry q (L+1) = 0)
    (haNG : carry a (L+1) = 0) (hbG : carry b (L+1) = 1)
    (hrq : ∀ k, k < L+1 → nextColumns r L k = q k)
    (hqa : ∀ k, k < L+1 → nextColumns q (L+1) k = a k)
    (hab : ∀ k, k < L+1 → nextColumns a (L+1) k = b k)
    (hbp : ∀ k, k < L+2 → nextColumns b (L+1) k = p k)
    (hi0 : 1 ≤ i) (hi : i < L) :
    fiveQ (actualFive r q a b p L i) (r i) = q i ∧
    fiveA (actualFive r q a b p L i) (r i)
      (carry q ((L+1)-(i+1))) = a i ∧
    fiveB (actualFive r q a b p L i) (r i)
      (carry q ((L+1)-(i+1))) (carry a ((L+1)-(i+1))) = b i ∧
    fiveP (actualFive r q a b p L i) (r i)
      (carry q ((L+1)-(i+1))) (carry a ((L+1)-(i+1))) = p i := by
  have hrEmit :=
    P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.growing_interior_emission
      r L i hr hi0 hi hrG
  have hQ : fiveQ (actualFive r q a b p L i) (r i) = q i := by
    change (r i+carry r i)%10+(r (i-1)+carry r (L-i))%10 = q i
    exact hrEmit.symm.trans (hrq i (by omega))
  have hMid : (L+1)-1-i = (L+1)-(i+1) := by omega
  have hqEmit := folded_emission_no_overflow q (L+1) i
    (by omega) hq.2.2.2.1 hqNG
  rw [hMid] at hqEmit
  have hA : fiveA (actualFive r q a b p L i) (r i)
      (carry q ((L+1)-(i+1))) = a i := by
    unfold fiveA
    rw [hQ]
    change (q i+carry q i)%10+(q i+carry q ((L+1)-(i+1)))%10 = a i
    exact hqEmit.symm.trans (hqa i (by omega))
  have haEmit := folded_emission_no_overflow a (L+1) i
    (by omega) ha.2.2.2.1 haNG
  rw [hMid] at haEmit
  have hB : fiveB (actualFive r q a b p L i) (r i)
      (carry q ((L+1)-(i+1))) (carry a ((L+1)-(i+1))) = b i := by
    unfold fiveB
    rw [hA]
    change (a i+carry a i)%10+(a i+carry a ((L+1)-(i+1)))%10 = b i
    exact haEmit.symm.trans (hab i (by omega))
  have hbEmit :=
    P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.growing_interior_emission
      b (L+1) i hb hi0 (by omega) hbG
  have hP : fiveP (actualFive r q a b p L i) (r i)
      (carry q ((L+1)-(i+1))) (carry a ((L+1)-(i+1))) = p i := by
    unfold fiveP
    rw [hB]
    change (b i+carry b i)%10+(b (i-1)+carry b ((L+1)-i))%10 = p i
    exact hbEmit.symm.trans (hbp i (by omega))
  exact ⟨hQ, hA, hB, hP⟩

/-- Every actual interior column satisfies the five-row local laws, and the
model successor is the next actual carry state. -/
theorem actual_five_cell_and_next
    (r q a b p : Nat → Nat) (L i : Nat)
    (hr : Admissible L r) (hq : Admissible (L+1) q)
    (ha : Admissible (L+1) a) (hb : Admissible (L+1) b)
    (hp : Admissible (L+2) p)
    (hrG : carry r L = 1) (hqNG : carry q (L+1) = 0)
    (haNG : carry a (L+1) = 0) (hbG : carry b (L+1) = 1)
    (hpNG : carry p (L+2) = 0)
    (hrq : ∀ k, k < L+1 → nextColumns r L k = q k)
    (hqa : ∀ k, k < L+1 → nextColumns q (L+1) k = a k)
    (hab : ∀ k, k < L+1 → nextColumns a (L+1) k = b k)
    (hbp : ∀ k, k < L+2 → nextColumns b (L+1) k = p k)
    (hi0 : 1 ≤ i) (hi : i < L) :
    ValidFiveCell (nextColumns p (L+2) i) (actualFive r q a b p L i)
      (r i) (carry r (L-(i+1)))
      (carry q ((L+1)-(i+1))) (carry a ((L+1)-(i+1)))
      (carry b ((L+1)-(i+1))) (carry p ((L+2)-(i+1))) ∧
    nextFive (actualFive r q a b p L i) (r i) (carry r (L-(i+1)))
      (carry q ((L+1)-(i+1))) (carry a ((L+1)-(i+1)))
      (carry b ((L+1)-(i+1))) (carry p ((L+2)-(i+1))) =
      actualFive r q a b p L (i+1) := by
  obtain ⟨hQ, hA, hB, hP⟩ :=
    actual_five_columns r q a b p L i hr hq ha hb
      hrG hqNG haNG hbG hrq hqa hab hbp hi0 hi
  have hRcut : L-1-i = L-(i+1) := by omega
  have hMid : (L+1)-1-i = (L+1)-(i+1) := by omega
  have hPcut : (L+2)-1-i = (L+2)-(i+1) := by omega
  constructor
  · unfold ValidFiveCell
    refine ⟨hr.2.2.1 i hi,
      carry_bounded r L hr.2.2.1 _ (by omega),
      carry_bounded q (L+1) hq.2.2.1 _ (by omega),
      carry_bounded a (L+1) ha.2.2.1 _ (by omega),
      carry_bounded b (L+1) hb.2.2.1 _ (by omega),
      carry_bounded p (L+2) hp.2.2.1 _ (by omega),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change carry r (L-i) = (r i+carry r (L-(i+1)))/10
      simpa only [hRcut] using
        (folded_carry_transition r L i hi hr.2.2.2.1).2
    · change carry q ((L+1)-i) =
        (fiveQ (actualFive r q a b p L i) (r i)+carry q ((L+1)-(i+1)))/10
      rw [hQ]
      simpa only [hMid] using
        (folded_carry_transition q (L+1) i (by omega) hq.2.2.2.1).2
    · change carry a ((L+1)-i) =
        (fiveA (actualFive r q a b p L i) (r i)
          (carry q ((L+1)-(i+1)))+carry a ((L+1)-(i+1)))/10
      rw [hA]
      simpa only [hMid] using
        (folded_carry_transition a (L+1) i (by omega) ha.2.2.2.1).2
    · change carry b ((L+1)-i) =
        (fiveB (actualFive r q a b p L i) (r i)
          (carry q ((L+1)-(i+1))) (carry a ((L+1)-(i+1)))+
          carry b ((L+1)-(i+1)))/10
      rw [hB]
      simpa only [hMid] using
        (folded_carry_transition b (L+1) i (by omega) hb.2.2.2.1).2
    · change carry p ((L+2)-i) =
        (fiveP (actualFive r q a b p L i) (r i)
          (carry q ((L+1)-(i+1))) (carry a ((L+1)-(i+1)))+
          carry p ((L+2)-(i+1)))/10
      rw [hP]
      simpa only [hPcut] using
        (folded_carry_transition p (L+2) i (by omega) hp.2.2.2.1).2
    · change
        (fiveP (actualFive r q a b p L i) (r i)
          (carry q ((L+1)-(i+1))) (carry a ((L+1)-(i+1)))+carry p i)%10+
        (fiveP (actualFive r q a b p L i) (r i)
          (carry q ((L+1)-(i+1))) (carry a ((L+1)-(i+1)))+
          carry p ((L+2)-(i+1)))%10 = nextColumns p (L+2) i
      rw [hP]
      simpa only [hPcut] using
        (folded_emission_no_overflow p (L+2) i (by omega) hp.2.2.2.1 hpNG).symm
  · simp only [nextFive, hQ, hA, hB, hP] <;>
      simp only [actualFive, Nat.add_sub_cancel, carry]

/-- At the actual central column the even/odd width geometry supplies every
centre compatibility equation; no separate meeting premise is required. -/
theorem actual_five_center_compatible
    (r q a b p : Nat → Nat) (L j : Nat)
    (hr : Admissible L r) (hq : Admissible (L+1) q)
    (ha : Admissible (L+1) a) (hb : Admissible (L+1) b)
    (hp : Admissible (L+2) p)
    (hrG : carry r L = 1) (hqNG : carry q (L+1) = 0)
    (haNG : carry a (L+1) = 0) (hbG : carry b (L+1) = 1)
    (hpNG : carry p (L+2) = 0)
    (hrq : ∀ k, k < L+1 → nextColumns r L k = q k)
    (hqa : ∀ k, k < L+1 → nextColumns q (L+1) k = a k)
    (hab : ∀ k, k < L+1 → nextColumns a (L+1) k = b k)
    (hbp : ∀ k, k < L+2 → nextColumns b (L+1) k = p k)
    (hgeom : L+2 = 2*j+14) :
    CenterCompatible (actualFive r q a b p L (j+6))
      (r (j+6)) (carry r (L-((j+6)+1)))
      (carry q ((L+1)-((j+6)+1))) (carry a ((L+1)-((j+6)+1)))
      (carry b ((L+1)-((j+6)+1))) (carry p ((L+2)-((j+6)+1))) := by
  have hi0 : 1 ≤ j+6 := by omega
  have hi : j+6 < L := by omega
  obtain ⟨hQ, hA, hB, hP⟩ :=
    actual_five_columns r q a b p L (j+6) hr hq ha hb
      hrG hqNG haNG hbG hrq hqa hab hbp hi0 hi
  have hSymR : L-1-(j+6) = (j+6)-1 := by omega
  have hrSym := hr.2.2.2.1 (j+6) hi
  rw [hSymR] at hrSym
  have hRhigh : L-(j+6) = j+6 := by omega
  have hRnext : L-((j+6)+1) = (j+6)-1 := by omega
  have hMidNext : (L+1)-((j+6)+1) = j+6 := by omega
  have hPnext : (L+2)-((j+6)+1) = (j+6)+1 := by omega
  have hMidCenter : j+6 = (L+1)-1-(j+6) := by omega
  have hqEven := hq.2.2.2.2 (j+6) (by omega) hMidCenter
  have haEven := ha.2.2.2.2 (j+6) (by omega) hMidCenter
  have hbEven := hb.2.2.2.2 (j+6) (by omega) hMidCenter
  unfold CenterCompatible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hrSym
  · change carry r (j+6) = carry r (L-(j+6))
    rw [hRhigh]
  · change carry r (L-((j+6)+1)) = carry r ((j+6)-1)
    rw [hRnext]
  · rw [hQ]
    exact hqEven
  · rw [hA]
    exact haEven
  · rw [hB]
    exact hbEven
  · change carry q ((L+1)-((j+6)+1)) = carry q (j+6)
    rw [hMidNext]
  · change carry a ((L+1)-((j+6)+1)) = carry a (j+6)
    rw [hMidNext]
  · change carry b ((L+1)-((j+6)+1)) = carry b (j+6)
    rw [hMidNext]
  · change
      (fiveP (actualFive r q a b p L (j+6)) (r (j+6))
        (carry q ((L+1)-((j+6)+1))) (carry a ((L+1)-((j+6)+1)))+
        carry p (j+6))/10 = carry p ((L+2)-((j+6)+1))
    simpa only [hP, hPnext] using
      (show (p (j+6)+carry p (j+6))/10 = carry p ((j+6)+1) from rfl)


/-- The four actual first-cut possibilities. Only the reflected r and b
carry bits remain free after the six specified outer coefficients. -/
def initialFour : List FiveState := [
  ⟨12, 0, 13, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨12, 0, 13, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1⟩,
  ⟨12, 0, 13, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1⟩,
  ⟨12, 0, 13, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1⟩
]

private theorem bit_cases (n : Nat) (hn : n ≤ 1) : n = 0 ∨ n = 1 := by
  omega

/-- The complete supplied finite history fixes its actual initial state
to the four listed states, including all actual low and reflected cuts. -/
theorem actual_five_initial
    (r q a b p : Nat → Nat) (L : Nat)
    (hr : Admissible L r) (hq : Admissible (L+1) q)
    (ha : Admissible (L+1) a) (hb : Admissible (L+1) b)
    (hp : Admissible (L+2) p)
    (hrG : carry r L = 1) (hqNG : carry q (L+1) = 0)
    (haNG : carry a (L+1) = 0) (hbG : carry b (L+1) = 1)
    (hpNG : carry p (L+2) = 0)
    (hrq : ∀ k, k < L+1 → nextColumns r L k = q k)
    (hqa : ∀ k, k < L+1 → nextColumns q (L+1) k = a k)
    (hab : ∀ k, k < L+1 → nextColumns a (L+1) k = b k)
    (hbp : ∀ k, k < L+2 → nextColumns b (L+1) k = p k)
    (hr0 : r 0 = 12) (hq0 : q 0 = 3)
    (ha0 : a 0 = 6) (hb0 : b 0 = 13) (hp0 : p 0 = 4)
    (hT0 : nextColumns p (L+2) 0 = 9) :
    actualFive r q a b p L 1 ∈ initialFour := by
  have hqBit := carry_bounded q (L+1) hq.2.2.1 L (by omega)
  have hqEmit := folded_emission_no_overflow q (L+1) 0
    (by omega) hq.2.2.2.1 hqNG
  rw [hqa 0 (by omega), hq0, ha0] at hqEmit
  change 6 = 3+(3+carry q L)%10 at hqEmit
  have hQhigh : carry q L = 0 := by omega
  have haBit := carry_bounded a (L+1) ha.2.2.1 L (by omega)
  have haEmit := folded_emission_no_overflow a (L+1) 0
    (by omega) ha.2.2.2.1 haNG
  rw [hab 0 (by omega), ha0, hb0] at haEmit
  change 13 = 6+(6+carry a L)%10 at haEmit
  have hAhigh : carry a L = 1 := by omega
  have hpBit := carry_bounded p (L+2) hp.2.2.1 (L+1) (by omega)
  have hpEmit := folded_emission_no_overflow p (L+2) 0
    (by omega) hp.2.2.2.1 hpNG
  rw [hT0, hp0] at hpEmit
  change 9 = 4+(4+carry p (L+1))%10 at hpEmit
  have hPhigh : carry p (L+1) = 1 := by omega
  have hrBit := carry_bounded r L hr.2.2.1 (L-1) (by omega)
  have hbBit := carry_bounded b (L+1) hb.2.2.1 L (by omega)
  rcases bit_cases _ hrBit with hR | hR <;>
    rcases bit_cases _ hbBit with hB | hB <;>
    simp [actualFive, initialFour, carry,
      hr0, hq0, ha0, hb0, hp0, hQhigh, hAhigh, hPhigh, hR, hB]

#print axioms actual_five_cell_and_next
#print axioms actual_five_center_compatible
#print axioms actual_five_initial

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry
