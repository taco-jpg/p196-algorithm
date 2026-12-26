import P196.Foundations.LychrelDigitSums
namespace P196.LocalDiagnostics.AfterFirstFourNextHelpers
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def NineRunState (a e u : Nat → Nat) (A E L i k : Nat) : Prop :=
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1

def OutgoingNineProfile (u : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))

def FirstFourPhaseProfile (a e : Nat → Nat) (A E i k : Nat) : Prop :=
  e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
  carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) ≤ 1 ∧
  carry a (i+1) ≤ 1 ∧ carry a (A-(i+1)) ≤ 1 ∧
  carry a ((i+1)+1) ≤ 1 ∧ carry a (A-((i+1)+1)) ≤ 1 ∧
  ((k = 4 ∧ a i = 4 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 1 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 1 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a i = 5 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 0 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 0 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a (i+1) = 18 ∧ carry a (A-(i+1)) = 1 ∧
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))

def AfterFourOutgoingProfile (u : Nat → Nat) (L z : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(z+1))
  let theta := carry T (L-(z+1))
  let phi := carry R (L-(z+1))
  (u z=4 ∨ u z=7 ∨ u z=8) ∧ carry u (z+1)=0 ∧
  ((u z=4 ∧ T z=9 ∧ R z=9 ∧ Q z=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T (z+1)=0 ∧ carry R (z+1)=0) ∨
   (u z=7 ∧ T z=14 ∧ R z=9 ∧ Q z=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T (z+1)=1 ∧ carry R (z+1)=0) ∨
   (u z=7 ∧ T z=15 ∧ R z=10 ∧ Q z=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=7 ∧ T z=15 ∧ R z=10 ∧ Q z=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=7 ∧ T z=15 ∧ R z=11 ∧ Q z=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=8 ∧ T z=16 ∧ R z=12 ∧ Q z=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=8 ∧ T z=17 ∧ R z=14 ∧ Q z=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1))

def AfterFourEProfile (e u : Nat → Nat) (E z : Nat) : Prop :=
  (u z=4 → e z=9 ∧ carry e (E-z)=0 ∧ carry e (E-(z+1))=0 ∧ carry e (z+1)=1) ∧
  (u z=7 → (e z=2 ∧ carry e (E-z)=0 ∧ carry e (z+1)=0) ∨
    (e z=11 ∧ carry e (E-z)=1 ∧ carry e (z+1)=1)) ∧
  (u z=8 → (e z=3 ∧ carry e (E-z)=0 ∧ carry e (z+1)=0) ∨
    (e z=12 ∧ carry e (E-z)=1 ∧ carry e (z+1)=1))

def AfterFourAProfile (a e u : Nat → Nat) (A i k : Nat) : Prop :=
  let j := i+1
  let z := j+1
  (k=4 →
    (u z=4 ∧ e z=9 ∧ a z=9 ∧ carry a (z+1)=0 ∧ carry a (A-(z+1))=1) ∨
    (u z=7 ∧ e z=2 ∧ a z=12 ∧ carry a (z+1)=1) ∨
    (u z=8 ∧ e z=3 ∧ a z=13 ∧ carry a (z+1)=1)) ∧
  (k=5 → a j=9 →
    (u z=4 ∧ e z=9 ∧ a z=0 ∧ carry a (z+1)=0) ∨
    (u z=7 ∧ e z=11 ∧ a z=2 ∧ carry a (z+1)=0) ∨
    (u z=8 ∧ e z=12 ∧ a z=3 ∧ carry a (z+1)=0)) ∧
  (k=5 → a j=18 →
    (carry a (A-z)=0 ∧
      ((u z=4 ∧ e z=9 ∧ a z=0 ∧ carry a (z+1)=0) ∨
       (u z=7 ∧ e z=11 ∧ a z=2 ∧ carry a (z+1)=0) ∨
       (u z=8 ∧ e z=12 ∧ a z=3 ∧ carry a (z+1)=0))) ∨
    (carry a (A-z)=1 ∧
      ((u z=4 ∧ e z=9 ∧ a z=9 ∧ carry a (z+1)=1 ∧ carry a (A-(z+1))=1) ∨
       (u z=7 ∧ e z=11 ∧ a z=11 ∧ carry a (z+1)=1) ∨
       (u z=8 ∧ e z=12 ∧ a z=12 ∧ carry a (z+1)=1))))


def AfterFourNineFourOutgoing (u : Nat → Nat) (L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u w=9 ∨ u w=14 ∨ u w=17 ∨ u w=18) ∧
    ((u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=9 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=0 ∧ carry T (w+1)=0 ∧ carry R (w+1)=0) ∨
     (u w=14 ∧ T w=9 ∧ R w=9 ∧ Q w=9 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=0) ∨
     (u w=17 ∧ T w=14 ∧ R w=9 ∧ Q w=9 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=0) ∨
     (u w=17 ∧ T w=15 ∧ R w=10 ∧ Q w=0 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=17 ∧ T w=15 ∧ R w=10 ∧ Q w=1 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=17 ∧ T w=15 ∧ R w=11 ∧ Q w=2 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=18 ∧ T w=16 ∧ R w=12 ∧ Q w=4 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=18 ∧ T w=17 ∧ R w=14 ∧ Q w=9 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1))

def AfterFourNineSevenOutgoing (u : Nat → Nat) (L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u w=7 ∨ u w=8) ∧
    ((u w=7 ∧ T w=14 ∧ R w=9 ∧ Q w=9 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=0) ∨
     (u w=7 ∧ T w=14 ∧ R w=10 ∧ Q w=0 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=7 ∧ T w=14 ∧ R w=10 ∧ Q w=1 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=7 ∧ T w=15 ∧ R w=11 ∧ Q w=2 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=7 ∧ T w=15 ∧ R w=12 ∧ Q w=4 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=8 ∧ T w=16 ∧ R w=14 ∧ Q w=9 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1))

def AfterFourNineEightOutgoing (u : Nat → Nat) (L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u w=9 ∨ u w=12 ∨ u w=13) ∧
    ((u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=0 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=12 ∧ T w=4 ∧ R w=9 ∧ Q w=0 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1) ∨
     (u w=12 ∧ T w=4 ∧ R w=10 ∧ Q w=1 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1) ∨
     (u w=12 ∧ T w=4 ∧ R w=10 ∧ Q w=2 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1) ∨
     (u w=12 ∧ T w=5 ∧ R w=11 ∧ Q w=4 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1) ∨
     (u w=13 ∧ T w=6 ∧ R w=14 ∧ Q w=9 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1))

def AfterFourNineFourIncoming (a e u : Nat → Nat) (A E w k : Nat) : Prop :=
  ((u w=9 ∧ e w=9 ∧ carry e (w+1)=1 ∧ carry e (E-(w+1))=0) ∨
   (u w=14 ∧ e w=4 ∧ carry e (w+1)=0) ∨
   (u w=17 ∧ e w=7 ∧ carry e (w+1)=0) ∨
   (u w=18 ∧ e w=8 ∧ carry e (w+1)=0)) ∧
  carry e (E-w)=0 ∧
  (k=4 → a w=u w ∧ carry a (A-w)=1 ∧ carry a (w+1)=u w/10 ∧
    (u w=9 → carry a (A-(w+1))=1)) ∧
  (k=5 → a w=e w+9*carry a (A-w) ∧ carry a (w+1)=carry a (A-w) ∧
    (e w=9 → carry a (A-w)=0 → carry a (A-(w+1))=0))

def AfterFourNineSevenIncoming (a e u : Nat → Nat) (A E w k : Nat) : Prop :=
  e w+2=u w ∧ carry e (E-w)=0 ∧ carry e (w+1)=0 ∧
  (k=4 → a w+3=e w+9*carry a (A-w) ∧ carry a (w+1)=carry a (A-w)) ∧
  (k=5 → a w+2=e w+9*carry a (A-w) ∧ carry a (w+1)=carry a (A-w))

def AfterFourNineEightIncoming (a e u : Nat → Nat) (A E L w k : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u w=9 ∧ e w=6 ∧ carry e (E-w)=0 ∧ carry e (w+1)=0) ∨
   (u w=12 ∧ e w=9 ∧ carry e (E-w)=0 ∧ carry e (E-(w+1))=0 ∧ carry e (w+1)=0) ∨
   (u w=13 ∧ e w=9 ∧ carry e (E-w)=1 ∧ carry e (E-(w+1))=1 ∧ carry e (w+1)=0)) ∧
  (k=4 → a w+4=e w+9*carry a (A-w) ∧ carry a (w+1)=carry a (A-w)) ∧
  (k=5 → u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=0 ∧
    carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧
    carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1 ∧
    e w=6 ∧ a w+3=e w+9*carry a (A-w) ∧ carry a (w+1)=carry a (A-w))

def AfterFourNineContinuation (a e u : Nat → Nat) (A E L z k : Nat) : Prop :=
  (u z=4 → AfterFourNineFourOutgoing u L (z+1) ∧
    AfterFourNineFourIncoming a e u A E (z+1) k) ∧
  (u z=7 → AfterFourNineSevenOutgoing u L (z+1) ∧
    AfterFourNineSevenIncoming a e u A E (z+1) k) ∧
  (u z=8 → AfterFourNineEightOutgoing u L (z+1) ∧
    AfterFourNineEightIncoming a e u A E L (z+1) k)

private theorem back_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (N-i) = (q i + carry q (N-(i+1))) / 10 := by
  have h := (folded_carry_transition q N i hi hq.2.2.2.1).2
  have he : N-1-i = N-(i+1) := by omega
  simpa only [he] using h

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem nongrowth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hg : carry q L = 0) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-i)) =
      2*q i+carry q i+carry q (L-(i+1)) := by
  have he := next_column_no_overflow q L i hi hq.2.2.2.1 hg
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private structure GrowthFacts (a e : Nat → Nat) (A z : Nat) : Prop where
  value_bound : a (z+1)≤18
  low_bound : carry a ((z+1)+1)≤1
  back_bound : carry a (A-(z+1))≤1
  next_back_bound : carry a (A-((z+1)+1))≤1
  previous_back : carry a (A-z)=(a z+carry a (A-(z+1)))/10
  current_back : carry a (A-(z+1))=(a (z+1)+carry a (A-((z+1)+1)))/10
  low_equation : carry a ((z+1)+1)=(a (z+1)+carry a (z+1))/10
  growth : e (z+1)+10*carry a (A-z)=output a (z+1)+a z+carry a (A-(z+1))
  balance : e (z+1)+10*carry a (A-z)+10*carry a ((z+1)+1)=
    a (z+1)+carry a (z+1)+a z+carry a (A-(z+1))
  output_bound : output a (z+1)≤9

private theorem growth_facts
    (a e : Nat → Nat) (A E z : Nat)
    (ha : Admissible A a) (hAE : E=A+1) (hag : carry a A=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p) (hroom : z+1<A) :
    GrowthFacts a e A z := by
  have hz : z<A := by omega
  have hwE : z+1<E := by omega
  have hprev : (z+1)-1=z := by omega
  have hg := growth_identity a A (z+1) ha hag (by omega) hroom
  rw [hprev,hae (z+1) hwE] at hg
  have hc := column_equation a (z+1)
  refine ⟨ha.2.2.1 (z+1) hroom,
    carry_bounded a A ha.2.2.1 ((z+1)+1) (by omega),
    carry_bounded a A ha.2.2.1 (A-(z+1)) (Nat.sub_le A (z+1)),
    carry_bounded a A ha.2.2.1 (A-((z+1)+1)) (Nat.sub_le A ((z+1)+1)),
    back_equation a A z ha hz,back_equation a A (z+1) ha hroom,rfl,hg,?_,
    output_bounded a (z+1)⟩
  omega

private theorem selected_next_room
    (x A E L : Nat) (_hL30 : 30≤L) (_hEA : E=A+1) (_hLE : L=E+1)
    (_hcenter : x<(E-1)/2) : x+2<A ∧ x+2<E ∧ x+2<L := by
  omega

private theorem selected_original_index (x r : Nat) (_hxr : x=13+r) :
    (12+r)+1=x := by omega

private theorem singleton_nine_interval
    (q : Nat → Nat) (z : Nat) (hz9 : q z=9) :
    ∀ j, z≤j → j<z+1 → q j=9 := by
  intro j hj hj'
  have he : j=z := by omega
  simpa only [he] using hz9

private theorem next_four_scalar
    (v t r q eta theta phi ul tl rl : Nat)
    (_heta : eta≤1) (_htheta : theta≤1) (_hphi : phi≤1)
    (_hv : v≤18) (_ht : t≤18) (_hr : r≤18)
    (_hUB : 1=(v+eta)/10) (_hTB : 1=(t+theta)/10) (_hRB : 1=(r+phi)/10)
    (_hUL : ul=v/10) (_hTL : tl=t/10) (_hRL : rl=r/10)
    (_hUT : t+10*(ul+1)=2*v+eta)
    (_hTR : r+10*(tl+1)=2*t+theta)
    (_hRQ : q+10*(rl+1)=2*r+phi)
    (hQ : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=9) :
    (v=9 ∨ v=14 ∨ v=17 ∨ v=18) ∧
    ((v=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ ul=0 ∧ tl=0 ∧ rl=0) ∨
     (v=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
     (v=17 ∧ t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=0) ∨
     (v=17 ∧ t=15 ∧ r=10 ∧ q=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=1 ∧ rl=1) ∨
     (v=17 ∧ t=15 ∧ r=10 ∧ q=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=1) ∨
     (v=17 ∧ t=15 ∧ r=11 ∧ q=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ ul=1 ∧ tl=1 ∧ rl=1) ∨
     (v=18 ∧ t=16 ∧ r=12 ∧ q=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=1 ∧ rl=1) ∨
     (v=18 ∧ t=17 ∧ r=14 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=1)) := by
  by_cases hv9 : v≤9
  ·
    have h_v : v=9 := by omega
    have h_t : t=9 := by omega
    have h_r : r=9 := by omega
    have h_q : q=9 := by omega
    have h_eta : eta=1 := by omega
    have h_theta : theta=1 := by omega
    have h_phi : phi=1 := by omega
    have h_ul : ul=0 := by omega
    have h_tl : tl=0 := by omega
    have h_rl : rl=0 := by omega
    exact ⟨Or.inl (h_v),Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)⟩
  · have hul1 : ul=1 := by omega
    by_cases ht9 : t≤9
    ·
      have h_v : v=14 := by omega
      have h_t : t=9 := by omega
      have h_r : r=9 := by omega
      have h_q : q=9 := by omega
      have h_eta : eta=1 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=0 := by omega
      exact ⟨Or.inr (Or.inl (h_v)),Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))⟩
    · have htl1 : tl=1 := by omega
      by_cases hr9 : r≤9
      ·
        have h_v : v=17 := by omega
        have h_t : t=14 := by omega
        have h_r : r=9 := by omega
        have h_q : q=9 := by omega
        have h_eta : eta=0 := by omega
        have h_theta : theta=1 := by omega
        have h_phi : phi=1 := by omega
        have h_ul : ul=1 := by omega
        have h_tl : tl=1 := by omega
        have h_rl : rl=0 := by omega
        exact ⟨Or.inr (Or.inr (Or.inl (h_v))),Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))⟩
      · have hrl1 : rl=1 := by omega
        rcases hQ with hq0 | hq1 | hq2 | hq4 | hq9
        ·
          have h_v : v=17 := by omega
          have h_t : t=15 := by omega
          have h_r : r=10 := by omega
          have h_q : q=0 := by omega
          have h_eta : eta=1 := by omega
          have h_theta : theta=0 := by omega
          have h_phi : phi=0 := by omega
          have h_ul : ul=1 := by omega
          have h_tl : tl=1 := by omega
          have h_rl : rl=1 := by omega
          exact ⟨Or.inr (Or.inr (Or.inl (h_v))),Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))))⟩
        ·
          have h_v : v=17 := by omega
          have h_t : t=15 := by omega
          have h_r : r=10 := by omega
          have h_q : q=1 := by omega
          have h_eta : eta=1 := by omega
          have h_theta : theta=0 := by omega
          have h_phi : phi=1 := by omega
          have h_ul : ul=1 := by omega
          have h_tl : tl=1 := by omega
          have h_rl : rl=1 := by omega
          exact ⟨Or.inr (Or.inr (Or.inl (h_v))),Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))⟩
        ·
          have h_v : v=17 := by omega
          have h_t : t=15 := by omega
          have h_r : r=11 := by omega
          have h_q : q=2 := by omega
          have h_eta : eta=1 := by omega
          have h_theta : theta=1 := by omega
          have h_phi : phi=0 := by omega
          have h_ul : ul=1 := by omega
          have h_tl : tl=1 := by omega
          have h_rl : rl=1 := by omega
          exact ⟨Or.inr (Or.inr (Or.inl (h_v))),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))))))⟩
        ·
          have h_v : v=18 := by omega
          have h_t : t=16 := by omega
          have h_r : r=12 := by omega
          have h_q : q=4 := by omega
          have h_eta : eta=0 := by omega
          have h_theta : theta=0 := by omega
          have h_phi : phi=0 := by omega
          have h_ul : ul=1 := by omega
          have h_tl : tl=1 := by omega
          have h_rl : rl=1 := by omega
          exact ⟨Or.inr (Or.inr (Or.inr (h_v))),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))))⟩
        ·
          have h_v : v=18 := by omega
          have h_t : t=17 := by omega
          have h_r : r=14 := by omega
          have h_q : q=9 := by omega
          have h_eta : eta=1 := by omega
          have h_theta : theta=0 := by omega
          have h_phi : phi=1 := by omega
          have h_ul : ul=1 := by omega
          have h_tl : tl=1 := by omega
          have h_rl : rl=1 := by omega
          exact ⟨Or.inr (Or.inr (Or.inr (h_v))),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))))⟩

private theorem next_seven_scalar
    (v t r q eta theta phi ul tl rl : Nat)
    (_heta : eta≤1) (_htheta : theta≤1) (_hphi : phi≤1)
    (_hv : v≤18) (_ht : t≤18) (_hr : r≤18)
    (_hUB : 0=(v+eta)/10) (_hTB : 1=(t+theta)/10) (_hRB : 1=(r+phi)/10)
    (_hUL : ul=v/10) (_hTL : tl=(t+1)/10) (_hRL : rl=r/10)
    (_hUT : t+10*ul=2*v+eta)
    (_hTR : r+10*(tl+1)=2*t+1+theta)
    (_hRQ : q+10*(rl+1)=2*r+phi)
    (hQ : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=9) :
    (v=7 ∨ v=8) ∧
    ((v=7 ∧ t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=0) ∨
     (v=7 ∧ t=14 ∧ r=10 ∧ q=0 ∧ eta=0 ∧ theta=1 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
     (v=7 ∧ t=14 ∧ r=10 ∧ q=1 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
     (v=7 ∧ t=15 ∧ r=11 ∧ q=2 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
     (v=7 ∧ t=15 ∧ r=12 ∧ q=4 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
     (v=8 ∧ t=16 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=1)) := by
  have hv9 : v≤9 := by omega
  have hul0 : ul=0 := by omega
  have ht10 : 10≤t := by
    by_cases ht9 : t≤9
    · have htEq : t=9 := by omega
      have htl1 : tl=1 := by omega
      have hr0 : r=0 := by omega
      omega
    · omega
  have htl1 : tl=1 := by omega
  by_cases hr9 : r≤9
  ·
    have h_v : v=7 := by omega
    have h_t : t=14 := by omega
    have h_r : r=9 := by omega
    have h_q : q=9 := by omega
    have h_eta : eta=0 := by omega
    have h_theta : theta=0 := by omega
    have h_phi : phi=1 := by omega
    have h_ul : ul=0 := by omega
    have h_tl : tl=1 := by omega
    have h_rl : rl=0 := by omega
    exact ⟨Or.inl (h_v),Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)⟩
  · have hrl1 : rl=1 := by omega
    rcases hQ with hq0 | hq1 | hq2 | hq4 | hq9
    ·
      have h_v : v=7 := by omega
      have h_t : t=14 := by omega
      have h_r : r=10 := by omega
      have h_q : q=0 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=0 := by omega
      have h_ul : ul=0 := by omega
      have h_tl : tl=1 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inl (h_v),Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))⟩
    ·
      have h_v : v=7 := by omega
      have h_t : t=14 := by omega
      have h_r : r=10 := by omega
      have h_q : q=1 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=0 := by omega
      have h_tl : tl=1 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inl (h_v),Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))⟩
    ·
      have h_v : v=7 := by omega
      have h_t : t=15 := by omega
      have h_r : r=11 := by omega
      have h_q : q=2 := by omega
      have h_eta : eta=1 := by omega
      have h_theta : theta=0 := by omega
      have h_phi : phi=0 := by omega
      have h_ul : ul=0 := by omega
      have h_tl : tl=1 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inl (h_v),Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))))⟩
    ·
      have h_v : v=7 := by omega
      have h_t : t=15 := by omega
      have h_r : r=12 := by omega
      have h_q : q=4 := by omega
      have h_eta : eta=1 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=0 := by omega
      have h_ul : ul=0 := by omega
      have h_tl : tl=1 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inl (h_v),Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))⟩
    ·
      have h_v : v=8 := by omega
      have h_t : t=16 := by omega
      have h_r : r=14 := by omega
      have h_q : q=9 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=0 := by omega
      have h_tl : tl=1 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (h_v),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))⟩

private theorem next_eight_scalar
    (v t r q eta theta phi ul tl rl : Nat)
    (_heta : eta≤1) (_htheta : theta≤1) (_hphi : phi≤1)
    (_hv : v≤18) (_ht : t≤18) (_hr : r≤18)
    (_hv13 : v≤13)
    (_hUB : 1=(v+eta)/10) (_hTB : 0=(t+theta)/10) (_hRB : 1=(r+phi)/10)
    (_hUL : ul=v/10) (_hTL : tl=(t+1)/10) (_hRL : rl=(r+1)/10)
    (_hUT : t+10*(ul+1)=2*v+eta)
    (_hTR : r+10*tl=2*t+1+theta)
    (_hRQ : q+10*(rl+1)=2*r+1+phi)
    (hQ : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=9) :
    (v=9 ∨ v=12 ∨ v=13) ∧
    ((v=9 ∧ t=9 ∧ r=9 ∧ q=0 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
     (v=12 ∧ t=4 ∧ r=9 ∧ q=0 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
     (v=12 ∧ t=4 ∧ r=10 ∧ q=1 ∧ eta=0 ∧ theta=1 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
     (v=12 ∧ t=4 ∧ r=10 ∧ q=2 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
     (v=12 ∧ t=5 ∧ r=11 ∧ q=4 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
     (v=13 ∧ t=6 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1)) := by
  by_cases hv9 : v≤9
  ·
    have h_v : v=9 := by omega
    have h_t : t=9 := by omega
    have h_r : r=9 := by omega
    have h_q : q=0 := by omega
    have h_eta : eta=1 := by omega
    have h_theta : theta=0 := by omega
    have h_phi : phi=1 := by omega
    have h_ul : ul=0 := by omega
    have h_tl : tl=1 := by omega
    have h_rl : rl=1 := by omega
    exact ⟨Or.inl (h_v),Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)⟩
  · have hul1 : ul=1 := by omega
    have ht7 : t≤7 := by omega
    have htl0 : tl=0 := by omega
    have hrl1 : rl=1 := by omega
    rcases hQ with hq0 | hq1 | hq2 | hq4 | hq9
    ·
      have h_v : v=12 := by omega
      have h_t : t=4 := by omega
      have h_r : r=9 := by omega
      have h_q : q=0 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=0 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (Or.inl (h_v)),Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))⟩
    ·
      have h_v : v=12 := by omega
      have h_t : t=4 := by omega
      have h_r : r=10 := by omega
      have h_q : q=1 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=0 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (Or.inl (h_v)),Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))⟩
    ·
      have h_v : v=12 := by omega
      have h_t : t=4 := by omega
      have h_r : r=10 := by omega
      have h_q : q=2 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (Or.inl (h_v)),Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩))))⟩
    ·
      have h_v : v=12 := by omega
      have h_t : t=5 := by omega
      have h_r : r=11 := by omega
      have h_q : q=4 := by omega
      have h_eta : eta=1 := by omega
      have h_theta : theta=0 := by omega
      have h_phi : phi=1 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (Or.inl (h_v)),Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))⟩
    ·
      have h_v : v=13 := by omega
      have h_t : t=6 := by omega
      have h_r : r=14 := by omega
      have h_q : q=9 := by omega
      have h_eta : eta=0 := by omega
      have h_theta : theta=1 := by omega
      have h_phi : phi=0 := by omega
      have h_ul : ul=1 := by omega
      have h_tl : tl=0 := by omega
      have h_rl : rl=1 := by omega
      exact ⟨Or.inr (Or.inr (h_v)),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h_v,h_t,h_r,h_q,h_eta,h_theta,h_phi,h_ul,h_tl,h_rl⟩)))))⟩

private theorem incoming_offset_scalar
    (a e al b bn c : Nat)
    (_hb : b≤1) (_hbn : bn≤1) (_hal : al≤1)
    (_hBack : b=(a+bn)/10)
    (_hBalance : e+10*al=a+c+b)
    (_hLower : c≤e) (_hUpper : e≤c+9) :
    a+c=e+9*b ∧ al=b := by
  by_cases hb0 : b=0
  · have hal0 : al=0 := by omega
    exact ⟨by omega,by omega⟩
  · have hb1 : b=1 := by omega
    have hal1 : al=1 := by omega
    exact ⟨by omega,by omega⟩

private theorem next_four_e_scalar
    (v e el ebn : Nat)
    (_hel : el≤1) (_hebn : ebn≤1)
    (_hBack : 0=(e+ebn)/10) (_hBalance : v+10*el=e+10)
    (hV : v=9 ∨ v=14 ∨ v=17 ∨ v=18) :
    (v=9 ∧ e=9 ∧ el=1 ∧ ebn=0) ∨
    (v=14 ∧ e=4 ∧ el=0) ∨
    (v=17 ∧ e=7 ∧ el=0) ∨
    (v=18 ∧ e=8 ∧ el=0) := by
  rcases hV with h9 | h14 | h17 | h18
  · exact Or.inl ⟨h9,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨h14,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h17,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h18,by omega,by omega⟩))

private theorem next_four_phase_four_a_scalar
    (v e a al abn : Nat)
    (_ha : a≤18) (_habn : abn≤1) (_hBack : 1=(a+abn)/10)
    (_hLow : al=a/10) (_hBalance : e+10*al=a)
    (hPair : (v=9 ∧ e=9) ∨ (v=14 ∧ e=4) ∨
      (v=17 ∧ e=7) ∨ (v=18 ∧ e=8)) :
    a=v ∧ al=v/10 ∧ (v=9 → abn=1) := by
  rcases hPair with ⟨h9,he9⟩ | ⟨h14,he4⟩ | ⟨h17,he7⟩ | ⟨h18,he8⟩
  · exact ⟨by omega,by omega,by intro _; omega⟩
  · exact ⟨by omega,by omega,by intro h; omega⟩
  · exact ⟨by omega,by omega,by intro h; omega⟩
  · exact ⟨by omega,by omega,by intro h; omega⟩

private theorem next_seven_e_scalar
    (v e el eb ebn : Nat)
    (_he13 : e≤13) (heb : eb≤1) (hebn : ebn≤1) (hel : el≤1)
    (hBack : eb=(e+ebn)/10) (hBalance : v+10*el=e+2+eb)
    (hV : v=7 ∨ v=8) :
    e+2=v ∧ eb=0 ∧ el=0 := by
  have hvLow : 2≤v := by rcases hV with h7 | h8 <;> omega
  have hvHigh : v≤2+9 := by rcases hV with h7 | h8 <;> omega
  obtain ⟨hEq,hLow⟩ := incoming_offset_scalar e v el eb ebn 2
    heb hebn hel hBack hBalance hvLow hvHigh
  have heb0 : eb=0 := by rcases hV with h7 | h8 <;> omega
  exact ⟨by omega,heb0,by omega⟩

private theorem next_eight_e_scalar
    (v e el eb ebn : Nat)
    (_he13 : e≤13) (_heb : eb≤1) (_hebn : ebn≤1) (_hel : el≤1)
    (_hBack : eb=(e+ebn)/10) (_hBalance : v+10*el=e+3+eb)
    (hV : v=9 ∨ v=12 ∨ v=13) :
    (v=9 ∧ e=6 ∧ eb=0 ∧ el=0) ∨
    (v=12 ∧ e=9 ∧ eb=0 ∧ ebn=0 ∧ el=0) ∨
    (v=13 ∧ e=9 ∧ eb=1 ∧ ebn=1 ∧ el=0) := by
  rcases hV with h9 | h12 | h13
  · obtain ⟨hEq,hLow⟩ := incoming_offset_scalar e v el eb ebn 3
      _heb _hebn _hel _hBack _hBalance (by omega) (by omega)
    have hb0 : eb=0 := by
      by_cases hb : eb=0
      · exact hb
      · have hb1 : eb=1 := by omega
        rw [hb1,h9] at hEq
        omega
    exact Or.inl ⟨h9,by omega,hb0,by omega⟩
  · obtain ⟨hEq,hLow⟩ := incoming_offset_scalar e v el eb ebn 3
      _heb _hebn _hel _hBack _hBalance (by omega) (by omega)
    have hb0 : eb=0 := by
      by_cases hb : eb=0
      · exact hb
      · have hb1 : eb=1 := by omega
        rw [hb1,h12] at hEq
        omega
    have he9 : e=9 := by omega
    have hbn0 : ebn=0 := by
      rw [hb0,he9] at _hBack
      omega
    exact Or.inr (Or.inl ⟨h12,he9,hb0,hbn0,by omega⟩)
  · have hl0 : el=0 := by omega
    have hb1 : eb=1 := by
      by_cases hb : eb=0
      · have he10 : e=10 := by omega
        rw [hb,he10] at _hBack
        omega
      · omega
    have he9 : e=9 := by omega
    have hbn1 : ebn=1 := by
      rw [hb1,he9] at _hBack
      omega
    exact Or.inr (Or.inr ⟨h13,he9,hb1,hbn1,hl0⟩)

private theorem outgoing_next_four
    (u : Nat → Nat) (L w : Nat) (hu : Admissible L u) (hw : w<L)
    (hU0 : carry u L=0) (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u w=0) (hUB : carry u (L-w)=1)
    (hTL : carry (nextColumns u L) w=0)
    (hTB : carry (nextColumns u L) (L-w)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) w=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-w)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 ∨ Q w=9) :
    AfterFourNineFourOutgoing u L w := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T w=0 at hTL
  change carry T (L-w)=1 at hTB
  change carry R w=0 at hRL
  change carry R (L-w)=1 at hRB
  change Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 ∨ Q w=9 at hCover
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hEta := carry_bounded u L hu.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have hTheta := carry_bounded T L hT.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have hPhi := carry_bounded R L hR.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have ub := back_equation u L w hu hw
  have tb := back_equation T L w hT hw
  have rb := back_equation R L w hR hw
  rw [hUB] at ub
  rw [hTB] at tb
  rw [hRB] at rb
  have ul : carry u (w+1)=(u w+0)/10 := by
    change (u w+carry u w)/10=(u w+0)/10
    rw [hUL]
  have tl : carry T (w+1)=(T w+0)/10 := by
    change (T w+carry T w)/10=(T w+0)/10
    rw [hTL]
  have rl : carry R (w+1)=(R w+0)/10 := by
    change (R w+carry R w)/10=(R w+0)/10
    rw [hRL]
  have ut := nongrowth_equation u L w hu hw hU0
  have tr := nongrowth_equation T L w hT hw hT0
  have rq := nongrowth_equation R L w hR hw hR0
  change T w+10*(carry u (w+1)+carry u (L-w))=
    2*u w+carry u w+carry u (L-(w+1)) at ut
  change R w+10*(carry T (w+1)+carry T (L-w))=
    2*T w+carry T w+carry T (L-(w+1)) at tr
  change Q w+10*(carry R (w+1)+carry R (L-w))=
    2*R w+carry R w+carry R (L-(w+1)) at rq
  rw [hUL,hUB] at ut
  rw [hTL,hTB] at tr
  rw [hRL,hRB] at rq
  exact next_four_scalar (u w) (T w) (R w) (Q w)
    (carry u (L-(w+1))) (carry T (L-(w+1))) (carry R (L-(w+1)))
    (carry u (w+1)) (carry T (w+1)) (carry R (w+1))
    hEta hTheta hPhi (hu.2.2.1 w hw) (hT.2.2.1 w hw) (hR.2.2.1 w hw)
    ub tb rb (by simpa only [Nat.add_zero] using ul)
    (by simpa only [Nat.add_zero] using tl) (by simpa only [Nat.add_zero] using rl)
    (by simpa only [Nat.add_zero] using ut)
    (by simpa only [Nat.add_zero] using tr) (by simpa only [Nat.add_zero] using rq) hCover

private theorem outgoing_next_seven
    (u : Nat → Nat) (L w : Nat) (hu : Admissible L u) (hw : w<L)
    (hU0 : carry u L=0) (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u w=0) (hUB : carry u (L-w)=0)
    (hTL : carry (nextColumns u L) w=1)
    (hTB : carry (nextColumns u L) (L-w)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) w=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-w)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 ∨ Q w=9) :
    AfterFourNineSevenOutgoing u L w := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T w=1 at hTL
  change carry T (L-w)=1 at hTB
  change carry R w=0 at hRL
  change carry R (L-w)=1 at hRB
  change Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 ∨ Q w=9 at hCover
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hEta := carry_bounded u L hu.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have hTheta := carry_bounded T L hT.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have hPhi := carry_bounded R L hR.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have ub := back_equation u L w hu hw
  have tb := back_equation T L w hT hw
  have rb := back_equation R L w hR hw
  rw [hUB] at ub
  rw [hTB] at tb
  rw [hRB] at rb
  have ul : carry u (w+1)=(u w+0)/10 := by
    change (u w+carry u w)/10=(u w+0)/10
    rw [hUL]
  have tl : carry T (w+1)=(T w+1)/10 := by
    change (T w+carry T w)/10=(T w+1)/10
    rw [hTL]
  have rl : carry R (w+1)=(R w+0)/10 := by
    change (R w+carry R w)/10=(R w+0)/10
    rw [hRL]
  have ut := nongrowth_equation u L w hu hw hU0
  have tr := nongrowth_equation T L w hT hw hT0
  have rq := nongrowth_equation R L w hR hw hR0
  change T w+10*(carry u (w+1)+carry u (L-w))=
    2*u w+carry u w+carry u (L-(w+1)) at ut
  change R w+10*(carry T (w+1)+carry T (L-w))=
    2*T w+carry T w+carry T (L-(w+1)) at tr
  change Q w+10*(carry R (w+1)+carry R (L-w))=
    2*R w+carry R w+carry R (L-(w+1)) at rq
  rw [hUL,hUB] at ut
  rw [hTL,hTB] at tr
  rw [hRL,hRB] at rq
  exact next_seven_scalar (u w) (T w) (R w) (Q w)
    (carry u (L-(w+1))) (carry T (L-(w+1))) (carry R (L-(w+1)))
    (carry u (w+1)) (carry T (w+1)) (carry R (w+1))
    hEta hTheta hPhi (hu.2.2.1 w hw) (hT.2.2.1 w hw) (hR.2.2.1 w hw)
    ub tb rb (by simpa only [Nat.add_zero] using ul)
    (by simpa only [Nat.add_zero] using tl) (by simpa only [Nat.add_zero] using rl)
    (by simpa only [Nat.add_zero] using ut)
    (by simpa only [Nat.add_zero] using tr) (by simpa only [Nat.add_zero] using rq) hCover

private theorem outgoing_next_eight
    (u : Nat → Nat) (L w : Nat) (hu : Admissible L u) (hw : w<L)
    (hU0 : carry u L=0) (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u w=0) (hUB : carry u (L-w)=1)
    (hTL : carry (nextColumns u L) w=1)
    (hTB : carry (nextColumns u L) (L-w)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) w=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-w)=1)
    (hv13 : u w≤13)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 ∨ Q w=9) :
    AfterFourNineEightOutgoing u L w := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T w=1 at hTL
  change carry T (L-w)=0 at hTB
  change carry R w=1 at hRL
  change carry R (L-w)=1 at hRB
  change Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 ∨ Q w=9 at hCover
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hEta := carry_bounded u L hu.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have hTheta := carry_bounded T L hT.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have hPhi := carry_bounded R L hR.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have ub := back_equation u L w hu hw
  have tb := back_equation T L w hT hw
  have rb := back_equation R L w hR hw
  rw [hUB] at ub
  rw [hTB] at tb
  rw [hRB] at rb
  have ul : carry u (w+1)=(u w+0)/10 := by
    change (u w+carry u w)/10=(u w+0)/10
    rw [hUL]
  have tl : carry T (w+1)=(T w+1)/10 := by
    change (T w+carry T w)/10=(T w+1)/10
    rw [hTL]
  have rl : carry R (w+1)=(R w+1)/10 := by
    change (R w+carry R w)/10=(R w+1)/10
    rw [hRL]
  have ut := nongrowth_equation u L w hu hw hU0
  have tr := nongrowth_equation T L w hT hw hT0
  have rq := nongrowth_equation R L w hR hw hR0
  change T w+10*(carry u (w+1)+carry u (L-w))=
    2*u w+carry u w+carry u (L-(w+1)) at ut
  change R w+10*(carry T (w+1)+carry T (L-w))=
    2*T w+carry T w+carry T (L-(w+1)) at tr
  change Q w+10*(carry R (w+1)+carry R (L-w))=
    2*R w+carry R w+carry R (L-(w+1)) at rq
  rw [hUL,hUB] at ut
  rw [hTL,hTB] at tr
  rw [hRL,hRB] at rq
  exact next_eight_scalar (u w) (T w) (R w) (Q w)
    (carry u (L-(w+1))) (carry T (L-(w+1))) (carry R (L-(w+1)))
    (carry u (w+1)) (carry T (w+1)) (carry R (w+1))
    hEta hTheta hPhi (hu.2.2.1 w hw) (hT.2.2.1 w hw) (hR.2.2.1 w hw)
    hv13
    ub tb rb (by simpa only [Nat.add_zero] using ul)
    (by simpa only [Nat.add_zero] using tl) (by simpa only [Nat.add_zero] using rl)
    (by simpa only [Nat.add_zero] using ut)
    (by simpa only [Nat.add_zero] using tr) (by simpa only [Nat.add_zero] using rq) hCover

private def FourASeed (a e : Nat → Nat) (A z k : Nat) : Prop :=
  (k=4 ∧ e z=9 ∧ a z=9 ∧ carry a (z+1)=0 ∧ carry a (A-(z+1))=1) ∨
  (k=5 ∧ e z=9 ∧ ((a z=0 ∧ carry a (z+1)=0) ∨
    (a z=9 ∧ carry a (z+1)=1 ∧ carry a (A-(z+1))=1)))

private def SevenASeed (a e : Nat → Nat) (_A z k : Nat) : Prop :=
  (k=4 ∧ e z=2 ∧ a z=12 ∧ carry a (z+1)=1) ∨
  (k=5 ∧ e z=11 ∧ ((a z=2 ∧ carry a (z+1)=0) ∨
    (a z=11 ∧ carry a (z+1)=1)))

private def EightASeed (a e : Nat → Nat) (_A z k : Nat) : Prop :=
  (k=4 ∧ e z=3 ∧ a z=13 ∧ carry a (z+1)=1) ∨
  (k=5 ∧ e z=12 ∧ ((a z=3 ∧ carry a (z+1)=0) ∨
    (a z=12 ∧ carry a (z+1)=1)))

private theorem select_four_a_seed
    (a e u : Nat → Nat) (A E i k : Nat)
    (hFirst : FirstFourPhaseProfile a e A E i k)
    (hAP : AfterFourAProfile a e u A i k)
    (hU : u ((i+1)+1)=4) : FourASeed a e A ((i+1)+1) k := by
  let j := i+1
  let z := j+1
  change u z=4 at hU
  unfold FirstFourPhaseProfile at hFirst
  obtain ⟨_hE14,_hEL,_hEB,_hEBNext,_hALBound,_hABBound,
    _hALNextBound,_hABNextBound,hCases⟩ := hFirst
  rcases hCases with hFour | hFiveNine | hFiveEighteen
  · obtain ⟨hk4,_hPrevious,_haNine,_hLowJ,_hBackPrevious,
      _hBackJ,_hLowZ,_hBackZ,_hNextRoom⟩ := hFour
    rcases hAP.1 hk4 with h4 | h7 | h8
    · obtain ⟨_hu,he,ha,hl,hb⟩ := h4
      exact Or.inl ⟨hk4,he,ha,hl,hb⟩
    · have hOther := h7.1
      change u z=7 at hOther
      omega
    · have hOther := h8.1
      change u z=8 at hOther
      omega
  · obtain ⟨hk5,_hPrevious,haNine,_hLowJ,_hBackPrevious,
      _hBackJ,_hLowZ,_hBackZ,_hNextRoom⟩ := hFiveNine
    rcases hAP.2.1 hk5 haNine with h4 | h7 | h8
    · obtain ⟨_hu,he,ha,hl⟩ := h4
      exact Or.inr ⟨hk5,he,Or.inl ⟨ha,hl⟩⟩
    · have hOther := h7.1
      change u z=7 at hOther
      omega
    · have hOther := h8.1
      change u z=8 at hOther
      omega
  · obtain ⟨hk5,haEighteen,_hBackJ,_hLowZ,_hPrevious⟩ := hFiveEighteen
    rcases hAP.2.2 hk5 haEighteen with ⟨_hb0,hLow⟩ | ⟨_hb1,hHigh⟩
    · rcases hLow with h4 | h7 | h8
      · obtain ⟨_hu,he,ha,hl⟩ := h4
        exact Or.inr ⟨hk5,he,Or.inl ⟨ha,hl⟩⟩
      · have hOther := h7.1
        change u z=7 at hOther
        omega
      · have hOther := h8.1
        change u z=8 at hOther
        omega
    · rcases hHigh with h4 | h7 | h8
      · obtain ⟨_hu,he,ha,hl,hb⟩ := h4
        exact Or.inr ⟨hk5,he,Or.inr ⟨ha,hl,hb⟩⟩
      · have hOther := h7.1
        change u z=7 at hOther
        omega
      · have hOther := h8.1
        change u z=8 at hOther
        omega

private theorem select_seven_a_seed
    (a e u : Nat → Nat) (A E i k : Nat)
    (hFirst : FirstFourPhaseProfile a e A E i k)
    (hAP : AfterFourAProfile a e u A i k)
    (hU : u ((i+1)+1)=7) : SevenASeed a e A ((i+1)+1) k := by
  let j := i+1
  let z := j+1
  change u z=7 at hU
  unfold FirstFourPhaseProfile at hFirst
  obtain ⟨_hE14,_hEL,_hEB,_hEBNext,_hALBound,_hABBound,
    _hALNextBound,_hABNextBound,hCases⟩ := hFirst
  rcases hCases with hFour | hFiveNine | hFiveEighteen
  · obtain ⟨hk4,_hPrevious,_haNine,_hLowJ,_hBackPrevious,
      _hBackJ,_hLowZ,_hBackZ,_hNextRoom⟩ := hFour
    rcases hAP.1 hk4 with h4 | h7 | h8
    · have hOther := h4.1
      change u z=4 at hOther
      omega
    · obtain ⟨_hu,he,ha,hl⟩ := h7
      exact Or.inl ⟨hk4,he,ha,hl⟩
    · have hOther := h8.1
      change u z=8 at hOther
      omega
  · obtain ⟨hk5,_hPrevious,haNine,_hLowJ,_hBackPrevious,
      _hBackJ,_hLowZ,_hBackZ,_hNextRoom⟩ := hFiveNine
    rcases hAP.2.1 hk5 haNine with h4 | h7 | h8
    · have hOther := h4.1
      change u z=4 at hOther
      omega
    · obtain ⟨_hu,he,ha,hl⟩ := h7
      exact Or.inr ⟨hk5,he,Or.inl ⟨ha,hl⟩⟩
    · have hOther := h8.1
      change u z=8 at hOther
      omega
  · obtain ⟨hk5,haEighteen,_hBackJ,_hLowZ,_hPrevious⟩ := hFiveEighteen
    rcases hAP.2.2 hk5 haEighteen with ⟨_hb0,hLow⟩ | ⟨_hb1,hHigh⟩
    · rcases hLow with h4 | h7 | h8
      · have hOther := h4.1
        change u z=4 at hOther
        omega
      · obtain ⟨_hu,he,ha,hl⟩ := h7
        exact Or.inr ⟨hk5,he,Or.inl ⟨ha,hl⟩⟩
      · have hOther := h8.1
        change u z=8 at hOther
        omega
    · rcases hHigh with h4 | h7 | h8
      · have hOther := h4.1
        change u z=4 at hOther
        omega
      · obtain ⟨_hu,he,ha,hl⟩ := h7
        exact Or.inr ⟨hk5,he,Or.inr ⟨ha,hl⟩⟩
      · have hOther := h8.1
        change u z=8 at hOther
        omega

private theorem select_eight_a_seed
    (a e u : Nat → Nat) (A E i k : Nat)
    (hFirst : FirstFourPhaseProfile a e A E i k)
    (hAP : AfterFourAProfile a e u A i k)
    (hU : u ((i+1)+1)=8) : EightASeed a e A ((i+1)+1) k := by
  let j := i+1
  let z := j+1
  change u z=8 at hU
  unfold FirstFourPhaseProfile at hFirst
  obtain ⟨_hE14,_hEL,_hEB,_hEBNext,_hALBound,_hABBound,
    _hALNextBound,_hABNextBound,hCases⟩ := hFirst
  rcases hCases with hFour | hFiveNine | hFiveEighteen
  · obtain ⟨hk4,_hPrevious,_haNine,_hLowJ,_hBackPrevious,
      _hBackJ,_hLowZ,_hBackZ,_hNextRoom⟩ := hFour
    rcases hAP.1 hk4 with h4 | h7 | h8
    · have hOther := h4.1
      change u z=4 at hOther
      omega
    · have hOther := h7.1
      change u z=7 at hOther
      omega
    · obtain ⟨_hu,he,ha,hl⟩ := h8
      exact Or.inl ⟨hk4,he,ha,hl⟩
  · obtain ⟨hk5,_hPrevious,haNine,_hLowJ,_hBackPrevious,
      _hBackJ,_hLowZ,_hBackZ,_hNextRoom⟩ := hFiveNine
    rcases hAP.2.1 hk5 haNine with h4 | h7 | h8
    · have hOther := h4.1
      change u z=4 at hOther
      omega
    · have hOther := h7.1
      change u z=7 at hOther
      omega
    · obtain ⟨_hu,he,ha,hl⟩ := h8
      exact Or.inr ⟨hk5,he,Or.inl ⟨ha,hl⟩⟩
  · obtain ⟨hk5,haEighteen,_hBackJ,_hLowZ,_hPrevious⟩ := hFiveEighteen
    rcases hAP.2.2 hk5 haEighteen with ⟨_hb0,hLow⟩ | ⟨_hb1,hHigh⟩
    · rcases hLow with h4 | h7 | h8
      · have hOther := h4.1
        change u z=4 at hOther
        omega
      · have hOther := h7.1
        change u z=7 at hOther
        omega
      · obtain ⟨_hu,he,ha,hl⟩ := h8
        exact Or.inr ⟨hk5,he,Or.inl ⟨ha,hl⟩⟩
    · rcases hHigh with h4 | h7 | h8
      · have hOther := h4.1
        change u z=4 at hOther
        omega
      · have hOther := h7.1
        change u z=7 at hOther
        omega
      · obtain ⟨_hu,he,ha,hl⟩ := h8
        exact Or.inr ⟨hk5,he,Or.inr ⟨ha,hl⟩⟩

private theorem next_four_incoming
    (a e u : Nat → Nat) (A E L z k : Nat)
    (hA : GrowthFacts a e A z) (hE : GrowthFacts e u E z)
    (hSeed : FourASeed a e A z k)
    (hEP : AfterFourEProfile e u E z) (hU : u z=4)
    (hOut : AfterFourNineFourOutgoing u L (z+1)) :
    AfterFourNineFourIncoming a e u A E (z+1) k := by
  obtain ⟨av,alB,abB,anB,aprev,aback,alow,_ag,abal,_ao⟩ := hA
  obtain ⟨_ev,elB,_ebB,enB,_eprev,eback,_elow,_eg,ebal,_eo⟩ := hE
  obtain ⟨he9,heb0,hebn0,hel1⟩ := hEP.1 hU
  have hEB : 0=(e (z+1)+carry e (E-((z+1)+1)))/10 := by
    simpa only [hebn0] using eback
  have hBalance : u (z+1)+10*carry e ((z+1)+1)=e (z+1)+10 := by
    rw [he9,heb0,hebn0,hel1] at ebal
    omega
  have hPairs := next_four_e_scalar (u (z+1)) (e (z+1))
    (carry e ((z+1)+1)) (carry e (E-((z+1)+1))) elB enB hEB hBalance hOut.1
  have hSmallPairs : (u (z+1)=9 ∧ e (z+1)=9) ∨
      (u (z+1)=14 ∧ e (z+1)=4) ∨ (u (z+1)=17 ∧ e (z+1)=7) ∨
      (u (z+1)=18 ∧ e (z+1)=8) := by
    rcases hPairs with h9 | h14 | h17 | h18
    · exact Or.inl ⟨h9.1,h9.2.1⟩
    · exact Or.inr (Or.inl ⟨h14.1,h14.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h17.1,h17.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h18.1,h18.2.1⟩))
  have heRange : 4≤e (z+1) ∧ e (z+1)≤9 := by
    rcases hSmallPairs with h9 | h14 | h17 | h18 <;> omega
  refine ⟨hPairs,hebn0,?_,?_⟩
  · intro hk4
    rcases hSeed with ⟨_hk,_he,ha9,hal0,hab1⟩ | ⟨hk5,_he,_hcase⟩
    · have hOld : carry a (A-z)=1 := by rw [ha9,hab1] at aprev; omega
      have hBack : 1=(a (z+1)+carry a (A-((z+1)+1)))/10 := by
        simpa only [hab1] using aback
      have hLow : carry a ((z+1)+1)=a (z+1)/10 := by
        simpa only [hal0,Nat.add_zero] using alow
      have hNorm : e (z+1)+10*carry a ((z+1)+1)=a (z+1) := by
        rw [hOld,ha9,hal0,hab1] at abal
        omega
      have hResult := next_four_phase_four_a_scalar (u (z+1)) (e (z+1))
        (a (z+1)) (carry a ((z+1)+1)) (carry a (A-((z+1)+1)))
        av anB hBack hLow hNorm hSmallPairs
      exact ⟨hResult.1,hab1,hResult.2.1,hResult.2.2⟩
    · omega
  · intro hk5
    have hNorm : e (z+1)+10*carry a ((z+1)+1)=
        a (z+1)+0+carry a (A-(z+1)) := by
      rcases hSeed with ⟨hk4,_he,_ha,_hl,_hb⟩ | ⟨_hk,_he,hCases⟩
      · omega
      · rcases hCases with ⟨ha0,hl0⟩ | ⟨ha9,hl1,hb1⟩
        · have hOld : carry a (A-z)=0 := by rw [ha0] at aprev; omega
          rw [hOld,ha0,hl0] at abal
          omega
        · have hOld : carry a (A-z)=1 := by rw [ha9,hb1] at aprev; omega
          rw [hOld,ha9,hl1,hb1] at abal
          omega
    obtain ⟨hEq,hLow⟩ := incoming_offset_scalar (a (z+1)) (e (z+1))
      (carry a ((z+1)+1)) (carry a (A-(z+1))) (carry a (A-((z+1)+1))) 0
      abB anB alB aback hNorm (by omega) (by omega)
    refine ⟨by simpa only [Nat.add_zero] using hEq,hLow,?_⟩
    intro heNine hbZero
    omega

private theorem next_seven_incoming
    (a e u : Nat → Nat) (A E L z k : Nat)
    (hA : GrowthFacts a e A z) (hE : GrowthFacts e u E z)
    (hSeed : SevenASeed a e A z k)
    (hEP : AfterFourEProfile e u E z) (hU : u z=7)
    (hOut : AfterFourNineSevenOutgoing u L (z+1)) :
    AfterFourNineSevenIncoming a e u A E (z+1) k := by
  obtain ⟨_av,alB,abB,anB,aprev,aback,_alow,ag,abal,ao⟩ := hA
  obtain ⟨_ev,elB,ebB,enB,_eprev,eback,_elow,_eg,ebal,_eo⟩ := hE
  have he13 : e (z+1)≤13 := by
    rcases hSeed with ⟨_hk,_he,ha12,_hl⟩ | ⟨_hk,_he,hCases⟩
    · have hOld : carry a (A-z)=1 := by rw [ha12] at aprev; omega
      rw [hOld,ha12] at ag
      omega
    · rcases hCases with ⟨ha2,_hl⟩ | ⟨ha11,_hl⟩
      · have hOld : carry a (A-z)=0 := by rw [ha2] at aprev; omega
        rw [hOld,ha2] at ag
        omega
      · have hOld : carry a (A-z)=1 := by rw [ha11] at aprev; omega
        rw [hOld,ha11] at ag
        omega
  have hBalance : u (z+1)+10*carry e ((z+1)+1)=
      e (z+1)+2+carry e (E-(z+1)) := by
    rcases hEP.2.1 hU with ⟨he2,hb0,hl0⟩ | ⟨he11,hb1,hl1⟩
    · rw [he2,hb0,hl0] at ebal
      omega
    · rw [he11,hb1,hl1] at ebal
      omega
  obtain ⟨hEqE,hBackE,hLowE⟩ := next_seven_e_scalar (u (z+1)) (e (z+1))
    (carry e ((z+1)+1)) (carry e (E-(z+1))) (carry e (E-((z+1)+1)))
    he13 ebB enB elB eback hBalance hOut.1
  have heRange : 5≤e (z+1) ∧ e (z+1)≤6 := by
    rcases hOut.1 with h7 | h8 <;> omega
  refine ⟨hEqE,hBackE,hLowE,?_,?_⟩
  · intro hk4
    have hNorm : e (z+1)+10*carry a ((z+1)+1)=
        a (z+1)+3+carry a (A-(z+1)) := by
      rcases hSeed with ⟨_hk,_he,ha12,hl1⟩ | ⟨hk5,_he,_hCases⟩
      · have hOld : carry a (A-z)=1 := by rw [ha12] at aprev; omega
        rw [hOld,ha12,hl1] at abal
        omega
      · omega
    exact incoming_offset_scalar (a (z+1)) (e (z+1))
      (carry a ((z+1)+1)) (carry a (A-(z+1))) (carry a (A-((z+1)+1))) 3
      abB anB alB aback hNorm (by omega) (by omega)
  · intro hk5
    have hNorm : e (z+1)+10*carry a ((z+1)+1)=
        a (z+1)+2+carry a (A-(z+1)) := by
      rcases hSeed with ⟨hk4,_he,_ha,_hl⟩ | ⟨_hk,_he,hCases⟩
      · omega
      · rcases hCases with ⟨ha2,hl0⟩ | ⟨ha11,hl1⟩
        · have hOld : carry a (A-z)=0 := by rw [ha2] at aprev; omega
          rw [hOld,ha2,hl0] at abal
          omega
        · have hOld : carry a (A-z)=1 := by rw [ha11] at aprev; omega
          rw [hOld,ha11,hl1] at abal
          omega
    exact incoming_offset_scalar (a (z+1)) (e (z+1))
      (carry a ((z+1)+1)) (carry a (A-(z+1))) (carry a (A-((z+1)+1))) 2
      abB anB alB aback hNorm (by omega) (by omega)

private theorem next_eight_upper
    (e u : Nat → Nat) (E z : Nat)
    (hE : GrowthFacts e u E z) (hEP : AfterFourEProfile e u E z)
    (hU : u z=8) : u (z+1)≤13 := by
  have hg := hE.growth
  have hb := hE.back_bound
  have ho := hE.output_bound
  rcases hEP.2.2 hU with ⟨he3,hb0,_hl0⟩ | ⟨he12,hb1,_hl1⟩
  · rw [he3,hb0] at hg
    omega
  · rw [he12,hb1] at hg
    omega

private theorem next_eight_incoming
    (a e u : Nat → Nat) (A E L z k : Nat)
    (hA : GrowthFacts a e A z) (hE : GrowthFacts e u E z)
    (hSeed : EightASeed a e A z k)
    (hEP : AfterFourEProfile e u E z) (hU : u z=8)
    (hOut : AfterFourNineEightOutgoing u L (z+1)) :
    AfterFourNineEightIncoming a e u A E L (z+1) k := by
  obtain ⟨_av,alB,abB,anB,aprev,aback,_alow,ag,abal,ao⟩ := hA
  obtain ⟨_ev,elB,ebB,enB,_eprev,eback,elow,_eg,ebal,_eo⟩ := hE
  have he13 : e (z+1)≤13 := by
    rcases hSeed with ⟨_hk,_he,ha13,_hl⟩ | ⟨_hk,_he,hCases⟩
    · have hOld : carry a (A-z)=1 := by rw [ha13] at aprev; omega
      rw [hOld,ha13] at ag
      omega
    · rcases hCases with ⟨ha3,_hl⟩ | ⟨ha12,_hl⟩
      · have hOld : carry a (A-z)=0 := by rw [ha3] at aprev; omega
        rw [hOld,ha3] at ag
        omega
      · have hOld : carry a (A-z)=1 := by rw [ha12] at aprev; omega
        rw [hOld,ha12] at ag
        omega
  have hBalance : u (z+1)+10*carry e ((z+1)+1)=
      e (z+1)+3+carry e (E-(z+1)) := by
    rcases hEP.2.2 hU with ⟨he3,hb0,hl0⟩ | ⟨he12,hb1,hl1⟩
    · rw [he3,hb0,hl0] at ebal
      omega
    · rw [he12,hb1,hl1] at ebal
      omega
  have hPairs := next_eight_e_scalar (u (z+1)) (e (z+1))
    (carry e ((z+1)+1)) (carry e (E-(z+1))) (carry e (E-((z+1)+1)))
    he13 ebB enB elB eback hBalance hOut.1
  have heRange : 6≤e (z+1) ∧ e (z+1)≤9 := by
    rcases hPairs with h9 | h12 | h13 <;> omega
  refine ⟨hPairs,?_,?_⟩
  · intro hk4
    have hNorm : e (z+1)+10*carry a ((z+1)+1)=
        a (z+1)+4+carry a (A-(z+1)) := by
      rcases hSeed with ⟨_hk,_he,ha13,hl1⟩ | ⟨hk5,_he,_hCases⟩
      · have hOld : carry a (A-z)=1 := by rw [ha13] at aprev; omega
        rw [hOld,ha13,hl1] at abal
        omega
      · omega
    exact incoming_offset_scalar (a (z+1)) (e (z+1))
      (carry a ((z+1)+1)) (carry a (A-(z+1))) (carry a (A-((z+1)+1))) 4
      abB anB alB aback hNorm (by omega) (by omega)
  · intro hk5
    have hEL1 : carry e (z+1)=1 := by
      have hEZ12 : e z=12 := by
        rcases hSeed with ⟨hk4,_he,_ha,_hl⟩ | ⟨_hk,he12,_hCases⟩
        · omega
        · exact he12
      rcases hEP.2.2 hU with ⟨he3,_hb,_hl⟩ | ⟨_he,_hb,hl1⟩
      · omega
      · exact hl1
    have hu9 : u (z+1)=9 := by
      rw [hEL1] at elow
      rcases hPairs with h9 | h12 | h13
      · exact h9.1
      · have he9 := h12.2.1
        have hel0 := h12.2.2.2.2
        rw [he9,hel0] at elow
        omega
      · have he9 := h13.2.1
        have hel0 := h13.2.2.2.2
        rw [he9,hel0] at elow
        omega
    have he6 : e (z+1)=6 := by
      rcases hPairs with h9 | h12 | h13 <;> omega
    have hNorm : e (z+1)+10*carry a ((z+1)+1)=
        a (z+1)+3+carry a (A-(z+1)) := by
      rcases hSeed with ⟨hk4,_he,_ha,_hl⟩ | ⟨_hk,_he,hCases⟩
      · omega
      · rcases hCases with ⟨ha3,hl0⟩ | ⟨ha12,hl1⟩
        · have hOld : carry a (A-z)=0 := by rw [ha3] at aprev; omega
          rw [hOld,ha3,hl0] at abal
          omega
        · have hOld : carry a (A-z)=1 := by rw [ha12] at aprev; omega
          rw [hOld,ha12,hl1] at abal
          omega
    have hAResult := incoming_offset_scalar (a (z+1)) (e (z+1))
      (carry a ((z+1)+1)) (carry a (A-(z+1))) (carry a (A-((z+1)+1))) 3
      abB anB alB aback hNorm (by omega) (by omega)
    rcases hOut.2 with h9 | h120 | h121 | h122 | h124 | h139
    · obtain ⟨_hu,ht,hr,hq,heta,htheta,hphi,hul,htl,hrl⟩ := h9
      exact ⟨hu9,ht,hr,hq,heta,htheta,hphi,hul,htl,hrl,he6,hAResult.1,hAResult.2⟩
    · have hOther := h120.1
      omega
    · have hOther := h121.1
      omega
    · have hOther := h122.1
      omega
    · have hOther := h124.1
      omega
    · have hOther := h139.1
      omega

private theorem same_rows_after_four_nine_continuation
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (heu : ∀ p, p<L → nextColumns e E p=u p)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hroom : ((i+1)+1)+1<A)
    (hFirst : FirstFourPhaseProfile a e A E i k)
    (hOP : AfterFourOutgoingProfile u L ((i+1)+1))
    (hEP : AfterFourEProfile e u E ((i+1)+1))
    (hAP : AfterFourAProfile a e u A i k)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L ((i+1)+1)=9)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (((i+1)+1)+1)=0 ∨ Q (((i+1)+1)+1)=1 ∨ Q (((i+1)+1)+1)=2 ∨
      Q (((i+1)+1)+1)=4 ∨ Q (((i+1)+1)+1)=9) :
    AfterFourNineContinuation a e u A E L ((i+1)+1) k := by
  let z := (i+1)+1
  let w := z+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hwA : z+1<A := hroom
  have hwE : z+1<E := by omega
  have hwL : w<L := by dsimp [w]; omega
  have hA := growth_facts a e A E z ha hAE hag hae hwA
  have hE := growth_facts e u E L z he hEL heg heu hwE
  change Q z=9 at hQ9
  change Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 ∨ Q w=9 at hCover
  obtain ⟨_hUcover,hUL,hCases⟩ := hOP
  change carry u w=0 at hUL
  rcases hCases with hFour | hSevenNine | hSevenZero | hSevenOne |
    hSevenTwo | hEightFour | hEightNine
  · obtain ⟨hUZ,_hTz,_hRz,_hQz,hUB,hTB,hRB,hTL,hRL⟩ := hFour
    change u z=4 at hUZ
    have hOut := outgoing_next_four u L w hu hwL hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hCover
    have hSeed := select_four_a_seed a e u A E i k hFirst hAP hUZ
    have hIn := next_four_incoming a e u A E L z k hA hE hSeed hEP hUZ hOut
    refine ⟨?_,?_,?_⟩
    · intro _h
      exact ⟨hOut,hIn⟩
    · intro h7
      change u z=7 at h7
      omega
    · intro h8
      change u z=8 at h8
      omega
  · obtain ⟨hUZ,_hTz,_hRz,_hQz,hUB,hTB,hRB,hTL,hRL⟩ := hSevenNine
    change u z=7 at hUZ
    have hOut := outgoing_next_seven u L w hu hwL hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hCover
    have hSeed := select_seven_a_seed a e u A E i k hFirst hAP hUZ
    have hIn := next_seven_incoming a e u A E L z k hA hE hSeed hEP hUZ hOut
    refine ⟨?_,?_,?_⟩
    · intro h4
      change u z=4 at h4
      omega
    · intro _h
      exact ⟨hOut,hIn⟩
    · intro h8
      change u z=8 at h8
      omega
  · have hQ0 := hSevenZero.2.2.2.1
    change Q z=0 at hQ0
    omega
  · have hQ1 := hSevenOne.2.2.2.1
    change Q z=1 at hQ1
    omega
  · have hQ2 := hSevenTwo.2.2.2.1
    change Q z=2 at hQ2
    omega
  · have hQ4 := hEightFour.2.2.2.1
    change Q z=4 at hQ4
    omega
  · obtain ⟨hUZ,_hTz,_hRz,_hQz,hUB,hTB,hRB,hTL,hRL⟩ := hEightNine
    change u z=8 at hUZ
    have hUpper := next_eight_upper e u E z hE hEP hUZ
    have hOut := outgoing_next_eight u L w hu hwL hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hUpper hCover
    have hSeed := select_eight_a_seed a e u A E i k hFirst hAP hUZ
    have hIn := next_eight_incoming a e u A E L z k hA hE hSeed hEP hUZ hOut
    refine ⟨?_,?_,?_⟩
    · intro h4
      change u z=4 at h4
      omega
    · intro h7
      change u z=7 at h7
      omega
    · intro _h
      exact ⟨hOut,hIn⟩

end P196.LocalDiagnostics.AfterFirstFourNextHelpers
