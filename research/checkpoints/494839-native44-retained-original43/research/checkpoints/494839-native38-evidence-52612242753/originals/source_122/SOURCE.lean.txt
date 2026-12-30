import P196.W20ScalarT240.Terminal13SevenTenThirteenIncomingAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenNineHighEarlyAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenNinthFourteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases : ∀ i : Fin 2, i=0 ∨ i=1 := by
  decide +kernel

private theorem incoming_scalar (t d a l : Nat)
    (tb : t≤18) (db : d≤1) (ab : a≤1) (lb : l≤1)
    (cut9 : a=(t+l)/10)
    (value : (t+d)%10+(7+9*d+a)%10=14) : t=7 ∨ t=16 := by
  have dd : d=0 ∨ d=1 := by omega
  have aa : a=0 ∨ a=1 := by omega
  rcases dd with rfl | rfl <;> rcases aa with rfl | rfl
  · change t%10+7=14 at value
    omega
  · change t%10+8=14 at value
    omega
  · change (t+1)%10+6=14 at value
    omega
  · change (t+1)%10+7=14 at value
    omega

theorem incoming_tenth_select (k j i : Fin 2) (p q r s t b d a l : Nat)
    (tb : t≤18) (bb : b≤1) (db : d≤1) (ab : a≤1) (lb : l≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b)
    (rr : r=2 ∨ r=11) (ss : s=7+9*d) (cut9 : a=(t+l)/10)
    (value : (Terminal13SevenTenThirteenIncoming.image9 k j i p q r s t l).getD 8 0=14) :
    t=7 ∨ t=16 := by
  have low7 := Terminal13SevenTenThirteenIncoming.low_seven
    p q i.val b (Nat.le_of_lt_succ i.isLt) bb pp qq
  have low8 : (r+b)/10≤1 := by rcases rr with hr | hr <;> omega
  have low9 : (s+(r+b)/10)/10=d := by omega
  rw [Terminal13SevenTenThirteenIncoming.image9_value,low7,low9,ss,←cut9] at value
  exact incoming_scalar t d a l tb db ab lb cut9 value

theorem physical_ten (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (tt : t=7 ∨ t=16)
    (tail : t=scalar (base+12)) : False := by
  rcases hb with rfl | rfl | rfl
  · change t=8 at tail
    omega
  · change t=14 at tail
    omega
  · change t=2 at tail
    omega

def source11 (k j i : Fin 2) (p q r s t v : Nat) : List Nat :=
  Terminal13SevenTenThirteenIncoming.source10 k j i p q r s t ++ [v]

def image10 (k j i : Fin 2) (p q r s t v a : Nat) : List Nat :=
  (step 12 (source11 k j i p q r s t v) a).take 10

theorem image10_value (k j i : Fin 2) (p q r s t v a : Nat) :
    (image10 k j i p q r s t v a).getD 9 0=
      (v+(t+(s+(r+(q+(p+i.val)/10)/10)/10)/10)/10)%10+
        (t+(v+a)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

theorem image10_lower (k j i : Fin 2) (p q r s t v a l : Nat)
    (lb : l≤1) (tt : t=7 ∨ t=16) (cut10 : l=(v+a)/10) :
    6≤(image10 k j i p q r s t v a).getD 9 0 := by
  rw [image10_value,←cut10]
  have delayed : 6≤(t+l)%10 := by rcases tt with ht | ht <;> omega
  omega

def tenth14 (z a : Nat) : List Nat :=
  (step 13 [8,6,6,8,7,10,8,9,14,z] a).take 10
def tenth15 (z a b : Nat) : List Nat := (step 14 (tenth14 z a) b).take 10

private theorem tenth_six : ∀ a b : Fin 2,
    12≤(tenth15 6 a.val b.val).getD 9 0 := by
  decide +kernel
private theorem tenth_seven : ∀ a b : Fin 2,
    12≤(tenth15 7 a.val b.val).getD 9 0 := by
  decide +kernel
private theorem tenth_eight : ∀ a b : Fin 2,
    12≤(tenth15 8 a.val b.val).getD 9 0 := by
  decide +kernel
private theorem tenth_nine : ∀ a b : Fin 2,
    (9+a.val)/10=0 → 12≤(tenth15 9 a.val b.val).getD 9 0 := by
  decide +kernel

theorem tenth15_lower (z : Fin 19) (a b : Fin 2)
    (lower : 6≤z.val) (gate13 : (z.val+a.val)/10=0) :
    12≤(tenth15 z.val a.val b.val).getD 9 0 := by
  have choices : z.val=6 ∨ z.val=7 ∨ z.val=8 ∨ z.val=9 := by omega
  rcases choices with hz | hz | hz | hz
  · simpa only [hz] using tenth_six a b
  · simpa only [hz] using tenth_seven a b
  · simpa only [hz] using tenth_eight a b
  · simpa only [hz] using tenth_nine a b (by simpa only [hz] using gate13)

theorem refined_values (y a c x e : Nat)
    (selected : Terminal13SevenTenThirteenNineHighEarly.SourceCases y a c x e)
    (safe : y≠14) : a=1 ∧ y≤13 := by
  rcases selected with h | h | h | h | h | h <;> omega

#print axioms incoming_tenth_select
#print axioms physical_ten
#print axioms image10_value
#print axioms image10_lower
#print axioms tenth15_lower
#print axioms refined_values
end W20ScalarT240.Terminal13SevenTenThirteenNinthFourteenClosed
