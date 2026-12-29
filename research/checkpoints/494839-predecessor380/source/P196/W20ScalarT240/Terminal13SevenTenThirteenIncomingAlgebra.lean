import P196.W20ScalarT240.Terminal13SevenTenIncomingAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenNextAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source9 (k j i : Fin 2) (p q r s : Nat) : List Nat :=
  Terminal13SevenTenIncoming.source8 k j i p q r ++ [s]

def image8 (k j i : Fin 2) (p q r s a : Nat) : List Nat :=
  (step 12 (source9 k j i p q r s) a).take 8

def source10 (k j i : Fin 2) (p q r s t : Nat) : List Nat :=
  source9 k j i p q r s ++ [t]

def image9 (k j i : Fin 2) (p q r s t a : Nat) : List Nat :=
  (step 12 (source10 k j i p q r s t) a).take 9

private theorem bit_cases : ∀ i : Fin 2, i=0 ∨ i=1 := by
  decide +kernel

theorem image8_value (k j i : Fin 2) (p q r s a : Nat) :
    (image8 k j i p q r s a).getD 7 0=
      (s+(r+(q+(p+i.val)/10)/10)/10)%10+(r+(s+a)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

theorem image9_value (k j i : Fin 2) (p q r s t a : Nat) :
    (image9 k j i p q r s t a).getD 8 0=
      (t+(s+(r+(q+(p+i.val)/10)/10)/10)/10)%10+(s+(t+a)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

theorem low_seven (p q i b : Nat) (ib : i≤1) (bb : b≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b) :
    (q+(p+i)/10)/10=b := by
  have bs : b=0 ∨ b=1 := by omega
  rcases pp with rfl | rfl <;> rcases bs with rfl | rfl <;> omega

theorem eighth_source (p q r i b c d : Nat)
    (ib : i≤1) (rb : r≤18) (bb : b≤1) (cb : c≤1) (db : d≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b) (cut7 : c=(r+d)/10)
    (value : (r+(q+(p+i)/10)/10)%10+(q+c)%10=8) :
    r=2 ∨ r=11 := by
  have low := low_seven p q i b ib bb pp qq
  rw [low,qq] at value
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases bs with rfl | rfl <;> rcases cs with rfl | rfl <;> omega

theorem eighth_upper (p q r s i b d k : Nat)
    (ib : i≤1) (bb : b≤1) (db : d≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b)
    (rr : r=2 ∨ r=11) (cut8 : d=(s+k)/10) :
    (s+(r+(q+(p+i)/10)/10)/10)%10+(r+(s+k)/10)%10≤12 := by
  have low := low_seven p q i b ib bb pp qq
  rw [low,←cut8]
  have reflected : (r+d)%10≤3 := by
    rcases rr with rfl | rfl <;> omega
  have first : (s+(r+b)/10)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  omega

theorem ninth_source (p q r s i b d k x : Nat)
    (ib : i≤1) (sb : s≤18) (bb : b≤1) (db : d≤1) (kb : k≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b)
    (rr : r=2 ∨ r=11) (cut8 : d=(s+k)/10)
    (xx : x=9 ∨ x=10)
    (value : (s+(r+(q+(p+i)/10)/10)/10)%10+(r+(s+k)/10)%10=x) :
    (x=9 ∧ s=7+9*d) ∨ (x=10 ∧ s=8+9*d) := by
  have low := low_seven p q i b ib bb pp qq
  rw [low,←cut8] at value
  have ds : d=0 ∨ d=1 := by omega
  rcases rr with rfl | rfl <;> rcases ds with rfl | rfl <;>
    rcases xx with rfl | rfl <;> omega

theorem physical_eight (base r x : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (rr : r=2 ∨ r=11) (xx : x=9 ∨ x=10 ∨ x=14)
    (rt : r=scalar (base+12)) (xt : x=scalar (base+13)) : False := by
  rcases hb with rfl | rfl | rfl
  · change r=8 at rt
    omega
  · change r=14 at rt
    omega
  · change x=4 at xt
    omega

theorem physical_nine (base s x d : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (db : d≤1)
    (selected : (x=9 ∧ s=7+9*d) ∨ (x=10 ∧ s=8+9*d))
    (st : s=scalar (base+12)) : x=10 ∧ base=0 := by
  rcases hb with rfl | rfl | rfl
  · change s=8 at st
    rcases selected with selected | selected <;> omega
  · change s=14 at st
    rcases selected with selected | selected <;> omega
  · change s=2 at st
    rcases selected with selected | selected <;> omega

theorem image9_ten_lower (k j i : Fin 2) (p q r s t l d a : Nat)
    (db : d≤1) (ab : a≤1) (ss : s=8+9*d) (cut9 : a=(t+l)/10) :
    7≤(image9 k j i p q r s t l).getD 8 0 := by
  rw [image9_value,←cut9]
  have ds : d=0 ∨ d=1 := by omega
  have reflected : 7≤(s+a)%10 := by
    rcases ds with rfl | rfl <;> omega
  omega

theorem image9_nine_bounds (k j i : Fin 2) (p q r s t l d a : Nat)
    (db : d≤1) (ab : a≤1) (ss : s=7+9*d) (cut9 : a=(t+l)/10) :
    6≤(image9 k j i p q r s t l).getD 8 0 ∧
      (image9 k j i p q r s t l).getD 8 0≤17 := by
  rw [image9_value,←cut9]
  have ds : d=0 ∨ d=1 := by omega
  have reflected : 6≤(s+a)%10 ∧ (s+a)%10≤8 := by
    rcases ds with rfl | rfl <;> omega
  have first : (t+(s+(r+(q+(p+i.val)/10)/10)/10)/10)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  omega

def ten14 (y a : Nat) : List Nat :=
  (step 13 [8,6,6,8,7,10,8,10,y] a).take 9
def ten15 (y a b : Nat) : List Nat := (step 14 (ten14 y a) b).take 9
def ten16 (y a b c : Nat) : List Nat := (step 15 (ten15 y a b) c).take 9
def ten17 (y a b c d : Nat) : List Nat := (step 16 (ten16 y a b c) d).take 8

private theorem ten_seven : ∀ a b c d : Fin 2,
    (7+a.val)/10=0 →
    ((ten15 7 a.val b.val).getD 8 0+c.val)/10=0 →
    12≤(ten17 7 a.val b.val c.val d.val).getD 7 0 := by
  decide +kernel

private theorem ten_eight : ∀ a b c d : Fin 2,
    (8+a.val)/10=0 →
    ((ten15 8 a.val b.val).getD 8 0+c.val)/10=0 →
    12≤(ten17 8 a.val b.val c.val d.val).getD 7 0 := by
  decide +kernel

private theorem ten_nine : ∀ a b c d : Fin 2,
    (9+a.val)/10=0 →
    ((ten15 9 a.val b.val).getD 8 0+c.val)/10=0 →
    12≤(ten17 9 a.val b.val c.val d.val).getD 7 0 := by
  decide +kernel

theorem ten_exit_lower (y : Fin 19) (a b c d : Fin 2)
    (lower : 7≤y.val) (gate13 : (y.val+a.val)/10=0)
    (gate15 : ((ten15 y.val a.val b.val).getD 8 0+c.val)/10=0) :
    12≤(ten17 y.val a.val b.val c.val d.val).getD 7 0 := by
  have ys : y.val=7 ∨ y.val=8 ∨ y.val=9 := by omega
  rcases ys with yy | yy | yy
  · simpa only [yy] using ten_seven a b c d
      (by simpa only [yy] using gate13) (by simpa only [yy] using gate15)
  · simpa only [yy] using ten_eight a b c d
      (by simpa only [yy] using gate13) (by simpa only [yy] using gate15)
  · simpa only [yy] using ten_nine a b c d
      (by simpa only [yy] using gate13) (by simpa only [yy] using gate15)

theorem source_ten_ports (a b c t : Nat)
    (p : Terminal13SevenTenThirteenNext.SourceCases 10 a b c t) :
    a=0 ∧ c=0 ∧ t=18 := by
  rcases p with p | p | p <;> omega

theorem source_nine_port (a b c t : Nat)
    (p : Terminal13SevenTenThirteenNext.SourceCases 9 a b c t) : a=1 := by
  rcases p with p | p | p <;> omega

theorem late_eighteen_zero (z e g i t : Nat)
    (p : Terminal13SevenTenThirteenNext.NextCases z e g i t) (zz : z=1) : e=0 := by
  rcases p with p | p | p | p | p <;> omega

#print axioms image8_value
#print axioms image9_value
#print axioms eighth_source
#print axioms eighth_upper
#print axioms ninth_source
#print axioms physical_eight
#print axioms physical_nine
#print axioms image9_ten_lower
#print axioms image9_nine_bounds
#print axioms ten_exit_lower
#print axioms source_ten_ports
#print axioms source_nine_port
#print axioms late_eighteen_zero
end W20ScalarT240.Terminal13SevenTenThirteenIncoming
