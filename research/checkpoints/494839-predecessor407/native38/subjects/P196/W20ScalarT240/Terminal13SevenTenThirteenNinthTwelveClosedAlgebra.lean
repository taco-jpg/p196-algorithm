import P196.W20ScalarT240.Terminal13SevenTenThirteenNinthFourteenClosedAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenNinthTwelveClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def ninth18 (z a : Nat) : List Nat :=
  (step 17 [10,7,6,8,11,13,17,10,z] a).take 9
def ninth19 (z a b : Nat) : List Nat := (step 18 (ninth18 z a) b).take 9
def ninth20 (z a b c : Nat) : List Nat := (step 19 (ninth19 z a b) c).take 9
def ninth21 (z a b c d : Nat) : List Nat := (step 20 (ninth20 z a b c) d).take 8

def NinthCases (z a c t e : Nat) : Prop :=
  ((z=12 ∧ a=1) ∨ (z=17 ∧ a=0)) ∧ c=1 ∧ t=9 ∧ e=1

private noncomputable instance (z a c t e : Nat) : Decidable (NinthCases z a c t e) := by
  unfold NinthCases
  infer_instance

private theorem ninth_9 : ∀ a b c d e : Fin 2,
    (9+a.val)/10=1 →
    ((ninth19 9 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 9 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 9 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 9 a.val c.val ((ninth21 9 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_10 : ∀ a b c d e : Fin 2,
    (10+a.val)/10=1 →
    ((ninth19 10 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 10 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 10 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 10 a.val c.val ((ninth21 10 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_11 : ∀ a b c d e : Fin 2,
    (11+a.val)/10=1 →
    ((ninth19 11 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 11 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 11 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 11 a.val c.val ((ninth21 11 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_12 : ∀ a b c d e : Fin 2,
    (12+a.val)/10=1 →
    ((ninth19 12 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 12 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 12 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 12 a.val c.val ((ninth21 12 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_13 : ∀ a b c d e : Fin 2,
    (13+a.val)/10=1 →
    ((ninth19 13 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 13 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 13 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 13 a.val c.val ((ninth21 13 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_14 : ∀ a b c d e : Fin 2,
    (14+a.val)/10=1 →
    ((ninth19 14 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 14 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 14 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 14 a.val c.val ((ninth21 14 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_15 : ∀ a b c d e : Fin 2,
    (15+a.val)/10=1 →
    ((ninth19 15 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 15 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 15 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 15 a.val c.val ((ninth21 15 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_16 : ∀ a b c d e : Fin 2,
    (16+a.val)/10=1 →
    ((ninth19 16 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 16 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 16 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 16 a.val c.val ((ninth21 16 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_17 : ∀ a b c d e : Fin 2,
    (17+a.val)/10=1 →
    ((ninth19 17 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 17 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 17 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 17 a.val c.val ((ninth21 17 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_18 : ∀ a b c d e : Fin 2,
    (18+a.val)/10=1 →
    ((ninth19 18 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 18 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 18 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 18 a.val c.val ((ninth21 18 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

theorem ninth_certificate (z : Fin 19) (a b c d e : Fin 2)
    (gate17 : (z.val+a.val)/10=1)
    (gate19 : ((ninth19 z.val a.val b.val).getD 8 0+c.val)/10=0)
    (gate20 : ((ninth20 z.val a.val b.val c.val).getD 8 0+d.val)/10=1)
    (gate21 : ((ninth21 z.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1) :
    NinthCases z.val a.val c.val
      ((ninth21 z.val a.val b.val c.val d.val).getD 7 0) e.val := by
  have zz : z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases zz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · simpa only [hz] using ninth_9 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_10 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_11 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_12 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_13 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_14 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_15 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_16 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_17 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_18 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)

theorem ninth_lower (z a c t e : Nat) (h : NinthCases z a c t e) : 12≤z := by
  rcases h.1 with h | h <;> omega

private theorem incoming_scalar (t d a l : Nat)
    (tb : t≤18) (db : d≤1) (ab : a≤1) (lb : l≤1)
    (cut9 : a=(t+l)/10)
    (value : (t+d)%10+(7+9*d+a)%10=12) : t=5 ∨ t=14 := by
  have dd : d=0 ∨ d=1 := by omega
  have aa : a=0 ∨ a=1 := by omega
  rcases dd with rfl | rfl <;> rcases aa with rfl | rfl
  · change t%10+7=12 at value
    omega
  · change t%10+8=12 at value
    omega
  · change (t+1)%10+6=12 at value
    omega
  · change (t+1)%10+7=12 at value
    omega

theorem incoming_tenth_select (k j i : Fin 2) (p q r s t b d a l : Nat)
    (tb : t≤18) (bb : b≤1) (db : d≤1) (ab : a≤1) (lb : l≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b)
    (rr : r=2 ∨ r=11) (ss : s=7+9*d) (cut9 : a=(t+l)/10)
    (value : (Terminal13SevenTenThirteenIncoming.image9 k j i p q r s t l).getD 8 0=12) :
    t=5 ∨ t=14 := by
  have low7 := Terminal13SevenTenThirteenIncoming.low_seven
    p q i.val b (Nat.le_of_lt_succ i.isLt) bb pp qq
  have low8 : (r+b)/10≤1 := by rcases rr with hr | hr <;> omega
  have low9 : (s+(r+b)/10)/10=d := by omega
  rw [Terminal13SevenTenThirteenIncoming.image9_value,low7,low9,ss,←cut9] at value
  exact incoming_scalar t d a l tb db ab lb cut9 value

theorem physical_ten_upper (base t z : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (tt : t=5 ∨ t=14)
    (tail12 : t=scalar (base+12)) (tail13 : z=scalar (base+13)) : z≤15 := by
  rcases hb with rfl | rfl | rfl
  · change t=8 at tail12
    omega
  · change z=10 at tail13
    omega
  · change t=2 at tail12
    omega

theorem image10_upper (k j i : Fin 2) (p q r s t v a l : Nat)
    (lb : l≤1) (tt : t=5 ∨ t=14) (cut10 : l=(v+a)/10) :
    (Terminal13SevenTenThirteenNinthFourteenClosed.image10
      k j i p q r s t v a).getD 9 0≤15 := by
  rw [Terminal13SevenTenThirteenNinthFourteenClosed.image10_value,←cut10]
  have delayed : (t+l)%10≤6 := by rcases tt with ht | ht <;> omega
  have digit : (v+(t+(s+(r+(q+(p+i.val)/10)/10)/10)/10)/10)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  omega

def twelve14 (z a : Nat) : List Nat :=
  (step 13 [8,6,6,8,7,10,8,9,12,z] a).take 10
def twelve15 (z a b : Nat) : List Nat := (step 14 (twelve14 z a) b).take 10
def twelve16 (z a b c : Nat) : List Nat := (step 15 (twelve15 z a b) c).take 10
def twelve17 (z a b c d : Nat) : List Nat := (step 16 (twelve16 z a b c) d).take 9

private theorem twelve_9 : ∀ a b c d e : Fin 2,
    (9+a.val)/10=1 →
    ((twelve15 9 a.val b.val).getD 9 0+c.val)/10=1 →
    ((twelve17 9 a.val b.val c.val d.val).getD 8 0+e.val)/10=1 →
    (twelve17 9 a.val b.val c.val d.val).getD 8 0≤10 := by
  decide +kernel

private theorem twelve_10 : ∀ a b c d e : Fin 2,
    (10+a.val)/10=1 →
    ((twelve15 10 a.val b.val).getD 9 0+c.val)/10=1 →
    ((twelve17 10 a.val b.val c.val d.val).getD 8 0+e.val)/10=1 →
    (twelve17 10 a.val b.val c.val d.val).getD 8 0≤10 := by
  decide +kernel

private theorem twelve_11 : ∀ a b c d e : Fin 2,
    (11+a.val)/10=1 →
    ((twelve15 11 a.val b.val).getD 9 0+c.val)/10=1 →
    ((twelve17 11 a.val b.val c.val d.val).getD 8 0+e.val)/10=1 →
    (twelve17 11 a.val b.val c.val d.val).getD 8 0≤10 := by
  decide +kernel

private theorem twelve_12 : ∀ a b c d e : Fin 2,
    (12+a.val)/10=1 →
    ((twelve15 12 a.val b.val).getD 9 0+c.val)/10=1 →
    ((twelve17 12 a.val b.val c.val d.val).getD 8 0+e.val)/10=1 →
    (twelve17 12 a.val b.val c.val d.val).getD 8 0≤10 := by
  decide +kernel

private theorem twelve_13 : ∀ a b c d e : Fin 2,
    (13+a.val)/10=1 →
    ((twelve15 13 a.val b.val).getD 9 0+c.val)/10=1 →
    ((twelve17 13 a.val b.val c.val d.val).getD 8 0+e.val)/10=1 →
    (twelve17 13 a.val b.val c.val d.val).getD 8 0≤10 := by
  decide +kernel

private theorem twelve_14 : ∀ a b c d e : Fin 2,
    (14+a.val)/10=1 →
    ((twelve15 14 a.val b.val).getD 9 0+c.val)/10=1 →
    ((twelve17 14 a.val b.val c.val d.val).getD 8 0+e.val)/10=1 →
    (twelve17 14 a.val b.val c.val d.val).getD 8 0≤10 := by
  decide +kernel

private theorem twelve_15 : ∀ a b c d e : Fin 2,
    (15+a.val)/10=1 →
    ((twelve15 15 a.val b.val).getD 9 0+c.val)/10=1 →
    ((twelve17 15 a.val b.val c.val d.val).getD 8 0+e.val)/10=1 →
    (twelve17 15 a.val b.val c.val d.val).getD 8 0≤10 := by
  decide +kernel

theorem twelve_exit_upper (z : Fin 19) (a b c d e : Fin 2)
    (upper : z.val≤15) (gate13 : (z.val+a.val)/10=1)
    (gate15 : ((twelve15 z.val a.val b.val).getD 9 0+c.val)/10=1)
    (gate17 : ((twelve17 z.val a.val b.val c.val d.val).getD 8 0+e.val)/10=1) :
    (twelve17 z.val a.val b.val c.val d.val).getD 8 0≤10 := by
  have zz : z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 := by omega
  rcases zz with hz | hz | hz | hz | hz | hz | hz
  · simpa only [hz] using twelve_9 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using gate17)
  · simpa only [hz] using twelve_10 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using gate17)
  · simpa only [hz] using twelve_11 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using gate17)
  · simpa only [hz] using twelve_12 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using gate17)
  · simpa only [hz] using twelve_13 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using gate17)
  · simpa only [hz] using twelve_14 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using gate17)
  · simpa only [hz] using twelve_15 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using gate17)

#print axioms ninth_certificate
#print axioms ninth_lower
#print axioms incoming_tenth_select
#print axioms physical_ten_upper
#print axioms image10_upper
#print axioms twelve_exit_upper
end W20ScalarT240.Terminal13SevenTenThirteenNinthTwelveClosed
