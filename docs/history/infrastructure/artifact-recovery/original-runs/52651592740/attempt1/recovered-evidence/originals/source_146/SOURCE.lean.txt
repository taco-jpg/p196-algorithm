import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenIncomingAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenEighteenSeventeen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def q17 (r t : Nat) : List Nat := Terminal13SevenTenThirteenEighteenIncoming.source17 r ++ [t]
def q18 (u : Nat) : List Nat := Terminal13SevenTenThirteenEighteenIncoming.source18 9 ++ [u]
def late18 (r t a : Nat) : Nat := (t+(if r=9 then 1 else 0))%10+(t+a)%10
def late19 (u b : Nat) : Nat := (u+1)%10+(9+(u+b)/10)%10
def LateCases (r t a b c u v : Nat) : Prop :=
  ((r=4 ∧ t=4 ∧ a=1) ∨ (r=9 ∧ (t=4 ∨ t=9) ∧ a=0)) ∧ b=0 ∧ c=0 ∧ u=9 ∧ v=9

theorem late17_value (r t a : Nat) (rr : r=4 ∨ r=9) :
    (step 17 (q17 r t) a).getD 9 0=late18 r t a := by
  rcases rr with rfl | rfl <;> rfl

theorem late18_value (u b : Nat) :
    (step 18 (q18 u) b).getD 9 0=late19 u b := by rfl

set_option synthInstance.maxSize 16384 in
private theorem late_four : ∀ t : Fin 19, ∀ a b c : Fin 2,
    (t.val+a.val)/10=0 → (late18 4 t.val a.val+b.val)/10=0 →
    (late19 (late18 4 t.val a.val) b.val+c.val)/10=0 →
    LateCases 4 t.val a.val b.val c.val
      (late18 4 t.val a.val) (late19 (late18 4 t.val a.val) b.val) := by
  unfold LateCases late18 late19
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem late_nine : ∀ t : Fin 19, ∀ a b c : Fin 2,
    (t.val+a.val)/10=0 → (late18 9 t.val a.val+b.val)/10=0 →
    (late19 (late18 9 t.val a.val) b.val+c.val)/10=0 →
    LateCases 9 t.val a.val b.val c.val
      (late18 9 t.val a.val) (late19 (late18 9 t.val a.val) b.val) := by
  unfold LateCases late18 late19
  decide +kernel

theorem late_certificate (r : Nat) (t : Fin 19) (a b c : Fin 2)
    (rr : r=4 ∨ r=9) (g17 : (t.val+a.val)/10=0)
    (g18 : (late18 r t.val a.val+b.val)/10=0)
    (g19 : (late19 (late18 r t.val a.val) b.val+c.val)/10=0) :
    LateCases r t.val a.val b.val c.val
      (late18 r t.val a.val) (late19 (late18 r t.val a.val) b.val) := by
  rcases rr with rfl | rfl
  · exact late_four t a b c g17 g18 g19
  · exact late_nine t a b c g17 g18 g19

def top14 (z : Nat) : Nat := 2*z-19
def top15 (z : Nat) : Nat := 2*z-28
def top16 (z : Nat) : Nat := if z=15 then 4 else if z=16 then 9 else 13
def low16 (z : Nat) : Nat := if z=17 then 1 else 0
def q13 (z y : Nat) : List Nat := Terminal13SevenTenThirteenEighteenIncoming.source13 14 z ++ [y]
def q14 (z u : Nat) : List Nat := Terminal13SevenTenThirteenEighteenIncoming.source14 9 (top14 z) ++ [u]
def q15 (z v : Nat) : List Nat := Terminal13SevenTenThirteenEighteenIncoming.source15 0 (top15 z) ++ [v]
def q16 (z w : Nat) : List Nat := Terminal13SevenTenThirteenEighteenIncoming.source16 0 (top16 z) ++ [w]
def U (y a : Nat) : Nat := (y+1)%10+(y+a)%10
def V (z u b : Nat) : Nat := (u+1)%10+(top14 z+(u+b)/10)%10
def W (v c : Nat) : Nat := v%10+(v+c)%10
def T (z w d : Nat) : Nat := (w+low16 z)%10+(top16 z+(w+d)/10)%10

theorem source13_value (z y a : Nat) (zz : z=15 ∨ z=16 ∨ z=17) :
    (step 13 (q13 z y) a).getD 10 0=U y a := by
  rcases zz with rfl | rfl | rfl <;> rfl

theorem source14_value (z u b : Nat) (zz : z=15 ∨ z=16 ∨ z=17) :
    (step 14 (q14 z u) b).getD 10 0=V z u b := by
  rcases zz with rfl | rfl | rfl <;> rfl

theorem source15_value (z v c : Nat) (zz : z=15 ∨ z=16 ∨ z=17) :
    (step 15 (q15 z v) c).getD 10 0=W v c := by
  rcases zz with rfl | rfl | rfl <;> rfl

theorem source16_value (z w d : Nat) (zz : z=15 ∨ z=16 ∨ z=17) :
    (step 16 (q16 z w) d).getD 9 0=T z w d := by
  rcases zz with rfl | rfl | rfl <;> rfl

private theorem bit_cases : ∀ b : Fin 2, b=0 ∨ b=1 := by decide +kernel

theorem old_rows (z : Nat) (b : Fin 2) (c : Nat)
    (p : (z=15 ∧ c=0) ∨ (z=16 ∧ c=1) ∨ (z=17 ∧ c=1)) :
    Terminal13SevenTenThirteenEighteenIncoming.smallU 14 z 0=top14 z ∧
    Terminal13SevenTenThirteenEighteenIncoming.smallV
      (Terminal13SevenTenThirteenEighteenIncoming.smallU 14 z 0) b.val=top15 z ∧
    Terminal13SevenTenThirteenEighteenIncoming.middleW
      (Terminal13SevenTenThirteenEighteenIncoming.smallV
        (Terminal13SevenTenThirteenEighteenIncoming.smallU 14 z 0) b.val) c=top16 z := by
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases bit_cases b with rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

set_option synthInstance.maxSize 16384 in
theorem fifteen_excluded : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    (y.val+a.val)/10=0 → (V 15 (U y.val a.val) b.val+c.val)/10=0 →
    T 15 (W (V 15 (U y.val a.val) b.val) c.val) d.val=4 → False := by
  unfold U V W T top14 top16 low16
  decide +kernel

def SixteenCases (y a c v w : Nat) : Prop :=
  ((y=2 ∧ a=1) ∨ (y=7 ∧ a=0)) ∧ c=0 ∧ v=10 ∧ w=0

set_option synthInstance.maxSize 16384 in
theorem sixteen_cases : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    (y.val+a.val)/10=0 → (V 16 (U y.val a.val) b.val+c.val)/10=1 →
    (W (V 16 (U y.val a.val) b.val) c.val+d.val)/10=0 →
    T 16 (W (V 16 (U y.val a.val) b.val) c.val) d.val=9 →
    SixteenCases y.val a.val c.val (V 16 (U y.val a.val) b.val)
      (W (V 16 (U y.val a.val) b.val) c.val) := by
  unfold SixteenCases U V W T top14 top16 low16
  decide +kernel

theorem sixteen_lower (w d : Nat) (gate : (w+d)/10=0) : 9≤T 16 w d := by
  change 9≤w%10+(9+(w+d)/10)%10
  rw [gate]
  omega

def SeventeenCases (y a c d v w : Nat) : Prop :=
  (((y=1 ∧ a=0) ∨ (y=5 ∧ a=1)) ∧ c=1 ∧ d=1 ∧ v=9 ∧ w=9) ∨
  (((y=3 ∧ a=1) ∨ (y=8 ∧ a=0)) ∧ c=1 ∧ d=1 ∧ v=14 ∧ w=9) ∨
  (((y=1 ∧ a=1) ∨ (y=6 ∧ a=0)) ∧ c=0 ∧ v=10 ∧ w=0)

set_option synthInstance.maxSize 16384 in
theorem seventeen_cases : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    (y.val+a.val)/10=0 → (V 17 (U y.val a.val) b.val+c.val)/10=1 →
    T 17 (W (V 17 (U y.val a.val) b.val) c.val) d.val=4 →
    SeventeenCases y.val a.val c.val d.val (V 17 (U y.val a.val) b.val)
      (W (V 17 (U y.val a.val) b.val) c.val) := by
  unfold SeventeenCases U V W T top14 top16 low16
  decide +kernel

def WithdrawnSeventeenCases (y a c d v w : Nat) : Prop :=
  (((y=1 ∧ a=0) ∨ (y=5 ∧ a=1)) ∧ c=1 ∧ d=1 ∧ v=9 ∧ w=9) ∨
  (((y=1 ∧ a=1) ∨ (y=6 ∧ a=0)) ∧ c=0 ∧ v=10 ∧ w=0)

theorem withdrawn_fourteen_control :
    (3+1)/10=0 ∧ (V 17 (U 3 1) 0+1)/10=1 ∧
    T 17 (W (V 17 (U 3 1) 0) 1) 1=4 ∧
    ¬WithdrawnSeventeenCases 3 1 1 1 (V 17 (U 3 1) 0) (W (V 17 (U 3 1) 0) 1) := by
  unfold WithdrawnSeventeenCases U V W T top14 top16 low16
  decide +kernel

theorem withdrawn_ninth_control :
    (4+0)/10=0 ∧ (late18 9 4 0+0)/10=0 ∧
    (late19 (late18 9 4 0) 0+0)/10=0 ∧ late18 9 4 0=9 := by
  decide +kernel

def last14 (m u b : Nat) : Nat := (u+m)%10+(8+9*m+(u+b)/10)%10
def last15 (v c : Nat) : Nat := (v+1)%10+(v+c)%10
def last16 (w d : Nat) : Nat := (w+1)%10+(9+(w+d)/10)%10

theorem high14_value (m : Fin 2) (u b : Nat) :
    (step 14 (q14 17 (8+9*m.val) ++ [u]) b).getD 11 0=last14 m.val u b := by
  rcases bit_cases m with rfl | rfl <;> rfl

theorem high15_value (v c : Nat) :
    (step 15 (q15 17 14 ++ [v]) c).getD 11 0=last15 v c := by rfl

theorem high16_value (w d : Nat) :
    (step 16 (q16 17 9 ++ [w]) d).getD 10 0=last16 w d := by rfl

theorem high_target : ∀ v : Fin 19, ∀ c d e : Fin 2,
    (v.val+c.val)/10=1 → (last15 v.val c.val+d.val)/10=1 →
    (last16 (last15 v.val c.val) d.val+e.val)/10=1 → v.val=18 ∧ c.val=1 := by
  unfold last15 last16
  decide +kernel

theorem high_middle_zero : ∀ u : Fin 19, ∀ b : Fin 2,
    last14 0 u.val b.val=18 → u.val=9 ∧ b.val=1 := by
  unfold last14
  decide +kernel

theorem high_middle_one : ∀ u : Fin 19, ∀ b : Fin 2, last14 1 u.val b.val≤17 := by
  unfold last14
  decide +kernel

def low9 (p q r s i : Nat) : Nat := (s+(r+(q+(p+i)/10)/10)/10)/10

theorem low9_bound (p q r s i : Nat)
    (pb : p≤18) (qb : q≤18) (rb : r≤18) (sb : s≤18) (ib : i≤1) :
    low9 p q r s i≤1 := by
  unfold low9
  omega

theorem incoming_sixteen (t R l n d : Nat)
    (Rb : R≤18) (lb : l≤1) (nb : n≤1) (db : d≤1)
    (ts : t=7 ∨ t=16) (cut10 : l=(R+n)/10)
    (value : (R+(t+d)/10)%10+(t+l)%10=16) :
    (t=7 ∧ R=9 ∧ l=0 ∧ n=0) ∨ (R=18 ∧ l=1) := by
  rcases ts with rfl | rfl
  · have hd : (7+d)/10=0 := by omega
    have hl : (7+l)%10=7+l := by omega
    rw [hd,Nat.add_zero,hl] at value
    have hq : R/10=0 ∨ R/10=1 := by omega
    rcases hq with hq | hq <;> omega
  · have hd : (16+d)/10=1 := by omega
    have hl : (16+l)%10=6+l := by omega
    rw [hd,hl] at value
    have hq : (R+1)/10=0 ∨ (R+1)/10=1 := by omega
    rcases hq with hq | hq <;> omega

theorem incoming_seventeen (t R l n d : Nat)
    (Rb : R≤18) (lb : l≤1) (nb : n≤1) (db : d≤1)
    (ts : t=7 ∨ t=16) (cut10 : l=(R+n)/10)
    (value : (R+(t+d)/10)%10+(t+l)%10=17) :
    t=7 ∧ R=9 ∧ l=1 ∧ n=1 := by
  rcases ts with rfl | rfl
  · have hd : (7+d)/10=0 := by omega
    have hl : (7+l)%10=7+l := by omega
    rw [hd,Nat.add_zero,hl] at value
    have hq : R/10=0 ∨ R/10=1 := by omega
    rcases hq with hq | hq <;> omega
  · have hd : (16+d)/10=1 := by omega
    have hl : (16+l)%10=6+l := by omega
    rw [hd,hl] at value
    omega

theorem physical_eleven (base R : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (rs : R=9 ∨ R=18) (tail : R=scalar (base+12)) : False := by
  rcases hb with rfl | rfl | rfl
  · change R=8 at tail
    omega
  · change R=14 at tail
    omega
  · change R=2 at tail
    omega

def source12 (k j i : Fin 2) (p q r s t R S : Nat) : List Nat :=
  Terminal13SevenTenThirteenEighteenIncoming.source11 k j i p q r s t R ++ [S]
def image11 (k j i : Fin 2) (p q r s t R S P : Nat) : List Nat :=
  (step 12 (source12 k j i p q r s t R S) P).take 11

theorem image11_value (k j i : Fin 2) (p q r s t R S P : Nat) :
    (image11 k j i p q r s t R S P).getD 10 0=
      (S+(R+(t+low9 p q r s i.val)/10)/10)%10+(R+(S+P)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

theorem sixteen_incoming_lower (R n X : Nat)
    (nb : n≤1) (rs : (R=9 ∧ n=0) ∨ R=18) : 8≤X+(R+n)%10 := by
  rcases rs with ⟨rfl,rfl⟩ | rfl <;> omega

theorem seventeen_incoming_pairs (S P y d : Nat)
    (Sb : S≤18) (Pb : P≤1) (db : d≤1) (cut11 : (S+P)/10=1)
    (value : (S+(9+(7+d)/10)/10)%10+(9+1)%10=y) (ys : y=1 ∨ y=6) :
    (y=1 ∧ S=11) ∨ (y=6 ∧ S=16) := by
  rcases ys with rfl | rfl <;> omega

#print axioms withdrawn_ninth_control
#print axioms withdrawn_fourteen_control
#print axioms high_target
#print axioms high_middle_zero
#print axioms high_middle_one
#print axioms late_certificate
#print axioms old_rows
#print axioms fifteen_excluded
#print axioms sixteen_cases
#print axioms seventeen_cases
#print axioms low9_bound
#print axioms incoming_sixteen
#print axioms incoming_seventeen
#print axioms physical_eleven
#print axioms image11_value
#print axioms sixteen_incoming_lower
#print axioms seventeen_incoming_pairs
end W20ScalarT240.Terminal13SevenTenThirteenEighteenSeventeen
