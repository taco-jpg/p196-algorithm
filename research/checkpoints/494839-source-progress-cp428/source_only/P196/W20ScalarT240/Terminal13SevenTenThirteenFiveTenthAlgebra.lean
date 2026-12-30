import P196.W20ScalarT240.Terminal13SevenTenThirteenTwentyOneFourClosedAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenFiveTenth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def FiveCases (x a b c d : Nat) : Prop :=
  (x=2 ∨ x=3) ∨ ((x=4 ∨ x=9) ∧ a=0 ∧ b=0 ∧ c=1 ∧ d=1)

private noncomputable instance (x a b c d : Nat) :
    Decidable (FiveCases x a b c d) := by
  unfold FiveCases
  infer_instance

def FiveGate (x : Nat) (a b c d : Fin 2) : Prop :=
  (x+a.val)/10=0 →
  ((Terminal13SevenTenThirteenTwentyOneFourClosed.early18 x a.val).getD 9 0+b.val)/10=0 →
  ((Terminal13SevenTenThirteenTwentyOneFourClosed.early19 x a.val b.val).getD 9 0+c.val)/10=1 →
  ((Terminal13SevenTenThirteenTwentyOneFourClosed.early20 x a.val b.val c.val).getD 9 0+d.val)/10=1 →
  FiveCases x a.val b.val c.val d.val

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Nat) (a b c d : Fin 2) :
    Decidable (FiveGate x a b c d) := by
  unfold FiveGate
  infer_instance

private theorem five_2 : ∀ a b c d : Fin 2, FiveGate 2 a b c d := by
  decide +kernel

private theorem five_3 : ∀ a b c d : Fin 2, FiveGate 3 a b c d := by
  decide +kernel

private theorem five_4 : ∀ a b c d : Fin 2, FiveGate 4 a b c d := by
  decide +kernel

private theorem five_5 : ∀ a b c d : Fin 2, FiveGate 5 a b c d := by
  decide +kernel

private theorem five_6 : ∀ a b c d : Fin 2, FiveGate 6 a b c d := by
  decide +kernel

private theorem five_7 : ∀ a b c d : Fin 2, FiveGate 7 a b c d := by
  decide +kernel

private theorem five_8 : ∀ a b c d : Fin 2, FiveGate 8 a b c d := by
  decide +kernel

private theorem five_9 : ∀ a b c d : Fin 2, FiveGate 9 a b c d := by
  decide +kernel

theorem five_certificate (x : Fin 19) (a b c d : Fin 2)
    (lower : 2≤x.val) (gate17 : (x.val+a.val)/10=0)
    (gate18 : ((Terminal13SevenTenThirteenTwentyOneFourClosed.early18 x.val a.val).getD 9 0+b.val)/10=0)
    (gate19 : ((Terminal13SevenTenThirteenTwentyOneFourClosed.early19 x.val a.val b.val).getD 9 0+c.val)/10=1)
    (gate20 : ((Terminal13SevenTenThirteenTwentyOneFourClosed.early20 x.val a.val b.val c.val).getD 9 0+d.val)/10=1) :
    FiveCases x.val a.val b.val c.val d.val := by
  have xx : x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 := by omega
  rcases xx with hx | hx | hx | hx | hx | hx | hx | hx
  · simpa only [hx] using five_2 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
  · simpa only [hx] using five_3 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
  · simpa only [hx] using five_4 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
  · simpa only [hx] using five_5 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
  · simpa only [hx] using five_6 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
  · simpa only [hx] using five_7 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
  · simpa only [hx] using five_8 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
  · simpa only [hx] using five_9 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)

theorem withdrawn_four_control :
    (4+0)/10=0 ∧
    ((Terminal13SevenTenThirteenTwentyOneFourClosed.early18 4 0).getD 9 0+0)/10=0 ∧
    ((Terminal13SevenTenThirteenTwentyOneFourClosed.early19 4 0 0).getD 9 0+1)/10=1 ∧
    ((Terminal13SevenTenThirteenTwentyOneFourClosed.early20 4 0 0 1).getD 9 0+1)/10=1 ∧
    ¬(4=2 ∨ 4=3) := by
  decide +kernel

theorem exceptional_values (x a b c d : Nat)
    (h : (x=4 ∨ x=9) ∧ a=0 ∧ b=0 ∧ c=1 ∧ d=1) :
    (Terminal13SevenTenThirteenTwentyOneFourClosed.early19 x a b).getD 9 0=9 ∧
    (Terminal13SevenTenThirteenTwentyOneFourClosed.early20 x a b c).getD 9 0=9 ∧
    (Terminal13SevenTenThirteenTwentyOneFourClosed.early21 x a b c d).getD 8 0=0 := by
  rcases h with ⟨hx,ha,hb,hc,hd⟩
  rcases hx with hx | hx <;>
    simp only [hx,ha,hb,hc,hd] <;> decide +kernel

def SourceCases (i z a c v w : Nat) : Prop :=
  (i=0 ∧ ((z=10 ∧ a=1) ∨ (z=15 ∧ a=0)) ∧ c=1 ∧ v=5 ∧ w=12) ∨
  (i=1 ∧ ((z=11 ∧ a=1) ∨ (z=16 ∧ a=0)) ∧ c=0 ∧ v=11 ∧ w=3) ∨
  (i=1 ∧ ((z=13 ∧ a=1) ∨ (z=18 ∧ a=0)) ∧ c=1 ∧ v=15 ∧ w=12)

private noncomputable instance (i z a c v w : Nat) :
    Decidable (SourceCases i z a c v w) := by
  unfold SourceCases
  infer_instance

def SourceGate (z : Nat) (i a b c d : Fin 2) : Prop :=
  (z+a.val)/10=1 →
  ((Terminal13SevenTenThirteenFourteenNinth.source15 i.val z a.val b.val).getD 9 0+c.val)/10=i.val →
  (Terminal13SevenTenThirteenFourteenNinth.source17 i.val z a.val b.val c.val d.val).getD 8 0=9 →
  SourceCases i.val z a.val c.val
    ((Terminal13SevenTenThirteenFourteenNinth.source15 i.val z a.val b.val).getD 9 0)
    ((Terminal13SevenTenThirteenFourteenNinth.source16 i.val z a.val b.val c.val).getD 9 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Nat) (i a b c d : Fin 2) :
    Decidable (SourceGate z i a b c d) := by
  unfold SourceGate
  infer_instance

private theorem source_9 : ∀ i a b c d : Fin 2, SourceGate 9 i a b c d := by
  decide +kernel

private theorem source_10 : ∀ i a b c d : Fin 2, SourceGate 10 i a b c d := by
  decide +kernel

private theorem source_11 : ∀ i a b c d : Fin 2, SourceGate 11 i a b c d := by
  decide +kernel

private theorem source_12 : ∀ i a b c d : Fin 2, SourceGate 12 i a b c d := by
  decide +kernel

private theorem source_13 : ∀ i a b c d : Fin 2, SourceGate 13 i a b c d := by
  decide +kernel

private theorem source_14 : ∀ i a b c d : Fin 2, SourceGate 14 i a b c d := by
  decide +kernel

private theorem source_15 : ∀ i a b c d : Fin 2, SourceGate 15 i a b c d := by
  decide +kernel

private theorem source_16 : ∀ i a b c d : Fin 2, SourceGate 16 i a b c d := by
  decide +kernel

private theorem source_17 : ∀ i a b c d : Fin 2, SourceGate 17 i a b c d := by
  decide +kernel

private theorem source_18 : ∀ i a b c d : Fin 2, SourceGate 18 i a b c d := by
  decide +kernel

theorem source_certificate (i : Fin 2) (z : Fin 19) (a b c d : Fin 2)
    (gate13 : (z.val+a.val)/10=1)
    (gate15 : ((Terminal13SevenTenThirteenFourteenNinth.source15 i.val z.val a.val b.val).getD 9 0+c.val)/10=i.val)
    (target : (Terminal13SevenTenThirteenFourteenNinth.source17 i.val z.val a.val b.val c.val d.val).getD 8 0=9) :
    SourceCases i.val z.val a.val c.val
      ((Terminal13SevenTenThirteenFourteenNinth.source15 i.val z.val a.val b.val).getD 9 0)
      ((Terminal13SevenTenThirteenFourteenNinth.source16 i.val z.val a.val b.val c.val).getD 9 0) := by
  have aa:=a.isLt
  have zb:=z.isLt
  have zz : z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases zz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · simpa only [hz] using source_9 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_10 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_11 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_12 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_13 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_14 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_15 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_16 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_17 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_18 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)

theorem source_refined (i z a c v w : Nat)
    (h : SourceCases i z a c v w) (safe : w≠3) (upper : z≤14+2*i) :
    z=10+3*i ∧ a=1 ∧ c=1 ∧ v=5+10*i ∧ w=12 := by
  rcases h with h | h | h
  · rcases h.2.1 with p | p <;> omega
  · omega
  · rcases h.2.1 with p | p <;> omega

theorem zero_high_positive (v c : Nat) (gate : (v+c)/10=0) :
    1≤(v+1)%10+(v+c)%10 := by
  have bound : v+c<10 := by omega
  by_cases nine : v=9
  · have czero : c=0 := by omega
    simpa only [nine,czero] using (by decide : 1≤(9+1)%10+(9+0)%10)
  · have vb : v≤8 := by omega
    rw [Nat.mod_eq_of_lt (by omega : v+1<10),Nat.mod_eq_of_lt bound]
    omega

private theorem incoming_scalar (i : Fin 2) (t d a l : Nat)
    (tb : t≤18) (db : d≤1) (ab : a≤1) (lb : l≤1)
    (cut9 : a=(t+l)/10)
    (value : (t+d)%10+(7+9*d+a)%10=11+2*i.val) :
    t=4+2*i.val ∨ t=13+2*i.val := by
  have ib:=i.isLt
  have ii : i.val=0 ∨ i.val=1 := by omega
  have dd : d=0 ∨ d=1 := by omega
  have aa : a=0 ∨ a=1 := by omega
  rcases ii with hi | hi <;> rcases dd with hd | hd <;> rcases aa with ha | ha <;>
    simp only [hi,hd,ha] at value ⊢ <;> omega

theorem incoming_tenth_select (k j i sigma : Fin 2) (p q r s t b d a l : Nat)
    (tb : t≤18) (bb : b≤1) (db : d≤1) (ab : a≤1) (lb : l≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b)
    (rr : r=2 ∨ r=11) (ss : s=7+9*d) (cut9 : a=(t+l)/10)
    (value : (Terminal13SevenTenThirteenIncoming.image9 k j i p q r s t l).getD 8 0=
      11+2*sigma.val) :
    t=4+2*sigma.val ∨ t=13+2*sigma.val := by
  have low7:=Terminal13SevenTenThirteenIncoming.low_seven
    p q i.val b (Nat.le_of_lt_succ i.isLt) bb pp qq
  have low8 : (r+b)/10≤1 := by rcases rr with hr | hr <;> omega
  have low9 : (s+(r+b)/10)/10=d := by omega
  rw [Terminal13SevenTenThirteenIncoming.image9_value,low7,low9,ss,←cut9] at value
  exact incoming_scalar sigma t d a l tb db ab lb cut9 value

theorem reflected_upper (i : Fin 2) (t l : Nat) (lb : l≤1)
    (selected : t=4+2*i.val ∨ t=13+2*i.val) :
    (t+l)%10≤5+2*i.val := by
  have ib:=i.isLt
  have ii : i.val=0 ∨ i.val=1 := by omega
  rcases selected with ht | ht <;> rcases ii with hi | hi <;>
    simp only [ht,hi] <;> omega

#print axioms five_certificate
#print axioms withdrawn_four_control
#print axioms exceptional_values
#print axioms source_certificate
#print axioms source_refined
#print axioms zero_high_positive
#print axioms incoming_tenth_select
#print axioms reflected_upper
end W20ScalarT240.Terminal13SevenTenThirteenFiveTenth
