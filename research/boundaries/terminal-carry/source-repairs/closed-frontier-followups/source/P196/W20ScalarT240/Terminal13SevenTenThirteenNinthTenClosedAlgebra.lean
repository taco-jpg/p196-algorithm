import P196.W20ScalarT240.Terminal13SevenTenThirteenNinthTwelveClosedAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenNinthTenClosed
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
    (value : (t+d)%10+(7+9*d+a)%10=10) : t=3 ∨ t=12 := by
  have dd : d=0 ∨ d=1 := by omega
  have aa : a=0 ∨ a=1 := by omega
  rcases dd with rfl | rfl <;> rcases aa with rfl | rfl
  · change t%10+7=10 at value
    omega
  · change t%10+8=10 at value
    omega
  · change (t+1)%10+6=10 at value
    omega
  · change (t+1)%10+7=10 at value
    omega

theorem incoming_tenth_select (k j i : Fin 2) (p q r s t b d a l : Nat)
    (tb : t≤18) (bb : b≤1) (db : d≤1) (ab : a≤1) (lb : l≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b)
    (rr : r=2 ∨ r=11) (ss : s=7+9*d) (cut9 : a=(t+l)/10)
    (value : (Terminal13SevenTenThirteenIncoming.image9 k j i p q r s t l).getD 8 0=10) :
    t=3 ∨ t=12 := by
  have low7 := Terminal13SevenTenThirteenIncoming.low_seven
    p q i.val b (Nat.le_of_lt_succ i.isLt) bb pp qq
  have low8 : (r+b)/10≤1 := by rcases rr with hr | hr <;> omega
  have low9 : (s+(r+b)/10)/10=d := by omega
  rw [Terminal13SevenTenThirteenIncoming.image9_value,low7,low9,ss,←cut9] at value
  exact incoming_scalar t d a l tb db ab lb cut9 value

theorem physical_ten (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (tt : t=3 ∨ t=12)
    (tail12 : t=scalar (base+12)) : False := by
  rcases hb with rfl | rfl | rfl
  · change t=8 at tail12
    omega
  · change t=14 at tail12
    omega
  · change t=2 at tail12
    omega

theorem image10_upper (k j i : Fin 2) (p q r s t v a l : Nat)
    (lb : l≤1) (tt : t=3 ∨ t=12) (cut10 : l=(v+a)/10) :
    (Terminal13SevenTenThirteenNinthFourteenClosed.image10
      k j i p q r s t v a).getD 9 0≤13 := by
  rw [Terminal13SevenTenThirteenNinthFourteenClosed.image10_value,←cut10]
  have delayed : (t+l)%10≤4 := by rcases tt with ht | ht <;> omega
  have digit : (v+(t+(s+(r+(q+(p+i.val)/10)/10)/10)/10)/10)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  omega

def ten14 (z a : Nat) : List Nat :=
  (step 13 [8,6,6,8,7,10,8,9,10,z] a).take 10
def ten15 (z a b : Nat) : List Nat := (step 14 (ten14 z a) b).take 10
def ten16 (z a b c : Nat) : List Nat := (step 15 (ten15 z a b) c).take 10
def ten17 (z a b c d : Nat) : List Nat := (step 16 (ten16 z a b c) d).take 9

def NinthPort (t e : Nat) : Prop := (t=12 ∧ e=1) ∨ (t=17 ∧ e=0)
def TenCases (z a c d t e : Nat) : Prop :=
  ((z=11 ∧ a=0) ∨ (z=13 ∧ a=1)) ∧ c=0 ∧ d=1 ∧ t=12 ∧ e=1

private noncomputable instance (t e : Nat) : Decidable (NinthPort t e) := by
  unfold NinthPort
  infer_instance

private noncomputable instance (z a c d t e : Nat) : Decidable (TenCases z a c d t e) := by
  unfold TenCases
  infer_instance

private theorem ten_9 : ∀ a b c d e : Fin 2,
    (9+a.val)/10=1 →
    ((ten15 9 a.val b.val).getD 9 0+c.val)/10=0 →
    NinthPort ((ten17 9 a.val b.val c.val d.val).getD 8 0) e.val →
    TenCases 9 a.val c.val d.val ((ten17 9 a.val b.val c.val d.val).getD 8 0) e.val := by
  decide +kernel

private theorem ten_10 : ∀ a b c d e : Fin 2,
    (10+a.val)/10=1 →
    ((ten15 10 a.val b.val).getD 9 0+c.val)/10=0 →
    NinthPort ((ten17 10 a.val b.val c.val d.val).getD 8 0) e.val →
    TenCases 10 a.val c.val d.val ((ten17 10 a.val b.val c.val d.val).getD 8 0) e.val := by
  decide +kernel

private theorem ten_11 : ∀ a b c d e : Fin 2,
    (11+a.val)/10=1 →
    ((ten15 11 a.val b.val).getD 9 0+c.val)/10=0 →
    NinthPort ((ten17 11 a.val b.val c.val d.val).getD 8 0) e.val →
    TenCases 11 a.val c.val d.val ((ten17 11 a.val b.val c.val d.val).getD 8 0) e.val := by
  decide +kernel

private theorem ten_12 : ∀ a b c d e : Fin 2,
    (12+a.val)/10=1 →
    ((ten15 12 a.val b.val).getD 9 0+c.val)/10=0 →
    NinthPort ((ten17 12 a.val b.val c.val d.val).getD 8 0) e.val →
    TenCases 12 a.val c.val d.val ((ten17 12 a.val b.val c.val d.val).getD 8 0) e.val := by
  decide +kernel

private theorem ten_13 : ∀ a b c d e : Fin 2,
    (13+a.val)/10=1 →
    ((ten15 13 a.val b.val).getD 9 0+c.val)/10=0 →
    NinthPort ((ten17 13 a.val b.val c.val d.val).getD 8 0) e.val →
    TenCases 13 a.val c.val d.val ((ten17 13 a.val b.val c.val d.val).getD 8 0) e.val := by
  decide +kernel

theorem ten_certificate (z : Fin 19) (a b c d e : Fin 2)
    (upper : z.val≤13) (gate13 : (z.val+a.val)/10=1)
    (gate15 : ((ten15 z.val a.val b.val).getD 9 0+c.val)/10=0)
    (later : NinthPort ((ten17 z.val a.val b.val c.val d.val).getD 8 0) e.val) :
    TenCases z.val a.val c.val d.val
      ((ten17 z.val a.val b.val c.val d.val).getD 8 0) e.val := by
  have zz : z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 := by omega
  rcases zz with hz | hz | hz | hz | hz
  · simpa only [hz] using ten_9 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using later)
  · simpa only [hz] using ten_10 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using later)
  · simpa only [hz] using ten_11 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using later)
  · simpa only [hz] using ten_12 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using later)
  · simpa only [hz] using ten_13 a b c d e
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using later)

theorem additional_thirteen_port :
    (13+1)/10=1 ∧
    ((ten15 13 1 0).getD 9 0+0)/10=0 ∧
    NinthPort ((ten17 13 1 0 0 1).getD 8 0) 1 ∧ (13:Nat)≠11 := by
  decide +kernel

theorem incoming_thirteen_ports (k j i : Fin 2) (p q r s t v b d l f : Nat)
    (vb : v≤18) (bb : b≤1) (db : d≤1) (lb : l≤1) (fb : f≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b)
    (rr : r=2 ∨ r=11) (ss : s=7+9*d) (tt : t=3 ∨ t=12)
    (cut10 : l=(v+f)/10)
    (value : (Terminal13SevenTenThirteenNinthFourteenClosed.image10
      k j i p q r s t v f).getD 9 0=13) :
    t=3 ∧ v=9 ∧ l=1 ∧ f=1 := by
  have low7 := Terminal13SevenTenThirteenIncoming.low_seven
    p q i.val b (Nat.le_of_lt_succ i.isLt) bb pp qq
  have low8 : (r+b)/10≤1 := by rcases rr with hr | hr <;> omega
  have low9 : (s+(r+b)/10)/10=d := by omega
  rw [Terminal13SevenTenThirteenNinthFourteenClosed.image10_value,low7,low9,←cut10] at value
  have ll : l=0 ∨ l=1 := by omega
  rcases tt with rfl | rfl
  · have low10 : (3+d)/10=0 := by omega
    rw [low10,Nat.add_zero] at value
    rcases ll with rfl | rfl
    · change v%10+3=13 at value
      have left : v%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
      omega
    · change v%10+4=13 at value
      have vq : v/10=0 ∨ v/10=1 := by omega
      have nine : v=9 := by
        rcases vq with vq | vq <;> omega
      have quotient : (9+f)/10=1 := by simpa only [nine] using cut10.symm
      have one : f=1 := by omega
      exact ⟨rfl,nine,rfl,one⟩
  · have low10 : (12+d)/10=1 := by omega
    rw [low10] at value
    have left : (v+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
    rcases ll with rfl | rfl
    · change (v+1)%10+2=13 at value
      omega
    · change (v+1)%10+3=13 at value
      omega

theorem incoming_eleventh_select (k j i : Fin 2) (p q r s t v b d l f : Nat)
    (vb : v≤18) (bb : b≤1) (db : d≤1) (lb : l≤1) (fb : f≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b)
    (rr : r=2 ∨ r=11) (ss : s=7+9*d) (tt : t=3 ∨ t=12)
    (cut10 : l=(v+f)/10)
    (value : (Terminal13SevenTenThirteenNinthFourteenClosed.image10
      k j i p q r s t v f).getD 9 0=11) :
    v=8 ∨ v=17 := by
  have low7 := Terminal13SevenTenThirteenIncoming.low_seven
    p q i.val b (Nat.le_of_lt_succ i.isLt) bb pp qq
  have low8 : (r+b)/10≤1 := by rcases rr with hr | hr <;> omega
  have low9 : (s+(r+b)/10)/10=d := by omega
  rw [Terminal13SevenTenThirteenNinthFourteenClosed.image10_value,low7,low9,←cut10] at value
  have ll : l=0 ∨ l=1 := by omega
  rcases tt with ht | ht
  · have low10 : (t+d)/10=0 := by omega
    rw [low10] at value
    rcases ll with hl | hl <;> omega
  · have low10 : (t+d)/10=1 := by omega
    rw [low10] at value
    rcases ll with hl | hl <;> omega

theorem physical_eleven_base (base v : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (vv : v=8 ∨ v=17)
    (tail12 : v=scalar (base+12)) : base=0 := by
  rcases hb with rfl | rfl | rfl
  · rfl
  · change v=14 at tail12
    omega
  · change v=2 at tail12
    omega

def source12 (k j i : Fin 2) (p q r s t v w : Nat) : List Nat :=
  Terminal13SevenTenThirteenNinthFourteenClosed.source11 k j i p q r s t v ++ [w]

def image11 (k j i : Fin 2) (p q r s t v w a : Nat) : List Nat :=
  (step 12 (source12 k j i p q r s t v w) a).take 11

theorem image11_value (k j i : Fin 2) (p q r s t v w a : Nat) :
    (image11 k j i p q r s t v w a).getD 10 0=
      (w+(v+(t+(s+(r+(q+(p+i.val)/10)/10)/10)/10)/10)/10)%10+
        (v+(w+a)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

theorem image11_lower (k j i : Fin 2) (p q r s t v w a f : Nat)
    (fb : f≤1) (vv : v=8 ∨ v=17) (cut11 : f=(w+a)/10) :
    7≤(image11 k j i p q r s t v w a).getD 10 0 := by
  rw [image11_value,←cut11]
  have delayed : 7≤(v+f)%10 := by rcases vv with hv | hv <;> omega
  omega

def eleven14 (q a : Nat) : List Nat :=
  (step 13 [8,6,6,8,7,10,8,9,10,11,q] a).take 11
def eleven15 (q a b : Nat) : List Nat := (step 14 (eleven14 q a) b).take 11
def eleven16 (q a b c : Nat) : List Nat := (step 15 (eleven15 q a b) c).take 11
def eleven17 (q a b c d : Nat) : List Nat := (step 16 (eleven16 q a b c) d).take 10

private theorem eleven_7 : ∀ a b c d e : Fin 2,
    (7+a.val)/10=0 →
    ((eleven15 7 a.val b.val).getD 10 0+c.val)/10=0 →
    ((eleven16 7 a.val b.val c.val).getD 10 0+d.val)/10=1 →
    ((eleven17 7 a.val b.val c.val d.val).getD 9 0+e.val)/10=1 →
    False := by
  decide +kernel

private theorem eleven_8 : ∀ a b c d e : Fin 2,
    (8+a.val)/10=0 →
    ((eleven15 8 a.val b.val).getD 10 0+c.val)/10=0 →
    ((eleven16 8 a.val b.val c.val).getD 10 0+d.val)/10=1 →
    ((eleven17 8 a.val b.val c.val d.val).getD 9 0+e.val)/10=1 →
    False := by
  decide +kernel

private theorem eleven_9 : ∀ a b c d e : Fin 2,
    (9+a.val)/10=0 →
    ((eleven15 9 a.val b.val).getD 10 0+c.val)/10=0 →
    ((eleven16 9 a.val b.val c.val).getD 10 0+d.val)/10=1 →
    ((eleven17 9 a.val b.val c.val d.val).getD 9 0+e.val)/10=1 →
    False := by
  decide +kernel

theorem eleventh_impossible (q : Fin 19) (a b c d e : Fin 2)
    (lower : 7≤q.val) (gate13 : (q.val+a.val)/10=0)
    (gate15 : ((eleven15 q.val a.val b.val).getD 10 0+c.val)/10=0)
    (gate16 : ((eleven16 q.val a.val b.val c.val).getD 10 0+d.val)/10=1)
    (gate17 : ((eleven17 q.val a.val b.val c.val d.val).getD 9 0+e.val)/10=1) :
    False := by
  have qq : q.val=7 ∨ q.val=8 ∨ q.val=9 := by omega
  rcases qq with hq | hq | hq
  · exact eleven_7 a b c d e
      (by simpa only [hq] using gate13)
      (by simpa only [hq] using gate15)
      (by simpa only [hq] using gate16)
      (by simpa only [hq] using gate17)
  · exact eleven_8 a b c d e
      (by simpa only [hq] using gate13)
      (by simpa only [hq] using gate15)
      (by simpa only [hq] using gate16)
      (by simpa only [hq] using gate17)
  · exact eleven_9 a b c d e
      (by simpa only [hq] using gate13)
      (by simpa only [hq] using gate15)
      (by simpa only [hq] using gate16)
      (by simpa only [hq] using gate17)

#print axioms incoming_tenth_select
#print axioms physical_ten
#print axioms image10_upper
#print axioms ten_certificate
#print axioms additional_thirteen_port
#print axioms incoming_thirteen_ports
#print axioms incoming_eleventh_select
#print axioms physical_eleven_base
#print axioms image11_value
#print axioms image11_lower
#print axioms eleventh_impossible
end W20ScalarT240.Terminal13SevenTenThirteenNinthTenClosed
