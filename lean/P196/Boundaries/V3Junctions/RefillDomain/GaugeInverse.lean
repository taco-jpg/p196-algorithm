import P196.Boundaries.V3Junctions.RefillFibre.Gauge
import P196.Boundaries.V3Junctions.RefillSources.OriginalSplices

/-! Symbolic phase-five predecessors of the entire exact refill fibre.
All carries below are forced by the actual two normalizations and the
original RIGHT port. This specializes the published carry-gauge algebra;
there is no mask enumeration, source-return assumption, or free inlet. -/
namespace V3RefillDomain.GaugeInverse
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def g7 (m : RefillGauge) : Nat := (4+9*m.k8.val)%2
def g6 (m : RefillGauge) : Nat := (1+9*m.k7.val)%2
def g5 (m : RefillGauge) : Nat := (1+9*m.k6.val+g7 m)%2
def g4 (m : RefillGauge) : Nat := (4+9*m.k5.val+g6 m)%2
def g3 (m : RefillGauge) : Nat := (1+9*m.k4.val+g5 m)%2
def g2 (m : RefillGauge) : Nat := (3+9*m.k3.val+g4 m)%2
def g1 (m : RefillGauge) : Nat := (8+9*m.k2.val+g3 m)%2
def g0 (m : RefillGauge) : Nat := (1+9*m.k1.val+g2 m)%2

private def digit (y c d g : Nat) : Nat := (y-c-d)/2+10*g

def oddPreimage (m : RefillGauge) (r : Nat) : List Nat :=
 [r+10*g0 m,
  digit (1+9*m.k1.val) (g0 m) (g2 m) (g1 m),
  digit (8+9*m.k2.val) (g1 m) (g3 m) (g2 m),
  digit (3+9*m.k3.val) (g2 m) (g4 m) (g3 m),
  digit (1+9*m.k4.val) (g3 m) (g5 m) (g4 m),
  digit (4+9*m.k5.val) (g4 m) (g6 m) (g5 m),
  digit (1+9*m.k6.val) (g5 m) (g7 m) (g6 m),
  digit (1+9*m.k7.val) (g6 m) 0 (g7 m),
  digit (4+9*m.k8.val) (g7 m) 0 0]

private theorem bit_le (x : Nat) : x%2≤1 := by omega
private theorem gauge_range (s k : Nat) (hs : 1≤s) (hs' : s≤8) (hk : k≤1) :
    1≤s+9*k ∧ s+9*k≤17 ∧ s+9*k≠9 := by omega

private theorem inverse_column (x c d g y : Nat)
    (hx : x≤18) (hc : c≤1) (hd : d≤1) (_hg : g≤1)
    (hy : 1≤y) (hy' : y≤17) (hy9 : y≠9)
    (hq : (x+c)/10=g) (h : (x+c)%10+(x+d)%10=y) :
    c=(y+d)%2 ∧ (x+d)/10=g ∧ x=digit y c d g := by
  have hx9 : x≠9 := by intro h9; subst x; omega
  have hreset : (x+d)/10=g := by omega
  have hpar : c=(y+d)%2 := by omega
  refine ⟨hpar,hreset,?_⟩
  unfold digit
  omega

private theorem forward_column (y c d g : Nat)
    (hy : 1≤y) (hy' : y≤17) (hd : d≤1) (hg : g≤1)
    (hc : c=(y+d)%2) :
    digit y c d g≤18 ∧
    (digit y c d g+c)/10=g ∧ (digit y c d g+d)/10=g ∧
    (digit y c d g+c)%10+(digit y c d g+d)%10=y := by
  have hc1 : c≤1 := by rw [hc]; exact bit_le _
  unfold digit
  omega

private theorem inverse_head (x c d g a : Nat)
    (hx : x≤18) (hc : c≤1) (hd : d≤1) (hg : g≤1) (ha : a≤7)
    (he : c=1-(x+d)/10) (hq : (x+c)/10=g)
    (hout : (x+c)%10+(x+d)%10=a) :
    x%10≤3 ∧ x=x%10+10*g ∧ a=2*(x%10)+(1-g)+d := by
  have hx9 : x≠9 := by
    intro h9
    subst x
    rcases (show d=0 ∨ d=1 by omega) with hd0 | hd1
    · have hc1 : c=1 := by simpa [hd0] using he
      have ha9 : a=9 := by simpa [hc1,hd0] using hout.symm
      omega
    · have hc0 : c=0 := by simpa [hd1] using he
      have ha9 : a=9 := by simpa [hc0,hd1] using hout.symm
      omega
  have hreset : (x+d)/10=g := by omega
  omega

private theorem forward_head (r g d : Nat) (hr : r≤3) (hg : g≤1) (hd : d≤1) :
    r+10*g≤18 ∧ (r+10*g+(1-g))/10=g ∧ (r+10*g+d)/10=g ∧
    (r+10*g+(1-g))%10+(r+10*g+d)%10=2*r+(1-g)+d := by omega

private theorem classify9 (t a b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat)
    (m : RefillGauge) (ht : t%6=5) (ha : a≤7)
    (hb : ∀ v ∈ [b0,b1,b2,b3,b4,b5,b6,b7,b8], v≤18)
    (hn : capNext t [b0,b1,b2,b3,b4,b5,b6,b7,b8]=gaugeRefillSource a m)
    (hp : capPort t [b0,b1,b2,b3,b4,b5,b6,b7,b8]=V (t+1)) :
    ∃ r, r≤3 ∧ a=2*r+(1-g0 m)+g1 m ∧
      [b0,b1,b2,b3,b4,b5,b6,b7,b8]=oddPreimage m r := by
  have hb0 := hb b0 (by simp)
  have hb1 := hb b1 (by simp)
  have hb2 := hb b2 (by simp)
  have hb3 := hb b3 (by simp)
  have hb4 := hb b4 (by simp)
  have hb5 := hb b5 (by simp)
  have hb6 := hb b6 (by simp)
  have hb7 := hb b7 (by simp)
  have hb8 := hb b8 (by simp)
  have hk1 : m.k1.val≤1 := Nat.le_of_lt_succ m.k1.isLt
  have hy1 := gauge_range 1 m.k1.val (by decide) (by decide) hk1
  have hk2 : m.k2.val≤1 := Nat.le_of_lt_succ m.k2.isLt
  have hy2 := gauge_range 8 m.k2.val (by decide) (by decide) hk2
  have hk3 : m.k3.val≤1 := Nat.le_of_lt_succ m.k3.isLt
  have hy3 := gauge_range 3 m.k3.val (by decide) (by decide) hk3
  have hk4 : m.k4.val≤1 := Nat.le_of_lt_succ m.k4.isLt
  have hy4 := gauge_range 1 m.k4.val (by decide) (by decide) hk4
  have hk5 : m.k5.val≤1 := Nat.le_of_lt_succ m.k5.isLt
  have hy5 := gauge_range 4 m.k5.val (by decide) (by decide) hk5
  have hk6 : m.k6.val≤1 := Nat.le_of_lt_succ m.k6.isLt
  have hy6 := gauge_range 1 m.k6.val (by decide) (by decide) hk6
  have hk7 : m.k7.val≤1 := Nat.le_of_lt_succ m.k7.isLt
  have hy7 := gauge_range 1 m.k7.val (by decide) (by decide) hk7
  have hk8 : m.k8.val≤1 := Nat.le_of_lt_succ m.k8.isLt
  have hy8 := gauge_range 4 m.k8.val (by decide) (by decide) hk8
  have hg0 : g0 m≤1 := bit_le _
  have hg1 : g1 m≤1 := bit_le _
  have hg2 : g2 m≤1 := bit_le _
  have hg3 : g3 m≤1 := bit_le _
  have hg4 : g4 m≤1 := bit_le _
  have hg5 : g5 m≤1 := bit_le _
  have hg6 : g6 m≤1 := bit_le _
  have hg7 : g7 m≤1 := bit_le _
  have ho : t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  let e := capIn t [b0,b1,b2,b3,b4,b5,b6,b7,b8]
  have he : e≤1 := (actual_opposed_inlet t _ hb).2.1
  let c1 := (b0+e)/10
  let c2 := (b1+c1)/10
  let c3 := (b2+c2)/10
  let c4 := (b3+c3)/10
  let c5 := (b4+c4)/10
  let c6 := (b5+c5)/10
  let c7 := (b6+c6)/10
  let c8 := (b7+c7)/10
  have hc1 : c1≤1 := digit_carry_bound b0 e hb0 he
  have hc2 : c2≤1 := digit_carry_bound b1 c1 hb1 hc1
  have hc3 : c3≤1 := digit_carry_bound b2 c2 hb2 hc2
  have hc4 : c4≤1 := digit_carry_bound b3 c3 hb3 hc3
  have hc5 : c5≤1 := digit_carry_bound b4 c4 hb4 hc4
  have hc6 : c6≤1 := digit_carry_bound b5 c5 hb5 hc5
  have hc7 : c7≤1 := digit_carry_bound b6 c6 hb6 hc6
  have hc8 : c8≤1 := digit_carry_bound b7 c7 hb7 hc7
  have hlo := norm_carry_le_one 10 (by decide) [b0,b1,b2,b3,b4,b5,b6,b7,b8] e hb he
  have hp' : rightPort t (norm 10 [b0,b1,b2,b3,b4,b5,b6,b7,b8] e).2=V (t+1) := by
    simpa only [capPort,ho,if_pos rfl] using hp
  have hout := (odd_port_arithmetic t _ 0 ho hlo (by decide)).2.mp hp'
  change (b8+c8)/10=0 at hout
  have hn' : capOdd t [b0,b1,b2,b3,b4,b5,b6,b7,b8] e=gaugeRefillSource a m := by
    simpa only [capNext,ho,if_pos rfl] using hn
  have h8 : (b8+c8)%10+(b8+0)%10=4+9*m.k8.val := by
    simpa [capOdd,norm_cons,hd,c1,c2,c3,c4,c5,c6,c7,c8,gaugeRefillSource] using
      congrArg (fun L : List Nat => L.getD 8 0) hn'
  have z8 := inverse_column b8 c8 (0) (0) (4+9*m.k8.val)
    hb8 hc8 (by decide) (by decide)
    hy8.1 hy8.2.1 hy8.2.2 hout h8
  have lc8 : c8=g7 m := by simpa [g7] using z8.1
  have rc8 : (b8+0)/10=0 := z8.2.1
  simp only [Nat.add_zero] at rc8
  have bx8 : b8=digit (4+9*m.k8.val) (g7 m) (0) (0) := by
    simpa only [lc8] using z8.2.2
  have h7 : (b7+c7)%10+(b7+0)%10=1+9*m.k7.val := by
    simpa [capOdd,norm_cons,hd,c1,c2,c3,c4,c5,c6,c7,rc8,gaugeRefillSource] using
      congrArg (fun L : List Nat => L.getD 7 0) hn'
  have z7 := inverse_column b7 c7 (0) (g7 m) (1+9*m.k7.val)
    hb7 hc7 (by decide) hg7
    hy7.1 hy7.2.1 hy7.2.2 lc8 h7
  have lc7 : c7=g6 m := by simpa [g6] using z7.1
  have rc7 : (b7+0)/10=g7 m := z7.2.1
  simp only [Nat.add_zero] at rc7
  have bx7 : b7=digit (1+9*m.k7.val) (g6 m) (0) (g7 m) := by
    simpa only [lc7] using z7.2.2
  have h6 : (b6+c6)%10+(b6+g7 m)%10=1+9*m.k6.val := by
    simpa [capOdd,norm_cons,hd,c1,c2,c3,c4,c5,c6,rc8,rc7,gaugeRefillSource] using
      congrArg (fun L : List Nat => L.getD 6 0) hn'
  have z6 := inverse_column b6 c6 (g7 m) (g6 m) (1+9*m.k6.val)
    hb6 hc6 hg7 hg6
    hy6.1 hy6.2.1 hy6.2.2 lc7 h6
  have lc6 : c6=g5 m := by simpa [g5] using z6.1
  have rc6 : (b6+g7 m)/10=g6 m := z6.2.1
  have bx6 : b6=digit (1+9*m.k6.val) (g5 m) (g7 m) (g6 m) := by
    simpa only [lc6] using z6.2.2
  have h5 : (b5+c5)%10+(b5+g6 m)%10=4+9*m.k5.val := by
    simpa [capOdd,norm_cons,hd,c1,c2,c3,c4,c5,rc8,rc7,rc6,gaugeRefillSource] using
      congrArg (fun L : List Nat => L.getD 5 0) hn'
  have z5 := inverse_column b5 c5 (g6 m) (g5 m) (4+9*m.k5.val)
    hb5 hc5 hg6 hg5
    hy5.1 hy5.2.1 hy5.2.2 lc6 h5
  have lc5 : c5=g4 m := by simpa [g4] using z5.1
  have rc5 : (b5+g6 m)/10=g5 m := z5.2.1
  have bx5 : b5=digit (4+9*m.k5.val) (g4 m) (g6 m) (g5 m) := by
    simpa only [lc5] using z5.2.2
  have h4 : (b4+c4)%10+(b4+g5 m)%10=1+9*m.k4.val := by
    simpa [capOdd,norm_cons,hd,c1,c2,c3,c4,rc8,rc7,rc6,rc5,gaugeRefillSource] using
      congrArg (fun L : List Nat => L.getD 4 0) hn'
  have z4 := inverse_column b4 c4 (g5 m) (g4 m) (1+9*m.k4.val)
    hb4 hc4 hg5 hg4
    hy4.1 hy4.2.1 hy4.2.2 lc5 h4
  have lc4 : c4=g3 m := by simpa [g3] using z4.1
  have rc4 : (b4+g5 m)/10=g4 m := z4.2.1
  have bx4 : b4=digit (1+9*m.k4.val) (g3 m) (g5 m) (g4 m) := by
    simpa only [lc4] using z4.2.2
  have h3 : (b3+c3)%10+(b3+g4 m)%10=3+9*m.k3.val := by
    simpa [capOdd,norm_cons,hd,c1,c2,c3,rc8,rc7,rc6,rc5,rc4,gaugeRefillSource] using
      congrArg (fun L : List Nat => L.getD 3 0) hn'
  have z3 := inverse_column b3 c3 (g4 m) (g3 m) (3+9*m.k3.val)
    hb3 hc3 hg4 hg3
    hy3.1 hy3.2.1 hy3.2.2 lc4 h3
  have lc3 : c3=g2 m := by simpa [g2] using z3.1
  have rc3 : (b3+g4 m)/10=g3 m := z3.2.1
  have bx3 : b3=digit (3+9*m.k3.val) (g2 m) (g4 m) (g3 m) := by
    simpa only [lc3] using z3.2.2
  have h2 : (b2+c2)%10+(b2+g3 m)%10=8+9*m.k2.val := by
    simpa [capOdd,norm_cons,hd,c1,c2,rc8,rc7,rc6,rc5,rc4,rc3,gaugeRefillSource] using
      congrArg (fun L : List Nat => L.getD 2 0) hn'
  have z2 := inverse_column b2 c2 (g3 m) (g2 m) (8+9*m.k2.val)
    hb2 hc2 hg3 hg2
    hy2.1 hy2.2.1 hy2.2.2 lc3 h2
  have lc2 : c2=g1 m := by simpa [g1] using z2.1
  have rc2 : (b2+g3 m)/10=g2 m := z2.2.1
  have bx2 : b2=digit (8+9*m.k2.val) (g1 m) (g3 m) (g2 m) := by
    simpa only [lc2] using z2.2.2
  have h1 : (b1+c1)%10+(b1+g2 m)%10=1+9*m.k1.val := by
    simpa [capOdd,norm_cons,hd,c1,rc8,rc7,rc6,rc5,rc4,rc3,rc2,gaugeRefillSource] using
      congrArg (fun L : List Nat => L.getD 1 0) hn'
  have z1 := inverse_column b1 c1 (g2 m) (g1 m) (1+9*m.k1.val)
    hb1 hc1 hg2 hg1
    hy1.1 hy1.2.1 hy1.2.2 lc2 h1
  have lc1 : c1=g0 m := by simpa [g0] using z1.1
  have rc1 : (b1+g2 m)/10=g1 m := z1.2.1
  have bx1 : b1=digit (1+9*m.k1.val) (g0 m) (g2 m) (g1 m) := by
    simpa only [lc1] using z1.2.2
  have heq : e=1-(b0+g1 m)/10 := by
    simp [e,capIn,highCarry,norm_cons,hd,rc8,rc7,rc6,rc5,rc4,rc3,rc2,rc1]
  have h0 : (b0+e)%10+(b0+g1 m)%10=a := by
    simpa [capOdd,norm_cons,hd,rc8,rc7,rc6,rc5,rc4,rc3,rc2,rc1,gaugeRefillSource] using
      congrArg (fun L : List Nat => L.getD 0 0) hn'
  have hh := inverse_head b0 e (g1 m) (g0 m) a hb0 he hg1 hg0 ha heq lc1 h0
  refine ⟨b0%10,hh.1,hh.2.2,?_⟩
  simpa only [oddPreimage,bx1,bx2,bx3,bx4,bx5,bx6,bx7,bx8] using
    congrArg (fun z => z :: [b1,b2,b3,b4,b5,b6,b7,b8]) hh.2.1

/-- Every actual odd precursor of any bounded gauge refill source has the
same symbolic backward-carry form. The original RIGHT port forces the
terminal exit; no independent carry bits or fixed mirror-7 inlet are used. -/
theorem odd_preimage_classification (t a : Nat) (R : List Nat) (m : RefillGauge)
    (ht : t%6=5) (ha : a≤7) (hR : ∀ v ∈ R, v≤18)
    (hn : capNext t R=gaugeRefillSource a m) (hp : capPort t R=V (t+1)) :
    ∃ r, r≤3 ∧ a=2*r+(1-g0 m)+g1 m ∧ R=oddPreimage m r := by
  have hlen : R.length=9 := by
    have h := congrArg List.length hn
    simpa [cap_length,gaugeRefillSource] using h
  rcases R with _ | ⟨b0,R⟩
  · simp at hlen
  rcases R with _ | ⟨b1,R⟩
  · simp at hlen
  rcases R with _ | ⟨b2,R⟩
  · simp at hlen
  rcases R with _ | ⟨b3,R⟩
  · simp at hlen
  rcases R with _ | ⟨b4,R⟩
  · simp at hlen
  rcases R with _ | ⟨b5,R⟩
  · simp at hlen
  rcases R with _ | ⟨b6,R⟩
  · simp at hlen
  rcases R with _ | ⟨b7,R⟩
  · simp at hlen
  rcases R with _ | ⟨b8,R⟩
  · simp at hlen
  have hnil : R=[] := by apply List.eq_nil_of_length_eq_zero; simpa using hlen
  subst R
  exact classify9 t a b0 b1 b2 b3 b4 b5 b6 b7 b8 m ht ha hR hn hp

/-- The reconstructed symbolic precursor has both actual normalizations
and the original RIGHT port. Together with classification this gives the
complete phase-five inverse of the bounded gauge refill family. -/
theorem odd_preimage_cap (t a r : Nat) (m : RefillGauge)
    (ht : t%6=5) (hr : r≤3) (_ha : a≤7)
    (ha : a=2*r+(1-g0 m)+g1 m) :
    (∀ v ∈ oddPreimage m r, v≤18) ∧
    highCarry t (oddPreimage m r)=g0 m ∧
    capIn t (oddPreimage m r)=1-g0 m ∧
    capNext t (oddPreimage m r)=gaugeRefillSource a m ∧
    capPort t (oddPreimage m r)=V (t+1) := by
  have ho : t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have hk1 : m.k1.val≤1 := Nat.le_of_lt_succ m.k1.isLt
  have hy1 := gauge_range 1 m.k1.val (by decide) (by decide) hk1
  have hk2 : m.k2.val≤1 := Nat.le_of_lt_succ m.k2.isLt
  have hy2 := gauge_range 8 m.k2.val (by decide) (by decide) hk2
  have hk3 : m.k3.val≤1 := Nat.le_of_lt_succ m.k3.isLt
  have hy3 := gauge_range 3 m.k3.val (by decide) (by decide) hk3
  have hk4 : m.k4.val≤1 := Nat.le_of_lt_succ m.k4.isLt
  have hy4 := gauge_range 1 m.k4.val (by decide) (by decide) hk4
  have hk5 : m.k5.val≤1 := Nat.le_of_lt_succ m.k5.isLt
  have hy5 := gauge_range 4 m.k5.val (by decide) (by decide) hk5
  have hk6 : m.k6.val≤1 := Nat.le_of_lt_succ m.k6.isLt
  have hy6 := gauge_range 1 m.k6.val (by decide) (by decide) hk6
  have hk7 : m.k7.val≤1 := Nat.le_of_lt_succ m.k7.isLt
  have hy7 := gauge_range 1 m.k7.val (by decide) (by decide) hk7
  have hk8 : m.k8.val≤1 := Nat.le_of_lt_succ m.k8.isLt
  have hy8 := gauge_range 4 m.k8.val (by decide) (by decide) hk8
  have hg0 : g0 m≤1 := bit_le _
  have hg1 : g1 m≤1 := bit_le _
  have hg2 : g2 m≤1 := bit_le _
  have hg3 : g3 m≤1 := bit_le _
  have hg4 : g4 m≤1 := bit_le _
  have hg5 : g5 m≤1 := bit_le _
  have hg6 : g6 m≤1 := bit_le _
  have hg7 : g7 m≤1 := bit_le _
  let x0 := r+10*g0 m
  let x1 := digit (1+9*m.k1.val) (g0 m) (g2 m) (g1 m)
  let x2 := digit (8+9*m.k2.val) (g1 m) (g3 m) (g2 m)
  let x3 := digit (3+9*m.k3.val) (g2 m) (g4 m) (g3 m)
  let x4 := digit (1+9*m.k4.val) (g3 m) (g5 m) (g4 m)
  let x5 := digit (4+9*m.k5.val) (g4 m) (g6 m) (g5 m)
  let x6 := digit (1+9*m.k6.val) (g5 m) (g7 m) (g6 m)
  let x7 := digit (1+9*m.k7.val) (g6 m) (0) (g7 m)
  let x8 := digit (4+9*m.k8.val) (g7 m) (0) (0)
  have f0 := forward_head r (g0 m) (g1 m) hr hg0 hg1
  have hx0 : x0≤18 := f0.1
  have ql0 : (x0+(1-g0 m))/10=g0 m := f0.2.1
  have qh0 : (x0+g1 m)/10=g0 m := f0.2.2.1
  have p0 : (x0+(1-g0 m))%10+(x0+g1 m)%10=a := by
    simpa only [ha] using f0.2.2.2
  have f1 := forward_column (1+9*m.k1.val) (g0 m) (g2 m) (g1 m)
    hy1.1 hy1.2.1 hg2 hg1 (by simp [g0])
  have hx1 : x1≤18 := f1.1
  have ql1 : (x1+g0 m)/10=g1 m := f1.2.1
  have qh1 : (x1+g2 m)/10=g1 m := f1.2.2.1
  have p1 : (x1+g0 m)%10+(x1+g2 m)%10=1+9*m.k1.val := f1.2.2.2
  have f2 := forward_column (8+9*m.k2.val) (g1 m) (g3 m) (g2 m)
    hy2.1 hy2.2.1 hg3 hg2 (by simp [g1])
  have hx2 : x2≤18 := f2.1
  have ql2 : (x2+g1 m)/10=g2 m := f2.2.1
  have qh2 : (x2+g3 m)/10=g2 m := f2.2.2.1
  have p2 : (x2+g1 m)%10+(x2+g3 m)%10=8+9*m.k2.val := f2.2.2.2
  have f3 := forward_column (3+9*m.k3.val) (g2 m) (g4 m) (g3 m)
    hy3.1 hy3.2.1 hg4 hg3 (by simp [g2])
  have hx3 : x3≤18 := f3.1
  have ql3 : (x3+g2 m)/10=g3 m := f3.2.1
  have qh3 : (x3+g4 m)/10=g3 m := f3.2.2.1
  have p3 : (x3+g2 m)%10+(x3+g4 m)%10=3+9*m.k3.val := f3.2.2.2
  have f4 := forward_column (1+9*m.k4.val) (g3 m) (g5 m) (g4 m)
    hy4.1 hy4.2.1 hg5 hg4 (by simp [g3])
  have hx4 : x4≤18 := f4.1
  have ql4 : (x4+g3 m)/10=g4 m := f4.2.1
  have qh4 : (x4+g5 m)/10=g4 m := f4.2.2.1
  have p4 : (x4+g3 m)%10+(x4+g5 m)%10=1+9*m.k4.val := f4.2.2.2
  have f5 := forward_column (4+9*m.k5.val) (g4 m) (g6 m) (g5 m)
    hy5.1 hy5.2.1 hg6 hg5 (by simp [g4])
  have hx5 : x5≤18 := f5.1
  have ql5 : (x5+g4 m)/10=g5 m := f5.2.1
  have qh5 : (x5+g6 m)/10=g5 m := f5.2.2.1
  have p5 : (x5+g4 m)%10+(x5+g6 m)%10=4+9*m.k5.val := f5.2.2.2
  have f6 := forward_column (1+9*m.k6.val) (g5 m) (g7 m) (g6 m)
    hy6.1 hy6.2.1 hg7 hg6 (by simp [g5])
  have hx6 : x6≤18 := f6.1
  have ql6 : (x6+g5 m)/10=g6 m := f6.2.1
  have qh6 : (x6+g7 m)/10=g6 m := f6.2.2.1
  have p6 : (x6+g5 m)%10+(x6+g7 m)%10=1+9*m.k6.val := f6.2.2.2
  have f7 := forward_column (1+9*m.k7.val) (g6 m) (0) (g7 m)
    hy7.1 hy7.2.1 (by decide) hg7 (by simp [g6])
  have hx7 : x7≤18 := f7.1
  have ql7 : (x7+g6 m)/10=g7 m := f7.2.1
  have qh7 : (x7+0)/10=g7 m := f7.2.2.1
  have p7 : (x7+g6 m)%10+(x7+0)%10=1+9*m.k7.val := f7.2.2.2
  have f8 := forward_column (4+9*m.k8.val) (g7 m) (0) (0)
    hy8.1 hy8.2.1 (by decide) (by decide) (by simp [g7])
  have hx8 : x8≤18 := f8.1
  have ql8 : (x8+g7 m)/10=0 := f8.2.1
  have qh8 : (x8+0)/10=0 := f8.2.2.1
  have p8 : (x8+g7 m)%10+(x8+0)%10=4+9*m.k8.val := f8.2.2.2
  simp only [Nat.add_zero] at qh7 qh8 p7 p8
  have hb : ∀ v ∈ [x0,x1,x2,x3,x4,x5,x6,x7,x8], v≤18 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hh : highCarry t [x0,x1,x2,x3,x4,x5,x6,x7,x8]=g0 m := by
    simp [highCarry,norm_cons,hd,qh0,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8]
  have hi : capIn t [x0,x1,x2,x3,x4,x5,x6,x7,x8]=1-g0 m := by simp [capIn,hh]
  have hn : capNext t [x0,x1,x2,x3,x4,x5,x6,x7,x8]=gaugeRefillSource a m := by
    simp [capNext,ho,capOdd,hi,norm_cons,hd,
      ql0,ql1,ql2,ql3,ql4,ql5,ql6,ql7,ql8,
      qh0,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8,
      p0,p1,p2,p3,p4,p5,p6,p7,p8,gaugeRefillSource]
  have hp : capPort t [x0,x1,x2,x3,x4,x5,x6,x7,x8]=V (t+1) := by
    have h := (odd_port_arithmetic t 0 0 ho (by decide) (by decide)).2.mpr rfl
    simpa [capPort,ho,hi,norm_cons,ql0,ql1,ql2,ql3,ql4,ql5,ql6,ql7,ql8] using h
  exact ⟨hb,hh,hi,hn,hp⟩

#print axioms odd_preimage_classification
#print axioms odd_preimage_cap
end V3RefillDomain.GaugeInverse
