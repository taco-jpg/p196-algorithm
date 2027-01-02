import P196.Obstructions.ScalarSeams.Rank

/-! Conditional separated two-cap gap debt. The arithmetic edge is
necessary for the scalar complement map in the separated signed-cap
representation described in the companion proof. No converse or
whole-row mask realization is claimed. The infinite-growth contradiction
uses the original folded decimal width lower bound. -/
namespace Fusion196.ScalarSeamGap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

structure State where
  gap : Int
  high : Int
  low : Int

def big (s : State) : Int := max s.high s.low
def small (s : State) : Int := min s.high s.low
def imbalance (s : State) : Int := big s-small s
def pot (s : State) : Int := s.gap-imbalance s

/-- Necessary arithmetic relations: g is original physical growth,
e is the low trailing rank gain, j is the high trailing gain, and w
is the true digit width of the low cap before stripping e. -/
structure Edge (s t : State) (g e j w : Int) : Prop where
  g0 : 0≤g
  g1 : g≤1
  e0 : 0≤e
  j0 : 0≤j
  lowWidth : big s≤w
  unequal : s.high≠s.low → j=0
  highGain : 0<j → big s+1≤w
  gapEq : t.gap=s.gap+small s+j-w
  highEq : t.high=big s+g-e-j
  lowEq : t.low=w-e

theorem imbalanceHigh (s : State) :
    s.high-s.low≤imbalance s := by
  unfold imbalance big small
  omega

theorem imbalanceLow (s : State) :
    s.low-s.high≤imbalance s := by
  unfold imbalance big small
  omega

/-- The gap budget pays at least one for every true growth clock,
even when the high rank gains and cap lengths are unequal. -/
theorem edge_pay {s t : State} {g e j w : Int} (he : Edge s t g e j w) :
    pot t+g≤pot s := by
  obtain ⟨hg0,hg1,he0,hj0,hw,hn,hJ,hgap,hh,hl⟩ := he
  unfold pot
  by_cases hz : j=0
  · have hI := imbalanceHigh t
    unfold imbalance at hI ⊢
    omega
  · have hpos : 0<j := by omega
    have hD := hJ hpos
    have hI := imbalanceLow t
    unfold imbalance at hI ⊢
    omega

/-- If the next separated state still exists, its nonnegative gap
ensures the current potential is nonnegative. -/
theorem pot_nonneg {s t : State} {g e j w : Int}
    (hs : 0≤s.gap) (ht : 0≤t.gap) (he : Edge s t g e j w) :
    0≤pot s := by
  by_cases heq : s.high=s.low
  · simp [pot,imbalance,big,small,heq,hs]
  · have hj := he.unequal heq
    have hw := he.lowWidth
    have hgap := he.gapEq
    unfold pot imbalance
    omega

def growthSum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => growthSum g k+g k

/-- A finite initial separated gap bounds all physical growth along
an infinite path in the necessary arithmetic model. -/
theorem growth_bound (s : Nat → State) (g e j w : Nat → Int)
    (hg : ∀ n, 0≤(s n).gap)
    (he : ∀ n, Edge (s n) (s (n+1)) (g n) (e n) (j n) (w n))
    (k : Nat) : growthSum g k≤pot (s 0) := by
  have hp : ∀ n, pot (s n)+growthSum g n≤pot (s 0) := by
    intro n
    induction n with
    | zero => simp [growthSum]
    | succ n ih =>
      have hpay := edge_pay (he n)
      simp only [growthSum]
      omega
  have hpos := pot_nonneg (hg k) (hg (k+1)) (he k)
  have h := hp k
  omega

theorem no_unbounded_growth (s : Nat → State) (g e j w : Nat → Int)
    (hg : ∀ n, 0≤(s n).gap)
    (he : ∀ n, Edge (s n) (s (n+1)) (g n) (e n) (j n) (w n))
    (hu : ∀ B : Int, ∃ k, B<growthSum g k) : False := by
  obtain ⟨k,hk⟩ := hu (pot (s 0))
  have hb := growth_bound s g e j w hg he k
  omega

open FoldedDecimal OverflowCarryNormalization DecimalWidthGrowth

/-- Original physical-width adapter as an explicit hypothesis. An
all-time separated scalar representation satisfying these necessary
edge equations and the actual width calendar cannot exist. -/
theorem no_original_width (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (s : Nat → State) (g e j w : Nat → Int)
    (hg : ∀ n, 0≤(s n).gap)
    (he : ∀ n, Edge (s n) (s (n+1)) (g n) (e n) (j n) (w n))
    (hwidth : ∀ n, ((iterPairs q L n).1 : Int) = (L : Int)+growthSum g n) :
    False := by
  have hp := pot_nonneg (hg 0) (hg 1) (he 0)
  let k := 4*(pot (s 0)).toNat+5
  have hk : (k : Int)=4*pot (s 0)+5 := by
    have hz := Int.toNat_of_nonneg hp
    dsimp [k]
    omega
  have hlow := width_lower_bound q L k ha
  have hsum := growth_bound s g e j w hg he k
  have hw := hwidth k
  omega

#print axioms edge_pay
#print axioms pot_nonneg
#print axioms growth_bound
#print axioms no_unbounded_growth
#print axioms no_original_width
end Fusion196.ScalarSeamGap
