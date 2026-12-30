import P196.Boundaries.V3Junctions.RefillFibre.Gauge
import P196.Boundaries.V3Junctions.RefillFibre.BufferedPair

/-! The exact symbolic refill fibre supplies the complete complementary-buffer
pair. Both RIGHT ports are discharged by the actual cap formulas. The true
odd LEFT port remains explicit; no recurring source or stock invariant follows. -/
namespace V3RefillFibre.Coupled
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3RefillFibre.BufferedPair
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def initial (t a q : Nat) (m : RefillGauge) (P : List Nat) : List Nat :=
  word ((P++buffer t)++dual (gaugeRefillSource a m)) (q+1) (gaugeRefillSource a m)

def intermediate (t a q : Nat) (P : List Nat) : List Nat :=
  word (secondPrefix t P++dual (nineEntryTarget a)) q (nineEntryTarget a)

def returned (t a q : Nat) (P : List Nat) : List Nat :=
  word ((returnedPrefix t P++buffer (t+2))++dual [2*a,2*a+4,9,2,9,10])
    q [2*a,2*a+4,9,2,9,10]

private theorem gauge_bound (a : Nat) (m : RefillGauge) (ha : a≤7) :
    ∀ v ∈ gaugeRefillSource a m, v≤18 := by
  have h1 : m.k1.val≤1 := Nat.le_of_lt_succ m.k1.isLt
  have h2 : m.k2.val≤1 := Nat.le_of_lt_succ m.k2.isLt
  have h3 : m.k3.val≤1 := Nat.le_of_lt_succ m.k3.isLt
  have h4 : m.k4.val≤1 := Nat.le_of_lt_succ m.k4.isLt
  have h5 : m.k5.val≤1 := Nat.le_of_lt_succ m.k5.isLt
  have h6 : m.k6.val≤1 := Nat.le_of_lt_succ m.k6.isLt
  have h7 : m.k7.val≤1 := Nat.le_of_lt_succ m.k7.isLt
  have h8 : m.k8.val≤1 := Nat.le_of_lt_succ m.k8.isLt
  intro v hv
  simp only [gaugeRefillSource,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals omega

/-- Every symbolic refill source supplies the complete even/odd pair for
every bounded earlier prefix and neutral length, under its actual odd LEFT
port. No independent prefix low carry or RIGHT port is assumed. The first
step has RIGHT trim2 and the second trim1, retaining one whole buffer. -/
theorem buffered_gauge_pair (t a q : Nat) (m : RefillGauge) (P : List Nat)
    (ht : t%6=0) (ha : a≤7) (hP : ∀ v ∈ P, v≤18)
    (hleft : leftPort (t+1)
      (norm 10 (secondPrefix t P).reverse (1-exitLow (t+1) (nineEntryTarget a))).2=U (t+2)) :
    mwNextJ 10 (B t) (U t) (initial t a q m P) (V t) (C t)=
      U (t+1) ++ (intermediate t a q P ++ rp (V (t+1)) 2) ∧
    mwNextJ 10 (B (t+1)) (U (t+1)) (intermediate t a q P) (V (t+1)) (C (t+1))=
      U (t+2) ++ (returned t a q P ++ V (t+2)) := by
  have he : t%2=0 := by omega
  obtain ⟨hh,hi,hn,hp⟩ := gauge_refill_cap t a m ht ha
  have hF : ∀ v ∈ nineEntryTarget a, v≤18 := by
    intro v hv
    simp only [nineEntryTarget,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega
  have hnext := nine_entry_phase1 t a ht ha
  constructor
  · have h := even_refill_splice t q (4+9*m.k8.val) P
      [a,1+9*m.k1.val,8+9*m.k2.val,3+9*m.k3.val,1+9*m.k4.val,
        4+9*m.k5.val,1+9*m.k6.val,1+9*m.k7.val] (nineEntryTarget a)
      he hP (by simpa [gaugeRefillSource] using gauge_bound a m ha)
      (by simpa [gaugeRefillSource] using hp)
      (by simpa [gaugeRefillSource] using hn)
    simpa [initial,intermediate,gaugeRefillSource,rp,List.append_assoc] using h
  · have h := odd_refill_splice t q P (nineEntryTarget a) he hF hnext.2.2.2 hleft
    rw [hnext.2.2.1] at h
    exact h

#print axioms buffered_gauge_pair
end V3RefillFibre.Coupled
