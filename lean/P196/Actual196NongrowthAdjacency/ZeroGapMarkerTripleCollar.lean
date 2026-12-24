import P196.Direct196Nongrowth.TripleProduct
import P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit

/-!
A shared three-track path through labels (1,0,10,0,10), followed by
a nonempty neutral-nine collar and a low marker.

Every edge uses consecutive entries of the SAME state function. The
collar state and all scalar witnesses are derived from that shared path.
No physical-word membership or actual196 clock is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar

open P196.Agent9.InverseFibers
open Direct196Nongrowth.TripleProduct
open P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def PrefixTarget (p : _root_.Direct196Nongrowth.TripleProduct.ProductState) : Prop :=
  p = 2 ∨ p = 3 ∨ p = 6 ∨ p = 7 ∨
  p = 18 ∨ p = 19 ∨ p = 22 ∨ p = 23

private def ZeroTarget (p : _root_.Direct196Nongrowth.TripleProduct.ProductState) : Prop :=
  p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 5 ∨
  p = 16 ∨ p = 17 ∨ p = 20 ∨ p = 21

private def CollarTarget (p : _root_.Direct196Nongrowth.TripleProduct.ProductState) : Prop :=
  p = 3 ∨ p = 7 ∨ p = 19 ∨ p = 23 ∨ p = 22

/-- These checks concern only the fixed prefix labels and neutral label nine. -/
private theorem zero_after_root :
    ∀ p : _root_.Direct196Nongrowth.TripleProduct.ProductState, (p = 0 ∨ p = 16) →
      ∀ r : _root_.Direct196Nongrowth.TripleProduct.ProductState, _root_.Direct196Nongrowth.TripleProduct.edgeB (0 : _root_.P196.Agent9.InverseFibers.Symbol) p r = true →
        p = 0 ∧ ZeroTarget r := by
  unfold ZeroTarget
  decide

private theorem ten_after_zero :
    ∀ p : _root_.Direct196Nongrowth.TripleProduct.ProductState, ZeroTarget p →
      ∀ r : _root_.Direct196Nongrowth.TripleProduct.ProductState, _root_.Direct196Nongrowth.TripleProduct.edgeB (10 : _root_.P196.Agent9.InverseFibers.Symbol) p r = true →
        p = 1 ∧ PrefixTarget r := by
  unfold ZeroTarget PrefixTarget
  decide

private theorem zero_after_ten :
    ∀ p : _root_.Direct196Nongrowth.TripleProduct.ProductState, PrefixTarget p →
      ∀ r : _root_.Direct196Nongrowth.TripleProduct.ProductState, _root_.Direct196Nongrowth.TripleProduct.edgeB (0 : _root_.P196.Agent9.InverseFibers.Symbol) p r = true →
        p = 2 ∧ ZeroTarget r := by
  unfold PrefixTarget ZeroTarget
  decide

private theorem nine_after_prefix :
    ∀ p : _root_.Direct196Nongrowth.TripleProduct.ProductState, PrefixTarget p →
      ∀ r : _root_.Direct196Nongrowth.TripleProduct.ProductState, _root_.Direct196Nongrowth.TripleProduct.edgeB (9 : _root_.P196.Agent9.InverseFibers.Symbol) p r = true →
        CollarTarget r := by
  unfold PrefixTarget CollarTarget
  decide

private theorem collar_to_prefix :
    ∀ p : _root_.Direct196Nongrowth.TripleProduct.ProductState, CollarTarget p → PrefixTarget p := by
  unfold CollarTarget PrefixTarget
  decide

private theorem nine_into_twenty_two :
    ∀ p : _root_.Direct196Nongrowth.TripleProduct.ProductState, _root_.Direct196Nongrowth.TripleProduct.edgeB (9 : _root_.P196.Agent9.InverseFibers.Symbol) p (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) = true →
      p = 22 := by
  decide

private theorem collar_low_high_zero :
    ∀ p : _root_.Direct196Nongrowth.TripleProduct.ProductState, CollarTarget p → _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.first p) = 0 →
      p = 22 := by
  unfold CollarTarget
  decide

/-- The five prefix edges share the same four interior states. -/
theorem prefix_states
    (labels : Nat → _root_.P196.Agent9.InverseFibers.Symbol) (states : Nat → _root_.Direct196Nongrowth.TripleProduct.ProductState)
    (hroot : states 0 = 0)
    (hedges : ∀ i, i < 5 →
      _root_.Direct196Nongrowth.TripleProduct.edgeB (labels i) (states i) (states (i+1)) = true)
    (h0 : labels 0 = 1) (h1 : labels 1 = 0)
    (h2 : labels 2 = 10) (h3 : labels 3 = 0)
    (h4 : labels 4 = 10) :
    states 1 = 0 ∧ states 2 = 1 ∧ states 3 = 2 ∧
    states 4 = 1 ∧ PrefixTarget (states 5) := by
  have e0 : _root_.Direct196Nongrowth.TripleProduct.edgeB (1 : _root_.P196.Agent9.InverseFibers.Symbol) (0 : _root_.Direct196Nongrowth.TripleProduct.ProductState) (states 1) = true := by
    simpa only [h0, hroot] using hedges 0 (by decide)
  have e1 : _root_.Direct196Nongrowth.TripleProduct.edgeB (0 : _root_.P196.Agent9.InverseFibers.Symbol) (states 1) (states 2) = true := by
    simpa only [h1] using hedges 1 (by decide)
  have e2 : _root_.Direct196Nongrowth.TripleProduct.edgeB (10 : _root_.P196.Agent9.InverseFibers.Symbol) (states 2) (states 3) = true := by
    simpa only [h2] using hedges 2 (by decide)
  have e3 : _root_.Direct196Nongrowth.TripleProduct.edgeB (0 : _root_.P196.Agent9.InverseFibers.Symbol) (states 3) (states 4) = true := by
    simpa only [h3] using hedges 3 (by decide)
  have e4 : _root_.Direct196Nongrowth.TripleProduct.edgeB (10 : _root_.P196.Agent9.InverseFibers.Symbol) (states 4) (states 5) = true := by
    simpa only [h4] using hedges 4 (by decide)
  have h01 := zero_after_root (states 1) (_root_.Direct196Nongrowth.TripleProduct.one_target (states 1) e0)
    (states 2) e1
  have h12 := ten_after_zero (states 2) h01.2 (states 3) e2
  have h23 := zero_after_ten (states 3) h12.2 (states 4) e3
  have h34 := ten_after_zero (states 4) h23.2 (states 5) e4
  exact ⟨h01.1, h12.1, h23.1, h34.1, h34.2⟩

theorem low_edge_first_high_zero
    (x : _root_.P196.Agent9.InverseFibers.Symbol) (p r : _root_.Direct196Nongrowth.TripleProduct.ProductState)
    (hx : x.val ≤ 8) (he : _root_.Direct196Nongrowth.TripleProduct.edgeB x p r = true) :
    _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.first p) = 0 := by
  have h : _root_.Direct196Nongrowth.TripleProduct.QuotientGuards x p r ∧ _root_.Direct196Nongrowth.TripleProduct.thirdOutput x p r ≤ 9 := by
    simpa only [_root_.Direct196Nongrowth.TripleProduct.edgeB, decide_eq_true_eq] using he
  have hcarry := h.1.2.1
  have hb := _root_.P196.Agent9.InverseFibers.high_bound (_root_.Direct196Nongrowth.TripleProduct.first r)
  omega

/-- The scalar witnesses are the three actual high bits of the same target. -/
theorem edge22_exact_exit
    (x : _root_.P196.Agent9.InverseFibers.Symbol) (r : _root_.Direct196Nongrowth.TripleProduct.ProductState)
    (hx : x.val ≤ 8) (he : _root_.Direct196Nongrowth.TripleProduct.edgeB x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r = true) :
    let a := _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.first r)
    let b := _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.second r)
    let c := _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.third r)
    let y := 2*x.val+1+a
    let z := y%10+(y+b)%10
    _root_.Direct196Nongrowth.TripleProduct.firstOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r = y ∧
    _root_.Direct196Nongrowth.TripleProduct.secondOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r = z ∧
    _root_.Direct196Nongrowth.TripleProduct.thirdOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r = z%10+(z+c)%10 ∧
    (y+b)/10 = 1 ∧ (z+c)/10 = 1 ∧ z%10+(z+c)%10 ≤ 9 ∧
    LowMarkerExit x.val ∧
    (x.val = 4 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8) := by
  have h : _root_.Direct196Nongrowth.TripleProduct.QuotientGuards x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r ∧
      _root_.Direct196Nongrowth.TripleProduct.thirdOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r ≤ 9 := by
    simpa only [_root_.Direct196Nongrowth.TripleProduct.edgeB, decide_eq_true_eq] using he
  rcases h with ⟨⟨h00, h01, h10, h11, h20, h21⟩, hout⟩
  let a := _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.first r)
  let b := _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.second r)
  let c := _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.third r)
  let y := 2*x.val+1+a
  let z := y%10+(y+b)%10
  have ha : a ≤ 1 := Nat.le_of_lt_succ (_root_.P196.Agent9.InverseFibers.high_bound (_root_.Direct196Nongrowth.TripleProduct.first r))
  have hb : b ≤ 1 := Nat.le_of_lt_succ (_root_.P196.Agent9.InverseFibers.high_bound (_root_.Direct196Nongrowth.TripleProduct.second r))
  have hc : c ≤ 1 := Nat.le_of_lt_succ (_root_.P196.Agent9.InverseFibers.high_bound (_root_.Direct196Nongrowth.TripleProduct.third r))
  have hfirst : _root_.Direct196Nongrowth.TripleProduct.firstOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r = y := by
    change (x.val+1)%10+(x.val+a)%10 = 2*x.val+1+a
    omega
  have hsecond : _root_.Direct196Nongrowth.TripleProduct.secondOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r = z := by
    change (_root_.Direct196Nongrowth.TripleProduct.firstOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r+0)%10+
      (_root_.Direct196Nongrowth.TripleProduct.firstOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r+b)%10 = y%10+(y+b)%10
    simp only [hfirst, Nat.add_zero]
  have hthird : _root_.Direct196Nongrowth.TripleProduct.thirdOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r = z%10+(z+c)%10 := by
    change (_root_.Direct196Nongrowth.TripleProduct.secondOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r+0)%10+
      (_root_.Direct196Nongrowth.TripleProduct.secondOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r+c)%10 = z%10+(z+c)%10
    simp only [hsecond, Nat.add_zero]
  have hy : (y+b)/10 = 1 := by
    change (_root_.Direct196Nongrowth.TripleProduct.firstOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r+b)/10 = 1 at h11
    simpa only [hfirst] using h11
  have hz : (z+c)/10 = 1 := by
    change (_root_.Direct196Nongrowth.TripleProduct.secondOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r+c)/10 = 1 at h21
    simpa only [hsecond] using h21
  have hsmall : z%10+(z+c)%10 ≤ 9 := by
    simpa only [hthird] using hout
  have hexit : LowMarkerExit x.val := by
    refine ⟨hx, a, b, c, ha, hb, hc, ?_⟩
    change (y+b)/10 = 1 ∧ (z+c)/10 = 1 ∧ z%10+(z+c)%10 ≤ 9
    exact ⟨hy, hz, hsmall⟩
  have hallowed := (low_marker_exit_iff x.val).mp hexit
  change _root_.Direct196Nongrowth.TripleProduct.firstOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r = y ∧
    _root_.Direct196Nongrowth.TripleProduct.secondOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r = z ∧
    _root_.Direct196Nongrowth.TripleProduct.thirdOutput x (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) r = z%10+(z+c)%10 ∧
    (y+b)/10 = 1 ∧ (z+c)/10 = 1 ∧ z%10+(z+c)%10 ≤ 9 ∧
    LowMarkerExit x.val ∧
    (x.val = 4 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8)
  exact ⟨hfirst, hsecond, hthird, hy, hz, hsmall, hexit, hallowed⟩

/-- A nonempty neutral collar and its low-marker edge force state22
throughout the collar. The three exit bits remain those of states(j+1). -/
theorem collar_low_marker_exit
    (labels : Nat → _root_.P196.Agent9.InverseFibers.Symbol) (states : Nat → _root_.Direct196Nongrowth.TripleProduct.ProductState) (j : Nat)
    (hroot : states 0 = 0)
    (hedges : ∀ i, i ≤ j →
      _root_.Direct196Nongrowth.TripleProduct.edgeB (labels i) (states i) (states (i+1)) = true)
    (h0 : labels 0 = 1) (h1 : labels 1 = 0)
    (h2 : labels 2 = 10) (h3 : labels 3 = 0)
    (h4 : labels 4 = 10) (hj : 6 ≤ j)
    (hnines : ∀ i, 5 ≤ i → i < j → labels i = 9)
    (hlow : (labels j).val ≤ 8) :
    (∀ i, 5 ≤ i → i ≤ j → states i = 22) ∧
    let x := labels j
    let r := states (j+1)
    let a := _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.first r)
    let b := _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.second r)
    let c := _root_.P196.Agent9.InverseFibers.high (_root_.Direct196Nongrowth.TripleProduct.third r)
    let y := 2*x.val+1+a
    let z := y%10+(y+b)%10
    _root_.Direct196Nongrowth.TripleProduct.firstOutput x (states j) r = y ∧
    _root_.Direct196Nongrowth.TripleProduct.secondOutput x (states j) r = z ∧
    _root_.Direct196Nongrowth.TripleProduct.thirdOutput x (states j) r = z%10+(z+c)%10 ∧
    (y+b)/10 = 1 ∧ (z+c)/10 = 1 ∧ z%10+(z+c)%10 ≤ 9 ∧
    LowMarkerExit x.val ∧
    (x.val = 4 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8) := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ :=
    prefix_states labels states hroot
      (fun i hi => hedges i (by omega)) h0 h1 h2 h3 h4
  have e5 := hedges 5 (by omega)
  rw [hnines 5 (by omega) (by omega)] at e5
  have hs6 : CollarTarget (states 6) :=
    nine_after_prefix (states 5) hs5 (states 6) e5
  have hforward : ∀ n, 6+n ≤ j → CollarTarget (states (6+n)) := by
    intro n
    induction n with
    | zero =>
        intro _
        simpa only [Nat.add_zero] using hs6
    | succ n ih =>
        intro hn
        have hp := ih (by omega)
        have he := hedges (6+n) (by omega)
        rw [hnines (6+n) (by omega) (by omega)] at he
        have hq := nine_after_prefix (states (6+n))
          (collar_to_prefix (states (6+n)) hp) (states ((6+n)+1)) he
        simpa only [Nat.add_assoc] using hq
  have hsj : CollarTarget (states j) := by
    have h := hforward (j-6) (by omega)
    simpa only [show 6+(j-6) = j by omega] using h
  have ej := hedges j (Nat.le_refl j)
  have hh := low_edge_first_high_zero (labels j) (states j)
    (states (j+1)) hlow ej
  have hjstate : states j = 22 := collar_low_high_zero (states j) hsj hh
  have hback : ∀ n, n ≤ j-5 → states (j-n) = 22 := by
    intro n
    induction n with
    | zero =>
        intro _
        simpa only [Nat.sub_zero] using hjstate
    | succ n ih =>
        intro hn
        have hp := ih (by omega)
        have he := hedges (j-(n+1)) (by omega)
        rw [hnines (j-(n+1)) (by omega) (by omega),
          show j-(n+1)+1 = j-n by omega, hp] at he
        exact nine_into_twenty_two (states (j-(n+1))) he
  have hall : ∀ i, 5 ≤ i → i ≤ j → states i = 22 := by
    intro i hilo hihi
    have h := hback (j-i) (by omega)
    simpa only [show j-(j-i) = i by omega] using h
  refine ⟨hall, ?_⟩
  have he : _root_.Direct196Nongrowth.TripleProduct.edgeB (labels j) (22 : _root_.Direct196Nongrowth.TripleProduct.ProductState) (states (j+1)) = true := by
    simpa only [hjstate] using ej
  have hexact := edge22_exact_exit (labels j) (states (j+1)) hlow he
  simpa only [hjstate] using hexact

#print axioms prefix_states
#print axioms low_edge_first_high_zero
#print axioms edge22_exact_exit
#print axioms collar_low_marker_exit

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar
