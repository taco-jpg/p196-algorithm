import P196.X07AdaptiveZeros.CoupledRankSoundness
import P196.X07AdaptiveZeros.FrontFourClock
import P196.X07AdaptiveZeros.FrontFourLive
import P196.X07AdaptiveZeros.FrontTripleBudget
import P196.X07AdaptiveZeros.FrontPairActualEntry
import P196.X07AdaptiveZeros.PredecessorCharge

/-! Conditional composition of the exact old triple budget, the complete
coupled rank checks, and the actual outer clock. All finite certificates
remain explicit hypotheses. The rank decreases on every old tight edge;
even old potentials supply at least two units of slack on every other
edge. The established rank-refinement theorem therefore gives183/427
with a strict unit. The existing outer clock converts this to183/425.

The ordinary return consumer uses the actual phase16 orbit, total live-gap
accounting, and the existing positive immediate predecessor of a regular
target. No state graph or finite check is recomputed in this module. -/
namespace X07AdaptiveZeros.CoupledRankBudget
open DecimalDigits FoldedDecimal PaperBandBudgets OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledRank FrontFourClock FrontFourCycle RankRefinement

/-- Public potential arguments follow FrontFourBudget: a,b,p,f,t,v.
The coupled rank data itself uses a,p,f,t,b,v. -/
def rankPotential (a b p f t v : Nat) : Nat :=
  61*frontTripleWidthPotential a p f t+globalRank a p f t b v

def clockPotential (a b p f t v : Nat) : Nat :=
  clockAdjusted rankPotential a b p f t v

private theorem old_potential_twice_half (a p f t : Nat) :
    2*(frontTripleWidthPotential a p f t/2)=frontTripleWidthPotential a p f t := by
  unfold frontTripleWidthPotential
  dsimp only
  omega

/-- The finite source budget and complete rank-check predicates are
explicit. Successor bounds are supplied by the existing coupled model. -/
theorem coupled_rank_strict_budget
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks) :
    StrictBudget rankPotential := by
  intro a b p f t v e u ha ha18 hb hp hf ht hv he hu
  let g := outerTwoCarry a b e
  let z := outerTwoNext a b e
  let w := frontFourStep g p f t v u
  let E := frontPairErosion g p f ((t+(v+u)/10)/10)
  let oldH := frontTripleWidthPotential a p f t
  let newH := frontTripleWidthPotential z.1 w.1 w.2.1 w.2.2.1
  let oldR := globalRank a p f t b v
  let newR := globalRank z.1 w.1 w.2.1 w.2.2.1 z.2 w.2.2.2
  have hD : (b+e)/10≤1 := by omega
  have hU : (v+u)/10≤1 := by omega
  have hprojection := coupled_projection a p f t b v e u ha18 hb he
  have hbudget : 3*E+newH≤oldH+7*g := by
    have hh := hOld a p f t ((b+e)/10) ((v+u)/10)
      ha ha18 hp hf ht hD hU
    change 3*frontPairErosion g p f ((t+(v+u)/10)/10)+
      frontTripleWidthPotential
        (tripleNext a p f t ((b+e)/10) ((v+u)/10)).1
        (tripleNext a p f t ((b+e)/10) ((v+u)/10)).2.1
        (tripleNext a p f t ((b+e)/10) ((v+u)/10)).2.2.1
        (tripleNext a p f t ((b+e)/10) ((v+u)/10)).2.2.2≤oldH+7*g at hh
    rw [hprojection] at hh
    exact hh
  have hnext := coupled_successor_bounded a p f t b v e u
    ha ha18 hp hf ht hb hv he hu
  change g≤1 ∧ 0<z.1 ∧ z.1≤18 ∧ w.1≤18 ∧ w.2.1≤18 ∧
    w.2.2.1≤18 ∧ z.2≤18 ∧ w.2.2.2≤18 at hnext
  obtain ⟨_,haNext,ha18Next,hpNext,hfNext,htNext,hbNext,hvNext⟩ := hnext
  have hRnext : newR≤121 := global_rank_bound hBase hLocal
    z.1 w.1 w.2.1 w.2.2.1 z.2 w.2.2.2
    haNext ha18Next hpNext hfNext htNext hbNext hvNext
  have hdecrease : 3*E+newH=oldH+7*g → newR<oldR := by
    intro htight
    have htightOld : OldTight a p f t ((b+e)/10) ((v+u)/10) := by
      change 3*frontPairErosion g p f ((t+(v+u)/10)/10)+
        frontTripleWidthPotential
          (tripleNext a p f t ((b+e)/10) ((v+u)/10)).1
          (tripleNext a p f t ((b+e)/10) ((v+u)/10)).2.1
          (tripleNext a p f t ((b+e)/10) ((v+u)/10)).2.2.1
          (tripleNext a p f t ((b+e)/10) ((v+u)/10)).2.2.2=oldH+7*g
      rw [hprojection]
      exact htight
    exact global_rank_strict hBase hLocal a p f t b v e u
      ha ha18 hp hf ht hb hv he hu htightOld
  let loss := (1-g)*((p+(f+(t+(v+u)/10)/10)/10)/10)
  have hE : E=2*loss+g := by
    simp only [E,loss,frontPairErosion,Nat.mul_assoc]
  have hOldEven : 2*(oldH/2)=oldH := old_potential_twice_half a p f t
  have hNewEven : 2*(newH/2)=newH :=
    old_potential_twice_half z.1 w.1 w.2.1 w.2.2.1
  have hhalf : 3*(2*loss+g)+2*(newH/2)≤2*(oldH/2)+7*g := by
    rw [hOldEven,hNewEven,←hE]
    exact hbudget
  have hgap : 3*E+newH=oldH+7*g ∨ 3*E+newH+2≤oldH+7*g := by
    simpa only [←hE,hOldEven,hNewEven] using
      three_seven_even_separation loss g (oldH/2) (newH/2) hhalf
  have hstrict := rank_refinement_strict_step 61 3 7 E g oldH newH oldR newR 121 2
    hgap hdecrease hRnext (by decide)
  change 183*E+(61*newH+newR)+1≤(61*oldH+oldR)+427*g
  exact hstrict

/-- Every certificate remains a hypothesis; the result is the generic
physical live-gap interface at the improved clock-adjusted rate. -/
theorem coupled_rank_clock_budget
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks) :
    FrontFourBudget 183 425 clockPotential := by
  exact strict_budget_to_clock_budget rankPotential
    (coupled_rank_strict_budget hOld hBase hLocal)

/-- The packed rank is1 at both initial triples independently of the
retained second outer and fourth front coefficients. -/
theorem coupled_clock_initial_values (b v : Nat) :
    clockPotential 8 b 3 8 11 v=2 ∧ clockPotential 8 b 5 13 13 v=2 := by
  have hL : rankPotential 8 b 3 8 11 v=1 := by
    simp only [rankPotential,front_triple_width_initial_values.1,
      (initial_rank_values b v).1,Nat.mul_zero,Nat.zero_add]
  have hR : rankPotential 8 b 5 13 13 v=1 := by
    simp only [rankPotential,front_triple_width_initial_values.2,
      (initial_rank_values b v).2,Nat.mul_zero,Nat.zero_add]
  exact ⟨clock_adjusted_initial rankPotential b 3 8 11 v hL,
    clock_adjusted_initial rankPotential b 5 13 13 v hR⟩

theorem regular_initial_coupled_clock_potential (r : Nat) (hr : 20≤r) :
    liveFrontFourGapPotential clockPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0=4 := by
  change (if 8<r then
    clockPotential (regularColumns r 0) (regularColumns r 1)
      (regularColumns r 7) (regularColumns r 6) (regularColumns r 5)
      (regularColumns r 4)+
    clockPotential (regularColumns r 0) (regularColumns r 1)
      (regularColumns r r) (regularColumns r (r+1)) (regularColumns r (r+2))
      (regularColumns r (r+3)) else 0)=4
  obtain ⟨h0,h7,hR⟩ := regular_front_values r hr
  obtain ⟨h6,hR1⟩ := regular_far_front_values r hr
  obtain ⟨h5,hR2⟩ := regular_front_pair_carry_columns r hr
  rw [if_pos (by omega),h0,h7,hR,h6,hR1,h5,hR2,
    (coupled_clock_initial_values (regularColumns r 1) (regularColumns r 4)).1,
    (coupled_clock_initial_values (regularColumns r 1) (regularColumns r (r+3))).2]

/-- Actual conditional return restriction. The exact terminal predecessor
width and exhaustion of the actual zero gap are established separately. -/
theorem regular_return_coupled_clock_of_predecessor_empty
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+1))=val 10 (W 10 s))
    (hempty : ¬(regularGap r h).1<(regularGap r h).2) :
    1033*r+1509≤850*s := by
  obtain ⟨_,_,hw⟩ := regular_model_return_predecessor_prefix r h s hr he
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_coupled_clock_potential r hr
  have hgapLength : gapLength (regularGap r h)=0 := by
    unfold gapLength
    omega
  have hterminal : liveFrontFourGapPotential clockPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h=0 := by
    change liveFrontFourBoundaryPotential clockPotential
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 (regularGap r h)=0
    exact if_neg hempty
  have hp := live_front_four_potential_trajectory 183 425 clockPotential
    (coupled_rank_clock_budget hOld hBase hLocal)
    (regularColumns r) (phaseWord 16 r).length 8 r h
    (regular_admissible r) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 183*(2*(r-8))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r h+850*(phaseWord 16 r).length≤
    183*(2*gapLength (regularGap r h))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      850*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw,hlen] at hp
  apply clock_return_arithmetic r s (by omega)
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hp

theorem regular_late_return_coupled_clock
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h s : Nat) (hr : 20≤r) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    1033*r+1509≤850*s := by
  cases h with
  | zero =>
      have hgap : (regularGap r 0).1<(regularGap r 0).2 := by
        change 8<r
        omega
      exact False.elim (regular_no_return_of_gap r 0 s hr hgap he)
  | succ h =>
      exact regular_return_coupled_clock_of_predecessor_empty hOld hBase hLocal
        r h s hr he (regular_predecessor_gap_empty r h s hr hs he)

/-- The endpoint is an ordinary integer-orbit claim conditional only on
the displayed finite certificate interfaces, with early times included. -/
theorem regular_return_coupled_clock
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    1033*r+1509≤850*s := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · apply regular_late_return_coupled_clock hOld hBase hLocal r (m-16) s hr hs
    simpa only [show 16+(m-16)=m by omega] using he

theorem integer_return_coupled_clock
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 1033*r+1509≤850*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_coupled_clock hOld hBase hLocal r m s hr hm hs he

theorem alltime_fixed_shift_coupled_clock
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r c : Nat) (hr : 20≤r) (hc : 850*c<183*r+1509) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have h := integer_return_coupled_clock hOld hBase hLocal r m (r+c)
    hr hm (by omega) he
  omega

#print axioms coupled_rank_strict_budget
#print axioms coupled_rank_clock_budget
#print axioms coupled_clock_initial_values
#print axioms regular_initial_coupled_clock_potential
#print axioms regular_return_coupled_clock_of_predecessor_empty
#print axioms regular_late_return_coupled_clock
#print axioms regular_return_coupled_clock
#print axioms integer_return_coupled_clock
#print axioms alltime_fixed_shift_coupled_clock
end X07AdaptiveZeros.CoupledRankBudget
