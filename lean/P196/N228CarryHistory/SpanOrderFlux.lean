import P196.N228CarryHistory.SpanFlux

/-!
Strict aggregate span cost from the rotation of three actual laps.

The exact gap flux is used with the signs of the actual oriented mass
gaps. A sign change has a positive triangle defect. Over one 76-phase
block the three gap endpoints rotate, and their nonzero zero-sum triple
forces at least two opposite sign changes in aggregate. This gives a
strict six-unit correction to the unrounded mass-span budget.

No equality of the three laps, terminal carries, internal traces, or
words is assumed. These are necessary global bounds, not a First228
contradiction or an original196 entry construction.
-/
namespace N228CarryHistory.SpanOrderFlux
open N228Construction
open N76LiteralBridge.CarryCountCuts
open N228CarryHistory.CountFlux
open N228CarryHistory.SpanFlux

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Integer magnitude, used without replacing the oriented gap itself. -/
def gapMagnitude (d : Int) : Int := if 0≤d then d else -d

/-- A sign observation of an actual oriented adjacent-lap mass gap. -/
def lapGapSign (Q : Nat → List Nat) (t : Nat) : Int :=
  if 0≤lapMassGap Q t then 1 else 0

/-- The triangle defect in the exact two-stream carry-count flux. -/
def lapGapTriangleDefect (Q : Nat → List Nat) (t : Nat) : Int :=
  gapMagnitude (lapMassGap Q (t+1))+
    9*gapMagnitude (lapCountGap Q t)-
    2*gapMagnitude (lapMassGap Q t)

/-- Sum of the ranges of the three actual phase-matched masses. -/
def totalMassSpan (Q : Nat → List Nat) : Int :=
  sumPrefix (lapMassSpan Q) 76

private def signBit (d : Int) : Int := if 0≤d then 1 else 0

private theorem magnitude_neg (d : Int) :
    gapMagnitude (-d)=gapMagnitude d := by
  by_cases hd : 0≤d <;> by_cases hn : 0≤-d
  all_goals simp only [gapMagnitude,hd,hn,ite_true,ite_false]
  all_goals omega

private theorem magnitude_sub (a b : Int) :
    gapMagnitude (b-a)=(if a≤b then b-a else a-b) := by
  by_cases hab : a≤b
  · have h : 0≤b-a := by omega
    simp only [gapMagnitude,h,hab,ite_true]
  · have h : ¬0≤b-a := by omega
    simp only [gapMagnitude,h,hab,ite_false]
    omega

private theorem three_magnitudes (a b c : Int) :
    gapMagnitude (b-a)+gapMagnitude (c-b)+gapMagnitude (a-c)=
      2*span3 a b c := by
  have hneg : a-c=-(c-a) := by omega
  rw [hneg,magnitude_neg,magnitude_sub a b,
    magnitude_sub b c,magnitude_sub a c]
  change
    (if a≤b then b-a else a-b)+
      (if b≤c then c-b else b-c)+
      (if a≤c then c-a else a-c) =
    2*((if a≤b then (if b≤c then c else b)
      else (if a≤c then c else a))-
      (if a≤b then (if a≤c then a else c)
      else (if b≤c then b else c)))
  by_cases hab : a≤b <;> by_cases hac : a≤c <;> by_cases hbc : b≤c
  all_goals
    simp only [hab,hac,hbc,ite_true,ite_false]
    omega

private theorem scalar_sign_cost (a b c : Int)
    (ha : a≤-3 ∨ 3≤a) (hb : b≤-3 ∨ 3≤b)
    (hflux : b+9*c=2*a) :
    6*(signBit b-signBit a)≤
      gapMagnitude b+9*gapMagnitude c-2*gapMagnitude a ∧
    6*(signBit a-signBit b)≤
      gapMagnitude b+9*gapMagnitude c-2*gapMagnitude a := by
  by_cases ha0 : 0≤a <;> by_cases hb0 : 0≤b <;> by_cases hc0 : 0≤c
  all_goals refine ⟨?_,?_⟩
  all_goals
    simp only [signBit,gapMagnitude,ha0,hb0,hc0,ite_true,ite_false]
    rcases ha with ha|ha <;> rcases hb with hb|hb
    all_goals omega

private theorem residue_gap_bound (d : Int)
    (hd : d%9=3 ∨ d%9=6) : d≤-3 ∨ 3≤d := by
  rcases hd with hd|hd <;> omega

private theorem potential_sum (p cost : Nat → Int) (n : Nat)
    (h : ∀ t, t<n → p (t+1)-p t≤cost t) :
    p n-p 0≤sumPrefix cost n := by
  induction n with
  | zero => simp [sumPrefix]
  | succ n ih =>
    have hp := ih (fun t ht => h t (by omega))
    have hn := h n (by omega)
    change p (n+1)-p 0≤sumPrefix cost n+cost n
    omega

/-- Either orientation of the endpoint sign difference is paid by the
same actual triangle defects on the entire chosen physical window.
The starting phase and the window length are arbitrary. -/
theorem first228_lap_sign_variation_cost
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (s n : Nat) :
    6*(lapGapSign Q (s+n)-lapGapSign Q s)≤
      sumPrefix (fun i => lapGapTriangleDefect Q (s+i)) n ∧
    6*(lapGapSign Q s-lapGapSign Q (s+n))≤
      sumPrefix (fun i => lapGapTriangleDefect Q (s+i)) n := by
  have hs : ∀ i, i<n →
      6*lapGapSign Q (s+(i+1))-6*lapGapSign Q (s+i)≤
        lapGapTriangleDefect Q (s+i) ∧
      (-6)*lapGapSign Q (s+(i+1))-(-6)*lapGapSign Q (s+i)≤
        lapGapTriangleDefect Q (s+i) := by
    intro i hi
    have ha := residue_gap_bound _ (first228_nonthree_lap_gap_residue Q hQ hm (s+i))
    have hb := residue_gap_bound _ (first228_nonthree_lap_gap_residue Q hQ hm (s+i+1))
    obtain ⟨hc0,hc1⟩ := scalar_sign_cost _ _ _ ha hb
      (first228_lap_mass_gap_step Q hQ (s+i))
    have hn : s+(i+1)=s+i+1 := by omega
    rw [hn]
    simp only [signBit] at hc0 hc1
    simp only [lapGapSign,lapGapTriangleDefect]
    exact ⟨by omega,by omega⟩
  have hf := potential_sum (fun i => 6*lapGapSign Q (s+i))
    (fun i => lapGapTriangleDefect Q (s+i)) n
    (fun i hi => (hs i hi).1)
  have hr := potential_sum (fun i => (-6)*lapGapSign Q (s+i))
    (fun i => lapGapTriangleDefect Q (s+i)) n
    (fun i hi => (hs i hi).2)
  simp only [Nat.add_zero] at hf hr
  exact ⟨by omega,by omega⟩

private theorem mass_period (Q : Nat → List Nat) (t : Nat) :
    phaseMass Q (t+228)=phaseMass Q t := by
  have hp : (t+228)%228=t%228 := by omega
  simp only [phaseMass,hp]

private theorem count_period (Q : Nat → List Nat) (t : Nat) :
    phaseCount Q (t+228)=phaseCount Q t := by
  have hp : (t+228)%228=t%228 := by omega
  have hf : (t+228)%76=t%76 := by omega
  simp only [phaseCount,hp,hf]

private theorem gap_period (Q : Nat → List Nat) (t : Nat) :
    lapMassGap Q (t+228)=lapMassGap Q t := by
  have ha : t+228+76=t+76+228 := by omega
  simp only [lapMassGap,ha,mass_period]

private theorem three_mass_magnitudes (Q : Nat → List Nat) (t : Nat) :
    gapMagnitude (lapMassGap Q t)+
      gapMagnitude (lapMassGap Q (t+76))+
      gapMagnitude (lapMassGap Q (t+152))=2*lapMassSpan Q t := by
  have h76 : t+76+76=t+152 := by omega
  have h152 : t+152+76=t+228 := by omega
  simp only [lapMassGap,h76,h152,mass_period,lapMassSpan]
  exact three_magnitudes _ _ _

private theorem three_count_magnitudes (Q : Nat → List Nat) (t : Nat) :
    gapMagnitude (lapCountGap Q t)+
      gapMagnitude (lapCountGap Q (t+76))+
      gapMagnitude (lapCountGap Q (t+152))=2*lapCarrySpan Q t := by
  have h76 : t+76+76=t+152 := by omega
  have h152 : t+152+76=t+228 := by omega
  simp only [lapCountGap,h76,h152,count_period,lapCarrySpan]
  exact three_magnitudes _ _ _

private theorem three_gap_sum (Q : Nat → List Nat) (t : Nat) :
    lapMassGap Q t+lapMassGap Q (t+76)+lapMassGap Q (t+152)=0 := by
  have h76 : t+76+76=t+152 := by omega
  have h152 : t+152+76=t+228 := by omega
  simp only [lapMassGap,h76,h152,mass_period]
  omega

private theorem three_defects (Q : Nat → List Nat) (t : Nat) :
    lapGapTriangleDefect Q t+
      lapGapTriangleDefect Q (t+76)+
      lapGapTriangleDefect Q (t+152)=
      2*(lapMassSpan Q (t+1)+9*lapCarrySpan Q t-2*lapMassSpan Q t) := by
  have hm := three_mass_magnitudes Q t
  have hn := three_mass_magnitudes Q (t+1)
  have hc := three_count_magnitudes Q t
  have h76 : t+76+1=t+1+76 := by omega
  have h152 : t+152+1=t+1+152 := by omega
  simp only [lapGapTriangleDefect,h76,h152]
  omega

private theorem summed_defects (Q : Nat → List Nat) (n : Nat) :
    sumPrefix (lapGapTriangleDefect Q) n+
      sumPrefix (fun t => lapGapTriangleDefect Q (t+76)) n+
      sumPrefix (fun t => lapGapTriangleDefect Q (t+152)) n=
      2*(9*sumPrefix (lapCarrySpan Q) n-
        sumPrefix (lapMassSpan Q) n+lapMassSpan Q n-lapMassSpan Q 0) := by
  induction n with
  | zero =>
    simp only [sumPrefix]
    omega
  | succ n ih =>
    have hn := three_defects Q n
    change
      (sumPrefix (lapGapTriangleDefect Q) n+lapGapTriangleDefect Q n)+
        (sumPrefix (fun t => lapGapTriangleDefect Q (t+76)) n+
          lapGapTriangleDefect Q (n+76))+
        (sumPrefix (fun t => lapGapTriangleDefect Q (t+152)) n+
          lapGapTriangleDefect Q (n+152)) =
      2*(9*(sumPrefix (lapCarrySpan Q) n+lapCarrySpan Q n)-
        (sumPrefix (lapMassSpan Q) n+lapMassSpan Q n)+
        lapMassSpan Q (n+1)-lapMassSpan Q 0)
    omega

private theorem span_closes (Q : Nat → List Nat) :
    lapMassSpan Q 76=lapMassSpan Q 0 := by
  have h0 := three_mass_magnitudes Q 0
  have h76 := three_mass_magnitudes Q 76
  have hp : lapMassGap Q 228=lapMassGap Q 0 := gap_period Q 0
  change
    gapMagnitude (lapMassGap Q 0)+gapMagnitude (lapMassGap Q 76)+
      gapMagnitude (lapMassGap Q 152)=2*lapMassSpan Q 0 at h0
  change
    gapMagnitude (lapMassGap Q 76)+gapMagnitude (lapMassGap Q 152)+
      gapMagnitude (lapMassGap Q 228)=2*lapMassSpan Q 76 at h76
  rw [hp] at h76
  omega

private theorem rotated_sign_cost (a b c u v w : Int)
    (ha : a≤-3 ∨ 3≤a) (hb : b≤-3 ∨ 3≤b)
    (hc : c≤-3 ∨ 3≤c) (hzero : a+b+c=0)
    (hu : 6*(signBit b-signBit a)≤u ∧ 6*(signBit a-signBit b)≤u)
    (hv : 6*(signBit c-signBit b)≤v ∧ 6*(signBit b-signBit c)≤v)
    (hw : 6*(signBit a-signBit c)≤w ∧ 6*(signBit c-signBit a)≤w) :
    12≤u+v+w := by
  obtain ⟨hu0,hu1⟩ := hu
  obtain ⟨hv0,hv1⟩ := hv
  obtain ⟨hw0,hw1⟩ := hw
  by_cases ha0 : 0≤a <;> by_cases hb0 : 0≤b <;> by_cases hc0 : 0≤c
  all_goals
    simp only [signBit,ha0,hb0,hc0,ite_true,ite_false] at hu0 hu1 hv0 hv1 hw0 hw1
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
    all_goals omega

/-- Rotation of the three independent oriented gaps forces a strict
aggregate correction. The constant six is paid by their sign changes;
it is not an assumed local excess or an equal-lap premise. -/
theorem first228_strict_aggregate_span_budget
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) :
    totalMassSpan Q+6≤9*totalCarrySpan Q := by
  have h0 := first228_lap_sign_variation_cost Q hQ hm 0 76
  have h76 := first228_lap_sign_variation_cost Q hQ hm 76 76
  have h152 := first228_lap_sign_variation_cost Q hQ hm 152 76
  simp only [Nat.zero_add] at h0
  simp only [Nat.add_comm 76] at h76
  simp only [Nat.add_comm 152] at h152
  have hp : lapMassGap Q 228=lapMassGap Q 0 := gap_period Q 0
  have hs : lapGapSign Q 228=lapGapSign Q 0 := by
    simp only [lapGapSign,hp]
  change
    6*(lapGapSign Q 76-lapGapSign Q 0)≤sumPrefix (lapGapTriangleDefect Q) 76 ∧
    6*(lapGapSign Q 0-lapGapSign Q 76)≤sumPrefix (lapGapTriangleDefect Q) 76 at h0
  change
    6*(lapGapSign Q 152-lapGapSign Q 76)≤
      sumPrefix (fun t => lapGapTriangleDefect Q (t+76)) 76 ∧
    6*(lapGapSign Q 76-lapGapSign Q 152)≤
      sumPrefix (fun t => lapGapTriangleDefect Q (t+76)) 76 at h76
  change
    6*(lapGapSign Q 228-lapGapSign Q 152)≤
      sumPrefix (fun t => lapGapTriangleDefect Q (t+152)) 76 ∧
    6*(lapGapSign Q 152-lapGapSign Q 228)≤
      sumPrefix (fun t => lapGapTriangleDefect Q (t+152)) 76 at h152
  rw [hs] at h152
  have ha := residue_gap_bound _ (first228_nonthree_lap_gap_residue Q hQ hm 0)
  have hb := residue_gap_bound _ (first228_nonthree_lap_gap_residue Q hQ hm 76)
  have hc := residue_gap_bound _ (first228_nonthree_lap_gap_residue Q hQ hm 152)
  have hz := three_gap_sum Q 0
  change lapMassGap Q 0+lapMassGap Q 76+lapMassGap Q 152=0 at hz
  have hr := rotated_sign_cost
    (lapMassGap Q 0) (lapMassGap Q 76) (lapMassGap Q 152)
    (sumPrefix (lapGapTriangleDefect Q) 76)
    (sumPrefix (fun t => lapGapTriangleDefect Q (t+76)) 76)
    (sumPrefix (fun t => lapGapTriangleDefect Q (t+152)) 76)
    ha hb hc hz
    (by simpa only [signBit,lapGapSign] using h0)
    (by simpa only [signBit,lapGapSign] using h76)
    (by simpa only [signBit,lapGapSign] using h152)
  have hsum := summed_defects Q 76
  rw [span_closes Q] at hsum
  unfold totalMassSpan totalCarrySpan
  omega

/-- At a carry-span budget of at most76, the total mass span is at most678.
No claim that the minimum budget is attained is made. -/
theorem first228_minimum_budget_total_mass_span
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (hbudget : totalCarrySpan Q≤76) :
    totalMassSpan Q≤678 := by
  have h := first228_strict_aggregate_span_budget Q hQ hm
  omega

/-- The exact ordinary196 entry equality supplies the nonzero mass
residue premise. All three actual laps and the full seed are retained. -/
theorem seed196_strict_aggregate_span_budget
    (Q : Nat → List Nat) (hQ : First228 Q) (a k entry : Nat)
    (he : N76CycleLift.seed Q a k=Lychrel196.orbit 196 entry) :
    totalMassSpan Q+6≤9*totalCarrySpan Q := by
  have hm : (Q 0).sum%3≠0 := by
    intro hz
    exact N152SeedReachability.seed_orbits_disjoint196_of_mass Q a k 0 entry hz he
  exact first228_strict_aggregate_span_budget Q hQ hm

#print axioms first228_lap_sign_variation_cost
#print axioms first228_strict_aggregate_span_budget
#print axioms first228_minimum_budget_total_mass_span
#print axioms seed196_strict_aggregate_span_budget
end N228CarryHistory.SpanOrderFlux
