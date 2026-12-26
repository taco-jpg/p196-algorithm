import P196.N228CarryHistory.CountFlux
import P196.N152SeedReachability.OrbitSeparation

/-!
A cyclic carry-spread budget on the three actual phase-matched laps.

The existing exact mass law and nonzero-modulo-three gap theorem are reused.
The new integer potential retains the residue of the mass span modulo nine.
It strengthens the direct real-valued span estimate: the aggregate carry
span must pay at least one unit per phase, after a telescoping correction.

Every count is the sum of the two actual outgoing normalization histories.
The three laps remain independent. This is a necessary global constraint,
not an existence theorem, a First228 contradiction, or an entry construction.
-/
namespace N228CarryHistory.SpanFlux
open N228Construction N76LiteralBridge.CarryCountCuts
open N228CarryHistory.CountFlux

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def lower3 (a b c : Int) : Int :=
  if a≤b then (if a≤c then a else c) else (if b≤c then b else c)

private def upper3 (a b c : Int) : Int :=
  if a≤b then (if b≤c then c else b) else (if a≤c then c else a)

/-- The range of three integer observations, with their order unrestricted. -/
def span3 (a b c : Int) : Int := upper3 a b c-lower3 a b c

private theorem bounds3 (a b c : Int) :
    lower3 a b c≤a ∧ lower3 a b c≤b ∧ lower3 a b c≤c ∧
      a≤upper3 a b c ∧ b≤upper3 a b c ∧ c≤upper3 a b c := by
  by_cases hab : a≤b <;> by_cases hac : a≤c <;> by_cases hbc : b≤c
  all_goals refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [lower3,upper3,hab,hac,hbc,ite_true,ite_false]
  all_goals omega

private theorem differences_le_span (a b c : Int) :
    a-b≤span3 a b c ∧ b-a≤span3 a b c ∧
      a-c≤span3 a b c ∧ c-a≤span3 a b c ∧
      b-c≤span3 a b c ∧ c-b≤span3 a b c := by
  obtain ⟨ha,hb,hc,ha',hb',hc'⟩ := bounds3 a b c
  unfold span3
  omega

private theorem span_le (a b c u : Int)
    (hab : a-b≤u) (hba : b-a≤u)
    (hac : a-c≤u) (hca : c-a≤u)
    (hbc : b-c≤u) (hcb : c-b≤u) : span3 a b c≤u := by
  by_cases h1 : a≤b <;> by_cases h2 : a≤c <;> by_cases h3 : b≤c
  all_goals simp only [span3,lower3,upper3,h1,h2,h3]
  all_goals omega

private theorem twice_span_le (a b c u : Int)
    (hab : 2*(a-b)≤u) (hba : 2*(b-a)≤u)
    (hac : 2*(a-c)≤u) (hca : 2*(c-a)≤u)
    (hbc : 2*(b-c)≤u) (hcb : 2*(c-b)≤u) : 2*span3 a b c≤u := by
  by_cases h1 : a≤b <;> by_cases h2 : a≤c <;> by_cases h3 : b≤c
  all_goals simp only [span3,lower3,upper3,h1,h2,h3]
  all_goals omega

private theorem span_rotate (a b c : Int) :
    span3 b c a=span3 a b c := by
  obtain ⟨hab,hba,hac,hca,hbc,hcb⟩ := differences_le_span a b c
  obtain ⟨hbc',hcb',hba',hab',hca',hac'⟩ := differences_le_span b c a
  have hleft : span3 b c a≤span3 a b c := by
    apply span_le <;> omega
  have hright : span3 a b c≤span3 b c a := by
    apply span_le <;> omega
  omega

private theorem span_residue (a b c : Int)
    (hba : (b-a)%9=3 ∨ (b-a)%9=6)
    (hcb : (c-b)%9=3 ∨ (c-b)%9=6)
    (hac : (a-c)%9=3 ∨ (a-c)%9=6) :
    6≤span3 a b c ∧ (span3 a b c%9=3 ∨ span3 a b c%9=6) := by
  have reverse_residue (d : Int) (hd : d%9=3 ∨ d%9=6) :
      (-d)%9=3 ∨ (-d)%9=6 := by
    rcases hd with hd|hd
    · right
      omega
    · left
      omega
  have positive_gap (d : Int) (hd : d%9=3 ∨ d%9=6)
      (hn : 0≤d) : 3≤d := by
    rcases hd with hd|hd <;> omega
  have hab := reverse_residue (b-a) hba
  have hbc := reverse_residue (c-b) hcb
  have hca := reverse_residue (a-c) hac
  have hneg_ab : -(b-a)=a-b := by omega
  have hneg_bc : -(c-b)=b-c := by omega
  have hneg_ca : -(a-c)=c-a := by omega
  rw [hneg_ab] at hab
  rw [hneg_bc] at hbc
  rw [hneg_ca] at hca
  by_cases h1 : a≤b
  · by_cases h3 : b≤c
    · have h2 : a≤c := by omega
      have hab3 := positive_gap (b-a) hba (by omega)
      have hbc3 := positive_gap (c-b) hcb (by omega)
      have hs : span3 a b c=c-a := by
        simp only [span3,lower3,upper3,h1,h2,h3,ite_true,ite_false]
      rw [hs]
      exact ⟨by omega,hca⟩
    · by_cases h2 : a≤c
      · have hac3 := positive_gap (c-a) hca (by omega)
        have hcb3 := positive_gap (b-c) hbc (by omega)
        have hs : span3 a b c=b-a := by
          simp only [span3,lower3,upper3,h1,h2,h3,ite_true,ite_false]
        rw [hs]
        exact ⟨by omega,hba⟩
      · have hca3 := positive_gap (a-c) hac (by omega)
        have hab3 := positive_gap (b-a) hba (by omega)
        have hs : span3 a b c=b-c := by
          simp only [span3,lower3,upper3,h1,h2,h3,ite_true,ite_false]
        rw [hs]
        exact ⟨by omega,hbc⟩
  · by_cases h2 : a≤c
    · have h3 : b≤c := by omega
      have hba3 := positive_gap (a-b) hab (by omega)
      have hac3 := positive_gap (c-a) hca (by omega)
      have hs : span3 a b c=c-b := by
        simp only [span3,lower3,upper3,h1,h2,h3,ite_true,ite_false]
      rw [hs]
      exact ⟨by omega,hcb⟩
    · by_cases h3 : b≤c
      · have hbc3 := positive_gap (c-b) hcb (by omega)
        have hca3 := positive_gap (a-c) hac (by omega)
        have hs : span3 a b c=a-b := by
          simp only [span3,lower3,upper3,h1,h2,h3,ite_true,ite_false]
        rw [hs]
        exact ⟨by omega,hab⟩
      · have hcb3 := positive_gap (b-c) hbc (by omega)
        have hba3 := positive_gap (a-b) hab (by omega)
        have hs : span3 a b c=a-c := by
          simp only [span3,lower3,upper3,h1,h2,h3,ite_true,ite_false]
        rw [hs]
        exact ⟨by omega,hac⟩

private theorem mass_span_step
    (a b c x y z u v w k : Int)
    (ha : x+9*u=2*a+k) (hb : y+9*v=2*b+k)
    (hc : z+9*w=2*c+k) :
    2*span3 a b c≤span3 x y z+9*span3 u v w := by
  obtain ⟨hxy,hyx,hxz,hzx,hyz,hzy⟩ := differences_le_span x y z
  obtain ⟨huv,hvu,huw,hwu,hvw,hwv⟩ := differences_le_span u v w
  apply twice_span_le <;> omega

/-- The integer residue gives a full unit of cost, rather than only two thirds. -/
private theorem residue_potential (s next cost : Int)
    (hs : 6≤s ∧ (s%9=3 ∨ s%9=6))
    (hn : 6≤next ∧ (next%9=3 ∨ next%9=6))
    (hstep : 2*s≤next+9*cost) :
    s/9+1≤cost+next/9 := by
  rcases hs with ⟨hs,hsr⟩
  rcases hn with ⟨hn,hnr⟩
  rcases hsr with hsr|hsr <;> rcases hnr with hnr|hnr <;> omega

def lapMassSpan (Q : Nat → List Nat) (t : Nat) : Int :=
  span3 (phaseMass Q t) (phaseMass Q (t+76)) (phaseMass Q (t+152))

def lapCarrySpan (Q : Nat → List Nat) (t : Nat) : Int :=
  span3 (phaseCount Q t) (phaseCount Q (t+76)) (phaseCount Q (t+152))

def sumPrefix (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumPrefix f n+f n

/-- The sum of ranges of the actual three-lap aggregate carry observations. -/
def totalCarrySpan (Q : Nat → List Nat) : Int :=
  sumPrefix (lapCarrySpan Q) 76

private theorem mass_period (Q : Nat → List Nat) (t : Nat) :
    phaseMass Q (t+228)=phaseMass Q t := by
  have hp : (t+228)%228=t%228 := by omega
  simp only [phaseMass,hp]

/-- The three actual masses are distinct modulo nine but congruent modulo three. -/
theorem first228_mass_span_residue
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (t : Nat) :
    6≤lapMassSpan Q t ∧
      (lapMassSpan Q t%9=3 ∨ lapMassSpan Q t%9=6) := by
  have h0 := first228_nonthree_lap_gap_residue Q hQ hm t
  have h1 := first228_nonthree_lap_gap_residue Q hQ hm (t+76)
  have h2 := first228_nonthree_lap_gap_residue Q hQ hm (t+152)
  have h76 : t+76+76=t+152 := by omega
  have h152 : t+152+76=t+228 := by omega
  simp only [lapMassGap,h76,h152,mass_period] at h0 h1 h2
  exact span_residue _ _ _ h0 h1 h2

private theorem original_span_step
    (Q : Nat → List Nat) (hQ : First228 Q) (t : Nat) (ht : t<76) :
    2*lapMassSpan Q t≤lapMassSpan Q (t+1)+9*lapCarrySpan Q t := by
  have h0 := first228_exact_mass Q hQ t (by omega)
  have h1 := first228_exact_mass Q hQ (t+76) (by omega)
  have h2 := first228_exact_mass Q hQ (t+152) (by omega)
  have hp1 : (t+76)%76=t%76 := by omega
  have hp2 : (t+152)%76=t%76 := by omega
  have hn1 : t+76+1=t+1+76 := by omega
  have hn2 : t+152+1=t+1+152 := by omega
  simp only [phaseOffset,hp1,hp2,hn1,hn2] at h0 h1 h2
  exact mass_span_step _ _ _ _ _ _ _ _ _ _ h0 h1 h2

/-- Each actual phase pays one unit of carry span after the integer correction. -/
theorem first228_span_cost_step
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (t : Nat) (ht : t<76) :
    lapMassSpan Q t/9+1≤lapCarrySpan Q t+lapMassSpan Q (t+1)/9 :=
  residue_potential _ _ _ (first228_mass_span_residue Q hQ hm t)
    (first228_mass_span_residue Q hQ hm (t+1))
    (original_span_step Q hQ t ht)

private theorem telescope_cost (p c : Nat → Int) (n : Nat)
    (h : ∀ t, t<n → p t+1≤c t+p (t+1)) :
    (n:Int)+p 0≤sumPrefix c n+p n := by
  induction n with
  | zero => simp [sumPrefix]
  | succ n ih =>
    have hi := ih (fun t ht => h t (by omega))
    have hn := h n (by omega)
    change ((n+1:Nat):Int)+p 0≤sumPrefix c n+c n+p (n+1)
    have hcast : ((n+1:Nat):Int)=(n:Int)+1 := by omega
    rw [hcast]
    omega

/-- A global necessary budget on all228 physical edges.
The endpoint span closes by a cyclic permutation of three independent masses. -/
theorem first228_total_carry_span
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) : 76≤totalCarrySpan Q := by
  have hs := telescope_cost (fun t => lapMassSpan Q t/9) (lapCarrySpan Q) 76
    (fun t ht => first228_span_cost_step Q hQ hm t ht)
  change (76:Int)+lapMassSpan Q 0/9≤
    sumPrefix (lapCarrySpan Q) 76+lapMassSpan Q 76/9 at hs
  have hclose : lapMassSpan Q 76=lapMassSpan Q 0 := by
    change span3 (phaseMass Q 76) (phaseMass Q 152) (phaseMass Q 228)=
      span3 (phaseMass Q 0) (phaseMass Q 76) (phaseMass Q 152)
    rw [show phaseMass Q 228=phaseMass Q 0 from mass_period Q 0]
    exact span_rotate _ _ _
  rw [hclose] at hs
  unfold totalCarrySpan
  omega

/-- Exact ordinary196 entry forces this same global budget.
The complete seed equality is retained as a premise. -/
theorem seed196_total_carry_span_obstruction
    (Q : Nat → List Nat) (hQ : First228 Q) (a k entry : Nat)
    (he : N76CycleLift.seed Q a k=Lychrel196.orbit 196 entry) :
    76≤totalCarrySpan Q := by
  apply first228_total_carry_span Q hQ
  intro hm
  exact N152SeedReachability.seed_orbits_disjoint196_of_mass Q a k 0 entry hm he

#print axioms first228_mass_span_residue
#print axioms first228_span_cost_step
#print axioms first228_total_carry_span
#print axioms seed196_total_carry_span_obstruction
end N228CarryHistory.SpanFlux
