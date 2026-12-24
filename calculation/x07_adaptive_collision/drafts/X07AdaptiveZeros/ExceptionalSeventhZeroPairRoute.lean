import P196.X07AdaptiveZeros.ExceptionalSeventhZeroPairActual
import P196.X07AdaptiveZeros.ExceptionalSeventhZeroProfile
import P196.X07AdaptiveZeros.ExceptionalHigherPrefix

/-! Completion of the seventh-overflow zero-pair obstruction on actual rows.
The finite fifth Route, its two-sided carries, and its centre are retained. -/
namespace X07AdaptiveZeros.ExceptionalSeventhZeroPair
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open RegularInverseLanguage N152CarrySeparation.NeutralRunInverse
set_option Elab.async false

/-- A bundle of hypotheses about six complete, coherent actual rows. -/
structure ActualRows where
  s : Nat
  q7 : Nat → Nat
  q6 : Nat → Nat
  q5 : Nat → Nat
  q4 : Nat → Nat
  q3 : Nat → Nat
  q2 : Nat → Nat
  hs : 2≤s
  ha7 : Admissible (2*s+1) q7
  ha6 : Admissible (2*s+2) q6
  ha5 : Admissible (2*s+2) q5
  ha4 : Admissible (2*s+3) q4
  ha3 : Admissible (2*s+3) q3
  he6 : q6=nextColumns q7 (2*s+1)
  he5 : q5=nextColumns q6 (2*s+2)
  he4 : q4=nextColumns q5 (2*s+2)
  he3 : q3=nextColumns q4 (2*s+3)
  he2 : q2=nextColumns q3 (2*s+3)
  hg7 : carry q7 (2*s+1)=1
  hg6 : carry q6 (2*s+2)=0
  hg5 : carry q5 (2*s+2)=1
  hg4 : carry q4 (2*s+3)=0
  hg3 : carry q3 (2*s+3)=0

def ActualRows.baseAt (r : ActualRows) (i phase : Nat) : ExceptionalFifth.State :=
  ExceptionalFifth.stateAt r.q5 r.q4 r.q3 (2*r.s+2) (2*r.s+3) i phase

def ActualRows.higherAt (r : ActualRows) (i phase : Nat) : State :=
  higherStateAt r.q7 r.q6 r.q5 r.q4 r.q3
    (2*r.s+1) (2*r.s+2) (2*r.s+3) i phase

def ActualRows.j3 (r : ActualRows) (i : Nat) := carry r.q3 (2*r.s+3-1-i)
def ActualRows.j4 (r : ActualRows) (i : Nat) := carry r.q4 (2*r.s+3-1-i)
def ActualRows.j5 (r : ActualRows) (i : Nat) := carry r.q5 (2*r.s+2-1-i)
def ActualRows.j6 (r : ActualRows) (i : Nat) := carry r.q6 (2*r.s+2-1-i)
def ActualRows.j7 (r : ActualRows) (i : Nat) := carry r.q7 (2*r.s+1-1-i)

private theorem bits (r : ActualRows) (i : Nat) :
    r.j3 i≤1 ∧ r.j4 i≤1 ∧ r.j5 i≤1 ∧ r.j6 i≤1 ∧ r.j7 i≤1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact carry_bounded r.q3 (2*r.s+3) r.ha3.2.2.1 _ (by omega)
  · exact carry_bounded r.q4 (2*r.s+3) r.ha4.2.2.1 _ (by omega)
  · exact carry_bounded r.q5 (2*r.s+2) r.ha5.2.2.1 _ (by omega)
  · exact carry_bounded r.q6 (2*r.s+2) r.ha6.2.2.1 _ (by omega)
  · exact carry_bounded r.q7 (2*r.s+1) r.ha7.2.2.1 _ (by omega)

private theorem choose_route_head (phase finalPhase a : Nat) (A : List Nat)
    (hr : Route phase (a::A) finalPhase) :
    ∃ move : Bool, Route (if move then tick phase else phase) A finalPhase ∧
      (move=true ∨ canHold phase) ∧ a=if move then tile phase else 9 := by
  rcases route_cons_cases phase finalPhase a A hr with h|h
  · exact ⟨false,h.2.2,Or.inr h.2.1,h.1⟩
  · exact ⟨true,h.2,Or.inl rfl,h.1⟩

private theorem actual_base_step (r : ActualRows) (i phase : Nat)
    (hi0 : 1≤i) (hi : i<2*r.s+2) (move : Bool)
    (hl : move=true ∨ canHold phase)
    (ho : r.q2 i=if move then tile phase else 9) :
    FifthStep (r.baseAt i phase) (r.q5 i) (r.j3 i) (r.j4 i) (r.j5 i) move ∧
    (edge (r.baseAt i phase) (r.q5 i) (r.j3 i) (r.j4 i) (r.j5 i) move).after =
      r.baseAt (i+1) (if move then tick phase else phase) := by
  have hc := ExceptionalFifth.actual_cell r.q5 r.q4 r.q3 r.q2
    (2*r.s+2) (2*r.s+3) i phase (by omega)
    r.ha5 r.ha4 r.ha3 r.he4 r.he3 r.he2 r.hg5 r.hg4 r.hg3 hi0 hi
  refine ⟨⟨hl,?_⟩,?_⟩
  · have hx := hc.2.2.1
    rw [ho] at hx
    exact hx
  · exact hc.2.2.2 (if move then tick phase else phase)

private theorem actual_route_suffix (r : ActualRows)
    (lo n k phase finalPhase : Nat)
    (hlo : 1≤lo) (hb : lo+n≤2*r.s+2) (hk : k≤n)
    (hr : Route phase (interval r.q2 lo n) finalPhase)
    (hz : ExceptionalFifth.Reach (r.baseAt lo phase)) :
    ∃ middlePhase,
      Route middlePhase (interval r.q2 (lo+k) (n-k)) finalPhase ∧
      ExceptionalFifth.Reach (r.baseAt (lo+k) middlePhase) := by
  induction k generalizing lo n phase with
  | zero =>
    exact ⟨phase,by simpa using hr,by simpa using hz⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      change Route phase (r.q2 lo::interval r.q2 (lo+1) n) finalPhase at hr
      obtain ⟨move,ht,hl,ho⟩ :=
        choose_route_head phase finalPhase (r.q2 lo) (interval r.q2 (lo+1) n) hr
      have hc := actual_base_step r lo phase hlo (by omega) move hl ho
      have bits0 := bits r lo
      have hf := fifth_step_reach (r.baseAt lo phase) (r.q5 lo)
        (r.j3 lo) (r.j4 lo) (r.j5 lo) move hz
        (r.ha5.2.2.1 lo (by omega)) bits0.1 bits0.2.1 bits0.2.2.1 hc.1
      rw [hc.2] at hf
      obtain ⟨middlePhase,htail,hreach⟩ := ih (lo:=lo+1) (n:=n)
        (phase:=if move then tick phase else phase)
        (by omega) (by omega) (by omega) ht hf.1
      refine ⟨middlePhase,?_,?_⟩
      · simpa only [show lo+1+k=lo+(k+1) by omega,
          show n+1-(k+1)=n-k by omega] using htail
      · simpa only [show lo+1+k=lo+(k+1) by omega] using hreach


private theorem actual_higher_step (r : ActualRows) (i phase : Nat)
    (hi0 : 1≤i) (hi : i<2*r.s+1) (move : Bool)
    (hl : move=true ∨ canHold phase)
    (ho : r.q2 i=if move then tile phase else 9) :
    Cell (r.higherAt i phase) (r.q7 i)
      (r.j3 i) (r.j4 i) (r.j5 i) (r.j6 i) (r.j7 i) move ∧
    next (r.higherAt i phase) (r.q7 i)
      (r.j3 i) (r.j4 i) (r.j5 i) (r.j6 i) (r.j7 i) move =
        r.higherAt (i+1) (if move then tick phase else phase) :=
  actual_higher_cell r.q7 r.q6 r.q5 r.q4 r.q3 r.q2
    (2*r.s+1) (2*r.s+2) (2*r.s+3) i phase (by omega) (by omega)
    r.ha7 r.ha6 r.ha5 r.ha4 r.ha3 r.he6 r.he5 r.he4 r.he3 r.he2
    r.hg7 r.hg6 r.hg5 r.hg4 r.hg3 hi0 hi move hl ho

/-- Backward completion excludes every state of the small bad invariant. -/
private theorem completed_no_bad (r : ActualRows) (lo n phase finalPhase : Nat)
    (hlo : 1≤lo) (hendIndex : lo+n=r.s)
    (hr : Route phase (interval r.q2 lo n) finalPhase)
    (hz : ExceptionalFifth.Reach (r.baseAt lo phase))
    (hend : (finalPhase=1 ∧ r.q2 r.s=14 ∧ r.q2 (r.s+1)=8) ∨
      (finalPhase=2 ∧ r.q2 r.s=13 ∧ r.q2 (r.s+1)=18)) :
    ExceptionalFifth.Good (r.baseAt lo phase) ∧ ¬Bad (r.higherAt lo phase) := by
  induction n generalizing lo phase with
  | zero =>
    change Route phase [] finalPhase at hr
    cases hr
    have heq : lo=r.s := by omega
    subst lo
    have hc := ExceptionalFifth.actual_centre r.q5 r.q4 r.q3 r.q2
      (2*r.s+2) (2*r.s+3) r.s finalPhase r.hs rfl rfl
      r.ha5 r.ha4 r.ha3 r.he4 r.he3 r.he2 r.hg5 r.hg4 r.hg3 hend
    have hf := ExceptionalFifth.centre (r.baseAt r.s finalPhase) (r.q5 r.s) hz
      (r.ha5.2.2.1 r.s (by omega)) hc
    have hhc := actual_higher_centre r.q7 r.q6 r.q5 r.q4 r.q3 r.q2
      (2*r.s+1) (2*r.s+2) (2*r.s+3) r.s finalPhase r.hs rfl rfl rfl
      r.ha7 r.ha6 r.ha5 r.ha4 r.ha3 r.he6 r.he5 r.he4 r.he3 r.he2
      r.hg7 r.hg6 r.hg5 r.hg4 r.hg3 hend
    exact ⟨hf.1,fun hbad => bad_centre (r.higherAt r.s finalPhase) (r.q7 r.s)
      hbad (r.ha7.2.2.1 r.s (by omega)) hhc⟩
  | succ n ih =>
    change Route phase (r.q2 lo::interval r.q2 (lo+1) n) finalPhase at hr
    obtain ⟨move,ht,hl,ho⟩ :=
      choose_route_head phase finalPhase (r.q2 lo) (interval r.q2 (lo+1) n) hr
    have hc := actual_base_step r lo phase hlo (by omega) move hl ho
    have bits0 := bits r lo
    have hf := fifth_step_reach (r.baseAt lo phase) (r.q5 lo)
      (r.j3 lo) (r.j4 lo) (r.j5 lo) move hz
      (r.ha5.2.2.1 lo (by omega)) bits0.1 bits0.2.1 bits0.2.2.1 hc.1
    rw [hc.2] at hf
    have htail := ih (lo:=lo+1) (phase:=if move then tick phase else phase)
      (by omega) (by omega) ht hf.1
    refine ⟨(hf.2 htail.1).1,?_⟩
    intro hbad
    have hh := actual_higher_step r lo phase hlo (by omega) move hl ho
    have hn : ExceptionalFifth.Good
        (next (r.higherAt lo phase) (r.q7 lo)
          (r.j3 lo) (r.j4 lo) (r.j5 lo) (r.j6 lo) (r.j7 lo) move).base := by
      rw [hh.2]
      exact htail.1
    have hbadNext := bad_step (r.higherAt lo phase) (r.q7 lo)
      (r.j3 lo) (r.j4 lo) (r.j5 lo) (r.j6 lo) (r.j7 lo) move hbad
      (r.ha7.2.2.1 lo (by omega)) bits0.1 bits0.2.1 bits0.2.2.1
      bits0.2.2.2.1 bits0.2.2.2.2 hh.1 hn
    rw [hh.2] at hbadNext
    exact htail.2 hbadNext


theorem actual_route_no_adjacent_zero (r : ActualRows) (finalPhase : Nat)
    (hstart : ExceptionalFifth.Reach (r.baseAt 2 1))
    (hr : Route 1 (interval r.q2 2 (r.s-2)) finalPhase)
    (hend : (finalPhase=1 ∧ r.q2 r.s=14 ∧ r.q2 (r.s+1)=8) ∨
      (finalPhase=2 ∧ r.q2 r.s=13 ∧ r.q2 (r.s+1)=18)) :
    ∀ i, 2≤i → i+1<r.s → r.q7 i=0 → r.q7 (i+1)≠0 := by
  intro i hi hic hz hz'
  obtain ⟨phase0,hroute0,hreach0⟩ := actual_route_suffix r 2 (r.s-2) (i-2)
    1 finalPhase (by decide) (by omega) (by omega) hr hstart
  rw [show 2+(i-2)=i by omega,
    show r.s-2-(i-2)=r.s-i by omega] at hroute0
  rw [show 2+(i-2)=i by omega] at hreach0
  rw [show r.s-i=(r.s-(i+1))+1 by omega] at hroute0
  change Route phase0 (r.q2 i::interval r.q2 (i+1) (r.s-(i+1))) finalPhase at hroute0
  obtain ⟨move0,hroute1,hlegal0,hout0⟩ :=
    choose_route_head phase0 finalPhase (r.q2 i)
      (interval r.q2 (i+1) (r.s-(i+1))) hroute0
  let phase1 := if move0 then tick phase0 else phase0
  have hc0 := actual_base_step r i phase0 (by omega) (by omega) move0 hlegal0 hout0
  have bits0 := bits r i
  have hf0 := fifth_step_reach (r.baseAt i phase0) (r.q5 i)
    (r.j3 i) (r.j4 i) (r.j5 i) move0 hreach0
    (r.ha5.2.2.1 i (by omega)) bits0.1 bits0.2.1 bits0.2.2.1 hc0.1
  rw [hc0.2] at hf0
  change Route phase1 (interval r.q2 (i+1) (r.s-(i+1))) finalPhase at hroute1
  rw [show r.s-(i+1)=(r.s-(i+2))+1 by omega] at hroute1
  change Route phase1
    (r.q2 (i+1)::interval r.q2 (i+2) (r.s-(i+2))) finalPhase at hroute1
  obtain ⟨move1,hroute2,hlegal1,hout1⟩ :=
    choose_route_head phase1 finalPhase (r.q2 (i+1))
      (interval r.q2 (i+2) (r.s-(i+2))) hroute1
  let phase2 := if move1 then tick phase1 else phase1
  have hc1 := actual_base_step r (i+1) phase1 (by omega) (by omega)
    move1 hlegal1 hout1
  have bits1 := bits r (i+1)
  have hf1 := fifth_step_reach (r.baseAt (i+1) phase1) (r.q5 (i+1))
    (r.j3 (i+1)) (r.j4 (i+1)) (r.j5 (i+1)) move1 hf0.1
    (r.ha5.2.2.1 (i+1) (by omega)) bits1.1 bits1.2.1 bits1.2.2.1 hc1.1
  rw [hc1.2] at hf1
  have hcomplete := completed_no_bad r (i+2) (r.s-(i+2)) phase2 finalPhase
    (by omega) (by omega) hroute2 hf1.1 hend
  let e := edge (r.baseAt i phase0) (r.q5 i)
    (r.j3 i) (r.j4 i) (r.j5 i) move0
  let f := edge (r.baseAt (i+1) phase1) (r.q5 (i+1))
    (r.j3 (i+1)) (r.j4 (i+1)) (r.j5 (i+1)) move1
  have hef : e.after=f.before := hc0.2
  have hfAfter : f.after=r.baseAt (i+2) phase2 := by
    simpa only [show i+1+1=i+2 by omega] using hc1.2
  let v := zeroProfile (r.q7 (i-2)) (r.q7 (i-1))
    (carry r.q7 (i-2)) (carry r.q6 (i-1)) (carry r.q5 (i-1))
    (carry r.q6 (2*r.s+2-i-2))
  have hp := actual_zero_profile r.q7 r.q6 r.q5
    (2*r.s+1) (2*r.s+2) r.s i r.hs rfl rfl r.ha7 r.ha6 r.ha5
    r.he6 r.he5 r.hg7 r.hg6 hi hic hz hz'
  change r.q5 (i-1)=v.previous5 ∧ carry r.q5 i=v.low5 ∧
    carry r.q5 (2*r.s+2-i)=v.high5 ∧ r.q5 i=v.first5 ∧
    r.q5 (i+1)=v.second5 ∧ r.q5 (i+1)≤2 ∧ r.q6 (i+1)=0 ∧
    carry r.q6 (i+2)=0 ∧ carry r.q7 (i+2)=0 at hp
  obtain ⟨hpPrev,hpLow,hpHigh,hpFirst,hpSecond,hsmall,hq6,hc6,hc7⟩ := hp
  have hlow : f∈lowEdges := low_step (r.baseAt (i+1) phase1)
    (r.q5 (i+1)) (r.j3 (i+1)) (r.j4 (i+1)) (r.j5 (i+1))
    move1 hf0.1 hsmall bits1.1 bits1.2.1 bits1.2.2.1 hc1.1
    (by rw [hfAfter]; exact hcomplete.1)
  have hbefore : e∈beforeLowEdges := before_low_step (r.baseAt i phase0)
    (r.q5 i) (r.j3 i) (r.j4 i) (r.j5 i) move0 hreach0
    (r.ha5.2.2.1 i (by omega)) bits0.1 bits0.2.1 bits0.2.2.1 hc0.1
    (by rw [hef]; exact low_source f hlow)
  have hmatch : Matches v e f := ⟨hpPrev,hpLow,hpHigh,hpFirst,hpSecond⟩
  have hentry := zero_profile_entry e f hbefore hlow hef
    (r.q7 (i-2)) (r.q7 (i-1))
    (carry r.q7 (i-2)) (carry r.q6 (i-1)) (carry r.q5 (i-1))
    (carry r.q6 (2*r.s+2-i-2))
    (r.ha7.2.2.1 (i-2) (by omega)) (r.ha7.2.2.1 (i-1) (by omega))
    (carry_bounded r.q7 (2*r.s+1) r.ha7.2.2.1 _ (by omega))
    (carry_bounded r.q6 (2*r.s+2) r.ha6.2.2.1 _ (by omega))
    (carry_bounded r.q5 (2*r.s+2) r.ha5.2.2.1 _ (by omega))
    (carry_bounded r.q6 (2*r.s+2) r.ha6.2.2.1 _ (by omega)) hmatch
  have hhigh6 : carry r.q6 (2*r.s+2-(i+2))=1 := by
    simpa only [show 2*r.s+2-(i+2)=2*r.s+2-i-2 by omega] using hentry.1
  have hstate : r.higherAt (i+2) phase2 =
      ⟨f.after,0,1,0,0,carry r.q7 (2*r.s+1-(i+2))⟩ := by
    change State.mk (r.baseAt (i+2) phase2)
      (carry r.q6 (i+2)) (carry r.q6 (2*r.s+2-(i+2)))
      (r.q7 (i+2-1)) (carry r.q7 (i+2)) (carry r.q7 (2*r.s+1-(i+2))) = _
    rw [←hfAfter,hc6,hhigh6,show i+2-1=i+1 by omega,hz',hc7]
  have hbad : Bad (r.higherAt (i+2) phase2) := by
    rw [hstate]
    exact entry_bad f.after hentry.2 _
      (carry_bounded r.q7 (2*r.s+1) r.ha7.2.2.1 _ (by omega))
  exact hcomplete.2 hbad


/-- The public six-row endpoint. Boundary APIs supply all extra carry ports. -/
theorem actual_no_adjacent_zero_of_exceptional_route
    (q7 q6 q5 q4 q3 q2 : Nat → Nat) (L7 L M s phase : Nat)
    (hs : 2≤s) (hL7 : L7=2*s+1) (hL : L=2*s+2) (hM : M=2*s+3)
    (ha7 : Admissible L7 q7) (ha6 : Admissible L q6)
    (ha5 : Admissible L q5) (ha4 : Admissible M q4) (ha3 : Admissible M q3)
    (he6 : q6=nextColumns q7 L7) (he5 : q5=nextColumns q6 L)
    (he4 : q4=nextColumns q5 L) (he3 : q3=nextColumns q4 M)
    (he2 : q2=nextColumns q3 M) (hg7 : carry q7 L7=1)
    (h40 : q4 0=1) (h41 : q4 1=6)
    (h30 : q3 0=2) (h31 : q3 1=12)
    (h20 : q2 0=5) (h21 : q2 1=4)
    (hr : Route 1 (interval q2 2 (s-2)) phase)
    (hend : (phase=1 ∧ q2 s=14 ∧ q2 (s+1)=8) ∨
      (phase=2 ∧ q2 s=13 ∧ q2 (s+1)=18)) :
    ∀ i, 2≤i → i+1<s → q7 i=0 → q7 (i+1)≠0 := by
  subst L7
  subst L
  subst M
  obtain ⟨h50,h51,hhigh5,hpositive⟩ :=
    ExceptionalFifth.source_data_of_exceptional_route q5 q4 q3 q2
      (2*s+2) (2*s+3) s phase hs rfl rfl ha5 ha4 ha3 he4 he3 he2
      h40 h41 h30 h31 h20 h21 hr hend
  obtain ⟨_,_,hg5,hl5⟩ :=
    ExceptionalFifthBoundary.actual_fifth_boundary q5 (2*s+2) ha5 (by omega)
      (by rw [←he4]; exact h40) (by rw [←he4]; exact h41)
  obtain ⟨hl4,hh4,hg4⟩ :=
    ExceptionalFifthBoundary.actual_one_six_to_two_twelve_ports q4 (2*s+3) ha4
      (by omega) h40 h41
      (by rw [←he3]; exact h30) (by rw [←he3]; exact h31)
  obtain ⟨hl3,hh3,hg3⟩ :=
    ExceptionalFifthBoundary.actual_two_twelve_to_five_four_ports q3 (2*s+3) ha3
      (by omega) h30 h31
      (by rw [←he2]; exact h20) (by rw [←he2]; exact h21)
  obtain ⟨_,_,hg6,_,_⟩ :=
    ExceptionalHigherPrefix.actual_sixth_boundary q6 (2*s+2) ha6 (by omega)
      (by rw [←he5]; exact h50) (by rw [←he5]; exact h51)
  let r : ActualRows := {
    s:=s, q7:=q7, q6:=q6, q5:=q5, q4:=q4, q3:=q3, q2:=q2, hs:=hs,
    ha7:=ha7, ha6:=ha6, ha5:=ha5, ha4:=ha4, ha3:=ha3,
    he6:=he6, he5:=he5, he4:=he4, he3:=he3, he2:=he2,
    hg7:=hg7, hg6:=hg6, hg5:=hg5, hg4:=hg4, hg3:=hg3 }
  have hstate : r.baseAt 2 1=⟨1,1,0,0,0,14,1,0⟩ := by
    change ExceptionalFifth.stateAt q5 q4 q3 (2*s+2) (2*s+3) 2 1=_
    simp only [ExceptionalFifth.stateAt,hl3,hh3,hl4,hh4,hl5,h51,hhigh5,
      Nat.reduceSub]
  have hstart : ExceptionalFifth.Reach (r.baseAt 2 1) := by
    rw [hstate]
    exact ExceptionalFifth.start_reach 14 0 (Or.inr rfl) (by decide)
  exact actual_route_no_adjacent_zero r phase hstart hr hend

#print axioms actual_route_no_adjacent_zero
#print axioms actual_no_adjacent_zero_of_exceptional_route
end X07AdaptiveZeros.ExceptionalSeventhZeroPair
