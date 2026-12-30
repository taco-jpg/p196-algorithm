import P196.Boundaries.Seam228.CarryHistory.CountFlux
import P196.Boundaries.UniformCaps.NeutralNineCap.CompatiblePair17413
import P196.Boundaries.UniformCaps.NeutralNineCap.AutomaticWidth
import P196.Boundaries.Seam152.SeedReachability.OrbitSeparation

/-!
Quantitative carry flux on the same compatible neutral caps. The four
neutral nines contribute exactly four to the two outgoing-carry totals
and exactly36 to mass. Both contributions cancel between adjacent laps.

The result constrains an exact seed196 entry; it does not manufacture one.
The external actual carry remains arbitrary at every row. In particular,
periodicity of that boundary carry does not assert equality of these
internal aggregate counts.
-/
namespace NeutralNineCompatiblePair.CountFlux
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.CarryCountCuts
open NeutralNineLeftCharge N228Construction N228CarryHistory.CountFlux

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Four actual outgoing totals on the two free caps. The reverse LEFT
inlet is the complementary actual transmitted carry, not a free variable. -/
def freeCapCount (P R : Nat → List Nat) (t : Nat) : Int :=
  let u := t%228
  let c := leftCarry (P u) u
  let f := tableFrame (u%76)
  (outgoingCount (P u) f.lowIn:Int)+
  (outgoingCount (P u).reverse (1-c):Int)+
  (outgoingCount (R u) c:Int)+
  (outgoingCount (R u).reverse f.highIn:Int)

def EqualFreeCountWindow (P R : Nat → List Nat) (s n : Nat) : Prop :=
  ∀ i, i<n → freeCapCount P R (s+i+76)=freeCapCount P R (s+i)

def TripleEqualFreeCountWindow (P R : Nat → List Nat) (s n : Nat) : Prop :=
  ∀ i, i<n →
    freeCapCount P R (s+i+76)=freeCapCount P R (s+i) ∧
    freeCapCount P R (s+i+152)=freeCapCount P R (s+i)

private theorem count_append (A B : List Nat) (c : Nat) :
    outgoingCount (A++B) c=
      outgoingCount A c+outgoingCount B (exitCarry A c) := by
  induction A generalizing c with
  | nil => simp [outgoingCount,exitCarry]
  | cons a A ih =>
    simp only [List.cons_append,outgoingCount,exitCarry,ih]
    omega

private theorem four_nines (c : Nat) (hc : c≤1) :
    outgoingCount [9,9,9,9] c=4*c ∧
    exitCarry [9,9,9,9] c=c := by
  have hn := NeutralNineCap.nine_carry c hc
  constructor
  · simp only [outgoingCount,hn]
    omega
  · simp only [exitCarry,hn]

private theorem joined_count
    (P R : List Nat) (low high c : Nat) (hc : c≤1)
    (hP : exitCarry P low=c) (hR : exitCarry R.reverse high=1-c) :
    (outgoingCount ((P++[9,9,9,9])++R) low:Int)+
      (outgoingCount (((P++[9,9,9,9])++R).reverse) high:Int)=
      (outgoingCount P low:Int)+(outgoingCount P.reverse (1-c):Int)+
      (outgoingCount R c:Int)+(outgoingCount R.reverse high:Int)+4 := by
  have hn := four_nines c hc
  have hn' := four_nines (1-c) (by omega)
  have hf : outgoingCount ((P++[9,9,9,9])++R) low=
      outgoingCount P low+4*c+outgoingCount R c := by
    simp only [count_append,exit_append,hP,hn.1,hn.2]
  have hrev : (((P++[9,9,9,9])++R).reverse)=
      R.reverse++([9,9,9,9]++P.reverse) := by
    simp [List.reverse_append,List.append_assoc]
  have hb : outgoingCount (((P++[9,9,9,9])++R).reverse) high=
      outgoingCount R.reverse high+4*(1-c)+outgoingCount P.reverse (1-c) := by
    rw [hrev]
    simp only [count_append,exit_append,hR,hn'.1,hn'.2,Nat.add_assoc]
  rw [hf,hb]
  omega

/-- The complete four-nine collar contributes exactly four to the SUM
of the two internal outgoing streams. No carry is dropped. -/
theorem compatible_free_count_eq_joined (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R) (t : Nat) :
    phaseCount (joined P R) t=freeCapCount P R t+4 := by
  let u := t%228
  let c := leftCarry (P u) u
  have hu : u<228 := Nat.mod_lt _ (by decide)
  have hc : c≤1 := (hR u hu).1
  have hP : bounded (P u) := by
    intro a ha
    exact (hL u hu).1 a (List.mem_append.mpr (Or.inl ha))
  have he : exitCarry (P u) (tableFrame (u%76)).lowIn≤1 :=
    exit_bound (P u) (tableFrame (u%76)).lowIn (low_in_bound u) hP
  have hn := NeutralNineCap.nine_carry
    (exitCarry (P u) (tableFrame (u%76)).lowIn) he
  have hleft : exitCarry (P u) (tableFrame (u%76)).lowIn=c := by
    dsimp [c,leftCarry]
    simp only [exit_append,exitCarry,hn]
  have hop := NeutralNineCap.returning_neutral_actual_opposition
    (fun t => leftCarry (P t) t) R hR u hu
  have hright : exitCarry (R u).reverse (tableFrame (u%76)).highIn=1-c := by
    change c+exitCarry (R u).reverse (tableFrame (u%76)).highIn=1 at hop
    omega
  have hj := joined_count (P u) (R u)
    (tableFrame (u%76)).lowIn (tableFrame (u%76)).highIn c hc hleft hright
  have hp : (t%228)%76=t%76 := by omega
  simpa only [phaseCount,freeCapCount,joined,u,c,hp,List.append_assoc,
    List.cons_append,List.nil_append] using hj

private theorem compatible_mass_span (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R) (t : Nat) :
    36≤phaseMass (joined P R) t ∧
      phaseMass (joined P R) t≤36+18*(((P 0).length+(R 0).length:Nat):Int) := by
  let u := t%228
  have hu : u<228 := Nat.mod_lt _ (by decide)
  have hP : ∀ a∈P u, a≤18 := by
    intro a ha
    exact (hL u hu).1 a (List.mem_append.mpr (Or.inl ha))
  have hRbound : ∀ a∈R u, a≤18 := by
    intro a ha
    exact (hR u hu).2.1 a (List.mem_append.mpr (Or.inr ha))
  have hPs := bounded_sum_le_eighteen (P u) hP
  have hRs := bounded_sum_le_eighteen (R u) hRbound
  have hfull := first228_of_compatible_caps P R hL hR
    (NeutralNineCap.returning_neutral_rows_nonempty
      (fun t => leftCarry (P t) t) R hR)
  have hw := first228_width_constant (joined P R) hfull t
  simp only [joined,List.length_append,List.length_cons,List.length_nil] at hw
  change (P u).length+2+(2+(R u).length)=
    (P 0).length+2+(2+(R 0).length) at hw
  have hm : phaseMass (joined P R) t=
      ((P u).sum:Int)+36+((R u).sum:Int) := by
    simp only [phaseMass,joined,Agent2Exterior.sum_append,List.sum_cons,List.sum_nil]
    dsimp [u]
    omega
  rw [hm]
  omega

/-- The fixed collar disappears from the width budget. The width is the
SUM of both free cap widths, not the LEFT width alone. -/
theorem compatible_equal_count_window_width_bound
    (P R : Nat → List Nat) (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (hm : (joined P R 0).sum%3≠0) (s n : Nat)
    (hc : EqualFreeCountWindow P R s n) :
    (2:Int)^n≤6*(((P 0).length+(R 0).length:Nat):Int) := by
  have hfull := first228_of_compatible_caps P R hL hR
    (NeutralNineCap.returning_neutral_rows_nonempty
      (fun t => leftCarry (P t) t) R hR)
  apply first228_equal_count_window_mass_span (joined P R) hfull hm 36
    ((P 0).length+(R 0).length) s n
  · exact compatible_mass_span P R hL hR
  · intro i hi
    simpa only [compatible_free_count_eq_joined P R hL hR] using
      congrArg (fun z : Int => z+4) (hc i hi)

/-- Exact entry of196 requires an internal aggregate-count mismatch in
every window exceeding the free-cap width budget. All original edge,
actual-carry and arbitrary-tail premises are retained. -/
theorem seed196_compatible_count_window_obstruction
    (P R : Nat → List Nat) (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (a k entry s n : Nat)
    (he : N76CycleLift.seed (joined P R) a k=Lychrel196.orbit 196 entry)
    (hw : 6*(((P 0).length+(R 0).length:Nat):Int)<(2:Int)^n) :
    ∃ i, i<n ∧ freeCapCount P R (s+i+76)≠freeCapCount P R (s+i) := by
  have hm : (joined P R 0).sum%3≠0 := by
    intro hz
    exact N152SeedReachability.seed_orbits_disjoint196_of_mass
      (joined P R) a k 0 entry hz he
  classical
  by_cases hh : ∃ i, i<n ∧
      freeCapCount P R (s+i+76)≠freeCapCount P R (s+i)
  · exact hh
  · have hc : EqualFreeCountWindow P R s n := by
      intro i hi
      by_cases heq : freeCapCount P R (s+i+76)=freeCapCount P R (s+i)
      · exact heq
      · exact False.elim (hh ⟨i,hi,heq⟩)
    have hb := compatible_equal_count_window_width_bound P R hL hR hm s n hc
    omega


/-- Agreement on all THREE phase-matched free-cap count totals gives the
sharper budget. Both normalization directions and the shared actual
transmitted carry remain present in each freeCapCount. -/
theorem compatible_triple_count_window_width_bound
    (P R : Nat → List Nat) (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (hm : (joined P R 0).sum%3≠0) (s n : Nat)
    (hc : TripleEqualFreeCountWindow P R s n) :
    (2:Int)^n≤3*(((P 0).length+(R 0).length:Nat):Int) := by
  have hfull := first228_of_compatible_caps P R hL hR
    (NeutralNineCap.returning_neutral_rows_nonempty
      (fun t => leftCarry (P t) t) R hR)
  apply first228_triple_count_window_mass_span (joined P R) hfull hm 36
    ((P 0).length+(R 0).length) s n
  · exact compatible_mass_span P R hL hR
  · intro i hi
    constructor
    · simpa only [compatible_free_count_eq_joined P R hL hR] using
        congrArg (fun z : Int => z+4) (hc i hi).1
    · simpa only [compatible_free_count_eq_joined P R hL hR] using
        congrArg (fun z : Int => z+4) (hc i hi).2

/-- Any exact196 entry must satisfy this quantitative internal-count
separation at every moving window. Terminal carry periodicity supplies
neither of the aggregate equalities ruled out here. -/
theorem seed196_compatible_triple_count_window_obstruction
    (P R : Nat → List Nat) (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (a k entry s n : Nat)
    (he : N76CycleLift.seed (joined P R) a k=Lychrel196.orbit 196 entry)
    (hw : 3*(((P 0).length+(R 0).length:Nat):Int)<(2:Int)^n) :
    ∃ i, i<n ∧
      (freeCapCount P R (s+i+76)≠freeCapCount P R (s+i) ∨
       freeCapCount P R (s+i+152)≠freeCapCount P R (s+i)) := by
  have hm : (joined P R 0).sum%3≠0 := by
    intro hz
    exact N152SeedReachability.seed_orbits_disjoint196_of_mass
      (joined P R) a k 0 entry hz he
  classical
  by_cases hh : ∃ i, i<n ∧
      (freeCapCount P R (s+i+76)≠freeCapCount P R (s+i) ∨
       freeCapCount P R (s+i+152)≠freeCapCount P R (s+i))
  · exact hh
  · have hc : TripleEqualFreeCountWindow P R s n := by
      intro i hi
      constructor
      · by_cases heq : freeCapCount P R (s+i+76)=freeCapCount P R (s+i)
        · exact heq
        · exact False.elim (hh ⟨i,hi,Or.inl heq⟩)
      · by_cases heq : freeCapCount P R (s+i+152)=freeCapCount P R (s+i)
        · exact heq
        · exact False.elim (hh ⟨i,hi,Or.inr heq⟩)
    have hb := compatible_triple_count_window_width_bound P R hL hR hm s n hc
    omega

#print axioms compatible_free_count_eq_joined
#print axioms compatible_equal_count_window_width_bound
#print axioms seed196_compatible_count_window_obstruction
#print axioms compatible_triple_count_window_width_bound
#print axioms seed196_compatible_triple_count_window_obstruction
end NeutralNineCompatiblePair.CountFlux
