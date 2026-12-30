import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter
import P196.ThreeLapSeamCycles.CycleLift.PhysicalMass

/-!
Full carry histories couple the three actual laps. The existing ten-step
coalescence theorem is reused on the SAME two physical streams, including
the moving phase7 cut. A matched opening window forces a 76-periodic
original stream, not merely agreement of boundary exits.
No matching-history premise is derived here. A repeated external carry
schedule alone does not discharge that premise.
-/
namespace N228CarryHistory
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228Construction
set_option autoImplicit false
set_option Elab.async false

/-- One complete physical stream, viewed from an independently indexed lap. -/
def lapRow (Q : Nat → List Nat) (k t : Nat) : List Nat :=
  Q ((76*k+t)%228)

/-- Both full normalization histories on the SAME adjacent-lap words. -/
def MatchedOpening (Q : Nat → List Nat) (k : Nat) : Prop :=
  ∀ t, t<10 →
    trace (lapRow Q k t) (tableFrame (t%76)).lowIn =
      trace (lapRow Q (k+1) t) (tableFrame (t%76)).lowIn ∧
    trace (lapRow Q k t).reverse (tableFrame (t%76)).highIn =
      trace (lapRow Q (k+1) t).reverse (tableFrame (t%76)).highIn

private def pickedFrame
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A : List Nat) : N152CarrySeparation.Frame :=
  { li := f.lowIn
    hi := f.highIn
    cut := f.targetLeft.length
    lowTail := if exitCarry A f.lowIn=0 then f.lowHead0 else f.lowHead1
    highPrefix := if exitCarry A.reverse f.highIn=0 then f.highLeft0 else f.highLeft1
    highTail := if exitCarry A f.lowIn=0 then f.highRight0 else f.highRight1 }

private theorem accepted_as_next
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A X : List Nat) (ha : Accept f A X) (hw : X.length=A.length) :
    X = N152CarrySeparation.next (pickedFrame f A) A := by
  change X = ((frameWindow f A).drop f.targetLeft.length).take A.length
  rw [ha.2.2.1, List.append_assoc, List.drop_left, ← hw, List.take_left]

private theorem paired_of_actual_traces
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A B X Y : List Nat) (ha : Accept f A X) (hb : Accept f B Y)
    (hx : X.length=A.length) (hy : Y.length=B.length)
    (hl : trace A f.lowIn=trace B f.lowIn)
    (hh : trace A.reverse f.highIn=trace B.reverse f.highIn) :
    Paired (pickedFrame f A) A B X Y := by
  have hlen : A.length=B.length := by
    have h := congrArg List.length hl
    simp only [trace_length] at h
    omega
  have hle : exitCarry A f.lowIn=exitCarry B f.lowIn := by
    have h := congrArg traceExit hl
    simpa only [traceExit_eq] using h
  have hhe : exitCarry A.reverse f.highIn=exitCarry B.reverse f.highIn := by
    have h := congrArg traceExit hh
    simpa only [traceExit_eq] using h
  have hf : pickedFrame f A=pickedFrame f B := by
    simp only [pickedFrame, hle, hhe]
  refine ⟨hlen,hl,hh,accepted_as_next f A X ha hx,?_⟩
  rw [hf]
  exact accepted_as_next f B Y hb hy

private theorem picked_aligned_of_shape
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A : List Nat)
    (h0 : f.highLeft0=[]) (h1 : f.highLeft1=[])
    (hL0 : f.lowHead0.length=f.highRight0.length)
    (hL1 : f.lowHead1.length=f.highRight1.length) :
    N152CarrySeparation.aligned (pickedFrame f A) := by
  refine ⟨?_,?_⟩
  · simp only [pickedFrame,h0,h1,ite_self]
  · by_cases h : exitCarry A f.lowIn=0
    · simpa only [pickedFrame,h,ite_true] using hL0
    · simpa only [pickedFrame,h,ite_false] using hL1

private theorem opening_odd_aligned (Q : Nat → List Nat) (k j : Nat)
    (hj : j<5) :
    N152CarrySeparation.aligned
      (pickedFrame (tableFrame ((2*j+1)%76)) (lapRow Q k (2*j+1))) := by
  have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl
  all_goals
    apply picked_aligned_of_shape <;> rfl

private theorem lap_accept (Q : Nat → List Nat) (hQ : First228 Q)
    (k t : Nat) :
    Accept (tableFrame (t%76)) (lapRow Q k t) (lapRow Q k (t+1)) := by
  let s := (76*k+t)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have ha := (literal_first228_iff_original Q).mpr hQ s hs
  have hm : s%76=t%76 := by dsimp [s]; omega
  have hn : (s+1)%228=(76*k+(t+1))%228 := by dsimp [s]; omega
  simpa only [Nat.mod_eq_of_lt hs,hm,hn,lapRow,s] using ha

private theorem lap_width_step (Q : Nat → List Nat) (hQ : First228 Q)
    (k t : Nat) :
    (lapRow Q k (t+1)).length=(lapRow Q k t).length := by
  have hp : t%76<76 := Nat.mod_lt _ (by decide)
  have ha := (table_accept_iff_original (t%76) hp _ _).mp (lap_accept Q hQ k t)
  exact N76Construction.accepted_width_eq (t%76) (by omega) _ _ ha

private theorem equal_targets
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A X Y : List Nat) (hx : Accept f A X) (hy : Accept f A Y) : X=Y := by
  have hw := hx.2.2.1.symm.trans hy.2.2.1
  have hl := (List.append_inj' hw rfl).1
  exact (List.append_inj hl rfl).2

private theorem equal_propagates (Q : Nat → List Nat) (hQ : First228 Q)
    (k s : Nat) (hs : lapRow Q k s=lapRow Q (k+1) s) :
    ∀ n, lapRow Q k (s+n)=lapRow Q (k+1) (s+n) := by
  intro n
  induction n with
  | zero => simpa only [Nat.add_zero] using hs
  | succ n ih =>
    have ha := lap_accept Q hQ k (s+n)
    have hb := lap_accept Q hQ (k+1) (s+n)
    rw [← ih] at hb
    simpa only [Nat.add_assoc] using equal_targets _ _ _ _ ha hb

private theorem lap_period (Q : Nat → List Nat) (k t : Nat) :
    lapRow Q k (t+228)=lapRow Q k t := by
  unfold lapRow
  apply congrArg Q
  omega

private theorem opening_coalesces (Q : Nat → List Nat) (hQ : First228 Q)
    (k : Nat) (hm : MatchedOpening Q k) :
    lapRow Q k 10=lapRow Q (k+1) 10 := by
  let F := fun t => pickedFrame (tableFrame (t%76)) (lapRow Q k t)
  have hp : ∀ t, t<10 →
      Paired (F t) (lapRow Q k t) (lapRow Q (k+1) t)
        (lapRow Q k (t+1)) (lapRow Q (k+1) (t+1)) := by
    intro t ht
    exact paired_of_actual_traces _ _ _ _ _
      (lap_accept Q hQ k t) (lap_accept Q hQ (k+1) t)
      (lap_width_step Q hQ k t) (lap_width_step Q hQ (k+1) t)
      (hm t ht).1 (hm t ht).2
  have hshape : ∀ j, j<5 →
      N152CarrySeparation.aligned (F (2*j)) ∨
      N152CarrySeparation.aligned (F (2*j+1)) := by
    intro j hj
    exact Or.inr (opening_odd_aligned Q k j hj)
  have hlen : (lapRow Q k 10).length=(lapRow Q (k+1) 10).length := by
    calc
      (lapRow Q k 10).length=(lapRow Q k 9).length := lap_width_step Q hQ k 9
      _=(lapRow Q (k+1) 9).length := (hp 9 (by decide)).1
      _=(lapRow Q (k+1) 10).length := (lap_width_step Q hQ (k+1) 9).symm
  exact ten_steps_coalesce F (lapRow Q k) (lapRow Q (k+1))
    hp hshape hlen (lap_accept Q hQ k 10).1 (lap_accept Q hQ (k+1) 10).1

/-- A matched opening window merges the complete adjacent lap streams.
The return to their original roots uses the actual 228-periodic indexing. -/
theorem first228_carry_window_lap_collapse
    (Q : Nat → List Nat) (hQ : First228 Q) (k : Nat)
    (hm : MatchedOpening Q k) :
    ∀ t, lapRow Q k t=lapRow Q (k+1) t := by
  have h10 := opening_coalesces Q hQ k hm
  have h228 := equal_propagates Q hQ k 10 h10 218
  change lapRow Q k 228=lapRow Q (k+1) 228 at h228
  have h0 : lapRow Q k 0=lapRow Q (k+1) 0 := by
    have ha : lapRow Q k 228=lapRow Q k 0 := by
      simpa only [Nat.zero_add] using lap_period Q k 0
    have hb : lapRow Q (k+1) 228=lapRow Q (k+1) 0 := by
      simpa only [Nat.zero_add] using lap_period Q (k+1) 0
    exact ha.symm.trans (h228.trans hb)
  intro t
  simpa only [Nat.zero_add] using equal_propagates Q hQ k 0 h0 t

/-- A genuine three-lap return cannot match the complete histories of
adjacent laps at any of the three independent roots. The nontriviality
premise is explicit; a 76-periodic stream is not excluded. -/
theorem first228_nontrivial_three_laps_separate
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hneq : Q 0≠Q 76) (k : Fin 3) :
    ¬MatchedOpening Q k.val := by
  intro hm
  have hall := first228_carry_window_lap_collapse Q hQ k.val hm
  have hk : k.val=0 ∨ k.val=1 ∨ k.val=2 := by omega
  apply hneq
  rcases hk with hk|hk|hk
  · simpa only [lapRow,hk,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hall 0
  · simpa only [lapRow,hk,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hall 152
  · simpa only [lapRow,hk,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hall 76

/-- In particular all three independent root words agree. -/
theorem first228_carry_window_roots
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : MatchedOpening Q 0) :
    Q 0=Q 76 ∧ Q 76=Q 152 := by
  have h := first228_carry_window_lap_collapse Q hQ 0 hm
  have h0 := h 0
  have h76 := h 76
  change Q 0=Q 76 at h0
  change Q 76=Q 152 at h76
  exact ⟨h0,h76⟩

/-- The existing physical mass relation now acts on the SAME merged words. -/
theorem first228_carry_window_mass_three
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : MatchedOpening Q 0) :
    (Q 0).sum%3=0 := by
  have he := (first228_carry_window_roots Q hQ hm).1
  have hr := (first228_root_relations Q hQ).1
  rw [← he] at hr
  omega

/-- A nonzero-mod3 original root must separate the two complete carry
histories somewhere in the opening ten edges. Exit equality is insufficient. -/
theorem first228_nonthree_mass_separates_histories
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hmass : (Q 0).sum%3≠0) :
    ¬MatchedOpening Q 0 := by
  intro hm
  exact hmass (first228_carry_window_mass_three Q hQ hm)


/-- The same two complete histories in an arbitrary physical ten-edge
window. The start may cross a lap seam or the actual 227-to-0 return. -/
def MatchedWindow (Q : Nat → List Nat) (k s : Nat) : Prop :=
  ∀ i, i<10 →
    trace (lapRow Q k (s+i)) (tableFrame ((s+i)%76)).lowIn =
      trace (lapRow Q (k+1) (s+i)) (tableFrame ((s+i)%76)).lowIn ∧
    trace (lapRow Q k (s+i)).reverse (tableFrame ((s+i)%76)).highIn =
      trace (lapRow Q (k+1) (s+i)).reverse (tableFrame ((s+i)%76)).highIn

-- Only the shapes of the existing 38 odd literal frames are checked here.
-- This is not a word, trajectory, carry assignment, or cap enumeration.
private theorem odd_literal_shapes :
    ∀ j : Fin 38,
      let f := tableFrame (2*j.val+1)
      f.highLeft0=[] ∧ f.highLeft1=[] ∧
      f.lowHead0.length=f.highRight0.length ∧
      f.lowHead1.length=f.highRight1.length := by
  decide

private theorem every_odd_aligned (A : List Nat) (t : Nat)
    (ht : t%2=1) :
    N152CarrySeparation.aligned (pickedFrame (tableFrame (t%76)) A) := by
  have hr : t%76<76 := Nat.mod_lt _ (by decide)
  let j : Fin 38 := ⟨(t%76)/2, by omega⟩
  have hj : 2*j.val+1=t%76 := by dsimp [j]; omega
  have hs := odd_literal_shapes j
  dsimp only at hs
  rw [hj] at hs
  exact picked_aligned_of_shape _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

private theorem window_coalesces (Q : Nat → List Nat) (hQ : First228 Q)
    (k s : Nat) (hm : MatchedWindow Q k s) :
    lapRow Q k (s+10)=lapRow Q (k+1) (s+10) := by
  let F := fun i =>
    pickedFrame (tableFrame ((s+i)%76)) (lapRow Q k (s+i))
  have hp : ∀ i, i<10 →
      Paired (F i) (lapRow Q k (s+i)) (lapRow Q (k+1) (s+i))
        (lapRow Q k (s+(i+1))) (lapRow Q (k+1) (s+(i+1))) := by
    intro i hi
    simpa only [Nat.add_assoc] using
      paired_of_actual_traces _ _ _ _ _
        (lap_accept Q hQ k (s+i)) (lap_accept Q hQ (k+1) (s+i))
        (lap_width_step Q hQ k (s+i)) (lap_width_step Q hQ (k+1) (s+i))
        (hm i hi).1 (hm i hi).2
  have hshape : ∀ j, j<5 →
      N152CarrySeparation.aligned (F (2*j)) ∨
      N152CarrySeparation.aligned (F (2*j+1)) := by
    intro j _
    by_cases hs : s%2=0
    · exact Or.inr (every_odd_aligned
        (lapRow Q k (s+(2*j+1))) (s+(2*j+1)) (by omega))
    · exact Or.inl (every_odd_aligned
        (lapRow Q k (s+2*j)) (s+2*j) (by omega))
  have hlen : (lapRow Q k (s+10)).length=
      (lapRow Q (k+1) (s+10)).length := by
    have ha := lap_width_step Q hQ k (s+9)
    have hb := lap_width_step Q hQ (k+1) (s+9)
    have hi : s+9+1=s+10 := by omega
    rw [hi] at ha hb
    exact ha.trans ((hp 9 (by decide)).1.trans hb.symm)
  exact ten_steps_coalesce F (fun i => lapRow Q k (s+i))
    (fun i => lapRow Q (k+1) (s+i)) hp hshape hlen
    (lap_accept Q hQ k (s+10)).1 (lap_accept Q hQ (k+1) (s+10)).1

/-- One matched window anywhere on the actual cycle merges the complete
adjacent-lap streams. No equality of external exits is substituted. -/
theorem first228_window_lap_collapse
    (Q : Nat → List Nat) (hQ : First228 Q) (k s : Nat)
    (hm : MatchedWindow Q k s) :
    ∀ t, lapRow Q k t=lapRow Q (k+1) t := by
  have h10 := window_coalesces Q hQ k s hm
  let n := 228-(s+10)%228
  have hf := equal_propagates Q hQ k (s+10) h10 n
  have ha : (76*k+(s+10+n))%228=(76*k)%228 := by
    dsimp [n]
    omega
  have hb : (76*(k+1)+(s+10+n))%228=(76*(k+1))%228 := by
    dsimp [n]
    omega
  have h0 : lapRow Q k 0=lapRow Q (k+1) 0 := by
    simpa only [lapRow,ha,hb,Nat.add_zero] using hf
  intro t
  simpa only [Nat.zero_add] using equal_propagates Q hQ k 0 h0 t

/-- Complete lap equality is equivalent to matching just one ten-edge
internal-history window. This remains a conditional criterion for equality. -/
theorem first228_lap_equality_iff_matched_window
    (Q : Nat → List Nat) (hQ : First228 Q) (k : Nat) :
    (∀ t, lapRow Q k t=lapRow Q (k+1) t) ↔
      ∃ s, MatchedWindow Q k s := by
  constructor
  · intro h
    refine ⟨0,?_⟩
    intro i _
    constructor
    · rw [h (0+i)]
    · rw [h (0+i)]
  · rintro ⟨s,hm⟩
    exact first228_window_lap_collapse Q hQ k s hm

/-- A non-76-periodic original return has an actual internal carry-history
difference in every consecutive ten-edge window of each adjacent-lap pair. -/
theorem first228_nontrivial_every_window_separates
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hneq : Q 0≠Q 76) (k : Fin 3) (s : Nat) :
    ∃ i, i<10 ∧
      (trace (lapRow Q k.val (s+i)) (tableFrame ((s+i)%76)).lowIn ≠
         trace (lapRow Q (k.val+1) (s+i)) (tableFrame ((s+i)%76)).lowIn ∨
       trace (lapRow Q k.val (s+i)).reverse (tableFrame ((s+i)%76)).highIn ≠
         trace (lapRow Q (k.val+1) (s+i)).reverse
           (tableFrame ((s+i)%76)).highIn) := by
  apply Classical.byContradiction
  intro hn
  have hm : MatchedWindow Q k.val s := by
    intro i hi
    constructor
    · apply Classical.byContradiction
      intro he
      exact hn ⟨i,hi,Or.inl he⟩
    · apply Classical.byContradiction
      intro he
      exact hn ⟨i,hi,Or.inr he⟩
  have hall := first228_window_lap_collapse Q hQ k.val s hm
  have hk : k.val=0 ∨ k.val=1 ∨ k.val=2 := by omega
  apply hneq
  rcases hk with hk|hk|hk
  · simpa only [lapRow,hk,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hall 0
  · simpa only [lapRow,hk,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hall 152
  · simpa only [lapRow,hk,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hall 76

/-- The complete original goal splits into a genuine 76-periodic stream
or the coupled history-separation condition at every window and every lap.
Neither branch is claimed impossible or constructed by this theorem. -/
theorem first228_lap_equality_or_every_window_separates
    (Q : Nat → List Nat) (hQ : First228 Q) :
    (∀ t, lapRow Q 0 t=lapRow Q 1 t) ∨
      (Q 0≠Q 76 ∧
       ∀ (k : Fin 3) (s : Nat), ∃ i, i<10 ∧
        (trace (lapRow Q k.val (s+i)) (tableFrame ((s+i)%76)).lowIn ≠
           trace (lapRow Q (k.val+1) (s+i)) (tableFrame ((s+i)%76)).lowIn ∨
         trace (lapRow Q k.val (s+i)).reverse (tableFrame ((s+i)%76)).highIn ≠
           trace (lapRow Q (k.val+1) (s+i)).reverse
             (tableFrame ((s+i)%76)).highIn)) := by
  by_cases he : Q 0=Q 76
  · apply Or.inl
    have h0 : lapRow Q 0 0=lapRow Q 1 0 := by
      simpa only [lapRow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using he
    intro t
    simpa only [Nat.zero_add] using equal_propagates Q hQ 0 0 h0 t
  · exact Or.inr ⟨he,fun k s =>
      first228_nontrivial_every_window_separates Q hQ he k s⟩

#print axioms first228_window_lap_collapse
#print axioms first228_lap_equality_iff_matched_window
#print axioms first228_nontrivial_every_window_separates
#print axioms first228_lap_equality_or_every_window_separates

#print axioms first228_carry_window_lap_collapse
#print axioms first228_nontrivial_three_laps_separate
#print axioms first228_carry_window_roots
#print axioms first228_carry_window_mass_three
#print axioms first228_nonthree_mass_separates_histories
end N228CarryHistory
