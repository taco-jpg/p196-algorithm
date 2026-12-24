import P196.UniformCapLeftTailDynamics.OddOpeningFamily
import P196.UniformCapLeftTailDynamics.OpeningHeads

/-! The exact width-six branch ending [0,6,6,2] is excluded. Actual LEFT
head and charge laws leave six roots. The two head17 roots are reused from
OddOpeningFamily; root [8,5,...] reuses its saved continuation after one
new accepted edge. Only three further traces need new physical checks. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge Agent2Exterior
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem closing6_head8_charge : ∀ y : Fin 19,
    alternatingSum [8,y.val,0,6,6,2]%11=1 → y.val=5 ∨ y.val=16 := by
  decide +kernel

private theorem closing6_head18_charge : ∀ y : Fin 19,
    alternatingSum [18,y.val,0,6,6,2]%11=1 → y.val=4 ∨ y.val=15 := by
  decide +kernel

def closing6JoinedTrace : List (List Nat) :=
  [8,5,0,6,6,2]::(openingTrace ⟨1,by decide⟩).tail

def closing6FreshTrace (i : Fin 3) : List (List Nat) :=
  if i.val=0 then [[8,16,0,6,6,2],[12,15,7,6,12,8],[6,11,15,13,4,17],[10,8,8,10,8,12],[1,17,17,0,18,5],[2,9,16,8,9,14],[6,9,12,18,9,9]]
  else if i.val=1 then [[18,4,0,6,6,2],[13,13,4,6,12,8],[8,7,9,13,4,17],[12,15,17,3,8,12],[6,12,15,7,17,5],[7,9,9,13,15,13],[16,9,9,7,12,8]]
  else [[18,15,0,6,6,2],[13,15,6,6,12,8],[8,11,13,13,4,17],[12,10,6,8,8,12],[6,1,13,16,17,5],[7,7,5,11,15,13],[15,14,11,3,12,8]]

def closing6FreshRaw (i : Fin 3) : List Nat :=
  if i.val=0 then [7,16,2,12,8,9,12,4,4]
  else if i.val=1 then [8,6,9,17,10,11,10,4,4]
  else [7,11,7,5,6,11,10,4,4]

/-- A full actual return has unique next words. The argument uses only
ordinary cancellation in the already supplied complete window equalities. -/
private theorem no_return_of_closing6_trace (T : List (List Nat))
    (hsteps : ∀ t : Fin 6, leftCapStep t.val 0 (T.getD t.val []) (T.getD (t.val+1) []))
    (hfail : ∀ Z : List Nat, ¬ leftCapStep 6 0 (T.getD 6 []) Z)
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hroot : Q 0=T.getD 0 []) : False := by
  have hforced : ∀ n, n≤6 → Q n=T.getD n [] := by
    intro n
    induction n with
    | zero =>
      intro _
      exact hroot
    | succ n ih =>
      intro hn
      have hn6 : n<6 := by omega
      have hp := ih (by omega)
      have hn228 : n<228 := by omega
      have hnext228 : n+1<228 := by omega
      have hs := h n hn228
      rw [Nat.mod_eq_of_lt hn228,Nat.mod_eq_of_lt hnext228,hp] at hs
      have ht := hsteps ⟨n,hn6⟩
      have he := hs.2.2.1.symm.trans ht.2.2.1
      simp only [List.append_assoc] at he
      exact List.append_cancel_right (List.append_cancel_left he)
  have hs := h 6 (by decide)
  change leftCapStep 6 0 (Q 6) (Q 7) at hs
  rw [hforced 6 (by decide)] at hs
  exact hfail (Q 7) hs

private theorem closing6_joined_step0 :
    leftCapStep 0 0 (closing6JoinedTrace.getD 0 []) (closing6JoinedTrace.getD 1 []) := by
  apply (acceptB_iff _ _ _).mp
  decide +kernel

/-- This is only a literal-list equality check, reusing every physical
edge of the previously supplied continuation rather than checking it again. -/
private theorem closing6_joined_tail_eq : ∀ t : Fin 6, 0<t.val →
    closing6JoinedTrace.getD t.val []=(openingTrace ⟨1,by decide⟩).getD t.val [] ∧
    closing6JoinedTrace.getD (t.val+1) []=
      (openingTrace ⟨1,by decide⟩).getD (t.val+1) [] := by
  decide +kernel

private theorem closing6_joined_steps (t : Fin 6) :
    leftCapStep t.val 0 (closing6JoinedTrace.getD t.val [])
      (closing6JoinedTrace.getD (t.val+1) []) := by
  by_cases ht : t.val=0
  · simpa only [ht] using closing6_joined_step0
  · obtain ⟨h0,h1⟩ := closing6_joined_tail_eq t (by omega)
    rw [h0,h1]
    exact opening_trace_accepted ⟨1,by decide⟩ t

private theorem closing6_joined_fail (Z : List Nat) :
    ¬ leftCapStep 6 0 (closing6JoinedTrace.getD 6 []) Z := by
  exact opening_phase6_no_successor ⟨1,by decide⟩ Z

theorem returning_left_no_root850662 (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) : Q 0≠[8,5,0,6,6,2] := by
  intro hroot
  exact no_return_of_closing6_trace closing6JoinedTrace closing6_joined_steps
    closing6_joined_fail Q h hroot

private theorem closing6_fresh_checked : ∀ i : Fin 3, ∀ t : Fin 6,
    acceptB (leftFrame (tableFrame (t.val%76))
      (uniformCarry t.val 0) (uniformDigit t.val 0) (uniformValue (t.val+1) 0))
      ((closing6FreshTrace i).getD t.val []++
        [uniformValue t.val 0,uniformValue t.val 0])
      ((closing6FreshTrace i).getD (t.val+1) []++
        [uniformValue (t.val+1) 0,uniformValue (t.val+1) 0])=true := by
  decide +kernel

theorem closing6_fresh_trace_accepted (i : Fin 3) (t : Fin 6) :
    leftCapStep t.val 0 ((closing6FreshTrace i).getD t.val [])
      ((closing6FreshTrace i).getD (t.val+1) []) := by
  exact (acceptB_iff _ _ _).mp (closing6_fresh_checked i t)

theorem closing6_fresh_phase6_window : ∀ i : Fin 3,
    frameWindow (leftFrame (tableFrame 6) 0 2 4)
      ((closing6FreshTrace i).getD 6 []++[2,2])=closing6FreshRaw i := by
  decide +kernel

private theorem closing6_fresh_bad_collar : ∀ i : Fin 3,
    (closing6FreshRaw i).reverse.take 3≠[4,4,4] := by
  decide +kernel

theorem closing6_fresh_no_successor (i : Fin 3) (Z : List Nat) :
    ¬ leftCapStep 6 0 ((closing6FreshTrace i).getD 6 []) Z := by
  intro h
  have hw := h.2.2.1
  change frameWindow (leftFrame (tableFrame 6) 0 2 4)
    ((closing6FreshTrace i).getD 6 []++[2,2])=[]++(Z++[4,4])++[4] at hw
  rw [closing6_fresh_phase6_window i] at hw
  have hr := congrArg (fun L : List Nat => L.reverse.take 3) hw
  have he : (closing6FreshRaw i).reverse.take 3=[4,4,4] := by
    simpa [List.reverse_append] using hr
  exact closing6_fresh_bad_collar i he

theorem returning_left_no_closing6_fresh_root (i : Fin 3) (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) : Q 0≠(closing6FreshTrace i).getD 0 [] := by
  intro hroot
  exact no_return_of_closing6_trace (closing6FreshTrace i)
    (closing6_fresh_trace_accepted i) (closing6_fresh_no_successor i) Q h hroot

/-- Head, charge, and exact physical continuation exclude every possible
pair of outer coefficients in this fixed width-six closing branch. -/
theorem returning_left_no_width_six_closing_family (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (a y : Nat) : Q 0≠[a,y,0,6,6,2] := by
  intro hroot
  have hy : y≤18 := by
    have h0 := h 0 (by decide)
    exact h0.1 y (by simp [hroot])
  have hh := UniformCapOpeningHeads.returning_left_root_head 0 Q h
    ⟨0,by decide⟩ a [y,0,6,6,2] hroot
  have hc := returning_left_all_phase_charge_automatic 0 Q h ⟨0,by decide⟩
  change alternatingSum (Q 0)%11=leftPhaseResidue (Q 0).length 0 0 at hc
  rw [hroot] at hc
  have hlen : ([a,y,0,6,6,2] : List Nat).length=6 := rfl
  rw [hlen,odd_opening_phase0_charge] at hc
  rcases hh with ha8 | ha17 | ha18
  · subst a
    rcases closing6_head8_charge ⟨y,by omega⟩ hc with hy5 | hy16
    · change y=5 at hy5
      subst y
      exact returning_left_no_root850662 Q h hroot
    · change y=16 at hy16
      subst y
      exact returning_left_no_closing6_fresh_root ⟨0,by decide⟩ Q h hroot
  · subst a
    exact returning_left_no_opening_family Q h y hy hroot
  · subst a
    rcases closing6_head18_charge ⟨y,by omega⟩ hc with hy4 | hy15
    · change y=4 at hy4
      subst y
      exact returning_left_no_closing6_fresh_root ⟨1,by decide⟩ Q h hroot
    · change y=15 at hy15
      subst y
      exact returning_left_no_closing6_fresh_root ⟨2,by decide⟩ Q h hroot

/-- An arbitrary displayed prefix is covered once the actual free width is6. -/
theorem returning_left_no_width_six_closing_suffix (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hw : (Q 0).length=6) (P : List Nat) :
    Q 0≠P++[0,6,6,2] := by
  intro hroot
  have hp : P.length=2 := by
    have hl := congrArg List.length hroot
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  cases P with
  | nil => simp at hp
  | cons a T =>
    cases T with
    | nil => simp at hp
    | cons y U =>
      cases U with
      | nil => exact returning_left_no_width_six_closing_family Q h a y hroot
      | cons z V =>
        simp only [List.length_cons] at hp
        omega

theorem checked_left_no_width_six_closing_suffix (rows : List (List Nat))
    (h : leftRowsB 0 rows=true) (hw : (rowFn rows 0).length=6) (P : List Nat) :
    rowFn rows 0≠P++[0,6,6,2] := by
  exact returning_left_no_width_six_closing_suffix (rowFn rows)
    (returning_left_of_checked 0 rows h) hw P

#print axioms returning_left_no_root850662
#print axioms closing6_fresh_trace_accepted
#print axioms closing6_fresh_phase6_window
#print axioms closing6_fresh_no_successor
#print axioms returning_left_no_closing6_fresh_root
#print axioms returning_left_no_width_six_closing_family
#print axioms returning_left_no_width_six_closing_suffix
#print axioms checked_left_no_width_six_closing_suffix
end UniformCapLeftTailDynamics
