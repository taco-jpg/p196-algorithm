import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowCaps

/-!
Forward necessity through the already saved four-prefix window.
The finite rows below come from forward_domains.json, derived previously from
the retained backward graph. No new source-state census is defined here.

Each check examines only the saved forward source rows and the two inward
carry choices. Every actual successor is also required to lie in the old
backward domain, supplied by the existing actual-cap profile.
-/
namespace W20ScalarT240.PrefixWindow45
open ExceptionalPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def forward47 : List (List Nat) := [[13,1,1,10],[13,1,1,11],[13,1,1,12],[13,1,1,15],[13,1,1,16],[13,1,2,10],[13,1,6,4],[13,1,6,5],[13,1,6,6],[13,1,7,4],[13,1,7,5],[13,1,7,6],[13,5,10,4],[13,5,10,8],[13,5,10,9],[13,5,11,10],[13,5,11,11],[13,5,11,14],[13,5,11,15],[13,5,12,9],[13,5,12,10],[13,5,12,11],[13,5,12,14],[13,5,12,15],[13,5,12,16],[13,5,14,18]]

def forward48 : List (List Nat) := [[7,3,3,1],[7,3,3,2],[7,3,3,3],[7,3,3,4],[7,3,3,10],[7,3,3,11],[7,3,3,12],[7,3,3,13],[7,3,5,0],[7,3,5,1],[7,3,12,9],[7,3,12,10],[7,3,12,11],[7,3,12,12],[7,3,12,13],[7,3,14,9],[7,3,14,10],[7,3,14,11],[7,3,14,12],[7,3,14,13],[7,12,0,9],[7,12,0,18],[7,12,3,1],[7,12,3,2],[7,12,3,3],[7,12,3,4],[7,12,3,10],[7,12,3,11],[7,12,3,12],[7,12,5,0],[7,12,5,1],[7,12,5,2],[7,12,5,3],[7,12,5,4],[7,12,5,10],[7,12,5,11],[7,12,5,12],[7,12,5,13],[7,12,9,18]]

def forward49 : List (List Nat) := [[10,3,9],[10,3,10],[10,6,2],[10,6,4],[10,6,5],[10,6,6],[10,6,7],[10,8,4],[10,8,5],[10,8,6],[10,8,7],[10,8,8],[10,8,9]]

def forward50 : List (List Nat) := [[0,8,1],[0,8,9],[0,13,4],[0,13,5],[0,13,9],[0,13,10],[0,13,11],[0,13,12],[0,13,13],[0,13,14],[0,17,8],[0,17,10],[0,17,11],[0,17,12],[0,17,13],[0,17,14],[0,17,15],[0,17,16],[0,17,17],[0,17,18]]

def forward51 : List (List Nat) := [[6,4,3],[6,4,4],[6,4,5],[6,4,6],[6,4,7],[6,4,8],[6,4,9],[6,8,9],[6,8,10],[6,8,11],[6,8,12],[6,8,13],[6,8,14],[6,8,15],[6,8,16],[6,8,17],[6,8,18]]

def forward52 : List (List Nat) := [[13,8,6],[13,8,7],[13,8,8],[13,8,9],[13,8,10],[13,8,11],[13,8,12],[13,8,13],[13,8,14],[13,8,15],[13,8,16],[13,8,17],[13,8,18],[13,17,0],[13,17,1],[13,17,2],[13,17,3],[13,17,4],[13,17,5],[13,17,6],[13,17,7],[13,17,8],[13,17,9],[13,17,10],[13,17,11],[13,17,12],[13,17,13],[13,17,14],[13,17,15],[13,17,16],[13,17,17]]

def forward53 : List (List Nat) := [[12,7],[12,8],[12,9],[12,10],[12,11],[12,12],[12,13],[12,14],[12,15],[12,16],[12,17],[12,18]]

/-- Exact saved forward domains. Initial45/46 reuse the unchanged old lists. -/
def forwardDomain (s : Nat) : List (List Nat) :=
  match s with
  | 45 => domain45
  | 46 => domain46
  | 47 => forward47
  | 48 => forward48
  | 49 => forward49
  | 50 => forward50
  | 51 => forward51
  | 52 => forward52
  | 53 => forward53
  | _ => []

/-- Only retained source rows times binary carries are checked. The successor
is computed by the original observedNext and tested by the original checker. -/
def forwardStepCheck (s : Nat) : Bool :=
  (forwardDomain s).all fun Q =>
    (List.range 2).all fun c =>
      decide (partialEdgeB s Q (observedNext s Q c) c = true →
        observedNext s Q c ∈ profileDomain (s+1) →
        observedNext s Q c ∈ forwardDomain (s+1))

private theorem checked_forward45 : forwardStepCheck 45 = true := by decide +kernel

private theorem checked_forward46 : forwardStepCheck 46 = true := by decide +kernel

private theorem checked_forward47 : forwardStepCheck 47 = true := by decide +kernel

private theorem checked_forward48 : forwardStepCheck 48 = true := by decide +kernel

private theorem checked_forward49 : forwardStepCheck 49 = true := by decide +kernel

private theorem checked_forward50 : forwardStepCheck 50 = true := by decide +kernel

private theorem checked_forward51 : forwardStepCheck 51 = true := by decide +kernel

private theorem checked_forward52 : forwardStepCheck 52 = true := by decide +kernel

/-- The eight small transition checks, with no all-19^k source enumeration. -/
theorem forward_step_checked (s : Nat) (hs0 : 45 ≤ s) (hs1 : s ≤ 52) :
    forwardStepCheck s = true := by
  have hs : s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨
      s = 50 ∨ s = 51 ∨ s = 52 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_forward45
  · exact checked_forward46
  · exact checked_forward47
  · exact checked_forward48
  · exact checked_forward49
  · exact checked_forward50
  · exact checked_forward51
  · exact checked_forward52

/-- This is the output projection of the original partial checker. It repeats
only the elementary Boolean extraction used privately by PrefixWindow45;
no normalization or finite classification is reproved. -/
private theorem partial_edge_output_data (s : Nat) (Q Z : List Nat) (c : Nat)
    (h : partialEdgeB s Q Z c = true) :
    c ≤ 1 ∧ observedNext s Q c = Z := by
  have hh := h
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  refine ⟨hh.1.1.2, ?_⟩
  have hout := hh.2
  unfold observedNext
  by_cases ha : advance s = 1
  · simp only [if_pos ha, Bool.and_eq_true, decide_eq_true_eq] at hout ⊢
    exact hout.2
  · simp only [if_neg ha, decide_eq_true_eq] at hout ⊢
    exact hout

/-- One accepted actual prefix edge propagates saved forward membership.
The target's old backward membership is retained as an explicit premise. -/
theorem forward_next (s : Nat) (hs0 : 45 ≤ s) (hs1 : s ≤ 52)
    (Q Z : List Nat) (c : Nat)
    (hQ : Q ∈ forwardDomain s) (hZ : Z ∈ profileDomain (s+1))
    (h : partialEdgeB s Q Z c = true) :
    Z ∈ forwardDomain (s+1) := by
  obtain ⟨hc, hout⟩ := partial_edge_output_data s Q Z c h
  have hall := forward_step_checked s hs0 hs1
  unfold forwardStepCheck at hall
  have hrow := List.all_eq_true.mp hall Q hQ
  have hbit := List.all_eq_true.mp hrow c (List.mem_range.mpr (by omega))
  have himp :
      partialEdgeB s Q (observedNext s Q c) c = true →
      observedNext s Q c ∈ profileDomain (s+1) →
      observedNext s Q c ∈ forwardDomain (s+1) := of_decide_eq_true hbit
  rw [hout] at himp
  exact himp h hZ

private theorem forward_width_step (s : Nat) (hs0 : 45 ≤ s) (hs1 : s ≤ 52) :
    0 < profileWidth s ∧ profileWidth s ≤ 4 ∧
      profileWidth (s+1) = profileWidth s - advance s := by
  have hs : s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨
      s = 50 ∨ s = 51 ∨ s = 52 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Simultaneous forward memberships on one independently indexed actual lap. -/
def ForwardOffsetProfile (rows : List (List Nat)) (b : Nat) : Prop :=
  ∀ s, 45 ≤ s → s ≤ 53 →
    (rows.getD (b+s) []).take (profileWidth s) ∈ forwardDomain s

/-- Forward induction reuses the old complete backward profile and each
actual edge's own omitted-suffix carry. No row or scalar period is imposed. -/
theorem caps_offset_forward_profile (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) : ForwardOffsetProfile rows b := by
  have hback := caps_offset_profile width rows hw hc b hb
  have hreach : ∀ n, n ≤ 8 →
      (rows.getD (b+(45+n)) []).take (profileWidth (45+n)) ∈
        forwardDomain (45+n) := by
    intro n
    induction n with
    | zero =>
        intro hn
        exact hback.phase45
    | succ n ih =>
        intro hn
        have hs0 : 45 ≤ 45+n := by omega
        have hs1 : 45+n ≤ 52 := by omega
        obtain ⟨hk0, hk4, hstep⟩ := forward_width_step (45+n) hs0 hs1
        have he := caps_window_partial_edge width rows hc b hb
          (45+n) (by omega) (profileWidth (45+n)) hk0 (by omega)
        rw [← hstep] at he
        have hz := OffsetProfile.at_phase rows b hback (45+n+1)
          (by omega) (by omega)
        have hf := forward_next (45+n) hs0 hs1 _ _ _
          (ih (by omega)) hz he
        simpa only [Nat.add_assoc] using hf
  intro s hs0 hs1
  have h := hreach (s-45) (by omega)
  have heq : 45+(s-45) = s := by omega
  simpa only [heq] using h

/-- Every original actual row in the three windows has its smaller forward
prefix. Only the known domain lookup is reduced modulo80. -/
theorem caps_phase_forward_window (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (t : Nat)
    (ht : t < 240) (hs0 : 45 ≤ t % 80) (hs1 : t % 80 ≤ 53) :
    (rows.getD t []).take (profileWidth (t % 80)) ∈
      forwardDomain (t % 80) := by
  let b := 80 * (t / 80)
  have hb : b = 0 ∨ b = 80 ∨ b = 160 := by
    dsimp only [b]
    omega
  have heq : b + t % 80 = t := by
    dsimp only [b]
    exact Nat.div_add_mod t 80
  have h := caps_offset_forward_profile width rows hw hc b hb
    (t % 80) hs0 hs1
  simpa only [heq] using h

/-- Counts of the preserved saved lists, not a new discovery or census. -/
theorem forward_domain_counts :
    (List.range 9).map (fun i => (forwardDomain (45+i)).length) =
      [106,66,26,39,13,20,17,31,12] := by decide +kernel

#print axioms forward_step_checked
#print axioms forward_next
#print axioms caps_offset_forward_profile
#print axioms caps_phase_forward_window
#print axioms forward_domain_counts
end W20ScalarT240.PrefixWindow45
