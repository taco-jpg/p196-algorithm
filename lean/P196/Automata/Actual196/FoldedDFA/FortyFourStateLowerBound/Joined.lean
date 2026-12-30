import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Split

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def expandedSet : List P := [11,0] :: [11,0,15] :: anchors
def omitOne (q : P) := expandedSet.filter (fun v => v != q)

theorem choose42 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ u ∈ ([[11,0],[11,0,15]] : List P), List.Pairwise (sep M) (u :: anchors) := by
  have hp := separated M hc hs hseed
  by_cases h : M.run M.start [11,0] = M.run M.start [6,14,14,10,11,16]
  · refine ⟨[11,0,15], by simp, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
    intro b hb
    by_cases h2 : exceptB b = true
    · have h3 := extraSep2 M hc hs hseed b (List.mem_filter.mpr ⟨hb, h2⟩)
      have he : M.run M.start [11,0,15] = M.run M.start [6,14,14,10,11,16,15] :=
        congrArg (fun z => M.step z 15) h
      unfold sep
      rw [he]
      exact h3
    · exact extraSep1 M hc hs hseed b (List.mem_filter.mpr ⟨hb, by simp [h2]⟩)
  · refine ⟨[11,0], by simp, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
    intro b hb
    by_cases h2 : b = [6,14,14,10,11,16]
    · subst b
      exact h
    · exact extraSep0 M hc hs hseed b
        (List.mem_filter.mpr ⟨hb, by simp [exceptA, h2]⟩)

theorem mustCoincide {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlt : N < 43) (p q : P)
    (hrow : ∀ b ∈ omitOne q, sep M p b) :
    M.run M.start p = M.run M.start q := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨u, hu, hup⟩ := choose42 M hc hs hseed
  have he : ∀ b ∈ (u :: anchors), sep M p b := by
    intro b hb
    by_cases h : b = q
    · subst b
      exact hne
    have hbu : b ∈ expandedSet := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hb
      simp only [expandedSet, List.mem_cons]
      rcases hb with rfl | hm
      · exact hu.imp_right (fun k => Or.inl k)
      · exact Or.inr (Or.inr hm)
    exact hrow b (List.mem_filter.mpr ⟨hbu, by simp [h]⟩)
  have h43 : 43 ≤ N :=
    size_bound M (p :: u :: anchors) (List.pairwise_cons.mpr ⟨he, hup⟩)
  exact Nat.not_le.mpr hlt h43

def extended : List Word := [⟨[15], some 16⟩,⟨[6,13], none⟩,⟨[13,7], none⟩,⟨[4,11], some 14⟩,⟨[9,3], some 10⟩,⟨[18,7], some 0⟩,⟨[9,16,7], none⟩,⟨[10,6,14], some 14⟩,⟨[1,7,11,10], none⟩,⟨[2,15,3,2], none⟩,⟨[5,10,7,4], none⟩,⟨[11,0,15,8], none⟩,⟨[2,2,6,14], some 16⟩,⟨[4,4,13,9], some 14⟩,⟨[8,9,7,0], some 10⟩,⟨[16,18,14,1], some 0⟩,⟨[7,16,14,6,1], none⟩,⟨[15,13,9,13,2], none⟩,⟨[6,10,4,4,6], some 4⟩,⟨[13,0,9,8,12], some 8⟩,⟨[4,4,9,17,11,11], none⟩,⟨[8,9,9,15,4,4], none⟩,⟨[17,9,9,10,9,8], none⟩,⟨[8,8,0,1,0,18], some 16⟩,⟨[16,16,0,2,1,17], some 14⟩,⟨[7,14,7,2,3,9,13], none⟩,⟨[15,8,15,4,7,9,7], none⟩,⟨[6,14,14,10,11,16,16], some 14⟩,⟨[13,9,10,2,4,14,14], some 10⟩,⟨[4,4,1,3,6,9,10,6], none⟩,⟨[8,8,2,6,13,9,0,13], none⟩,⟨[16,16,4,13,6,9,2,7], none⟩,⟨[7,14,11,8,10,15,11,9], some 14⟩,⟨[15,9,3,18,1,12,4,0], some 10⟩,⟨[6,5,13,12,10,4,7,4,1], none⟩,⟨[12,11,7,6,1,9,14,8,2], none⟩,⟨[3,5,9,13,7,11,4,13,10], some 4⟩,⟨[6,11,9,6,16,2,10,7,1], some 10⟩,⟨[13,2,9,14,12,6,0,15,3], some 0⟩,⟨[4,6,12,4,8,9,6,6,9,3], none⟩,⟨[8,13,4,9,16,18,12,12,18,6], none⟩,⟨[17,6,10,9,13,18,6,6,17,13], none⟩,⟨[8,14,7,1,4,13,15,12,14,12], some 8⟩,⟨[17,8,15,2,9,7,12,6,10,5], some 18⟩,⟨[8,16,14,8,11,16,10,9,7,6,14], none⟩,⟨[17,13,9,18,3,14,1,9,15,13,9], none⟩,⟨[8,12,4,9,12,8,6,11,5,10,4], some 0⟩,⟨[17,4,10,9,4,17,13,2,12,0,9], some 0⟩]

theorem extended_ok : checkForwardChain ⟨[7], some 18⟩ extended = true := by decide +kernel
theorem extended_accepted {N : Nat} (M : DFA N) (hc : Closed M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ w ∈ (⟨[7], some 18⟩ : Word) :: extended, M.accepts w :=
  forwardChain_accepted M hc _ _ extended_ok hseed

def joint_m : List Trace := [
  (⟨[11,0,15,8], none⟩, [.r ⟨[15,8], none⟩,.f ⟨[3,9,14], some 16⟩,.f ⟨[7,9,9], some 14⟩,.f ⟨[15,9,9], some 8⟩,.f ⟨[6,5,9,18], none⟩,.f ⟨[12,11,9,17], none⟩,.l ⟨[11,9,17], none⟩,.f ⟨[2,2,2,2,8], some 16⟩,.f ⟨[4,4,4,4,17], some 12⟩,.f ⟨[8,8,8,9,15], some 6⟩,.f ⟨[16,16,17,9,10], some 14⟩,.f ⟨[7,14,15,8,1,6], none⟩,.f ⟨[15,9,11,17,2,12], none⟩,.f ⟨[6,6,2,10,10,5], some 6⟩,.f ⟨[12,12,5,1,1,11], some 12⟩,.f ⟨[3,6,8,6,2,3,5], none⟩]),
  (⟨[11,0,15,8], none⟩, [.r ⟨[8], none⟩,.f ⟨[3,11], some 16⟩,.f ⟨[7,3], some 14⟩,.f ⟨[14,7], some 8⟩,.f ⟨[5,12,15], none⟩,.f ⟨[11,5,12], none⟩,.f ⟨[2,7,8], some 6⟩]),
  (⟨[4,11], some 14⟩, [.r ⟨[4,11], some 14⟩,.f ⟨[3,7,6,7], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[7,11,10], none⟩,.f ⟨[3,10,9,3], some 2⟩,.f ⟨[7,0,9,7], some 4⟩]),
  (⟨[2,15,3,2], none⟩, [.r ⟨[15,3,2], none⟩,.f ⟨[3,9,9,5], some 4⟩]),
  (⟨[3,5,9,13,7,11,4,13,10], some 4⟩, [.r ⟨[5,9,13,7,11,4,13,10], some 4⟩,.f ⟨[3,8,15,3,11,9,6,8,5,5], none⟩,.r ⟨[8,15,3,11,9,6,8,5,5], none⟩,.f ⟨[3,11,14,9,5,1,16,14,13,10], some 10⟩,.r ⟨[11,14,9,5,1,16,14,13,10], some 10⟩,.f ⟨[3,5,7,4,15,6,8,12,9,5,2], none⟩,.f ⟨[6,10,14,9,10,13,17,4,9,11,4], none⟩,.f ⟨[13,1,10,0,2,8,15,10,9,2,9], none⟩,.f ⟨[4,5,2,1,2,10,14,7,0,12,11], some 18⟩,.f ⟨[8,10,4,2,5,1,9,15,1,5,4], some 18⟩,.f ⟨[17,0,9,4,10,3,9,10,3,10,9], some 16⟩,.f ⟨[8,8,9,13,5,4,13,0,4,4,1,7], none⟩,.f ⟨[16,17,9,6,11,9,6,1,8,8,2,14], none⟩,.f ⟨[7,15,7,16,8,1,16,7,9,16,10,7], some 10⟩,.f ⟨[15,10,16,12,17,3,12,16,9,13,1,16], some 0⟩,.f ⟨[6,7,8,10,11,11,6,10,7,4,5,8,7], none⟩,.f ⟨[12,14,17,1,4,3,14,0,15,8,10,16,14], none⟩,.l ⟨[14,17,1,4,3,14,0,15,8,10,16,14], none⟩,.f ⟨[7,9,15,3,8,7,8,2,10,18,1,14,10], none⟩,.f ⟨[15,9,10,7,16,14,16,5,1,17,4,9,2], none⟩,.f ⟨[6,6,1,8,14,12,12,12,6,9,12,13,11], some 4⟩,.f ⟨[12,12,2,17,9,6,6,5,14,9,5,8,3], some 10⟩,.f ⟨[3,6,5,10,7,16,12,11,10,4,15,13,11,4], none⟩,.r ⟨[6,5,10,7,16,12,11,10,4,15,13,11,4], none⟩,.f ⟨[3,9,11,6,8,14,10,5,3,5,10,10,6,6], some 8⟩,.r ⟨[9,11,6,8,14,10,5,3,5,10,10,6,6], some 8⟩,.f ⟨[3,3,2,8,14,13,6,6,8,8,6,2,7,12,14], none⟩,.f ⟨[6,6,4,17,9,7,13,12,16,16,12,4,15,5,10], none⟩,.f ⟨[12,12,9,14,9,16,7,6,14,14,5,10,10,12,1], none⟩,.f ⟨[3,6,3,5,5,7,14,13,11,10,10,6,2,4,4], some 2⟩,.r ⟨[6,3,5,5,7,14,13,11,10,10,6,2,4,4], some 2⟩,.f ⟨[3,9,9,8,10,12,12,9,6,3,2,7,8,6,8,6], none⟩,.r ⟨[9,9,8,10,12,12,9,6,3,2,7,8,6,8,6], none⟩,.f ⟨[3,2,9,18,9,4,6,2,16,9,5,9,15,14,14,14], some 12⟩,.f ⟨[6,5,9,16,9,9,12,5,12,9,12,9,11,10,10,10], some 6⟩,.f ⟨[12,11,9,13,0,0,5,12,5,0,6,0,4,2,2,1], some 14⟩,.f ⟨[3,5,2,4,4,0,5,8,8,5,6,6,4,6,4,3,6], none⟩]),
  (⟨[4,11], some 14⟩, [.r ⟨[11], some 14⟩,.f ⟨[3,5,7], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[10,7,4], none⟩,.f ⟨[3,4,8,11], some 8⟩,.f ⟨[6,8,17,2], some 18⟩,.f ⟨[12,17,14,6], some 16⟩,.f ⟨[3,11,13,11,13], none⟩,.f ⟨[7,3,8,4,8], none⟩]),
  (⟨[6,13], none⟩, [.r ⟨[13], none⟩,.f ⟨[3,7], some 8⟩]),
  (⟨[7], some 18⟩, [.r ⟨[], some 18⟩,.f ⟨[3,12], none⟩,.f ⟨[7,5], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[9,7,0], some 10⟩,.f ⟨[3,2,17,7,1], none⟩,.f ⟨[6,5,14,15,2], none⟩,.f ⟨[12,11,9,11,5], none⟩,.l ⟨[11,9,11,5], none⟩,.f ⟨[17,3,0,3,11], none⟩,.f ⟨[8,11,3,3,5], some 4⟩,.r ⟨[11,3,3,5], some 4⟩,.f ⟨[3,5,5,6,8,9], none⟩]),
  (⟨[9,3], some 10⟩, [.r ⟨[3], some 10⟩,.f ⟨[3,6,4], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[6,14], some 14⟩,.f ⟨[3,9,11,10], none⟩,.f ⟨[7,9,3,2], none⟩]),
  (⟨[13,7], none⟩, [.r ⟨[7], none⟩,.f ⟨[3,10], some 14⟩,.f ⟨[7,1], some 10⟩,.f ⟨[14,3], some 0⟩,.f ⟨[5,8,3], none⟩]),
  (⟨[15,13,9,13,2], none⟩, [.r ⟨[13,9,13,2], none⟩,.f ⟨[3,7,4,4,6], some 4⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[18,14,1], some 0⟩,.f ⟨[3,12,14,6,1], none⟩,.f ⟨[7,5,9,13,2], none⟩,.f ⟨[14,11,9,6,5], none⟩,.f ⟨[5,7,1,16,11], some 10⟩,.f ⟨[10,14,3,13,4], some 2⟩,.f ⟨[1,6,8,7,8,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,9,10,9,8], none⟩,.f ⟨[3,3,0,1,0,18], some 16⟩,.f ⟨[6,6,0,2,1,17], some 14⟩,.f ⟨[12,12,0,4,3,15], some 10⟩,.f ⟨[3,6,3,4,7,9,7], none⟩]),
  (⟨[18,7], some 0⟩, [.r ⟨[7], some 0⟩,.f ⟨[3,10,7], none⟩,.f ⟨[7,0,15], none⟩,.f ⟨[14,1,11], none⟩,.f ⟨[5,6,3], some 4⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[11,10], none⟩,.f ⟨[3,5,3], some 2⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[6,14], some 16⟩,.f ⟨[3,9,11,12], none⟩,.f ⟨[7,9,3,6], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[13,9], some 14⟩,.f ⟨[3,7,4,5], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,4,6], some 4⟩,.f ⟨[3,7,8,10,10], none⟩,.f ⟨[6,14,17,1,2], none⟩,.f ⟨[13,9,15,3,4], none⟩,.f ⟨[4,4,6,9,7], some 8⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[7,0], some 10⟩,.f ⟨[3,10,7,1], none⟩,.f ⟨[7,0,15,2], none⟩,.f ⟨[14,1,10,5], none⟩,.f ⟨[5,6,2,6], some 10⟩,.f ⟨[10,12,4,13], some 0⟩,.f ⟨[1,4,7,8,4], none⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩,.f ⟨[3,10], some 14⟩,.f ⟨[7,1], some 10⟩,.f ⟨[14,3], some 0⟩,.f ⟨[5,8,3], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[14], some 14⟩,.f ⟨[3,8,10], none⟩,.f ⟨[6,17,1], none⟩,.f ⟨[13,14,3], none⟩,.f ⟨[4,9,8], some 6⟩]),
  (⟨[13,0,9,8,12], some 8⟩, [.r ⟨[9,8,12], some 8⟩,.f ⟨[3,2,18,11,11], none⟩,.f ⟨[6,5,17,4,4], none⟩,.f ⟨[12,11,14,9,8], none⟩,.f ⟨[3,5,7,4,18], some 16⟩,.f ⟨[6,10,14,9,17], some 14⟩,.f ⟨[13,1,10,0,16], some 10⟩,.f ⟨[4,5,2,1,7,8], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[10], none⟩,.f ⟨[3,4], some 2⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[14], some 16⟩,.f ⟨[3,8,12], none⟩,.f ⟨[6,17,5], none⟩,.f ⟨[13,14,11], none⟩,.f ⟨[4,9,7], some 4⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[9], some 14⟩,.f ⟨[3,3,5], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩,.f ⟨[3,7], some 8⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩,.f ⟨[3,7,10,10], none⟩,.f ⟨[6,15,1,2], none⟩,.f ⟨[13,10,3,4], none⟩,.f ⟨[4,5,4,7], some 8⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩,.f ⟨[3,9,7], some 2⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩,.f ⟨[3,3,1], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩,.f ⟨[3,4,1], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[], some 14⟩,.f ⟨[3,8], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩,.f ⟨[3,4], some 2⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩,.f ⟨[3,4], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩,.f ⟨[3,7,8], some 8⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩,.f ⟨[3,3], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩,.f ⟨[3,2,18], some 16⟩,.f ⟨[6,5,17], some 14⟩,.f ⟨[12,11,15], some 10⟩,.f ⟨[3,5,8,7], none⟩]),
  (⟨[6,14,14,10,11,16,16], some 14⟩, [.r ⟨[16], some 14⟩,.f ⟨[3,10,12], none⟩,.f ⟨[7,1,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩,.f ⟨[3], some 6⟩])]
theorem checked_m :
    testRow (⟨[7], some 18⟩ :: extended) [12] (omitOne [15,8,15]) joint_m = true := by
  decide +kernel
theorem force_m {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) (hlt : N < 43) :
    M.run M.start [12] = M.run M.start [15,8,15] :=
  mustCoincide M hc hs hseed hlt _ _
    (row_sound M hc hs _ (extended_accepted M hc hseed) _ _ _ checked_m)

def joint_fc : List Trace := [
  (⟨[11,0,15,8], none⟩, [.r ⟨[15,8], none⟩,.f ⟨[10,5,10,17], none⟩,.f ⟨[1,6,6,9], some 16⟩,.f ⟨[2,12,13,9], some 12⟩,.f ⟨[5,5,8,0], some 6⟩]),
  (⟨[11,0,15,8], none⟩, [.r ⟨[8], none⟩]),
  (⟨[15], some 16⟩, [.r ⟨[15], some 16⟩,.f ⟨[10,5,11], some 14⟩,.f ⟨[1,6,7,7], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[7,11,10], none⟩,.f ⟨[10,4,15,3,2], none⟩,.f ⟨[1,5,10,9,5], some 4⟩,.r ⟨[5,10,9,5], some 4⟩,.f ⟨[10,4,11,0,9,11], some 8⟩,.f ⟨[1,5,6,2,10,1,10], none⟩,.r ⟨[5,6,2,10,1,10], none⟩,.f ⟨[10,4,10,12,5,0,4,1], none⟩,.f ⟨[1,5,5,4,8,5,4,5], some 2⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[2,6,14], some 16⟩,.f ⟨[10,4,4,13,9], some 14⟩,.f ⟨[1,5,8,8,4,5], none⟩]),
  (⟨[4,11], some 14⟩, [.r ⟨[11], some 14⟩,.f ⟨[10,5,3], some 10⟩,.f ⟨[1,6,8,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[10,7,4], none⟩,.r ⟨[2,10,7,4], none⟩,.f ⟨[10,4,5,0,15,8], none⟩,.f ⟨[1,5,9,5,6,14], some 16⟩,.f ⟨[2,10,18,10,13,9], some 14⟩,.f ⟨[5,1,18,2,8,0], some 10⟩,.r ⟨[1,18,2,8,0], some 10⟩,.r ⟨[2,1,18,2,8,0], some 10⟩,.f ⟨[10,4,4,3,16,5,16,1], some 0⟩,.f ⟨[1,5,8,7,10,12,12,8,1], none⟩,.f ⟨[2,10,16,15,1,6,5,17,2], none⟩,.f ⟨[5,1,14,11,3,12,11,14,5], none⟩,.f ⟨[10,3,9,3,8,5,4,9,11], none⟩,.f ⟨[1,4,12,12,11,13,9,14,1], some 4⟩,.f ⟨[2,9,5,6,4,8,0,9,3], some 8⟩]),
  (⟨[6,13], none⟩, [.r ⟨[13], none⟩,.f ⟨[10,5,7], none⟩,.f ⟨[1,6,12], some 14⟩,.f ⟨[2,13,5], some 10⟩,.f ⟨[5,6,12], some 0⟩,.f ⟨[10,13,4], some 2⟩,.f ⟨[1,5,8,6], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[16,14,6,1], none⟩,.f ⟨[10,5,13,9,13,2], none⟩,.f ⟨[1,6,9,4,4,6], some 4⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[9,7,0], some 10⟩,.f ⟨[10,4,18,14,1], some 0⟩,.f ⟨[1,5,13,14,6,1], none⟩,.f ⟨[2,11,7,9,13,2], none⟩,.f ⟨[5,2,16,9,6,5], none⟩,.f ⟨[10,5,12,9,13,10], none⟩,.f ⟨[1,6,8,3,4,5], some 2⟩]),
  (⟨[9,3], some 10⟩, [.r ⟨[3], some 10⟩,.f ⟨[10,4,7], some 0⟩,.f ⟨[1,5,11,7], none⟩,.f ⟨[2,11,2,15], none⟩,.f ⟨[5,2,6,11], none⟩,.f ⟨[10,4,13,3], none⟩,.f ⟨[1,5,8,7], some 6⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[6,14], some 14⟩,.f ⟨[10,4,13,9], some 10⟩,.f ⟨[1,5,8,4,1], none⟩]),
  (⟨[13,7], none⟩, [.r ⟨[7], none⟩]),
  (⟨[15], some 16⟩, [.r ⟨[], some 16⟩,.f ⟨[10,5], some 12⟩,.f ⟨[1,6,8], none⟩]),
  (⟨[16,16,0,2,1,17], some 14⟩, [.r ⟨[16,0,2,1,17], some 14⟩,.f ⟨[10,5,12,1,4,3,15], some 10⟩,.f ⟨[1,6,8,4,5,7,9,7], none⟩]),
  (⟨[17,4,10,9,4,17,13,2,12,0,9], some 0⟩, [.r ⟨[4,10,9,4,17,13,2,12,0,9], some 0⟩,.f ⟨[10,4,9,0,9,10,15,7,6,4,1,18], some 0⟩,.f ⟨[1,5,13,9,10,0,7,13,13,10,5,10,9], none⟩,.f ⟨[2,11,7,0,1,1,15,7,8,1,12,1,0], none⟩,.f ⟨[5,2,15,0,2,3,10,15,16,3,4,3,0], none⟩,.l ⟨[15,0,2,3,10,15,16,3,4,3,0], none⟩,.f ⟨[8,14,6,2,5,4,7,13,10,7,7,3], some 0⟩,.f ⟨[17,8,13,4,10,8,15,7,1,15,14,6], some 0⟩,.f ⟨[8,16,12,8,5,9,14,13,8,7,11,11,6], none⟩,.f ⟨[17,13,5,17,11,9,9,7,17,15,3,3,13], none⟩,.r ⟨[13,5,17,11,9,9,7,17,15,3,3,13], none⟩,.f ⟨[10,5,6,12,15,3,9,9,16,15,11,7,7,7], none⟩,.f ⟨[1,6,11,9,9,9,13,9,6,13,8,9,14,14], some 14⟩,.f ⟨[2,13,3,0,0,0,7,9,14,6,18,9,9,10], some 10⟩,.f ⟨[5,6,7,0,0,0,15,9,8,14,17,0,0,2], some 2⟩,.f ⟨[10,12,14,0,0,1,10,9,18,9,15,1,0,4], some 4⟩,.f ⟨[1,4,8,5,0,1,2,1,9,9,6,7,1,4,8], none⟩]),
  (⟨[18,7], some 0⟩, [.r ⟨[7], some 0⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[11,10], none⟩,.f ⟨[10,5,3,2], none⟩,.f ⟨[1,6,8,5], some 4⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[6,14], some 16⟩,.f ⟨[10,4,13,9], some 14⟩,.f ⟨[1,5,8,4,5], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[13,9], some 14⟩,.f ⟨[10,5,7,0], some 10⟩,.f ⟨[1,6,12,7,1], none⟩,.f ⟨[2,13,4,15,2], none⟩,.f ⟨[5,6,10,10,5], none⟩,.f ⟨[10,13,1,1,11], none⟩,.f ⟨[1,5,5,2,3], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,4,6], some 4⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[7,0], some 10⟩,.f ⟨[10,4,14,1], some 0⟩,.f ⟨[1,5,9,6,1], none⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[14], some 14⟩,.f ⟨[10,5,9], some 10⟩,.f ⟨[1,6,15,0], none⟩,.f ⟨[2,13,10,1], none⟩,.f ⟨[5,7,1,3], none⟩]),
  (⟨[13,0,9,8,12], some 8⟩, [.r ⟨[9,8,12], some 8⟩,.f ⟨[10,4,18,17,4], some 18⟩,.f ⟨[1,5,13,17,12,13], none⟩,.f ⟨[2,11,7,16,6,8], none⟩,.f ⟨[5,2,16,12,13,16], none⟩,.l ⟨[16,12,13,16], none⟩,.f ⟨[4,4,7,10,7,11], some 14⟩,.f ⟨[8,8,15,0,16,3], some 10⟩,.f ⟨[16,17,10,2,12,8], some 0⟩,.f ⟨[7,15,9,3,5,11,8], none⟩,.f ⟨[15,10,9,7,11,2,17], none⟩,.f ⟨[6,7,0,17,9,4,10], some 16⟩,.f ⟨[12,14,1,14,9,10,1], some 14⟩,.f ⟨[3,8,6,6,5,1,2,6], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[10], none⟩,.f ⟨[10,5,1], none⟩,.f ⟨[1,6,6], some 2⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[14], some 16⟩,.f ⟨[10,5,9], some 14⟩,.f ⟨[1,6,15,4], none⟩,.f ⟨[2,13,10,9], none⟩,.f ⟨[5,7,2,0], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[9], some 14⟩,.f ⟨[10,5,9], some 8⟩,.f ⟨[1,6,14,17], none⟩,.f ⟨[2,13,9,16], none⟩,.f ⟨[5,7,0,14], none⟩,.f ⟨[10,14,1,9], none⟩,.f ⟨[1,6,6,10], some 18⟩,.f ⟨[2,12,13,1], some 18⟩,.f ⟨[5,5,7,4], some 16⟩,.f ⟨[10,10,14,9], some 12⟩,.f ⟨[1,2,6,5,3], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩,.f ⟨[10,4,1], some 0⟩,.f ⟨[1,5,5,1], none⟩]),
  (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[4,7,9,7], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[], some 14⟩,.f ⟨[10,5], some 8⟩,.f ⟨[1,6,13], none⟩,.f ⟨[2,13,7], none⟩,.f ⟨[5,6,15], none⟩,.f ⟨[10,13,11], none⟩,.f ⟨[1,5,6], some 4⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩,.f ⟨[10,5], some 0⟩,.f ⟨[1,6,5], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩]),
  (⟨[6,14,14,10,11,16,16], some 14⟩, [.r ⟨[16], some 14⟩,.f ⟨[10,5,13], some 10⟩,.f ⟨[1,6,9,5], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩])]
theorem checked_fc :
    testRow (⟨[7], some 18⟩ :: extended) [5,2] (omitOne [3]) joint_fc = true := by
  decide +kernel
theorem force_fc {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) (hlt : N < 43) :
    M.run M.start [5,2] = M.run M.start [3] :=
  mustCoincide M hc hs hseed hlt _ _
    (row_sound M hc hs _ (extended_accepted M hc hseed) _ _ _ checked_fc)

def finalMoves : List Move := [.r ⟨[7,11,16,16], some 14⟩,.f ⟨[10,4,15,3,14,14], some 10⟩,.f ⟨[1,5,10,9,8,10,6], none⟩,.f ⟨[2,11,0,9,18,0,13], none⟩,.f ⟨[5,2,2,9,16,2,7], none⟩,.f ⟨[10,4,5,9,12,5,14], none⟩,.f ⟨[1,5,9,15,2,8,10], some 10⟩,.f ⟨[2,11,9,10,5,17,1], some 2⟩,.f ⟨[5,3,0,1,12,14,3], some 4⟩,.f ⟨[10,6,0,3,5,9,7], some 8⟩,.f ⟨[1,7,6,3,8,14,16,15], none⟩,.f ⟨[2,14,12,6,17,9,14,12], none⟩,.f ⟨[5,9,5,14,15,0,10,6], none⟩,.f ⟨[10,18,11,9,11,2,0,13], none⟩,.f ⟨[1,10,11,2,2,4,2,4], some 8⟩,.f ⟨[3,1,3,5,4,8,4,8], some 16⟩,.f ⟨[6,2,6,10,8,16,8,17], some 12⟩,.f ⟨[12,4,13,0,18,12,18,15], some 6⟩,.f ⟨[3,7,8,4,9,12,12,15,12], none⟩,.f ⟨[6,14,16,9,9,5,6,12,6], none⟩,.f ⟨[13,9,13,9,9,11,13,4,13], none⟩,.f ⟨[4,4,4,4,0,2,6,8,8], some 8⟩]
theorem final_checked : test [5,2] [3] ⟨[3,7,11,16,16], some 14⟩ finalMoves = true := by decide +kernel

/-- Two otherwise possible identifications contradict safety when used together. -/
theorem any_actual196_invariant_needs_43_states {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) : 43 ≤ N := by
  apply Nat.le_of_not_lt
  intro hlt
  have hm := force_m M hc hs hseed hlt
  have hf := force_fc M hc hs hseed hlt
  have h1 : M.accepts ⟨[15,8,15,4,7,9,7], none⟩ :=
    extended_accepted M hc hseed _ (by decide +kernel)
  have h2 : M.accepts ⟨[12,4,7,9,7], none⟩ :=
    splice M ⟨[4,7,9,7], none⟩ hm.symm h1
  have h3 : M.accepts ⟨[3,7,11,16,16], some 14⟩ := by
    have hr : Ready ⟨[12,4,7,9,7], none⟩ := by decide +kernel
    have hv : stepWord ⟨[12,4,7,9,7], none⟩ = ⟨[3,7,11,16,16], some 14⟩ := by decide +kernel
    rw [← hv]
    exact ready_step_accepted M hc hr h2
  exact test_sound M hc hs _ _ _ _ final_checked h3 hf
#print axioms any_actual196_invariant_needs_43_states

end Fusion196
