import P196.W20ScalarT240.Terminal53B13BackFinite
import P196.W20ScalarT240.Terminal53C4Back

/-!
Actual-row backward bridge for the remaining B13 branch.
Both fourth3 and fourth12 at50 remain, with correlated actual49 rows.
Private list/cap adapters are attributed copies from Terminal48Back50adf6dc.
No lower bound is inferred from the unverified forward Fourth53 proposal.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53B13Back
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
open PrefixWindow45.Terminal53
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

/-- Necessary history of the same original rows, never a realizability claim. -/
def History (rows : List (List Nat)) (b : Nat) : Prop :=
  let Q (s : Nat) := rows.getD (b+s) []
  (Q 51).take 4=[6,8,11,6] ∧ highCarry (b+51) (Q 51) 4=0 ∧
    (((Q 50).take 4=[0,17,12,3] ∧ (Q 49).take 4=[10,8,6,1] ∧
        highCarry (b+49) (Q 49) 4=1) ∨
     ((Q 50).take 4=[0,17,12,12] ∧ (Q 49).take 4=[10,8,6,6] ∧
        highCarry (b+49) (Q 49) 4=0))

/-- Original source52 prefix B13 has both earlier alternatives. -/
theorem caps_phase52_b13_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h52 : (rows.getD (b+52) []).take 4=[13,17,2,13]) :
    History rows b := by
  have hw5 := caps_width_five width rows hc
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s : Nat) := highCarry (b+s) (Q s) 4
  have hlen (s : Nat) (hs : s≤51) : 4 ≤ (Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length=width at hl
    omega
  have p4 (s : Nat) (hs : s≤51) :
      (Q s).take 4=(Q s).take 3++[(Q s).getD 3 0] :=
    take_succ_getD (Q s) 3 (by have := hlen s hs; omega)
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  change (Q 52).take 4=[13,17,2,13] at h52
  have e51 := caps_window_partial_edge width rows hc b hb 51 (by decide)
    4 (by decide) (by omega)
  change partialEdgeB 51 ((Q 51).take 4) ((Q 52).take 4) (c 51)=true at e51
  rw [p4 51 (by decide),h52] at e51
  have g51 := partial_bounds 51 _ _ _ e51
  obtain ⟨hq51,hx51,hc51⟩ := phase51_b13_predecessor
    ((Q 51).take 3) [13,17,2,13] ((Q 51).getD 3 0) (c 51)
    (profile 51 (by decide) (by decide))
    (g51.1 _ (by simp)) g51.2 e51 (by decide) (by decide) (by decide)
  have h51four : (Q 51).take 4=[6,8,11,6] := by
    rw [p4 51 (by decide),hq51,hx51] <;> rfl
  have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
    4 (by decide) (by omega)
  change partialEdgeB 50 ((Q 50).take 4) ((Q 51).take 4) (c 50)=true at e50
  rw [p4 50 (by decide),h51four] at e50
  have g50 := partial_bounds 50 _ _ _ e50
  obtain ⟨hq50,hx50⟩ := phase50_b13_predecessor
    ((Q 50).take 3) [6,8,11,6] ((Q 50).getD 3 0) (c 50)
    (profile 50 (by decide) (by decide))
    (g50.1 _ (by simp)) g50.2 e50 (by decide) (by decide)
  have h50four : (Q 50).take 4=[0,17,12,3] ∨
      (Q 50).take 4=[0,17,12,12] := by
    rcases hx50 with hx | hx
    · exact Or.inl (by rw [p4 50 (by decide),hq50,hx] <;> rfl)
    · exact Or.inr (by rw [p4 50 (by decide),hq50,hx] <;> rfl)
  have hd50 : ((Q 50).take 4).getD 1 0=17 ∧
      ((Q 50).take 4).getD 2 0=12 ∧
      (((Q 50).take 4).getD 3 0=3 ∨ ((Q 50).take 4).getD 3 0=12) := by
    rcases h50four with hp | hp <;> rw [hp] <;> decide
  have e49 := caps_window_partial_edge width rows hc b hb 49 (by decide)
    4 (by decide) (by omega)
  change partialEdgeB 49 ((Q 49).take 4) ((Q 50).take 4) (c 49)=true at e49
  rw [p4 49 (by decide)] at e49
  have g49 := partial_bounds 49 _ _ _ e49
  obtain ⟨hq49,hbranch⟩ := phase49_b13_predecessor
    ((Q 49).take 3) ((Q 50).take 4) ((Q 49).getD 3 0) (c 49)
    (profile 49 (by decide) (by decide))
    (g49.1 _ (by simp)) g49.2 e49 hd50.1 hd50.2.1 hd50.2.2
  change (Q 51).take 4=[6,8,11,6] ∧ c 51=0 ∧
    (((Q 50).take 4=[0,17,12,3] ∧ (Q 49).take 4=[10,8,6,1] ∧ c 49=1) ∨
     ((Q 50).take 4=[0,17,12,12] ∧ (Q 49).take 4=[10,8,6,6] ∧ c 49=0))
  refine ⟨h51four,hc51,?_⟩
  rcases hbranch with ⟨hx,hc49,htarget⟩ | ⟨hx,hc49,htarget⟩
  · have hx50' : (Q 50).getD 3 0=3 := by
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by decide : 3<4)] using htarget
    exact Or.inl ⟨by rw [p4 50 (by decide),hq50,hx50'] <;> rfl,
      by rw [p4 49 (by decide),hq49,hx] <;> rfl,hc49⟩
  · have hx50' : (Q 50).getD 3 0=12 := by
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by decide : 3<4)] using htarget
    exact Or.inr ⟨by rw [p4 50 (by decide),hq50,hx50'] <;> rfl,
      by rw [p4 49 (by decide),hq49,hx] <;> rfl,hc49⟩

/-- Apply the complete bridge to the source restriction in the pending C4
packet, retaining explicit actual target third6/fourth12. -/
theorem caps_phase53_six_twelve_b13_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : (rows.getD (b+53) []).getD 3 0=12) :
    History rows b := by
  have hp := Terminal53C4Back.caps_phase53_six_twelve_B_predecessors
    width rows hc b hb h6 h12
  have h52 : (rows.getD (b+52) []).take 4=[13,17,2,13] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    · have h := congrArg (fun A : List Nat => A.take 4) hp
      simpa only [List.take_take] using h
    · have h := congrArg (fun A : List Nat => A.take 4) hp
      simpa only [List.take_take] using h
  exact caps_phase52_b13_history width rows hc b hb h52

#print axioms caps_phase52_b13_history
#print axioms caps_phase53_six_twelve_b13_history
end W20ScalarT240.Terminal53B13Back
