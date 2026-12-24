import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindow45
import P196.Boundaries.Scalar240.PrefixWindows.PrefixPhysical
import P196.Boundaries.Scalar240.PrefixWindows.PrefixTransport
import P196.Boundaries.Scalar240.OuterColumns.ExceptionalHead

/-!
Actual-cap application of the four-cell local classifier at45,125,205.
Every observed prefix and omitted-suffix carry comes from its own original
cap row. Only known exterior ports are transported between laps; neither
unknown rows nor their scalar inlets are identified.
-/
namespace W20ScalarT240.PrefixWindow45
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem shifted_checker (b s : Nat) (Q Z : List Nat) (c : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) (hs : s < 80) :
    partialEdgeB (b+s) Q Z c = partialEdgeB s Q Z c := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s Q Z c (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s Q Z c hs

private theorem actual_prefix (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) (s : Nat) (hs : s ≤ 52)
    (k : Nat) (hk0 : 0 < k) (hkw : k ≤ width) :
    partialEdgeB s ((rows.getD (b+s) []).take k)
      ((rows.getD (b+(s+1)) []).take (k - advance s))
      (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2 = true := by
  have ht : b+s < 240 := by omega
  have he := caps_edge width rows hc (b+s) ht
  have hp := edge_partial_prefix width (b+s) (rows.getD (b+s) [])
    (rows.getD ((b+s+1)%240) []) k he ht hk0 hkw
  have hn : (b+s+1)%240 = b+(s+1) := by omega
  have hmod : (b+s)%4 = s%4 := by omega
  have ha : advance (b+s) = advance s := by simp only [advance, hmod]
  rw [hn, ha] at hp
  rw [shifted_checker b s _ _ _ hb (by omega)] at hp
  exact hp

/-- Public reuse of the existing actual-prefix projection. Only exterior ports
are shifted; the omitted suffix and scalar inlet stay at the actual time. -/
theorem caps_window_partial_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) (s : Nat) (hs : s ≤ 52)
    (k : Nat) (hk0 : 0 < k) (hkw : k ≤ width) :
    partialEdgeB s ((rows.getD (b+s) []).take k)
      ((rows.getD (b+(s+1)) []).take (k - advance s))
      (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2 = true :=
  actual_prefix width rows hc b hb s hs k hk0 hkw

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem four_prefix (Q : List Nat) (hQ : 4 ≤ Q.length) :
    Q.take 4 = [Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega), take_succ_getD Q 2 (by omega),
    take_succ_getD Q 1 (by omega), take_succ_getD Q 0 (by omega)]
  rfl

private theorem three_prefix (Q : List Nat) (hQ : 4 ≤ Q.length) :
    Q.take 3 = [Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h := congrArg (fun P : List Nat => P.take 3) (four_prefix Q hQ)
  change (Q.take 4).take 3 = [Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] at h
  rw [List.take_take] at h
  exact h

private theorem two_prefix (Q : List Nat) (hQ : 4 ≤ Q.length) :
    Q.take 2 = [Q.getD 0 0,Q.getD 1 0] := by
  have h := congrArg (fun P : List Nat => P.take 2) (four_prefix Q hQ)
  change (Q.take 4).take 2 = [Q.getD 0 0,Q.getD 1 0] at h
  rw [List.take_take] at h
  exact h

private theorem bulk_head_values (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (leftRow (b+46)).getD (cut (b+46)%20) 0 = 9 ∧
    (leftRow (b+47)).getD (cut (b+47)%20) 0 = 13 ∧
    (leftRow (b+48)).getD (cut (b+48)%20) 0 = 7 ∧
    (leftRow (b+49)).getD (cut (b+49)%20) 0 = 10 ∧
    (leftRow (b+50)).getD (cut (b+50)%20) 0 = 0 ∧
    (leftRow (b+51)).getD (cut (b+51)%20) 0 = 6 ∧
    (leftRow (b+52)).getD (cut (b+52)%20) 0 = 13 ∧
    (leftRow (b+53)).getD (cut (b+53)%20) 0 = 12 := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

/-- Simultaneous necessary prefixes from one actual lap window.
The three possible offsets refer to independent original cap rows. -/
structure OffsetProfile (rows : List (List Nat)) (b : Nat) : Prop where
  phase45 : (rows.getD (b+45) []).take 4 ∈ domain45
  phase46 : (rows.getD (b+46) []).take 4 ∈ domain46
  phase47 : (rows.getD (b+47) []).take 4 ∈ domain47
  phase48 : (rows.getD (b+48) []).take 4 ∈ domain48
  phase49 : (rows.getD (b+49) []).take 3 ∈ domain49
  phase50 : (rows.getD (b+50) []).take 3 ∈ domain50
  phase51 : (rows.getD (b+51) []).take 3 ∈ domain51
  phase52 : (rows.getD (b+52) []).take 3 ∈ domain52
  phase53 : (rows.getD (b+53) []).take 2 ∈ domain53

/-- Number of coefficients retained in the already established window. -/
def profileWidth (s : Nat) : Nat :=
  if s ≤ 48 then 4 else if s ≤ 52 then 3 else 2

/-- Lookup of the unchanged intermediate domains. -/
def profileDomain (s : Nat) : List (List Nat) :=
  match s with
  | 45 => domain45
  | 46 => domain46
  | 47 => domain47
  | 48 => domain48
  | 49 => domain49
  | 50 => domain50
  | 51 => domain51
  | 52 => domain52
  | 53 => domain53
  | _ => []

theorem OffsetProfile.at_phase (rows : List (List Nat)) (b : Nat)
    (h : OffsetProfile rows b) (s : Nat) (hs0 : 45 ≤ s) (hs1 : s ≤ 53) :
    (rows.getD (b+s) []).take (profileWidth s) ∈ profileDomain s := by
  have hs : s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨
      s = 50 ∨ s = 51 ∨ s = 52 ∨ s = 53 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.phase45
  · exact h.phase46
  · exact h.phase47
  · exact h.phase48
  · exact h.phase49
  · exact h.phase50
  · exact h.phase51
  · exact h.phase52
  · exact h.phase53

/-- All intermediate memberships from the existing physical prefix chain. -/
theorem caps_offset_profile (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) : OffsetProfile rows b := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := (norm ((Q s).drop k).reverse (scalarCarry (b+s))).2
  have hlen (s : Nat) (hs : s ≤ 53) : 4 ≤ (Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length = width at hl
    rw [hl]
    exact hw
  have hhead (s : Nat) (hs0 : 46 ≤ s) (hs1 : s ≤ 53) :
      a s 0 = (leftRow (b+s)).getD (cut (b+s)%20) 0 := by
    exact caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  rcases bulk_head_values b hb with ⟨v46,v47,v48,v49,v50,v51,v52,v53⟩
  have h46 : a 46 0 = 9 := (hhead 46 (by decide) (by decide)).trans v46
  have h47 : a 47 0 = 13 := (hhead 47 (by decide) (by decide)).trans v47
  have h48 : a 48 0 = 7 := (hhead 48 (by decide) (by decide)).trans v48
  have h49 : a 49 0 = 10 := (hhead 49 (by decide) (by decide)).trans v49
  have h50 : a 50 0 = 0 := (hhead 50 (by decide) (by decide)).trans v50
  have h51 : a 51 0 = 6 := (hhead 51 (by decide) (by decide)).trans v51
  have h52 : a 52 0 = 13 := (hhead 52 (by decide) (by decide)).trans v52
  have h53 : a 53 0 = 12 := (hhead 53 (by decide) (by decide)).trans v53
  have h45 : a 45 0 ∈ [4,9] := by
    have hd := caps_head_domain width rows hc (b+45) (by omega)
    have he : headDomain (b+45) = [4,9] := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    rw [he] at hd
    exact hd
  have p45 : (Q 45).take 4 = [a 45 0,a 45 1,a 45 2,a 45 3] :=
    four_prefix (Q 45) (hlen 45 (by decide))
  have p46 : (Q 46).take 4 = [9,a 46 1,a 46 2,a 46 3] := by
    have hp := four_prefix (Q 46) (hlen 46 (by decide))
    change (Q 46).take 4 = [a 46 0,a 46 1,a 46 2,a 46 3] at hp
    rw [h46] at hp
    exact hp
  have p47 : (Q 47).take 4 = [13,a 47 1,a 47 2,a 47 3] := by
    have hp := four_prefix (Q 47) (hlen 47 (by decide))
    change (Q 47).take 4 = [a 47 0,a 47 1,a 47 2,a 47 3] at hp
    rw [h47] at hp
    exact hp
  have p48 : (Q 48).take 4 = [7,a 48 1,a 48 2,a 48 3] := by
    have hp := four_prefix (Q 48) (hlen 48 (by decide))
    change (Q 48).take 4 = [a 48 0,a 48 1,a 48 2,a 48 3] at hp
    rw [h48] at hp
    exact hp
  have p49 : (Q 49).take 3 = [10,a 49 1,a 49 2] := by
    have hp := three_prefix (Q 49) (hlen 49 (by decide))
    change (Q 49).take 3 = [a 49 0,a 49 1,a 49 2] at hp
    rw [h49] at hp
    exact hp
  have p50 : (Q 50).take 3 = [0,a 50 1,a 50 2] := by
    have hp := three_prefix (Q 50) (hlen 50 (by decide))
    change (Q 50).take 3 = [a 50 0,a 50 1,a 50 2] at hp
    rw [h50] at hp
    exact hp
  have p51 : (Q 51).take 3 = [6,a 51 1,a 51 2] := by
    have hp := three_prefix (Q 51) (hlen 51 (by decide))
    change (Q 51).take 3 = [a 51 0,a 51 1,a 51 2] at hp
    rw [h51] at hp
    exact hp
  have p52 : (Q 52).take 3 = [13,a 52 1,a 52 2] := by
    have hp := three_prefix (Q 52) (hlen 52 (by decide))
    change (Q 52).take 3 = [a 52 0,a 52 1,a 52 2] at hp
    rw [h52] at hp
    exact hp
  have p53 : (Q 53).take 2 = [12,a 53 1] := by
    have hp := two_prefix (Q 53) (hlen 53 (by decide))
    change (Q 53).take 2 = [a 53 0,a 53 1] at hp
    rw [h53] at hp
    exact hp
  have hb53 : a 53 1 ≤ 18 :=
    (caps_second_data width rows (by omega) hc (b+53) (by omega)).source_second_le
  have d53 : [12,a 53 1] ∈ domain53 := terminal53 (a 53 1) hb53
  have e52 := actual_prefix width rows hc b hb 52 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 52 ((Q 52).take 3) ((Q 53).take 2) (c 52 3) = true at e52
  rw [p52, p53] at e52
  have d52 : [13,a 52 1,a 52 2] ∈ domain52 :=
    backward52 (a 52 1) (a 52 2) (c 52 3) _ e52 d53
  have e51 := actual_prefix width rows hc b hb 51 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 51 ((Q 51).take 3) ((Q 52).take 3) (c 51 3) = true at e51
  rw [p51, p52] at e51
  have d51 : [6,a 51 1,a 51 2] ∈ domain51 :=
    backward51 (a 51 1) (a 51 2) (c 51 3) _ e51 d52
  have e50 := actual_prefix width rows hc b hb 50 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 50 ((Q 50).take 3) ((Q 51).take 3) (c 50 3) = true at e50
  rw [p50, p51] at e50
  have d50 : [0,a 50 1,a 50 2] ∈ domain50 :=
    backward50 (a 50 1) (a 50 2) (c 50 3) _ e50 d51
  have e49 := actual_prefix width rows hc b hb 49 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 49 ((Q 49).take 3) ((Q 50).take 3) (c 49 3) = true at e49
  rw [p49, p50] at e49
  have d49 : [10,a 49 1,a 49 2] ∈ domain49 :=
    backward49 (a 49 1) (a 49 2) (c 49 3) _ e49 d50
  have e48 := actual_prefix width rows hc b hb 48 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 48 ((Q 48).take 4) ((Q 49).take 3) (c 48 4) = true at e48
  rw [p48, p49] at e48
  have d48 : [7,a 48 1,a 48 2,a 48 3] ∈ domain48 :=
    backward48 (a 48 1) (a 48 2) (a 48 3) (c 48 4) _ e48 d49
  have e47 := actual_prefix width rows hc b hb 47 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 47 ((Q 47).take 4) ((Q 48).take 4) (c 47 4) = true at e47
  rw [p47, p48] at e47
  have d47 : [13,a 47 1,a 47 2,a 47 3] ∈ domain47 :=
    backward47 (a 47 1) (a 47 2) (a 47 3) (c 47 4) _ e47 d48
  have e46 := actual_prefix width rows hc b hb 46 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 46 ((Q 46).take 4) ((Q 47).take 4) (c 46 4) = true at e46
  rw [p46, p47] at e46
  have d46 : [9,a 46 1,a 46 2,a 46 3] ∈ domain46 :=
    backward46 (a 46 1) (a 46 2) (a 46 3) (c 46 4) _ e46 d47
  have e45 := actual_prefix width rows hc b hb 45 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 45 ((Q 45).take 4) ((Q 46).take 4) (c 45 4) = true at e45
  rw [p45, p46] at e45
  have d45 : [a 45 0,a 45 1,a 45 2,a 45 3] ∈ domain45 :=
    backward45 (a 45 0) (a 45 1) (a 45 2) (a 45 3) (c 45 4) _ h45 e45 d46
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (Q 45).take 4 ∈ domain45
    rw [p45]
    exact d45
  · change (Q 46).take 4 ∈ domain46
    rw [p46]
    exact d46
  · change (Q 47).take 4 ∈ domain47
    rw [p47]
    exact d47
  · change (Q 48).take 4 ∈ domain48
    rw [p48]
    exact d48
  · change (Q 49).take 3 ∈ domain49
    rw [p49]
    exact d49
  · change (Q 50).take 3 ∈ domain50
    rw [p50]
    exact d50
  · change (Q 51).take 3 ∈ domain51
    rw [p51]
    exact d51
  · change (Q 52).take 3 ∈ domain52
    rw [p52]
    exact d52
  · change (Q 53).take 2 ∈ domain53
    rw [p53]
    exact d53

private theorem caps_offset_domain (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+45) []).take 4 ∈ domain45 :=
  (caps_offset_profile width rows hw hc b hb).phase45

/-- The profile at every actual time in the three original windows.
The remainder selects a known domain; no unknown rows are identified. -/
theorem caps_phase_window (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (t : Nat)
    (ht : t < 240) (hs0 : 45 ≤ t % 80) (hs1 : t % 80 ≤ 53) :
    (rows.getD t []).take (profileWidth (t % 80)) ∈
      profileDomain (t % 80) := by
  let b := 80 * (t / 80)
  have hb : b = 0 ∨ b = 80 ∨ b = 160 := by
    dsimp only [b]
    omega
  have heq : b + t % 80 = t := by
    dsimp only [b]
    exact Nat.div_add_mod t 80
  have hm := OffsetProfile.at_phase rows b
    (caps_offset_profile width rows hw hc b hb) (t % 80) hs0 hs1
  simpa only [heq] using hm

/-- Every actual cap of width at least4 has one of106 necessary four-prefixes
at each independently indexed exceptional phase45,125,205. -/
theorem caps_phase45_prefix (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (t : Nat)
    (ht : t < 240) (hp : t%80 = 45) : (rows.getD t []).take 4 ∈ domain45 := by
  have hs : t = 45 ∨ t = 125 ∨ t = 205 := by omega
  rcases hs with rfl | rfl | rfl
  · exact caps_offset_domain width rows hw hc 0 (Or.inl rfl)
  · exact caps_offset_domain width rows hw hc 80 (Or.inr (Or.inl rfl))
  · exact caps_offset_domain width rows hw hc 160 (Or.inr (Or.inr rfl))

/-- The full actual-cap consequence: only these21 triples remain at the
three exceptional phases. This is necessary membership, with no converse
actual-cap realization or exclusion of the entire head9 branch. -/
theorem caps_phase45_triples (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (t : Nat)
    (ht : t < 240) (hp : t%80 = 45) : (rows.getD t []).take 3 ∈ triples45 := by
  have h := initial_triple _ (caps_phase45_prefix width rows hw hc t ht hp)
  rw [List.take_take] at h
  exact h

#print axioms caps_window_partial_edge
#print axioms OffsetProfile.at_phase
#print axioms caps_offset_profile
#print axioms caps_phase_window
#print axioms caps_phase45_prefix
#print axioms caps_phase45_triples
end W20ScalarT240.PrefixWindow45
