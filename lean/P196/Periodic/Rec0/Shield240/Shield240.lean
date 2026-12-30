import P196.Periodic.Rec0.SharpShield.Shield160
import P196.Periodic.Rec0.Shield240.Trace80
import P196.Periodic.Rec0.ReturnReachability.Numerical

/-! Reuse the proved first160 steps and check only the final eighty edges.
The old terminal prefix and exact tile insertion give the q11/time160
initial frame. The checked suffix proves protection for every bounded
centre; exact finite lifting then gives all reserves at least11.
The q11 threshold is prior paper work, not a global minimality claim.
No returning centre is supplied. -/
namespace P8SharpShield240
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

private theorem old_row_terminal :
    P8SharpShield.row 160 = cap 0 ++ tile 0 ++ (tile 0).take 10 := by
  decide +kernel

private theorem old_terminal_frame (E : List Nat) :
    P8SharpShield.frame (P8SharpShield.row 160) E =
      template 0 1 (P8SharpShield.frame ((tile 0).take 10) E) := by
  rw [old_row_terminal]
  simp only [
    P8SharpShield.frame, template, rp_succ, rp_zero,
    List.append_nil, List.reverse_append, List.append_assoc
  ]

private theorem new_initial_frame (E : List Nat) :
    template 0 4 (P8SharpShield.frame ((tile 0).take 10) E) =
      P8SharpShield.frame (row 0) E := by
  rw [row_initial]
  simp only [
    P8SharpShield.frame, template, List.reverse_append,
    reverse_rp, List.append_assoc
  ]

private theorem after160_frame
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18) :
    ∃ E, (∀ v ∈ E, v ≤ 18) ∧
      wordIter 160 (template 0 11 C) = P8SharpShield.frame (row 0) E := by
  obtain ⟨E, hE, hframe⟩ :=
    P8SharpShield.protected_frames C hC 8 (by decide) 160 (by decide)
  obtain ⟨D, _, hbase, hall⟩ :=
    P8SharpShield.finite_lift 8 160 P8SharpShield.shield160
      C hC 8 (by decide) 160 (by decide)
  have hphase : phaseIter 0 160 = 0 :=
    phaseIter_period 0 160 (by decide)
  rw [hphase] at hbase hall
  have hDE : D = P8SharpShield.frame ((tile 0).take 10) E := by
    apply template_injective_core 0 1
    exact hbase.symm.trans (hframe.trans (old_terminal_frame E))
  have hl := hall 3
  change wordIter 160 (template 0 11 C) = template 0 4 D at hl
  rw [hDE] at hl
  exact ⟨E, hE, hl.trans (new_initial_frame E)⟩

private theorem protected_tail_frames
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (n : Nat) (hn : n ≤ 80) :
    ∃ D, (∀ v ∈ D, v ≤ 18) ∧
      wordIter (160 + n) (template 0 11 C) =
        P8SharpShield.frame (row ⟨n, by omega⟩) D := by
  induction n with
  | zero => simpa only [Nat.add_zero] using after160_frame C hC
  | succ n ih =>
      obtain ⟨D, hD, he⟩ := ih (by omega)
      obtain ⟨E, hE, hstep⟩ := P8SharpShield.prefixStep_sound
        (row ⟨n, by omega⟩) (row ⟨n + 1, by omega⟩)
        D (trace_edges ⟨n, by omega⟩) hD
      refine ⟨E, hE, ?_⟩
      have htime : 160 + (n + 1) = (160 + n) + 1 := by omega
      rw [htime, wordIter, he]
      exact hstep

private theorem tail_phase (n : Nat) :
    phaseIter 0 (160 + n) = phaseIter 0 n := by
  apply Fin.ext
  rw [phaseIter_val, phaseIter_val]
  omega

theorem trace240 (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18) :
    P8ReturnReachability.TraceShield 11 240 C := by
  intro n hn
  by_cases hearly : n ≤ 160
  · exact P8SharpShield.shield160 C hC 11 (by decide) n hearly
  · let m := n - 160
    have hm : m ≤ 80 := by dsimp [m]; omega
    have hn' : 160 + m = n := by dsimp [m]; omega
    obtain ⟨D, _, he⟩ := protected_tail_frames C hC m hm
    let t := phaseIter 0 m
    obtain ⟨E, hshrink⟩ := P8SharpShield.frame_shrink
      (row ⟨m, by omega⟩) (cap t ++ tile t) D
      (trace_guards ⟨m, by omega⟩)
    have hout : wordIter (160 + m) (template 0 11 C) =
        P8SharpShield.frame (cap t ++ tile t) E := he.trans hshrink
    have houtput :
        ∀ v ∈ wordIter (160 + m) (template 0 11 C), v ≤ 18 := by
      have htime : 160 + m = (159 + m) + 1 := by omega
      rw [htime, wordIter]
      exact P8SharpShield.wordStep_bounded _
    have hEb : ∀ v ∈ E, v ≤ 18 :=
      P8SharpShield.frame_inner_bound (cap t ++ tile t) E
        (by rw [← hout]; exact houtput)
    refine ⟨E, hEb, ?_⟩
    have htemplate : wordIter (160 + m) (template 0 11 C) =
        template (phaseIter 0 m) 1 E := by
      simpa only [
        P8SharpShield.frame, template, rp_succ, rp_zero,
        List.append_nil, List.reverse_append, List.append_assoc, t
      ] using hout
    calc
      wordIter n (template 0 11 C) =
          wordIter (160 + m) (template 0 11 C) := by rw [hn']
      _ = template (phaseIter 0 m) 1 E := htemplate
      _ = template (phaseIter 0 n) 1 E := by rw [← hn', tail_phase]

/-- This is sufficient protection, with no global minimality assertion. -/
theorem shield240 : P8SharpShield.RawShield 11 240 := by
  intro C hC q hq n hn
  by_cases hearly : n ≤ 160
  · exact P8SharpShield.shield160 C hC q (by omega) n hearly
  · obtain ⟨D, _, _, hall⟩ :=
      P8ReturnReachability.trace_finite_lift
        11 240 C (trace240 C hC) n hn
    let k := q - 11
    let E := rp (tile (phaseIter 0 n)) k ++ D ++
      rp (tile (phaseIter 0 n)).reverse k
    have hqk : 11 + k = q := by dsimp [k]; omega
    have hext : wordIter n (template 0 q C) =
        template (phaseIter 0 n) 1 E := by
      have hw := hall k
      rw [hqk] at hw
      rw [Nat.add_comm k 1, template_add_core] at hw
      exact hw
    have houtput : ∀ v ∈ wordIter n (template 0 q C), v ≤ 18 := by
      cases n with
      | zero => omega
      | succ n => exact P8SharpShield.wordStep_bounded _
    refine ⟨E, ?_, hext⟩
    intro v hv
    apply houtput v
    rw [hext]
    simp [template, hv]

theorem return240_iff_return11 (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18) :
    (wordIter 240 (template 0 240 C) = template 0 243 C) ↔
      (wordIter 240 (template 0 11 C) = template 0 14 C) := by
  exact P8SharpShield.reference_return_iff_le
    11 240 shield240 C hC 11 240 3 (by decide) (by decide)
    (phaseIter_period 0 240 (by decide))

theorem sharp240_return_suffices
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (hret : wordIter 240 (template 0 11 C) = template 0 14 C) :
    0 < val 10 (template 0 11 C) ∧ Lychrel 10 (val 10 (template 0 11 C)) := by
  exact P8SharpShield.reference_return_lychrel_of_dvd
    11 240 shield240 C hC 11 3 (by decide) (by decide) (by decide) hret

/-- Exactly the same bounded symmetric centres satisfy the old large raw
target and the smaller ordinary numerical target. -/
theorem numeric11_iff_return240
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18) (hs : C.reverse = C) :
    (orbit 10 (val 10 (template 0 11 C)) 240 =
      val 10 (template 0 14 C)) ↔
      wordIter 240 (template 0 240 C) = template 0 243 C := by
  exact (P8ReturnReachability.shielded_numeric_return_iff_raw_return
    11 240 shield240 C hC hs 11 3 (by decide)).trans
    (return240_iff_return11 C hC).symm

theorem sharp240_numeric_return_suffices
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18) (hs : C.reverse = C)
    (hnum : orbit 10 (val 10 (template 0 11 C)) 240 =
      val 10 (template 0 14 C)) :
    0 < val 10 (template 0 11 C) ∧ Lychrel 10 (val 10 (template 0 11 C)) := by
  have hraw := (P8ReturnReachability.shielded_numeric_return_iff_raw_return
    11 240 shield240 C hC hs 11 3 (by decide)).mp hnum
  exact sharp240_return_suffices C hC hraw

#print axioms trace240
#print axioms shield240
#print axioms return240_iff_return11
#print axioms sharp240_return_suffices
#print axioms numeric11_iff_return240
#print axioms sharp240_numeric_return_suffices
end P8SharpShield240
