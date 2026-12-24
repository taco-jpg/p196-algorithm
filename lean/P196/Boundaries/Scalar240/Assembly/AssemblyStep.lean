import P196.Boundaries.Scalar240.Assembly.AssemblyData
import P196.Boundaries.Scalar240.Core.ScalarPairing
import P196.Boundaries.V3Junctions.FiniteReturnBridge.CentralIteration

/-! Exact complete-word consequence of one original W20 physical edge.
All carries in this module are the carries already computed by edgeB. -/
namespace W20ScalarT240.Assembly
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def capLow (t : Nat) (Q : List Nat) : List Nat :=
  (W20ScalarT240.norm Q (leftLow t (cut t))).1
def capHigh (t : Nat) (Q : List Nat) : List Nat :=
  (W20ScalarT240.norm Q.reverse (scalarCarry t)).1
def centreDigits (t : Nat) (Q : List Nat) : List Nat :=
  capLow t Q ++ List.replicate (stockLength t) (scalarDigit t) ++ capHigh t Q
def alignedCentreDigits (t : Nat) (Q : List Nat) : List Nat :=
  centreDigits t Q ++
    if clock t = 0 then [] else [leftHighDigit t (cut t + 19)]

theorem edge_source_bound (width t : Nat) (Q R : List Nat)
    (he : edgeB width t Q R = true) : ∀ v ∈ Q, v ≤ 18 := by
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hb⟩, _⟩, _⟩, _⟩, _⟩
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp hb v hv)

theorem edge_centre_norm (width t : Nat) (Q R : List Nat)
    (ht : t < 240) (he : edgeB width t Q R = true) :
    Agent120.Neutral.norm 10 (stockCentre t Q) (leftLow t (cut t)) =
      (centreDigits t Q, leftHigh t (cut t)) := by
  have hs := (stock_facts t ht).2.2.1
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hlo⟩, hhi⟩, _⟩
  rw [W20ScalarGauge.norm_eq_repository] at hlo hhi
  simp only [stockCentre, centreDigits, capLow, capHigh,
    W20ScalarGauge.norm_eq_repository, Agent120.Neutral.norm_append, hlo, hs, hhi]

theorem cap_digits_length (t : Nat) (Q : List Nat) :
    (capLow t Q).length = (capHigh t Q).length := by
  simp only [capLow, capHigh, W20ScalarGauge.norm_length, List.length_reverse]

theorem edge_window (width t : Nat) (Q R : List Nat)
    (he : edgeB width t Q R = true) :
    W20ScalarGauge.window (clock t) (leftHighDigit t (cut t + 19))
      (scalarDigit t) (capLow t Q) (capHigh t Q).reverse =
      if advance t = 1 then
        (leftRow ((t + 1) % 240)).getD (cut t % 20) 0 :: R
      else R ++ [scalar ((t + 1) % 240)] := by
  have hd := he
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at hd
  rcases hd with ⟨⟨⟨⟨⟨⟨⟨hw, hlen⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hr : W20ScalarGauge.edgeR 0 width t Q R = true := by
    simpa only [W20ScalarGauge.edgeR_zero] using he
  have heq := W20ScalarGauge.edge_raw_eq 0 width t Q R hr
  rw [W20ScalarGauge.rawR_window 0 width t Q hw hlen] at heq
  simpa only [W20ScalarGauge.carryR, W20ScalarGauge.digitR,
    W20ScalarGauge.scalarR, Nat.add_zero, capLow, capHigh,
    scalarCarry, scalarDigit] using heq

/-- The complete actual daughter, before using the accepted local output crop.
The overflow marker is retained in the centre exactly when clock=1. -/
theorem edge_normalized_pairing (width t : Nat) (Q R : List Nat)
    (ht : t < 240) (he : edgeB width t Q R = true) :
    wordStep (frame (exterior t) (stockCentre t Q)) =
      frame (branch t) (pairs (alignedCentreDigits t Q)) := by
  rcases exterior_facts t ht with ⟨hpb, hpne, hlo, hgam, hhi, hhead, _⟩
  have hp : ∀ v ∈ exterior t, v ≤ 18 := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hpb v hv)
  have hC := stockCentre_bounded t ht Q (edge_source_bound width t Q R he)
  have hcanon := V3FiniteReturnBridge.canonical_of_frame
    (exterior t) (stockCentre t Q) (clock t) hp hC hpne
    (fun h hg => (hgam h).2 ((hgam h).1.symm.trans hg))
    (fun h => (hgam h).1)
  let A := (Agent120.Neutral.norm 10 (exterior t) 0).1
  let H := highDigits (exterior t) (leftHigh t (cut t))
  let D := centreDigits t Q
  have hn : (Agent120.Neutral.norm 10
      (frame (exterior t) (stockCentre t Q)) 0).1 = A ++ D ++ H := by
    simp only [frame, Agent120.Neutral.norm_append, hlo,
      edge_centre_norm width t Q R ht he, A, D, H, highDigits]
  have hAH : A.length = H.length := by
    simp only [A, H, highDigits, Agent120.Neutral.norm_length, List.length_reverse]
  have hHne : H ≠ [] := by
    intro hh
    have hlen : H.length = (exterior t).length := by
      simp only [H, highDigits, Agent120.Neutral.norm_length, List.length_reverse]
    rw [hh] at hlen
    exact hpne (List.length_eq_zero_iff.mp hlen.symm)
  have hg : gamma (exterior t) (leftHigh t (cut t)) = clock t :=
    (hgam ⟨leftHigh t (cut t), by omega⟩).1
  unfold wordStep
  rw [hcanon, hn]
  by_cases hc : clock t = 0
  · simp only [hc, ite_true]
    rw [pairs_frame A D H hAH]
    simp only [branch, branchPrefix, alignedHigh, hg, hc, ite_true,
      alignedCentreDigits, List.append_nil, A, H, D]
  · simp only [hc, ite_false]
    cases hh : H with
    | nil => exact False.elim (hHne hh)
    | cons a S =>
        have hlen : A.length = (S ++ [1]).length := by
          rw [hh] at hAH
          simp only [List.length_cons, List.length_append, List.length_singleton,
            List.length_nil] at hAH ⊢ <;> omega
        have ha : a = leftHighDigit t (cut t + 19) := by
          change H.headD 0 = leftHighDigit t (cut t + 19) at hhead
          simpa only [hh, List.headD_cons] using hhead
        have hword : (A ++ D ++ (a :: S)) ++ [1] =
            A ++ (D ++ [a]) ++ (S ++ [1]) := by
          simp only [List.append_assoc, List.cons_append,
            List.singleton_append, List.nil_append]
        rw [hword, pairs_frame A (D ++ [a]) (S ++ [1]) hlen]
        have hb : branch t =
            List.zipWith (· + ·) A (S ++ [1]).reverse := by
          simp only [branch, branchPrefix, alignedHigh, hg, hc, ite_false,
            show highDigits (exterior t) (leftHigh t (cut t)) = H from rfl,
            hh, List.tail_cons, A]
        rw [← hb, ha]
        simp only [alignedCentreDigits, hc, ite_false, D]

/-- An accepted local window gives an exact complete raw-word step. -/
theorem edge_full_small_step (width t : Nat) (Q R : List Nat)
    (ht : t < 240) (he : edgeB width t Q R = true) :
    wordStep (template (phase t) 1 (smallCentre t Q)) =
      template (phase (t + 1)) (1 + winding t) (smallCentre (t + 1) R) := by
  rw [source_word_eq, target_word_eq, edge_normalized_pairing width t Q R ht he]
  have hw := edge_window width t Q R he
  have hlen := cap_digits_length t Q
  have hext := (exterior_facts t ht).2.2.2.2.2.2
  rcases stock_facts t ht with ⟨_, _, _, hsmod, hsnext, hcases⟩
  rcases hcases with ⟨hg, ha, hL⟩ | ⟨hg, ha, hL, hLn⟩ | ⟨hg, ha, hL, hLn⟩
  · have hw' : W20ScalarGauge.window 0 (leftHighDigit t (cut t + 19))
        (scalarDigit t) (capLow t Q) (capHigh t Q).reverse =
          R ++ [2 * scalarDigit t] := by
      simpa only [hg, ha, Nat.zero_ne_one, ite_false, ← hsmod, hsnext] using hw
    have hp := ScalarPairing.pairs_clock_zero_fixed (capLow t Q) (capHigh t Q) R
      (scalarDigit t) (leftHighDigit t (cut t + 19)) (stockLength t) hlen hw'
    simp only [alignedCentreDigits, hg, ite_true, List.append_nil, centreDigits]
    rw [hp, hext]
    simp only [consumed, ha, Nat.zero_ne_one, ite_false, List.append_nil,
      stockCentre, frame, hL, hsnext]
  · have hw' : W20ScalarGauge.window 1 (leftHighDigit t (cut t + 19))
        (scalarDigit t) (capLow t Q) (capHigh t Q).reverse =
          R ++ [scalar (t + 1)] := by
      simpa only [hg, ha, Nat.zero_ne_one, ite_false, ← hsmod] using hw
    have hp := ScalarPairing.pairs_clock_one_fixed (capLow t Q) (capHigh t Q) R
      (scalarDigit t) (leftHighDigit t (cut t + 19)) (scalar (t + 1)) hlen hw'
    simp only [alignedCentreDigits, hg, Nat.one_ne_zero, ite_false,
      centreDigits, hL, List.replicate_succ, List.replicate_zero]
    rw [hp, hext]
    simp only [consumed, ha, Nat.zero_ne_one, ite_false, List.append_nil,
      stockCentre, frame, hLn, List.replicate_succ, List.replicate_zero]
  · have hw' : W20ScalarGauge.window 1 (leftHighDigit t (cut t + 19))
        (scalarDigit t) (capLow t Q) (capHigh t Q).reverse =
          (leftRow ((t + 1) % 240)).getD (cut t % 20) 0 :: R := by
      simpa only [hg, ha, ite_true] using hw
    have hp := ScalarPairing.pairs_clock_one_stock_two (capLow t Q) (capHigh t Q)
      (scalarDigit t) (leftHighDigit t (cut t + 19)) hlen
    simp only [alignedCentreDigits, hg, Nat.one_ne_zero, ite_false,
      centreDigits, hL, List.replicate_succ, List.replicate_zero]
    rw [hp, hw', hext]
    simp only [consumed, ha, ite_true, stockCentre, hLn, hsnext,
      List.replicate_succ, List.replicate_zero, frame, List.reverse_append,
      List.reverse_cons, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append, List.reverse_nil]

/-- Existing actual_pair_step and raw cancellation identify the full core. -/
theorem edge_core_step (width t : Nat) (Q R : List Nat)
    (ht : t < 240) (he : edgeB width t Q R = true) :
    nextCore (phase t) (smallCentre t Q) =
      rp (tile (phase (t + 1))) (1 + winding t) ++
        smallCentre (t + 1) R ++
        rp (tile (phase (t + 1))).reverse (1 + winding t) := by
  have hb := smallCentre_bounded t ht Q (edge_source_bound width t Q R he)
  have hp := actual_pair_step (phase t) 0 (smallCentre t Q) hb
  have hs := edge_full_small_step width t Q R ht he
  change wordStep (template (phase t) 1 (smallCentre t Q)) =
    template (nextPhase (phase t)) 0 (nextCore (phase t) (smallCentre t Q)) at hp
  rw [phase_next] at hp
  have hc := hp.symm.trans hs
  have hf := template_add_core (phase (t + 1)) 0 (1 + winding t)
    (smallCentre (t + 1) R)
  simp only [Nat.zero_add] at hf
  rw [hf] at hc
  exact template_injective_core (phase (t + 1)) 0 hc

/-- Exact step at every positive outer reserve, without a shield premise. -/
theorem edge_word_step (width t q : Nat) (Q R : List Nat)
    (ht : t < 240) (hq : 1 ≤ q) (he : edgeB width t Q R = true) :
    wordStep (template (phase t) (q + cut t / 20) (smallCentre t Q)) =
      template (phase (t + 1)) (q + cut (t + 1) / 20)
        (smallCentre (t + 1) R) := by
  have hb := smallCentre_bounded t ht Q (edge_source_bound width t Q R he)
  have hp := actual_pair_step (phase t) (q + cut t / 20 - 1) (smallCentre t Q) hb
  have hq' : q + cut t / 20 - 1 + 1 = q + cut t / 20 := by omega
  rw [hq', phase_next, edge_core_step width t Q R ht he] at hp
  change wordStep _ = _ at hp
  have hfold := template_add_core (phase (t + 1))
    (q + cut t / 20 - 1) (1 + winding t) (smallCentre (t + 1) R)
  rw [← hfold] at hp
  have hres : q + cut t / 20 - 1 + (1 + winding t) =
      q + cut (t + 1) / 20 := by
    rw [winding_step]
    omega
  simpa only [hres] using hp

#print axioms edge_centre_norm
#print axioms edge_window
#print axioms edge_normalized_pairing
#print axioms edge_full_small_step
#print axioms edge_core_step
#print axioms edge_word_step

end W20ScalarT240.Assembly
