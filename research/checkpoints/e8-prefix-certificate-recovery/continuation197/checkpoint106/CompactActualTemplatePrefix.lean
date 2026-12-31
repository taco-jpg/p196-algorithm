import P196.P8UniversalPump.Iteration
import P196.Agent104P620Witness.ActualPrefix
import P196.PaperX07Predecessors.DecimalBridge

/-! Canonical finite observers for an actual entry into the original
protected template. The ordinary value equality is kept explicit.
Canonical columns advance the raw template phase by one. The final
history theorem reuses an actual complete raw return and an actual
intersection; it supplies neither hypothesis. -/
namespace Rec0Rotation.CompactActualTemplatePrefix

open Agent120.Neutral LatticeBand P8UniversalPump SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem val_ofFn (d : Nat → Nat) (L : Nat) :
    val 10 (List.ofFn (fun i : Fin L => d i.val)) =
      DecimalDigits.value d L := by
  induction L generalizing d with
  | zero => rfl
  | succ L ih =>
      rw [List.ofFn_succ, val]
      change d 0 + 10 * val 10
        (List.ofFn (fun i : Fin L => d (i.val + 1))) =
          DecimalDigits.value d (L + 1)
      rw [ih (fun i => d (i + 1))]
      exact (DecimalDigits.value_shift d L).symm

private theorem canonical_ofFn (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : DecimalDigits.Canonical n d L) :
    Agent120.Neutral.Canonical 10
      (List.ofFn (fun i : Fin L => d i.val)) := by
  constructor
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact Nat.lt_succ_of_le (hc.2.1 i.val i.isLt)
  · have hne : List.ofFn (fun i : Fin L => d i.val) ≠ [] := by
      intro hn
      have hl := congrArg List.length hn
      simp only [List.length_ofFn, List.length_nil] at hl
      have hp := hc.1
      omega
    have he : (List.ofFn (fun i : Fin L => d i.val)).getLast? =
        some (d (L - 1)) := by
      rw [List.getLast?_eq_getLast hne, List.getLast_ofFn]
    intro hz
    rw [he] at hz
    have hv := Option.some.inj hz
    have hp := hc.2.2.1
    omega

private theorem digits_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : DecimalDigits.Canonical n d L) :
    digits 10 n = List.ofFn (fun i : Fin L => d i.val) := by
  have h := digits_val 10 (by decide)
    (List.ofFn (fun i : Fin L => d i.val))
    (canonical_ofFn n d L hc)
  simpa only [val_ofFn, hc.2.2.2] using h

private theorem canonical_pairs (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : DecimalDigits.Canonical n d L) :
    pairs (digits 10 n) =
      List.ofFn (fun i : Fin L => DecimalDigits.columnSum d L i.val) := by
  rw [digits_of_canonical n d L hc, pairs]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_zipWith, List.getElem_ofFn,
      List.getElem_reverse, List.length_ofFn]
    rfl

private theorem prefix_ofFn (d : Nat → Nat) (L k : Nat) (hk : k ≤ L) :
    wordPrefix d k =
      (List.ofFn (fun i : Fin L => d i.val)).take k := by
  rw [wordPrefix_eq_range_map]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take,
      List.length_ofFn, Nat.min_eq_left hk]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_range,
      List.getElem_take, List.getElem_ofFn]

theorem canonical_columns_template
    (s : Fin 8) (r : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18)
    (n W : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d W)
    (hvalue : n = val 10 (template s (r + 1) C)) :
    List.ofFn (fun i : Fin W => DecimalDigits.columnSum d W i.val) =
      template (nextPhase s) r (nextCore s C) := by
  rw [← canonical_pairs n d W hc, hvalue]
  exact actual_pair_step s r C hC

theorem canonical_template_prefix
    (s : Fin 8) (r : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18)
    (n W : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d W)
    (hvalue : n = val 10 (template s (r + 1) C))
    (k : Nat) (hk : k ≤ 39) :
    39 ≤ W ∧
      wordPrefix (DecimalDigits.columnSum d W) k =
        (cap (nextPhase s)).take k := by
  have h := canonical_columns_template s r C hC n W d hc hvalue
  have hcap : (cap (nextPhase s)).length = 39 :=
    (phase_bounds (nextPhase s)).1
  have hw : 39 ≤ W := by
    have hl := congrArg List.length h
    simp only [List.length_ofFn, template, List.length_append, hcap] at hl
    omega
  refine ⟨hw, ?_⟩
  rw [prefix_ofFn _ W k (by omega), h]
  have hkcap : k ≤ (cap (nextPhase s)).length := by
    rw [hcap]
    exact hk
  simp only [template, List.take_append_of_le_length hkcap]

theorem actual_entry_prefix_history
    (t : Nat) (s : Fin 8) (q : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18)
    (hentry : Lychrel196.orbit 196 t = val 10 (template s q C))
    (j : Nat) (hj : j < q)
    (W : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical (Lychrel196.orbit 196 (t + j)) d W)
    (k : Nat) (hk : k ≤ 39) :
    39 ≤ W ∧
      wordPrefix (DecimalDigits.columnSum d W) k =
        (cap (phaseIter s (j + 1))).take k := by
  have hwidth : j + (q - j) = q := by omega
  have hrows := wordIter_template s C hC j (q - j)
  rw [hwidth] at hrows
  have hv :
      Lychrel196.orbit 196 (t + j) =
        val 10 (template (phaseIter s j) (q - j) (coreIter s C j)) := by
    rw [Lychrel196.orbit_add, hentry,
      PaperX07Predecessors.decimal_orbit_eq, orbit_wordIter, hrows]
  have hpositive : q - j = (q - j - 1) + 1 := by omega
  rw [hpositive] at hv
  have h := canonical_template_prefix (phaseIter s j) (q - j - 1)
    (coreIter s C j) (coreIter_bounded s C hC j)
    (Lychrel196.orbit 196 (t + j)) W d hc hv k hk
  simpa only [phaseIter] using h

theorem actual_entry_eight_prefixes
    (t : Nat) (s : Fin 8) (q : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hq : 8 ≤ q)
    (hentry : Lychrel196.orbit 196 t = val 10 (template s q C)) :
    ∀ (j : Fin 8) (W : Nat) (d : Nat → Nat),
      DecimalDigits.Canonical (Lychrel196.orbit 196 (t + j.val)) d W →
      39 ≤ W ∧
        wordPrefix (DecimalDigits.columnSum d W) 39 =
          cap (phaseIter s (j.val + 1)) := by
  intro j W d hc
  have hj : j.val < q := by have h := j.isLt; omega
  have h := actual_entry_prefix_history t s q C hC hentry
    j.val hj W d hc 39 (by omega)
  have hcap : (cap (phaseIter s (j.val + 1))).length = 39 :=
    (phase_bounds (phaseIter s (j.val + 1))).1
  refine ⟨h.1, ?_⟩
  calc
    wordPrefix (DecimalDigits.columnSum d W) 39 =
        (cap (phaseIter s (j.val + 1))).take 39 := h.2
    _ = cap (phaseIter s (j.val + 1)) := by
      rw [← hcap, List.take_length]

theorem intersection_requires_eight_prefix_history
    (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18)
    (hT : 8 ≤ T) (hq : T ≤ q0)
    (hphase : phaseIter (0 : Fin 8) T = 0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (n t : Nat)
    (hjoin : Lychrel196.orbit (val 10 (template 0 q0 C)) n =
      Lychrel196.orbit 196 t) :
    ∃ t' r, t ≤ t' ∧ 8 ≤ r ∧
      Lychrel196.orbit 196 t' = val 10 (template 0 r C) ∧
      ∀ (j : Fin 8) (W : Nat) (d : Nat → Nat),
        DecimalDigits.Canonical (Lychrel196.orbit 196 (t' + j.val)) d W →
        39 ≤ W ∧
          wordPrefix (DecimalDigits.columnSum d W) 39 =
            cap (phaseIter (0 : Fin 8) (j.val + 1)) := by
  let N := (n + 1) * T
  have hnN : n ≤ N := by
    have hm := Nat.mul_le_mul_left (n + 1) (show 1 ≤ T by omega)
    simp only [Nat.mul_one] at hm
    dsimp only [N]
    omega
  have hnum :
      Lychrel196.orbit (val 10 (template 0 q0 C)) N =
        val 10 (template 0 (q0 + (n + 1) * e) C) := by
    rw [PaperX07Predecessors.decimal_orbit_eq, orbit_wordIter]
    exact congrArg (val 10)
      (wordIter_reference_blocks 0 T q0 e C hC hphase hq hret (n + 1))
  have hentry :
      Lychrel196.orbit 196 (t + (N - n)) =
        val 10 (template 0 (q0 + (n + 1) * e) C) := by
    calc
      Lychrel196.orbit 196 (t + (N - n)) =
          Lychrel196.orbit (Lychrel196.orbit 196 t) (N - n) :=
        Lychrel196.orbit_add 196 t (N - n)
      _ = Lychrel196.orbit
          (Lychrel196.orbit (val 10 (template 0 q0 C)) n) (N - n) :=
        congrArg (fun z => Lychrel196.orbit z (N - n)) hjoin.symm
      _ = Lychrel196.orbit (val 10 (template 0 q0 C)) (n + (N - n)) :=
        (Lychrel196.orbit_add (val 10 (template 0 q0 C)) n (N - n)).symm
      _ = Lychrel196.orbit (val 10 (template 0 q0 C)) N := by
        rw [show n + (N - n) = N by omega]
      _ = val 10 (template 0 (q0 + (n + 1) * e) C) := hnum
  have hr : 8 ≤ q0 + (n + 1) * e := by omega
  exact ⟨t + (N - n), q0 + (n + 1) * e, by omega, hr, hentry,
    actual_entry_eight_prefixes (t + (N - n)) 0
      (q0 + (n + 1) * e) C hC hr hentry⟩

#print axioms canonical_columns_template
#print axioms canonical_template_prefix
#print axioms actual_entry_prefix_history
#print axioms actual_entry_eight_prefixes
#print axioms intersection_requires_eight_prefix_history
end Rec0Rotation.CompactActualTemplatePrefix
