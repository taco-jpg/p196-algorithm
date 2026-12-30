import P196.PeriodicCarryStructure.TwoCellCycles.Main

/-!
# Complete nonuniform decimal two-cell bulk cycle classification

Formalizes REPORT_204 Theorem 3 and REPORT_214 Section 4.2 for nonuniform
rows. The actual `PaperTwoCell.Step` relation is conjugate, on its recurrent
nonuniform rows, to doubling modulo 99 with 0 and 99 retained separately.
Exactly three ten-cycles and two thirty-cycles occur. Finite kernel-checked
tables are connected to arbitrary-length paths and an exact return-time
divisibility theorem. These are bulk cycles, not periodic integer orbits.
-/

namespace PaperTwoCell.DecimalCycles

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def decode (n : Nat) : Row := (2 * (n % 10), 2 * (n / 10))
def encode (w : Row) : Nat := w.1 / 2 + 10 * (w.2 / 2)
def nextCode (n : Nat) : Nat := if n = 99 then 99 else (2 * n) % 99
def period (n : Nat) : Nat := if n % 3 = 0 then 10 else 30

def iterate : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => iterate t (nextCode n)

def Even (w : Row) : Prop := w.1 % 2 = 0 ∧ w.2 % 2 = 0

theorem encode_decode (n : Nat) (_hn : n < 100) : encode (decode n) = n := by
  unfold encode decode
  omega

theorem decode_encode {w : Row} (hw : Admissible 10 w) (he : Even w) :
    decode (encode w) = w := by
  rcases w with ⟨a, d⟩
  simp only [Admissible, Even] at hw he
  apply Prod.ext <;> simp only [decode, encode] <;> omega

theorem encode_lt {w : Row} (hw : Admissible 10 w) : encode w < 100 := by
  unfold encode
  rcases hw with ⟨_, ha, hd⟩
  omega

theorem decode_injective (n m : Nat) (hn : n < 100) (hm : m < 100)
    (he : decode n = decode m) : n = m := by
  have h := congrArg encode he
  simpa only [encode_decode n hn, encode_decode m hm] using h

theorem decode_uniform_iff (n : Nat) (hn : n < 100) :
    Uniform (decode n) ↔ n % 11 = 0 := by
  unfold Uniform decode
  omega

theorem nextCode_lt (n : Nat) (_hn : n < 100) : nextCode n < 100 := by
  unfold nextCode
  split
  · decide
  · have := Nat.mod_lt (2 * n) (by decide : 0 < 99)
    omega

theorem iterate_lt (t n : Nat) (hn : n < 100) : iterate t n < 100 := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih => exact ih _ (nextCode_lt n hn)

private instance lowDec (b : Nat) (w c : Row) : Decidable (Low b w c) :=
  decidable_of_iff
    (c.1 ≤ 1 ∧ c.2 ≤ 1 ∧ c.2 = (w.1 + c.1) / b ∧ c.1 = (w.2 + c.2) / b)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
     fun h => ⟨h.bit0, h.bit1, h.at0, h.at1⟩⟩

private instance highDec (b : Nat) (w h : Row) : Decidable (High b w h) :=
  decidable_of_iff (Low b w (h.2, h.1))
    ⟨fun s => ⟨s.bit1, s.bit0, s.at0, s.at1⟩, High.toLow⟩

/-- The 100 even rows use the actual cyclic carry equations, not an abstract map. -/
theorem decoded_edge : ∀ n, n < 100 →
    Low 10 (decode n) ((2 * (n / 10)) / 10, (2 * (n % 10)) / 10) ∧
    High 10 (decode n) ((2 * (n % 10)) / 10, (2 * (n / 10)) / 10) ∧
    decode (nextCode n) = next 10 false (decode n)
      ((2 * (n / 10)) / 10, (2 * (n % 10)) / 10)
      ((2 * (n % 10)) / 10, (2 * (n / 10)) / 10) := by
  decide +kernel

theorem decoded_step (n : Nat) (hn : n < 100) :
    Step 10 false (decode n) (decode (nextCode n)) := by
  have hs := decoded_edge n hn
  refine ⟨?_, _, _, hs.1, hs.2.1, hs.2.2⟩
  unfold Admissible decode
  omega

theorem decoded_step_unique (n : Nat) (hn : n < 100) (v : Row)
    (hs : Step 10 false (decode n) v) : v = decode (nextCode n) := by
  apply step_unique_of_nonneutral hs (decoded_step n hn)
  unfold decode
  omega

theorem nonuniform_step_even {g : Bool} {w v : Row}
    (hs : Step 10 g w v) (hv : ¬ Uniform v) : Even v := by
  have hnw : ¬ Uniform w := fun hu => hv (step_uniform hs hu)
  cases g with
  | true => exact False.elim (hv (overflow_step_uniform hs))
  | false =>
    rcases hs with ⟨hw, c, h, hc, hh, rfl⟩
    have hn : w.1 ≠ 9 ∨ w.2 ≠ 9 := by unfold Uniform at hnw; omega
    rw [nonoverflow_formula hw hc hh hn]
    unfold Even
    omega

theorem path_nonuniform_last_even {gs : List Bool} {w v : Row}
    (hp : Path 10 gs w v) (hne : gs ≠ []) (hv : ¬ Uniform v) : Even v := by
  induction hp with
  | nil => exact False.elim (hne rfl)
  | @cons g gs w z v hs hp ih =>
    cases hp with
    | nil => exact nonuniform_step_even hs hv
    | cons hs' hp' => exact ih (by simp) hv

theorem nonuniform_path_no_overflow {gs : List Bool} {w v : Row}
    (hp : Path 10 gs w v) (hv : ¬ Uniform v) : ∀ g ∈ gs, g = false := by
  intro g hg
  cases g with
  | false => rfl
  | true => exact False.elim (hv (path_with_overflow_uniform hp hg))

theorem path_decode (gs : List Bool) (n : Nat) (hn : n < 100) (v : Row)
    (hp : Path 10 gs (decode n) v) (hg : ∀ g ∈ gs, g = false) :
    v = decode (iterate gs.length n) := by
  induction gs generalizing n v with
  | nil => cases hp; rfl
  | cons g gs ih =>
    cases hp with
    | @cons _ _ _ z _ hs hp =>
      have hf : g = false := hg g List.mem_cons_self
      subst g
      have hz := decoded_step_unique n hn z hs
      subst z
      exact ih _ (nextCode_lt n hn) v hp (fun g hmem => hg g (List.mem_cons_of_mem _ hmem))

theorem iterate_path (t n : Nat) (hn : n < 100) :
    Path 10 (List.replicate t false) (decode n) (decode (iterate t n)) := by
  induction t generalizing n with
  | zero => exact Path.nil _
  | succ t ih =>
    exact Path.cons (decoded_step n hn) (ih _ (nextCode_lt n hn))

theorem iterate_add (t s n : Nat) : iterate (t + s) n = iterate t (iterate s n) := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    simpa only [Nat.add_succ, iterate] using ih (nextCode n)

theorem period_pos (n : Nat) : 0 < period n := by unfold period; split <;> decide

/-- Least positive return times, checked exhaustively for the 90 nonuniform rows. -/
theorem least_period_data : ∀ n, n < 100 → n % 11 ≠ 0 →
    iterate (period n) n = n ∧
      ∀ t, t < period n → 0 < t → iterate t n ≠ n := by
  decide +kernel

theorem iterate_mod_period (n : Nat) (hn : n < 100) (hu : n % 11 ≠ 0) :
    ∀ t, iterate t n = iterate (t % period n) n := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < period n
    · rw [Nat.mod_eq_of_lt ht]
    · have hpos := period_pos n
      have he : t = (t - period n) + period n := by omega
      have hm : t % period n = (t - period n) % period n := by
        calc
          t % period n = ((t - period n) + period n) % period n := congrArg (· % period n) he
          _ = (t - period n) % period n := Nat.add_mod_right _ _
      calc
        iterate t n = iterate (t - period n) n := by
          rw [he, iterate_add, (least_period_data n hn hu).1]
          simp
        _ = iterate ((t - period n) % period n) n := ih _ (by omega)
        _ = iterate (t % period n) n := by rw [hm]

/-- The finite least-period checks imply all-time return divisibility. -/
theorem returns_iff (n : Nat) (hn : n < 100) (hu : n % 11 ≠ 0) (t : Nat) :
    iterate t n = n ↔ period n ∣ t := by
  rw [iterate_mod_period n hn hu t]
  constructor
  · intro he
    have hz : t % period n = 0 := by
      by_cases hz : t % period n = 0
      · exact hz
      · exact False.elim ((least_period_data n hn hu).2 _
          (Nat.mod_lt _ (period_pos n)) (by omega) he)
    exact Nat.dvd_of_mod_eq_zero hz
  · intro hd
    rw [Nat.mod_eq_zero_of_dvd hd]
    rfl

/-- Exact returns of actual bulk paths, for every temporal length. -/
theorem bulk_returns_iff (n : Nat) (hn : n < 100) (hu : n % 11 ≠ 0) (t : Nat) :
    Path 10 (List.replicate t false) (decode n) (decode n) ↔ period n ∣ t := by
  constructor
  · intro hp
    have he := path_decode (List.replicate t false) n hn (decode n) hp
      (by intro g hg; simpa using (List.mem_replicate.mp hg).2)
    simp only [List.length_replicate] at he
    have hcode : iterate t n = n :=
      decode_injective _ _ (iterate_lt t n hn) hn he.symm
    exact (returns_iff n hn hu t).mp hcode
  · intro hd
    have hp := iterate_path t n hn
    rwa [(returns_iff n hn hu t).mpr hd] at hp

def representatives : List Nat := [9, 3, 15, 1, 5]
def cycle (n : Nat) : List Nat := (List.range (period n)).map (fun t => iterate t n)
def cycles : List (List Nat) := representatives.map cycle

theorem cycles_cover : ∀ n, n < 100 → (n % 11 ≠ 0 ↔ n ∈ cycles.flatten) := by
  decide +kernel

theorem cycles_disjoint : cycles.flatten.Nodup := by decide +kernel

theorem cycles_lengths : cycles.map List.length = [10, 10, 10, 30, 30] := by
  decide +kernel

theorem cycles_edges : ∀ c ∈ cycles, ∀ i, i < c.length →
    nextCode (c.getD i 0) = c.getD ((i + 1) % c.length) 0 := by
  decide +kernel

theorem cycles_bounded : ∀ n ∈ cycles.flatten, n < 100 := by decide +kernel

/-- Every enumerated cycle edge is an edge of the actual cyclic-carry bulk map. -/
theorem cycles_actual_edges (c : List Nat) (hc : c ∈ cycles) (i : Nat) (hi : i < c.length) :
    Step 10 false (decode (c.getD i 0)) (decode (c.getD ((i + 1) % c.length) 0)) := by
  have hm : c.getD i 0 ∈ c := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hb : c.getD i 0 < 100 := cycles_bounded _ (List.mem_flatten.mpr ⟨c, hc, hm⟩)
  have hs := decoded_step (c.getD i 0) hb
  rwa [cycles_edges c hc i hi] at hs

def Recurrent (w : Row) : Prop := ∃ gs, gs ≠ [] ∧ Path 10 gs w w

/-- Exactly the 90 encoded nonuniform rows are recurrent; none are missing. -/
theorem recurrent_iff (w : Row) (hu : ¬ Uniform w) :
    Recurrent w ↔ ∃ n, n < 100 ∧ n % 11 ≠ 0 ∧ w = decode n := by
  constructor
  · rintro ⟨gs, hgs, hp⟩
    have he := path_nonuniform_last_even hp hgs hu
    have hw : Admissible 10 w := by
      cases hp with
      | nil => exact False.elim (hgs rfl)
      | cons hs hp => exact hs.1
    have hn := encode_lt hw
    have hd := decode_encode hw he
    refine ⟨encode w, hn, ?_, hd.symm⟩
    intro hz
    exact hu (hd ▸ (decode_uniform_iff (encode w) hn).mpr hz)
  · rintro ⟨n, hn, hnu, rfl⟩
    refine ⟨List.replicate (period n) false, ?_,
      (bulk_returns_iff n hn hnu (period n)).mpr (Nat.dvd_refl _)⟩
    have := period_pos n
    simp only [ne_eq, List.replicate_eq_nil_iff]
    omega

/-- Every nonuniform closed path belongs to the five cycles, with the stated period. -/
theorem closed_path_classification {gs : List Bool} {w : Row}
    (hp : Path 10 gs w w) (hne : gs ≠ []) (hu : ¬ Uniform w) :
    ∃ n, n < 100 ∧ n ∈ cycles.flatten ∧ w = decode n ∧
      (∀ g ∈ gs, g = false) ∧ period n ∣ gs.length := by
  obtain ⟨n, hn, hnu, hw⟩ := (recurrent_iff w hu).mp ⟨gs, hne, hp⟩
  have hg := nonuniform_path_no_overflow hp hu
  refine ⟨n, hn, (cycles_cover n hn).mp hnu, hw, hg, ?_⟩
  rw [hw] at hp
  have he := path_decode gs n hn (decode n) hp hg
  have hcode := decode_injective _ _ (iterate_lt gs.length n hn) hn he.symm
  exact (returns_iff n hn hnu gs.length).mp hcode

end PaperTwoCell.DecimalCycles

#print axioms PaperTwoCell.DecimalCycles.decoded_step
#print axioms PaperTwoCell.DecimalCycles.bulk_returns_iff
#print axioms PaperTwoCell.DecimalCycles.cycles_disjoint
#print axioms PaperTwoCell.DecimalCycles.recurrent_iff
#print axioms PaperTwoCell.DecimalCycles.closed_path_classification
