import P196.Automata.Actual196.FoldedDFA.TerminalSaturation.Boolean

/-! A repeat-free certificate of reachability for the fixed transition
criterion. The bound counts arithmetic edges, with their full admissible
input widths. -/
namespace Fusion196.TerminalSaturation
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety.FinitePrefixCertificate
open Agent104.DFASafety.MonitorProof
open Agent104.DFASafety.NativeEncodingCompleteness
set_option autoImplicit false

/-- The predecessor list runs backward from the target to the seed. -/
inductive Route {N : Nat} (M : DFA N) : Cell N → List (Cell N) → Prop
  | seedCell : Route M (cell M seed) []
  | extend {u v : Cell N} {tail : List (Cell N)} :
      Route M u tail → Edge M u v → Route M v (u :: tail)

theorem route_forced {N : Nat} {M : DFA N} {u : Cell N} {tail : List (Cell N)}
    (hr : Route M u tail) : Forced M u := by
  induction hr with
  | seedCell => exact .seedCell
  | extend _ h ih => exact .next ih h

private theorem route_suffix {N : Nat} {M : DFA N} {u v : Cell N}
    {tail : List (Cell N)} (hr : Route M u tail) (hd : (u :: tail).Nodup)
    (hv : v ∈ u :: tail) : ∃ tail', Route M v tail' ∧ (v :: tail').Nodup := by
  induction hr with
  | seedCell =>
    have eq : v = cell M seed := by simpa using hv
    subst v
    exact ⟨[], .seedCell, hd⟩
  | @extend p q rest hroute he ih =>
    rcases List.mem_cons.mp hv with eq | hm
    · subst v
      exact ⟨p :: rest, .extend hroute he, hd⟩
    · exact ih (List.nodup_cons.mp hd).2 hm

theorem simple_route {N : Nat} {M : DFA N} {u : Cell N}
    (hf : Forced M u) : ∃ tail, Route M u tail ∧ (u :: tail).Nodup := by
  classical
  induction hf with
  | seedCell => exact ⟨[], .seedCell, by simp⟩
  | @next p q _ edge ih =>
    obtain ⟨tail, route, nd⟩ := ih
    by_cases repeated : q ∈ p :: tail
    · exact route_suffix route nd repeated
    · exact ⟨p :: tail, .extend route edge, List.nodup_cons.mpr ⟨repeated, nd⟩⟩

theorem forced_center_valid {N : Nat} {M : DFA N} {u : Cell N}
    (hf : Forced M u) : CenterValid u.2 := by
  cases hf with
  | seedCell => change CenterValid (some 18); decide
  | next _ he =>
    obtain ⟨L,q,ha,_,eq⟩ := he
    rw [eq]
    exact admissible_inputCenter_valid _ _ (NormalizationBridge.admissible_next q L ha)

private def encode {N : Nat} (u : Cell N) (hu : CenterValid u.2) : Fin (N * 11) :=
  ⟨u.1.val * 11 + centerCode u.2, by
    have hq := u.1.isLt
    have hz := centerCode_lt _ hu
    omega⟩

private theorem encode_injective {N : Nat} {u v : Cell N}
    (hu : CenterValid u.2) (hv : CenterValid v.2) (eq : encode u hu = encode v hv) :
    u = v := by
  have h := congrArg Fin.val eq
  change u.1.val * 11 + centerCode u.2 = v.1.val * 11 + centerCode v.2 at h
  have hu' := centerCode_lt _ hu
  have hv' := centerCode_lt _ hv
  have hstate : u.1 = v.1 := Fin.ext (by omega)
  have hcenter : (⟨centerCode u.2,hu'⟩ : Fin 11) = ⟨centerCode v.2,hv'⟩ :=
    Fin.ext (by simp; omega)
  have hz := congrArg decodeCenter hcenter
  rw [decodeCenter_code _ hu, decodeCenter_code _ hv] at hz
  exact Prod.ext hstate hz

/-- Every forced cell has a path with strictly fewer than N * 11
arithmetic edges. Each of the eleven valid centers occupies its own cell. -/
theorem forced_iff_bounded_route {N : Nat} (M : DFA N) (u : Cell N) :
    Forced M u ↔ ∃ tail, Route M u tail ∧ tail.length < N * 11 := by
  constructor
  · intro hf
    obtain ⟨tail, route, nd⟩ := simple_route hf
    let s := u :: tail
    have valid (i : Fin s.length) : CenterValid (s.get i).2 := by
      obtain ⟨_, r, _⟩ := route_suffix route nd (List.get_mem s i)
      exact forced_center_valid (route_forced r)
    let f (i : Fin s.length) : Fin (N * 11) := encode (s.get i) (valid i)
    have different (i j : Fin s.length) (hij : i.val < j.val) : s.get i ≠ s.get j := by
      have h : s.Pairwise (fun a b => a ≠ b) := nd
      exact List.pairwise_iff_getElem.mp h _ _ i.isLt j.isLt hij
    have bound := fin_injective_le _ _ f (by
      intro i j h
      have eq := encode_injective (valid i) (valid j) h
      apply Fin.ext
      have hnlt : ¬ i.val < j.val := fun lt => different i j lt eq
      have hngt : ¬ j.val < i.val := fun gt => different j i gt eq.symm
      omega)
    have hb : tail.length + 1 ≤ N * 11 := bound
    exact ⟨tail, route, by omega⟩
  · rintro ⟨_,route,_⟩
    exact route_forced route

/-- Checking for forbidden endpoints up to N * 11 - 1 arithmetic edges
characterizes existence of the original Boolean certificate for these
transitions. This equivalence leaves the search for the table open. -/
theorem fixed_transitions_certificate_iff_bounded {N : Nat} (M : DFA N) :
    (∃ B : BooleanDFA N, SameSteps B.toDFA M ∧
      ∃ raw : Fin N → Agent104.DFASafety.MonitorState → Bool,
      ∃ rb : Agent107.FoldedTransducer.State → Fin N → Fin N → Bool,
        Agent104.DFASafety.checkBooleanCertificate196 B raw rb = true) ↔
      (∀ u tail, Route M u tail → tail.length < N * 11 → ¬ Forbidden M u) := by
  rw [fixed_transitions_certificate_iff]
  constructor
  · exact fun h u _ hr _ => h u (route_forced hr)
  · intro h u hf
    obtain ⟨tail,hr,hl⟩ := (forced_iff_bounded_route M u).mp hf
    exact h u tail hr hl

#print axioms forced_iff_bounded_route
#print axioms fixed_transitions_certificate_iff_bounded
end Fusion196.TerminalSaturation
