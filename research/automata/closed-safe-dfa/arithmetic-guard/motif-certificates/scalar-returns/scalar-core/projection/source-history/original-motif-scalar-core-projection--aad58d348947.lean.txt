import P196.OriginalMotifScalarTwoPrefixObstruction
import P196.OriginalMotifZeroDefectCommutation

/-!
Full original scalar-core projection, conditional on a supplied edge or return.
The original left path, scalar loop and overflow are retained. The original
right cap is replaced by an empty cap, and a present center by the phase scalar.
This changes the represented rows and gains. It preserves neither actual196
ancestry nor safety. It is not the existing zero-defect right normalization.

The seven private scalar/path adapters below are literal from qualified
OriginalMotifScalarTwoPrefixObstruction bad2754a97802472953df8258a299cea47b12cc3.
No private imported declarations or finite table evaluations are used.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarCoreProjection

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue P196.OriginalMotifZeroDefectCommutation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def scalarPort (h q : Nat) : State :=
  if q = 6 then ⟨h, 0, 0, if h = 0 then -1 else 6, true⟩
  else ⟨h, 1, 1, if h = 0 then -1 else 3, true⟩

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    t.overflow = s.overflow := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    exact ih.trans hnext

private theorem scalar_loop_state {h q : Nat} {s : State}
    {ys : List Nat} (hp : PairPath s [q] ys s)
    (hq : q = 6 ∨ q = 12) (hlow : s.low ≤ 1)
    (hoverflow : s.overflow = h) :
    s = scalarPort h q ∧ ys = [18 - q] := by
  cases hp with
  | cons he ht =>
    cases ht
    have hlo := congrArg State.low he.2.2.2.2
    change s.low = (q + s.low) / 10 at hlo
    have hhi := he.2.2.1
    have hh := he.2.2.2.1
    rcases hq with rfl | rfl
    · have hslo : s.low = 0 := by omega
      have hshi : s.high = 0 := by omega
      have hs : s = scalarPort h 6 := by
        calc
          s = nextState s 6 s.high := he.2.2.2.2
          _ = scalarPort h 6 := by
            simp only [nextState, scalarPort, if_pos rfl,
              hoverflow, hslo, hshi] <;> rfl
      refine ⟨hs, ?_⟩
      rw [hs]
      by_cases hz : h = 0
      · simp only [emit, scalarPort, if_pos rfl, ite_true, if_pos hz] <;> rfl
      · simp only [emit, scalarPort, if_pos rfl, ite_true, if_neg hz] <;> rfl
    · have hslo : s.low = 1 := by omega
      have hshi : s.high = 1 := by omega
      have hne : ¬ (12 : Nat) = 6 := by decide
      have hs : s = scalarPort h 12 := by
        calc
          s = nextState s 12 s.high := he.2.2.2.2
          _ = scalarPort h 12 := by
            simp only [nextState, scalarPort, if_neg hne,
              hoverflow, hslo, hshi] <;> rfl
      refine ⟨hs, ?_⟩
      rw [hs]
      by_cases hz : h = 0
      · simp only [emit, scalarPort, if_neg hne, if_pos hz] <;> rfl
      · simp only [emit, scalarPort, if_neg hne, if_neg hz] <;> rfl

private theorem initial_path_low {h : Nat} {s : State}
    {xs ys : List Nat} (hp : PairPath (initial h) xs ys s) :
    s.low ≤ 1 := by
  obtain ⟨_, _, _, _, hl⟩ :=
    path_charge_budget hp (by exact Nat.zero_le 1)
  exact hl

private theorem singleton_loop_data {s : State} {q : Nat}
    {ys : List Nat} (hp : PairPath s [q] ys s) :
    Transition s q s ∧ ys = [emit s q s.high] := by
  cases hp with
  | cons hst htail =>
    cases htail
    exact ⟨hst, rfl⟩

private theorem edge_scalar_carries {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    e.port.low = q / 10 ∧ e.port.high = q / 10 := by
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  obtain ⟨he, _⟩ := singleton_loop_data hp
  have hl := initial_path_low e.prefixPath
  have hlo := congrArg State.low he.2.2.2.2
  change e.port.low = (q + e.port.low) / 10 at hlo
  have hhi := he.2.2.1
  have hhigh := he.2.2.2.1
  rcases hq with rfl | rfl <;> constructor <;> omega

private theorem edge_scalar_target {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    b.motif = [18 - q] := by
  have hl := edge_motif_length e
  rw [hm] at hl
  change b.motif.length = 1 at hl
  have hnot : (9 : Nat) ∉ a.motif := by
    rw [hm]
    rcases hq with rfl | rfl <;> simp
  have hmass := motif_edge_charge_no_nine e hnot
  cases hb : b.motif with
  | nil =>
    simp only [hb, List.length_nil] at hl
    omega
  | cons r rs =>
    have hrs : rs = [] := List.length_eq_zero.mp (by
      simp only [hb, List.length_cons] at hl
      omega)
    rw [hm, hb, hrs] at hmass
    rcases hq with rfl | rfl
    · change r + 0 + 9 * 0 = 2 * (6 + 0) at hmass
      have hr : r = 12 := by omega
      simp only [hb, hrs, hr]
    · change r + 0 + 9 * 2 = 2 * (12 + 0) at hmass
      have hr : r = 6 := by omega
      simp only [hb, hrs, hr]

private theorem edge_scalar_port {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    e.port = scalarPort e.overflow q := by
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  have hl := initial_path_low e.prefixPath
  have ho := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at ho
  exact (scalar_loop_state hp hq hl ho).1


private def coreCenter (q : Nat) (c : Option Nat) : Option Nat :=
  c.map (fun _ => q)

private def coreGain (h : Nat) (c : Option Nat) : Nat :=
  if h = 0 then 0 else c.toList.length

/-- Retain the exact original left cap and motif, with empty right cap and
the phase scalar at each present center. This is a new family of rows. -/
def scalarCore (a : Frame) : Frame :=
  ⟨a.left, a.motif, [], coreCenter (a.motif.getD 0 0) a.center⟩

private theorem scalar_core_terminal_data
    (h q : Nat) (hq : q = 6 ∨ q = 12) (hh : h ≤ 1)
    (t : State) (ht : t.overflow = h) (c : Option Nat) :
    Terminal (scalarPort h q) (coreCenter q c) ∧
    (terminalExtra (scalarPort h q) (coreCenter q c)).toList =
      motifPower [18-q] (coreGain h c) ∧
    terminalCenter (scalarPort h q) (coreCenter q c) =
      coreCenter (18-q) (terminalCenter t c) := by
  have hc : h = 0 ∨ h = 1 := by omega
  rcases hc with rfl | rfl <;>
    rcases hq with rfl | rfl <;>
    cases c <;>
    simp [coreCenter, coreGain, scalarPort, Terminal,
      terminalExtra, terminalCenter, ht, motifPower]

/-- Every supplied scalar edge with rigid left layout has a full original
scalar-core edge. It retains the original overflow, loop port, prefix output
and loop output. Its finish is the loop port and its gain is exactly the
new terminal contribution. No equality with the original represented rows
or right gain is asserted. -/
theorem scalar_core_edge {a b : Frame}
    (e : MotifEdge a b) (q : Nat)
    (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (hleft : e.outLeft = b.left) (hbridge : e.bridge = []) :
    ∃ v : MotifEdge (scalarCore a) (scalarCore b),
      v.overflow = e.overflow ∧ v.port = e.port ∧
      v.finish = e.port ∧ v.outLeft = e.outLeft ∧
      v.outMotif = e.outMotif ∧ v.outRight = [] ∧
      v.bridge = [] ∧ v.leftAdded = 0 ∧
      v.rightAdded = v.added ∧
      v.added = (if e.overflow = 0 then 0 else a.center.toList.length) ∧
      centralDefect (scalarCore a) = 0 := by
  have htarget := edge_scalar_target e q hq hm
  have hport := edge_scalar_port e q hq hm
  have ho := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at ho
  have hf : e.finish.overflow = e.overflow :=
    (path_overflow e.suffix).trans ho
  obtain ⟨ht, hx, hc⟩ :=
    scalar_core_terminal_data e.overflow q hq e.start_valid
      e.finish hf a.center
  have hma : a.motif.getD 0 0 = q := by rw [hm]; rfl
  have hmb : b.motif.getD 0 0 = 18-q := by rw [htarget]; rfl
  have hterminal : Terminal e.port (scalarCore a).center := by
    change Terminal e.port (coreCenter (a.motif.getD 0 0) a.center)
    rw [hma, hport]
    exact ht
  have hout : b.motif = e.outMotif := by
    have hb := e.bridge_layout
    simpa only [hbridge, List.append_nil, List.nil_append] using hb
  have hright :
      ([] : List Nat) ++ ([] ++
        (terminalExtra e.port (scalarCore a).center).toList) =
      motifPower (scalarCore b).motif (coreGain e.overflow a.center) ++
        (scalarCore b).right := by
    change ([] : List Nat) ++ ([] ++
      (terminalExtra e.port (coreCenter (a.motif.getD 0 0) a.center)).toList) =
      motifPower b.motif (coreGain e.overflow a.center) ++ []
    rw [hma, hport, htarget]
    simpa only [List.nil_append, List.append_nil] using hx
  have hcenter : terminalCenter e.port (scalarCore a).center =
      (scalarCore b).center := by
    change terminalCenter e.port
      (coreCenter (a.motif.getD 0 0) a.center) =
      coreCenter (b.motif.getD 0 0) b.center
    rw [hma, hmb, hport, ← e.center_layout]
    exact hc
  let v : MotifEdge (scalarCore a) (scalarCore b) := {
    overflow := e.overflow
    port := e.port
    finish := e.port
    outLeft := e.outLeft
    outMotif := e.outMotif
    outRight := []
    bridge := []
    added := coreGain e.overflow a.center
    leftAdded := 0
    rightAdded := coreGain e.overflow a.center
    added_split := by simp
    start_valid := e.start_valid
    prefixPath := e.prefixPath
    loop := e.loop
    suffix := PairPath.nil e.port
    terminal := hterminal
    left_layout := by
      change e.outLeft = (b.left ++ motifPower b.motif 0) ++ []
      simpa only [motifPower, List.append_nil] using hleft
    bridge_layout := by
      change b.motif ++ [] = [] ++ e.outMotif
      simpa only [List.append_nil, List.nil_append] using hout
    right_layout := hright
    center_layout := hcenter }
  have hz : centralDefect (scalarCore a) = 0 := by
    apply (motif_edge_zero_defect_iff_commutation v).mpr
    change a.motif ++
        fullCoefficients (⟨[], coreCenter (a.motif.getD 0 0) a.center⟩ : Word) =
      fullCoefficients (⟨[], coreCenter (a.motif.getD 0 0) a.center⟩ : Word) ++
        a.motif.reverse
    rw [hm]
    cases a.center <;> simp [coreCenter, fullCoefficients]
  exact ⟨v, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hz⟩

/-- A full scalar6/12 return projects to a full zero-defect return with
exactly the same original left frames, overflow calendar and loop ports.
This reduces abstract scalar-return existence to its prefix and center
presence schedule; it does not transport safety or actual196 entry. -/
theorem returned_scalar_core_projection
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∃ (g : Nat → Frame)
      (v : ∀ j, j < p → MotifEdge (g j) (g (j+1))),
      g p = g 0 ∧ (∀ j, g j = scalarCore (f j)) ∧
      (∀ j (hj : j < p),
        (v j hj).overflow = (e j hj).overflow ∧
        (v j hj).port = (e j hj).port ∧
        (v j hj).finish = (e j hj).port ∧
        (v j hj).outLeft = (e j hj).outLeft ∧
        (v j hj).outMotif = (e j hj).outMotif ∧
        (v j hj).outRight = [] ∧
        (v j hj).bridge = [] ∧
        (v j hj).leftAdded = 0 ∧
        (v j hj).rightAdded = (v j hj).added ∧
        (v j hj).added =
          (if (e j hj).overflow = 0 then 0
            else (f j).center.toList.length) ∧
        centralDefect (g j) = 0) := by
  classical
  have hm : ∀ j, j ≤ p →
      (f j).motif = [6] ∨ (f j).motif = [12] := by
    intro j
    induction j with
    | zero => exact fun _ => hinitial
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h6 | h12
      · exact Or.inr (edge_scalar_target (e j (by omega))
          6 (Or.inl rfl) h6)
      · exact Or.inl (edge_scalar_target (e j (by omega))
          12 (Or.inr rfl) h12)
  let g : Nat → Frame := fun j => scalarCore (f j)
  have each : ∀ j (hj : j < p),
      ∃ u : MotifEdge (g j) (g (j+1)),
        u.overflow = (e j hj).overflow ∧
        u.port = (e j hj).port ∧
        u.finish = (e j hj).port ∧
        u.outLeft = (e j hj).outLeft ∧
        u.outMotif = (e j hj).outMotif ∧
        u.outRight = [] ∧ u.bridge = [] ∧ u.leftAdded = 0 ∧
        u.rightAdded = u.added ∧
        u.added = (if (e j hj).overflow = 0 then 0
          else (f j).center.toList.length) ∧
        centralDefect (g j) = 0 := by
    intro j hj
    have hr := returning_cycle_rigid_left p f e hreturn j hj
    have hne : (f (j+1)).motif ≠ [] := by
      rcases hm (j+1) (by omega) with hh | hh <;>
        simp only [hh, List.cons_ne_nil, not_false_eq_true]
    have hg := hr.2.2.1 hne
    have hleft : (e j hj).outLeft = (f (j+1)).left := by
      have hh := (e j hj).left_layout
      simpa only [hg, hr.2.1, motifPower, List.append_nil] using hh
    rcases hm j (by omega) with h6 | h12
    · exact scalar_core_edge (e j hj) 6 (Or.inl rfl) h6 hleft hr.2.1
    · exact scalar_core_edge (e j hj) 12 (Or.inr rfl) h12 hleft hr.2.1
  let v : ∀ j, j < p → MotifEdge (g j) (g (j+1)) :=
    fun j hj => Classical.choose (each j hj)
  refine ⟨g, v, ?_, (fun _ => rfl), ?_⟩
  · exact congrArg scalarCore hreturn
  · intro j hj
    exact Classical.choose_spec (each j hj)

#print axioms P196.OriginalMotifScalarCoreProjection.scalarCore
#print axioms P196.OriginalMotifScalarCoreProjection.scalar_core_edge
#print axioms P196.OriginalMotifScalarCoreProjection.returned_scalar_core_projection

end P196.OriginalMotifScalarCoreProjection
