import P196.OriginalMotifCarryBudget
import P196.OriginalMotifZeroDefectTransport
import P196.OriginalMotifWidthBudget

/-!
Right-cap resource accounting for complete original scalar-six/twelve
edges. Both carries and the growth delay remain explicit.
The four initial scalar/path adapters and six finite-carrier adapters are
literal qualified c1c44 reuse. The phase-classification proof fragment is
credited to the reviewed, source-only FlatDebt draft.
No private declaration is imported. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifSixTwelveRightAlias

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifCarryBudget
open P196.OriginalMotifZeroDefectCommutation
open P196.OriginalMotifZeroDefectTransport
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifPrefixCycle
open P196.OriginalMotifWidthBudget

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


private def frontStock (q : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => if r = q then frontStock q rs + 1 else 0

private def scalarAlias (q : Nat) : Nat :=
  if q = 6 then 15 else 3

private def PureCentral (q : Nat) (xs : List Nat) (c : Option Nat) : Prop :=
  (∀ r, r ∈ xs → r = q) ∧ (c = none ∨ c = some q)

private def SuffixState (h q : Nat) (s : State) : Prop :=
  s.overflow = h ∧
  s.low = (if q = 6 then 0 else 1) ∧
  s.high ≤ 1 ∧
  (h = 0 → s.high = (if q = 6 then 0 else 1) ∧ s.delay = -1) ∧
  (h = 1 → s.delay = Int.ofNat ((q + s.high) % 10))

private theorem scalar_port_suffix_state
    (h q : Nat) (hq : q = 6 ∨ q = 12) (hh : h ≤ 1) :
    SuffixState h q (scalarPort h q) := by
  have hc : h = 0 ∨ h = 1 := by omega
  rcases hc with rfl | rfl <;>
    rcases hq with rfl | rfl <;>
    simp [SuffixState, scalarPort]

private theorem edge_suffix_state {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    SuffixState e.overflow q e.port := by
  obtain ⟨_, _, _, _, hl⟩ :=
    path_charge_budget e.prefixPath (by exact Nat.zero_le 1)
  have ho := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at ho
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  have hs := (scalar_loop_state hp hq hl ho).1
  rw [hs]
  exact scalar_port_suffix_state e.overflow q hq e.start_valid



private theorem stock_emission_input
    {h q r : Nat} {s t : State}
    (hq : q = 6 ∨ q = 12) (hh : h ≤ 1)
    (he : Transition s r t) (hs : SuffixState h q s)
    (hAvoid : h = 1 → r ≠ scalarAlias q)
    (hem : emit s r t.high = 18 - q) :
    r = q ∧ (h = 0 → t.high = (if q = 6 then 0 else 1)) := by
  have hr := he.1
  have ht := he.2.2.1
  have hcarry := he.2.2.2.1
  have hl := hs.2.1
  have hb := hs.2.2.1
  have hc : h = 0 ∨ h = 1 := by omega
  rcases hc with h0 | h1
  · have hf := hs.2.2.2.1 h0
    have hem' : (r + s.low) % 10 + (r + t.high) % 10 = 18 - q := by
      simpa only [emit, hs.1, h0, if_pos rfl, ite_true] using hem
    rcases hq with rfl | rfl
    · simp only [if_pos rfl, ite_true] at hl hf
      have heq : r = 6 := by omega
      have hhi : t.high = 0 := by omega
      exact ⟨heq, fun _ => by simpa only [if_pos rfl, ite_true] using hhi⟩
    · have hne : ¬ (12 : Nat) = 6 := by decide
      simp only [if_neg hne] at hl hf
      have heq : r = 12 := by omega
      have hhi : t.high = 1 := by omega
      exact ⟨heq, fun _ => by simpa only [if_neg hne] using hhi⟩
  · have hd := congrArg Int.toNat (hs.2.2.2.2 h1)
    change s.delay.toNat = (q + s.high) % 10 at hd
    have hem' : (r + s.low) % 10 + s.delay.toNat = 18 - q := by
      simpa only [emit, hs.1, h1, if_neg (by decide : ¬ (1 : Nat) = 0)]
        using hem
    have ha := hAvoid h1
    rcases hq with rfl | rfl
    · simp only [scalarAlias, if_pos rfl, ite_true] at hl ha
      have heq : r = 6 := by
        by_cases hz : s.high = 0
        · omega
        · have hone : s.high = 1 := by omega
          omega
      refine ⟨heq, ?_⟩
      intro hz
      omega
    · have hne : ¬ (12 : Nat) = 6 := by decide
      simp only [scalarAlias, if_neg hne] at hl ha
      have heq : r = 12 := by
        by_cases hz : s.high = 0
        · omega
        · have hone : s.high = 1 := by omega
          omega
      refine ⟨heq, ?_⟩
      intro hz
      omega

private theorem stock_emission_step
    {h q r : Nat} {s t : State}
    (hq : q = 6 ∨ q = 12) (hh : h ≤ 1)
    (he : Transition s r t) (hs : SuffixState h q s)
    (hAvoid : h = 1 → r ≠ scalarAlias q)
    (hem : emit s r t.high = 18 - q) :
    r = q ∧ SuffixState h q t := by
  obtain ⟨hr, hflat⟩ := stock_emission_input hq hh he hs hAvoid hem
  have ho := congrArg State.overflow he.2.2.2.2
  change t.overflow = s.overflow at ho
  have hl := congrArg State.low he.2.2.2.2
  change t.low = (r + s.low) / 10 at hl
  have hd := congrArg State.delay he.2.2.2.2
  change t.delay =
    (if s.overflow = 0 then -1 else Int.ofNat ((r + t.high) % 10)) at hd
  have hlow : t.low = (if q = 6 then 0 else 1) := by
    rw [hl, hr, hs.2.1]
    rcases hq with rfl | rfl <;> decide
  rw [hs.1, hr] at hd
  refine ⟨hr, ho.trans hs.1, hlow, he.2.2.1, ?_, ?_⟩
  · intro hz
    refine ⟨hflat hz, ?_⟩
    simpa only [hz, if_pos rfl, ite_true] using hd
  · intro hone
    simpa only [hone, if_neg (by decide : ¬ (1 : Nat) = 0)] using hd



private theorem terminal_front_zero
    {h q : Nat} {s : State} {c : Option Nat}
    (hq : q = 6 ∨ q = 12) (hh : h ≤ 1)
    (hs : SuffixState h q s) (ht : Terminal s c)
    (hnon : ¬ PureCentral q [] c) :
    frontStock (18-q) (terminalExtra s c).toList = 0 := by
  cases c with
  | none =>
    apply False.elim
    apply hnon
    refine ⟨?_, Or.inl rfl⟩
    intro r hr
    cases hr
  | some v =>
    have hvne : v ≠ q := by
      intro hv
      subst v
      apply hnon
      refine ⟨?_, Or.inr rfl⟩
      intro r hr
      cases hr
    have hv := ht.2.1
    have heven := ht.2.2.1
    have hcarry := ht.2.2.2
    by_cases hz : h = 0
    · have ho : s.overflow = 0 := hs.1.trans hz
      simp only [terminalExtra, ho, if_pos rfl, ite_true,
        Option.toList_none, frontStock]
    · have hone : h = 1 := by omega
      have ho : s.overflow = 1 := hs.1.trans hone
      have hd := congrArg Int.toNat (hs.2.2.2.2 hone)
      change s.delay.toNat = (q + s.high) % 10 at hd
      have hl := hs.2.1
      have hb := hs.2.2.1
      have hne :
          (v + s.low) % 10 + s.delay.toNat ≠ 18-q := by
        intro hem
        rcases hq with rfl | rfl
        · simp only [if_pos rfl, ite_true] at hl
          by_cases hhigh : s.high = 0
          · omega
          · have hhigh' : s.high = 1 := by omega
            omega
        · have h12 : ¬ (12 : Nat) = 6 := by decide
          simp only [if_neg h12] at hl
          by_cases hhigh : s.high = 0
          · omega
          · have hhigh' : s.high = 1 := by omega
            omega
      have hextra : terminalExtra s (some v) =
          some ((v + s.low) % 10 + s.delay.toNat) := by
        unfold terminalExtra
        rw [ho] <;> rfl
      rw [hextra]
      change frontStock (18-q) [(v + s.low) % 10 + s.delay.toNat] = 0
      simp only [frontStock, if_neg hne]

private theorem suffix_front_bound
    (h q : Nat) (hq : q = 6 ∨ q = 12) (hh : h ≤ 1)
    {s t : State} {xs ys : List Nat} {c : Option Nat}
    (hp : PairPath s xs ys t) :
    SuffixState h q s → Terminal t c →
    (¬ PureCentral q xs c) →
    (h = 1 → ∀ r, r ∈ xs → r ≠ scalarAlias q) →
    frontStock (18-q) (ys ++ (terminalExtra t c).toList) ≤
      frontStock q xs := by
  induction hp with
  | nil s =>
    intro hs ht hnon hAvoid
    have hz := terminal_front_zero hq hh hs ht hnon
    change frontStock (18-q) (terminalExtra s c).toList ≤ 0
    simpa only [hz] using (Nat.le_refl 0)
  | @cons s t u r xs ys he ht ih =>
    intro hs hterm hnon hAvoid
    by_cases hem : emit s r t.high = 18-q
    · have ha : h = 1 → r ≠ scalarAlias q := by
        intro hg
        exact hAvoid hg r (List.Mem.head xs)
      obtain ⟨hr, hnext⟩ := stock_emission_step hq hh he hs ha hem
      have hnonTail : ¬ PureCentral q xs c := by
        intro hpure
        apply hnon
        refine ⟨?_, hpure.2⟩
        intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · exact hz.trans hr
        · exact hpure.1 z hz
      have haTail : h = 1 → ∀ z, z ∈ xs → z ≠ scalarAlias q := by
        intro hg z hz
        exact hAvoid hg z (List.Mem.tail r hz)
      have hbound := ih hnext hterm hnonTail haTail
      have hemq : emit s q t.high = 18-q := by
        simpa only [hr] using hem
      simpa only [List.cons_append, frontStock, hr, hemq,
        if_pos rfl, ite_true] using Nat.succ_le_succ hbound
    · simp only [List.cons_append, frontStock, if_neg hem]
      exact Nat.zero_le _



private theorem front_power (q n : Nat) (xs : List Nat) :
    frontStock q (motifPower [q] n ++ xs) = n + frontStock q xs := by
  induction n with
  | zero =>
    simp only [motifPower, List.nil_append, Nat.zero_add]
  | succ n ih =>
    rw [motifPower, List.append_assoc]
    change frontStock q (q :: (motifPower [q] n ++ xs)) =
      n + 1 + frontStock q xs
    simp only [frontStock, if_pos rfl, ite_true]
    rw [ih]
    omega

private theorem constant_word_commutes (q : Nat) (xs : List Nat) :
    (∀ r, r ∈ xs → r = q) → [q] ++ xs = xs ++ [q] := by
  induction xs with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro hx
    have hr := hx r (List.Mem.head rs)
    subst r
    have ht : ∀ z, z ∈ rs → z = q := by
      intro z hz
      exact hx z (List.Mem.tail q hz)
    have he := ih ht
    exact congrArg (List.cons q) he

private theorem pure_central_zero {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hm : a.motif = [q])
    (hpure : PureCentral q a.right a.center) :
    centralDefect a = 0 := by
  apply (motif_edge_zero_defect_iff_commutation e).mpr
  have hall : ∀ r,
      r ∈ fullCoefficients (⟨a.right, a.center⟩ : Word) → r = q := by
    intro r hr
    change r ∈ (a.right ++ a.center.toList) ++ a.right.reverse at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hpure.1 r hr
      · rcases hpure.2 with hc | hc
        · rw [hc] at hr
          change r ∈ ([] : List Nat) at hr
          cases hr
        · rw [hc] at hr
          change r ∈ [q] at hr
          rcases List.mem_cons.mp hr with heq | hnil
          · exact heq
          · cases hnil
    · exact hpure.1 r (List.mem_reverse.mp hr)
  have hcomm := constant_word_commutes q
    (fullCoefficients (⟨a.right, a.center⟩ : Word)) hall
  simpa only [hm, List.reverse_cons, List.reverse_nil, List.nil_append]
    using hcomm

private theorem scalar_right_budget {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (hlayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [18-q] e.rightAdded ++ b.right)
    (hNonzero : centralDefect a ≠ 0)
    (hAvoid : e.overflow = 1 →
      ∀ r, r ∈ a.right → r ≠ scalarAlias q) :
    e.rightAdded + frontStock (18-q) b.right ≤ frontStock q a.right := by
  have hs := edge_suffix_state e q hq hm
  have hnon : ¬ PureCentral q a.right a.center := by
    intro hpure
    exact hNonzero (pure_central_zero e q hm hpure)
  have hbound := suffix_front_bound e.overflow q hq e.start_valid
    e.suffix hs e.terminal hnon hAvoid
  rw [hlayout, front_power] at hbound
  exact hbound


private def targetEdge {a b c : Frame} (e : MotifEdge a b)
    (h : b = c) : MotifEdge a c := h ▸ e

private def cycleNext (t : Nat) (ht : 0 < t) (j : Fin t) : Fin t :=
  if hj : j.val + 1 < t then ⟨j.val + 1, hj⟩ else ⟨0, ht⟩

private theorem cycle_target_eq (t : Nat) (ht : 0 < t)
    (f : Nat → Frame) (hreturn : f t = f 0) (j : Fin t) :
    f (j.val + 1) = f (cycleNext t ht j).val := by
  by_cases hj : j.val + 1 < t
  · simp only [cycleNext, dif_pos hj]
  · have hlast : j.val + 1 = t := by
      have hb := j.isLt
      omega
    simpa only [cycleNext, dif_neg hj, hlast, dif_neg (Nat.lt_irrefl t)]
      using hreturn

private def cycleDynamics
    (t : Nat) (ht : 0 < t) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j + 1)))
    (hreturn : f t = f 0) : MotifDynamics t where
  frame := fun j => f j.val
  next := cycleNext t ht
  edge := fun j => targetEdge (e j.val j.isLt)
    (cycle_target_eq t ht f hreturn j)

private theorem cycle_phase_at
    (t : Nat) (ht : 0 < t) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j + 1)))
    (hreturn : f t = f 0) (j : Nat) (hj : j < t) :
    (certificateState (cycleDynamics t ht f e hreturn)
      ⟨0, ht⟩ 2 j).1 = ⟨j, hj⟩ := by
  revert hj
  induction j with
  | zero =>
    intro hj
    apply Fin.ext
    rfl
  | succ j ih =>
    intro hj
    have hj0 : j < t := by omega
    have hs := ih hj0
    change (cycleDynamics t ht f e hreturn).next
      (certificateState (cycleDynamics t ht f e hreturn) ⟨0, ht⟩ 2 j).1 =
        ⟨j + 1, hj⟩
    rw [hs]
    change (if h : j + 1 < t then (⟨j + 1, h⟩ : Fin t) else ⟨0, ht⟩) =
      ⟨j + 1, hj⟩
    rw [dif_pos hj]

private theorem cycle_phase_return
    (t : Nat) (ht : 0 < t) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j + 1)))
    (hreturn : f t = f 0) :
    (certificateState (cycleDynamics t ht f e hreturn)
      ⟨0, ht⟩ 2 t).1 = ⟨0, ht⟩ := by
  have hlast : t - 1 + 1 = t := by omega
  have hb : t - 1 < t := by omega
  have hs := cycle_phase_at t ht f e hreturn (t - 1) hb
  calc
    (certificateState (cycleDynamics t ht f e hreturn) ⟨0, ht⟩ 2 t).1 =
        (certificateState (cycleDynamics t ht f e hreturn)
          ⟨0, ht⟩ 2 ((t - 1) + 1)).1 := by rw [hlast]
    _ = (cycleDynamics t ht f e hreturn).next ⟨t - 1, hb⟩ := by
      change (cycleDynamics t ht f e hreturn).next
        (certificateState (cycleDynamics t ht f e hreturn)
          ⟨0, ht⟩ 2 (t - 1)).1 = _
      rw [hs]
    _ = ⟨0, ht⟩ := by
      change (if h : t - 1 + 1 < t then
          (⟨t - 1 + 1, h⟩ : Fin t) else ⟨0, ht⟩) = ⟨0, ht⟩
      rw [dif_neg (by omega : ¬ t - 1 + 1 < t)]

private theorem targetEdge_finish {a b c : Frame}
    (e : MotifEdge a b) (h : b = c) :
    (targetEdge e h).finish = e.finish := by
  cases h
  rfl

/-- A positive complete returned scalar-six/twelve path in the nonzero-defect
sector must contain a growth step whose actual right cap contains the
matching alias: 15 on the six phase or 3 on the twelve phase.
No actual196 entry or full-return existence is asserted. -/

theorem returned_scalar_nonzero_right_alias
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0) :
    ∃ j, ∃ hj : j < p, (e j hj).overflow = 1 ∧
      (((f j).motif = [6] ∧ 15 ∈ (f j).right) ∨
       ((f j).motif = [12] ∧ 3 ∈ (f j).right)) := by
  classical
  apply Classical.byContradiction
  intro hn
  let q : Nat → Nat := fun j => (f j).motif.getD 0 0
  let K : Nat → Nat := fun j => frontStock (q j) (f j).right
  let g : Nat → Nat := fun j => if hj : j < p then (e j hj).added else 0
  let x : Nat → Nat := fun j => if hj : j < p then
    (terminalExtra (e j hj).finish (f j).center).toList.length else 0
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
  have hq : ∀ j, j ≤ p → q j = 6 ∨ q j = 12 := by
    intro j hj
    change (f j).motif.getD 0 0 = 6 ∨ (f j).motif.getD 0 0 = 12
    rcases hm j hj with hh | hh
    · rw [hh]
      exact Or.inl rfl
    · rw [hh]
      exact Or.inr rfl
  have hmq : ∀ j, j ≤ p → (f j).motif = [q j] := by
    intro j hj
    change (f j).motif = [(f j).motif.getD 0 0]
    rcases hm j hj with hh | hh <;> rw [hh] <;> rfl
  have hnext : ∀ j, j < p → q (j+1) = 18-q j := by
    intro j hj
    have hs := edge_scalar_target (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega))
    have he := congrArg (fun B : List Nat => B.getD 0 0) hs
    exact he
  have hphase_nonzero : ∀ j, j ≤ p → centralDefect (f j) ≠ 0 := by
    intro j hj hz
    let F : Nat → Frame := fun r => f (j+r)
    let E : ∀ r, r < p-j → MotifEdge (F r) (F (r+1)) := by
      intro r hr
      dsimp only [F]
      simpa only [Nat.add_assoc] using e (j+r) (by omega)
    have hne : (F 0).motif ≠ [] := by
      change (f (j+0)).motif ≠ []
      rw [Nat.add_zero, hmq j hj]
      intro hnil
      cases hnil
    have hz0 : centralDefect (F 0) = 0 := by
      simpa only [F, Nat.add_zero] using hz
    have hend := (zero_defect_path (p-j) F E hne hz0).1
      (p-j) (Nat.le_refl _)
    have hindex : j + (p-j) = p := by omega
    have hfinal : centralDefect (f p) = 0 := by
      simpa only [F, hindex] using hend
    exact hNonzero (by simpa only [hreturn] using hfinal)
  have hKreturn : K p = K 0 := by
    have hright := congrArg Frame.right hreturn
    have hqreturn : q p = q 0 :=
      congrArg (fun a : Frame => a.motif.getD 0 0) hreturn
    change frontStock (q p) (f p).right = frontStock (q 0) (f 0).right
    rw [hqreturn, hright]
  have hlocal : ∀ j, j < p → g j + K (j+1) ≤ K j := by
    intro j hj
    have hrigid := returning_cycle_rigid_left p f e hreturn j hj
    have htarget := edge_scalar_target (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega))
    have hlayout :
        (e j hj).outRight ++
            (terminalExtra (e j hj).finish (f j).center).toList =
          motifPower [18-q j] (e j hj).rightAdded ++ (f (j+1)).right := by
      simpa only [htarget] using hrigid.2.2.2.2
    have hAvoid : (e j hj).overflow = 1 →
        ∀ r, r ∈ (f j).right → r ≠ scalarAlias (q j) := by
      intro ho r hr halias
      rcases hq j (by omega) with h6 | h12
      · have hr15 : r = 15 := by
          simpa [scalarAlias, h6] using halias
        have hm6 : (f j).motif = [6] := by
          simpa only [h6] using hmq j (by omega)
        exact hn ⟨j, hj, ho, Or.inl ⟨hm6, hr15 ▸ hr⟩⟩
      · have hr3 : r = 3 := by
          simpa [scalarAlias, h12] using halias
        have hm12 : (f j).motif = [12] := by
          simpa only [h12] using hmq j (by omega)
        exact hn ⟨j, hj, ho, Or.inr ⟨hm12, hr3 ▸ hr⟩⟩
    have hb := scalar_right_budget (e j hj) (q j) (hq j (by omega))
      (hmq j (by omega)) hlayout (hphase_nonzero j (by omega)) hAvoid
    have hne : (f (j+1)).motif ≠ [] := by
      rw [hmq (j+1) (by omega)]
      intro hnil
      cases hnil
    have hlzero := hrigid.2.2.1 hne
    have hadded : (e j hj).added = (e j hj).rightAdded := by
      have hsplit := (e j hj).added_split
      omega
    simpa only [g, dif_pos hj, K, hnext j hj, hadded] using hb
  have htel : ∀ r, r ≤ p → budgetSum g r + K r ≤ K 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa only [budgetSum, Nat.zero_add] using (Nat.le_refl (K 0))
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hstep := hlocal r (by omega)
      simp only [budgetSum]
      omega
  have hsumg : budgetSum g p = 0 := by
    have hfull := htel p (Nat.le_refl p)
    rw [hKreturn] at hfull
    omega
  have hbudget := returning_cycle_terminal_budget p f e hreturn g x
    (fun j hj => by simp only [g, dif_pos hj])
    (fun j hj => by simp only [x, dif_pos hj])
  have hsumx : budgetSum x p = 0 := by
    rw [hsumg, Nat.mul_zero] at hbudget
    exact hbudget.symm
  let C := cycleDynamics p hp f e hreturn
  let i : Fin p := ⟨0, hp⟩
  have hphase : (certificateState C i 2 p).1 = i :=
    cycle_phase_return p hp f e hreturn
  have hxC : ∀ j, j < p → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length := by
    intro j hj
    simp only [x, dif_pos hj]
    have hs : (certificateState C i 2 j).1 = ⟨j, hj⟩ :=
      cycle_phase_at p hp f e hreturn j hj
    rw [hs]
    change (terminalExtra (e j hj).finish (f j).center).toList.length =
      (terminalExtra
        (targetEdge (e j hj)
          (cycle_target_eq p hp f hreturn (⟨j, hj⟩ : Fin p))).finish
        (f j).center).toList.length
    rw [targetEdge_finish]
  have hpositive :=
    (motif_phase_terminal_frequency C i p hp hphase x hxC).1
  omega

#print axioms P196.OriginalMotifSixTwelveRightAlias.returned_scalar_nonzero_right_alias

end P196.OriginalMotifSixTwelveRightAlias
