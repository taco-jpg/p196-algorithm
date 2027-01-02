import P196.OriginalMotifScalarRightStockPositive

/-!
An arbitrary right cap over the scalar/alias alphabet collapses to the
opposite scalar on an original growth edge, when the true center is absent
or equals the input scalar. The proof follows the actual PairPath carries;
it does not choose a free carry calendar or bound the right-cap length.

The eight scalar-port adapters are literal retained source from
ScalarTwoPrefixObstruction86dda, whose corresponding arithmetic donors are
qualified BirthSign6e1 and StockPositive7b09. constant_word_commutes is
literal qualified BirthSign6e1. The pure-central commutation proof below
adapts the same donor to its explicit coefficient bound, using the admitted
public centralDefect_zero_iff_commutation. No carry or zero-preservation
supplier is reproved.

The complete-return consequence forbids these growth phases in a supplied
nonzero full Frame return. It does not assert that every remaining contact
has this right alphabet or center, and does not exclude all scalar returns.
SOURCE_ONLY_UNCOMPILED. No grid, source invocation or native action.
-/
namespace P196.OriginalMotifScalarAliasLanguage

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifZeroDefectCommutation
open P196.OriginalMotifZeroDefectTransport
open P196.OriginalMotifScalarRightBirthSign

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

/-- The original delayed carry ledger for a growth path over d and d+9. -/
private def AliasLedger (d : Nat) (s : State) : Prop :=
  s.overflow = 1 ∧ s.low ≤ 1 ∧ s.high ≤ 1 ∧
    s.delay = Int.ofNat (d - s.low + s.high)

private theorem alias_transition
    (d : Nat) (hd : 1 ≤ d) (hD : d ≤ 8)
    {s t : State} {r : Nat}
    (hs : AliasLedger d s) (hr : r = d ∨ r = d+9)
    (he : Transition s r t) :
    emit s r t.high = 2*d ∧ AliasLedger d t := by
  obtain ⟨ho, hl, hh, hdelay⟩ := hs
  have hdn : s.delay.toNat = d - s.low + s.high := by
    rw [hdelay] <;> rfl
  have htl := congrArg State.low he.2.2.2.2
  change t.low = (r + s.low) / 10 at htl
  have hto := congrArg State.overflow he.2.2.2.2
  change t.overflow = s.overflow at hto
  have htd := congrArg State.delay he.2.2.2.2
  change t.delay =
    (if s.overflow = 0 then -1 else Int.ofNat ((r+t.high)%10)) at htd
  have htd' : t.delay = Int.ofNat ((r+t.high)%10) := by
    simpa only [ho, if_neg (by decide : ¬ (1 : Nat) = 0)] using htd
  have htHigh := he.2.2.1
  have hcarry := he.2.2.2.1
  rcases hr with hr | hr
  · subst r
    have hdl : (d+s.low)/10 = 0 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hdh : (d+t.high)/10 = 0 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hml : (d+s.low)%10 = d+s.low := Nat.mod_eq_of_lt (by omega)
    have hmh : (d+t.high)%10 = d+t.high := Nat.mod_eq_of_lt (by omega)
    have hsh : s.high = 0 := by omega
    have htl0 : t.low = 0 := by omega
    constructor
    · simp only [emit, ho, if_neg (by decide : ¬ (1 : Nat) = 0),
        hml, hdn, hsh, Nat.add_zero]
      omega
    · refine ⟨hto.trans ho, by omega, htHigh, ?_⟩
      simpa only [htl0, Nat.sub_zero, hmh] using htd'
  · subst r
    have hdl : (d+9+s.low)/10 = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hdh : (d+9+t.high)/10 = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hml : (d+9+s.low)%10 = d-1+s.low := by
      rw [Nat.mod_def, hdl]
      omega
    have hmh : (d+9+t.high)%10 = d-1+t.high := by
      rw [Nat.mod_def, hdh]
      omega
    have hsh : s.high = 1 := by omega
    have htl1 : t.low = 1 := by omega
    constructor
    · simp only [emit, ho, if_neg (by decide : ¬ (1 : Nat) = 0),
        hml, hdn, hsh]
      omega
    · refine ⟨hto.trans ho, by omega, htHigh, ?_⟩
      simpa only [htl1, hmh] using htd'

private theorem alias_path
    (d : Nat) (hd : 1 ≤ d) (hD : d ≤ 8)
    {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    AliasLedger d s →
    (∀ r, r ∈ xs → r = d ∨ r = d+9) →
    (∀ r, r ∈ ys → r = 2*d) ∧ AliasLedger d t := by
  induction hp with
  | nil s =>
    intro hs _
    refine ⟨?_, hs⟩
    intro r hr
    cases hr
  | @cons s t u r xs ys he ht ih =>
    intro hs hletters
    have hr := hletters r (List.Mem.head xs)
    obtain ⟨hEmit, hNext⟩ := alias_transition d hd hD hs hr he
    have hTail : ∀ z, z ∈ xs → z = d ∨ z = d+9 := by
      intro z hz
      exact hletters z (List.Mem.tail r hz)
    obtain ⟨hOutputs, hEnd⟩ := ih hNext hTail
    refine ⟨?_, hEnd⟩
    intro z hz
    rcases List.mem_cons.mp hz with hz | hz
    · exact hz.trans hEmit
    · exact hOutputs z hz

private theorem alias_terminal
    (d : Nat) (hd : 1 ≤ d) (hD : d ≤ 8)
    {s : State} {c : Option Nat}
    (hs : AliasLedger d s) (ht : Terminal s c)
    (hc : c = none ∨ c = some d ∨ c = some (d+9)) :
    (∀ r, r ∈ (terminalExtra s c).toList → r = 2*d) ∧
      (terminalCenter s c = none ∨
        terminalCenter s c = some (2*d)) := by
  obtain ⟨ho, hl, hh, hdelay⟩ := hs
  have hdn : s.delay.toNat = d - s.low + s.high := by
    rw [hdelay] <;> rfl
  have hSome : ∀ v : Nat, (v = d ∨ v = d+9) →
      Terminal s (some v) →
      (∀ r, r ∈ (terminalExtra s (some v)).toList → r = 2*d) ∧
        terminalCenter s (some v) = none := by
    intro v hv hterm
    have hcarry := hterm.2.2.2
    have hvalue : (v+s.low)%10+s.delay.toNat = 2*d := by
      rcases hv with hv | hv
      · subst v
        have hdiv : (d+s.low)/10 = 0 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        have hmod : (d+s.low)%10 = d+s.low := Nat.mod_eq_of_lt (by omega)
        rw [hmod, hdn]
        omega
      · subst v
        have hdiv : (d+9+s.low)/10 = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        have hmod : (d+9+s.low)%10 = d-1+s.low := by
          rw [Nat.mod_def, hdiv]
          omega
        rw [hmod, hdn]
        omega
    have hExtra : terminalExtra s (some v) = some (2*d) := by
      unfold terminalExtra
      rw [ho]
      change some ((v+s.low)%10+s.delay.toNat) = some (2*d)
      rw [hvalue]
    constructor
    · intro r hr
      rw [hExtra] at hr
      change r ∈ [2*d] at hr
      rcases List.mem_cons.mp hr with heq | hnil
      · exact heq
      · cases hnil
    · unfold terminalCenter
      rw [ho] <;> rfl
  rcases hc with hc | hc | hc
  · subst c
    have hlh : s.low = s.high := ht.2
    have hdNat : s.delay.toNat = d := by omega
    constructor
    · intro r hr
      have hExtra : terminalExtra s none = none := by
        unfold terminalExtra
        rw [ho] <;> rfl
      rw [hExtra] at hr
      change r ∈ ([] : List Nat) at hr
      cases hr
    · apply Or.inr
      unfold terminalCenter
      rw [ho]
      change some (2*s.delay.toNat) = some (2*d)
      rw [hdNat]
  · subst c
    have h := hSome d (Or.inl rfl) ht
    exact ⟨h.1, Or.inl h.2⟩
  · subst c
    have h := hSome (d+9) (Or.inr rfl) ht
    exact ⟨h.1, Or.inl h.2⟩

private theorem pure_frame_zero
    (a : Frame) (q : Nat) (hq : q ≤ 18)
    (hm : a.motif = [q])
    (hRight : ∀ r, r ∈ a.right → r = q)
    (hCenter : a.center = none ∨ a.center = some q) :
    centralDefect a = 0 := by
  have hall : ∀ r,
      r ∈ fullCoefficients (⟨a.right, a.center⟩ : Word) → r = q := by
    intro r hr
    change r ∈ (a.right ++ a.center.toList) ++ a.right.reverse at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hRight r hr
      · rcases hCenter with hc | hc
        · rw [hc] at hr
          change r ∈ ([] : List Nat) at hr
          cases hr
        · rw [hc] at hr
          change r ∈ [q] at hr
          rcases List.mem_cons.mp hr with heq | hnil
          · exact heq
          · cases hnil
    · exact hRight r (List.mem_reverse.mp hr)
  have hBound : ∀ r, r ∈
      a.motif ++ fullCoefficients (⟨a.right, a.center⟩ : Word) → r ≤ 18 := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [hm] at hr
      rcases List.mem_cons.mp hr with heq | hnil
      · simpa only [heq] using hq
      · cases hnil
    · simpa only [hall r hr] using hq
  apply (centralDefect_zero_iff_commutation a hBound).mpr
  have hcomm := constant_word_commutes q
    (fullCoefficients (⟨a.right, a.center⟩ : Word)) hall
  simpa only [hm, List.reverse_cons, List.reverse_nil, List.nil_append]
    using hcomm

/-- An arbitrary original right cap over the scalar/alias alphabet, with
the absent or matching true center, enters the zero-defect sector on a
growth edge. The exact full right layout retains every gain and cap. -/
theorem scalar_alias_language_growth_zero
    {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hGrowth : e.overflow = 1)
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower b.motif e.rightAdded ++ b.right)
    (hLetters : ∀ r, r ∈ a.right →
      r = q ∨ r = (if q = 6 then 15 else 3))
    (hCenter : a.center = none ∨ a.center = some q) :
    centralDefect b = 0 := by
  have hPort := edge_scalar_port e q hq hMotif
  have hTarget := edge_scalar_target e q hq hMotif
  have hResult : (∀ r, r ∈ e.outRight ++
      (terminalExtra e.finish a.center).toList → r = 18-q) ∧
      (b.center = none ∨ b.center = some (18-q)) := by
    rcases hq with rfl | rfl
    · have hLedger : AliasLedger 6 e.port := by
        rw [hPort, hGrowth]
        unfold AliasLedger scalarPort
        decide
      have hInput : ∀ r, r ∈ a.right → r = 6 ∨ r = 6+9 := by
        intro r hr
        simpa only [if_pos rfl] using hLetters r hr
      obtain ⟨hOut, hEnd⟩ := alias_path 6 (by decide) (by decide)
        e.suffix hLedger hInput
      have hC : a.center = none ∨ a.center = some 6 ∨
          a.center = some (6+9) := by
        rcases hCenter with hc | hc
        · exact Or.inl hc
        · exact Or.inr (Or.inl hc)
      obtain ⟨hExtra, hEndCenter⟩ := alias_terminal 6 (by decide) (by decide)
        hEnd e.terminal hC
      constructor
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hOut r hr
        · exact hExtra r hr
      · simpa only [e.center_layout] using hEndCenter
    · have hLedger : AliasLedger 3 e.port := by
        rw [hPort, hGrowth]
        unfold AliasLedger scalarPort
        decide
      have hInput : ∀ r, r ∈ a.right → r = 3 ∨ r = 3+9 := by
        intro r hr
        have h := hLetters r hr
        have hn : ¬ (12 : Nat) = 6 := by decide
        simp only [if_neg hn] at h
        rcases h with h | h
        · exact Or.inr h
        · exact Or.inl h
      obtain ⟨hOut, hEnd⟩ := alias_path 3 (by decide) (by decide)
        e.suffix hLedger hInput
      have hC : a.center = none ∨ a.center = some 3 ∨
          a.center = some (3+9) := by
        rcases hCenter with hc | hc
        · exact Or.inl hc
        · exact Or.inr (Or.inr hc)
      obtain ⟨hExtra, hEndCenter⟩ := alias_terminal 3 (by decide) (by decide)
        hEnd e.terminal hC
      constructor
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hOut r hr
        · exact hExtra r hr
      · simpa only [e.center_layout] using hEndCenter
  apply pure_frame_zero b (18-q) (by omega) hTarget
  · intro r hr
    have hmem : r ∈ motifPower b.motif e.rightAdded ++ b.right :=
      List.mem_append.mpr (Or.inr hr)
    rw [← hLayout] at hmem
    exact hResult.1 r hmem
  · exact hResult.2

/-- No growth phase of a supplied positive full nonzero return can have
only the scalar/alias right alphabet and the absent or matching center.
The target zero is transported through the actual remaining path, including
the wrap endpoint; no recurrence of a prefix or free carry schedule is used. -/
theorem returned_scalar_alias_language_flat
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hNonzero : centralDefect (f 0) ≠ 0)
    (j : Nat) (hj : j < p) (q : Nat)
    (hq : q = 6 ∨ q = 12) (hMotif : (f j).motif = [q])
    (hLetters : ∀ r, r ∈ (f j).right →
      r = q ∨ r = (if q = 6 then 15 else 3))
    (hCenter : (f j).center = none ∨ (f j).center = some q) :
    (e j hj).overflow = 0 := by
  by_cases hZero : (e j hj).overflow = 0
  · exact hZero
  · have hGrowth : (e j hj).overflow = 1 := by
      have hb := (e j hj).start_valid
      omega
    have hLayout := (returning_cycle_rigid_left p f e hreturn j hj).2.2.2.2
    have hTarget := edge_scalar_target (e j hj) q hq hMotif
    have hz := scalar_alias_language_growth_zero (e j hj) q hq hMotif
      hGrowth hLayout hLetters hCenter
    let F : Nat → Frame := fun r => f ((j+1)+r)
    let E : ∀ r, r < p-(j+1) → MotifEdge (F r) (F (r+1)) := by
      intro r hr
      dsimp only [F]
      simpa only [Nat.add_assoc] using e ((j+1)+r) (by omega)
    have hne : (F 0).motif ≠ [] := by
      change (f ((j+1)+0)).motif ≠ []
      rw [Nat.add_zero, hTarget]
      intro hnil
      cases hnil
    have hz0 : centralDefect (F 0) = 0 := by
      simpa only [F, Nat.add_zero] using hz
    have hend := (zero_defect_path (p-(j+1)) F E hne hz0).1
      (p-(j+1)) (Nat.le_refl _)
    have hindex : (j+1)+(p-(j+1)) = p := by omega
    have hfinal : centralDefect (f p) = 0 := by
      simpa only [F, hindex] using hend
    exact False.elim (hNonzero (by simpa only [hreturn] using hfinal))

#print axioms P196.OriginalMotifScalarAliasLanguage.scalar_alias_language_growth_zero
#print axioms P196.OriginalMotifScalarAliasLanguage.returned_scalar_alias_language_flat

end P196.OriginalMotifScalarAliasLanguage
