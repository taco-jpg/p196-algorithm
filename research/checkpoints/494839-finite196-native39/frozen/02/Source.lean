import P196.OriginalMotifScalarRightStockPositive

/-!
Exact arbitrary scalar/alias prefix collapse along a complete original
growth MotifEdge. The actual residual PairPath, cut State, original finish,
and true center are retained. The first coefficient outside the two-letter
alphabet emits a nonstock coefficient at this exact cut.

The scalar-port and AliasLedger/alias_transition bodies below are literal
source adapters from the sealed OriginalMotifScalarAliasLanguage a858d5,
whose admitted BirthSign/Stock donors are recorded separately. path_first
is literal reviewed MinimumStockReset428686. Source-only donor
bodies carry no native credit; no private name is imported. The new proofs
expose exact prefix output and first-exit transport, not a cap monotonicity
or returned-cycle exclusion. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarAliasPrefix

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget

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

private theorem edge_scalar_port {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    e.port = scalarPort e.overflow q := by
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  have hl := initial_path_low e.prefixPath
  have ho := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at ho
  exact (scalar_loop_state hp hq hl ho).1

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

private theorem path_first
    {s t : State} {q : Nat} {R X : List Nat}
    (hp : PairPath s (q :: R) X t) :
    ∃ u : State, ∃ Y : List Nat,
      Transition s q u ∧ X = emit s q u.high :: Y ∧
        PairPath u R Y t := by
  cases hp with
  | cons he ht => exact ⟨_, _, he, rfl, ht⟩

private theorem alias_emission_iff
    (d : Nat) (hd : 1 ≤ d) (hD : d ≤ 8)
    {s t : State} {r : Nat}
    (hs : AliasLedger d s) (he : Transition s r t) :
    emit s r t.high = 2*d ↔ r = d ∨ r = d+9 := by
  constructor
  · intro hEmit
    obtain ⟨ho, hl, hh, hdelay⟩ := hs
    have hdn : s.delay.toNat = d - s.low + s.high := by
      rw [hdelay] <;> rfl
    have hvalue : (r+s.low)%10 + (d-s.low+s.high) = 2*d := by
      simpa only [emit, ho, if_neg (by decide : ¬ (1 : Nat) = 0),
        hdn] using hEmit
    have hrBound := he.1
    have htHigh := he.2.2.1
    have hcarry := he.2.2.2.1
    by_cases hSmall : r+s.low < 10
    · have hmod : (r+s.low)%10 = r+s.low :=
        Nat.mod_eq_of_lt hSmall
      rw [hmod] at hvalue
      have hrd : r ≤ d := by omega
      have hdiv : (r+t.high)/10 = 0 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      have hsh : s.high = 0 := by omega
      exact Or.inl (by omega)
    · have hdiv : (r+s.low)/10 = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      have hmod : (r+s.low)%10 = r+s.low-10 := by
        rw [Nat.mod_def, hdiv]
      rw [hmod] at hvalue
      have hrTen : 10 ≤ r := by omega
      have hdivHigh : (r+t.high)/10 = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      have hsh : s.high = 1 := by omega
      exact Or.inr (by omega)
  · intro hr
    exact (alias_transition d hd hD hs hr he).1

private theorem alias_prefix_path
    (d : Nat) (hd : 1 ≤ d) (hD : d ≤ 8)
    (P R : List Nat) {s t : State} {X : List Nat}
    (hp : PairPath s (P ++ R) X t)
    (hs : AliasLedger d s)
    (hLetters : ∀ r, r ∈ P → r = d ∨ r = d+9) :
    ∃ u : State, ∃ Y : List Nat,
      X = motifPower [2*d] P.length ++ Y ∧
      PairPath s P (motifPower [2*d] P.length) u ∧
      PairPath u R Y t ∧ AliasLedger d u := by
  induction P generalizing s X with
  | nil =>
    refine ⟨s, X, ?_, ?_, ?_, hs⟩
    · rfl
    · exact PairPath.nil s
    · simpa only [List.nil_append] using hp
  | cons r rs ih =>
    have hp' : PairPath s (r :: (rs ++ R)) X t := by
      simpa only [List.cons_append] using hp
    obtain ⟨v, Z, he, hX, ht⟩ := path_first hp'
    have hr := hLetters r (List.Mem.head rs)
    obtain ⟨hEmit, hNext⟩ := alias_transition d hd hD hs hr he
    have hTail : ∀ z, z ∈ rs → z = d ∨ z = d+9 := by
      intro z hz
      exact hLetters z (List.Mem.tail r hz)
    obtain ⟨u, Y, hZ, hPrefix, hResidual, hEnd⟩ :=
      ih ht hNext hTail
    refine ⟨u, Y, ?_, ?_, hResidual, hEnd⟩
    · rw [hX, hZ, hEmit] <;> rfl
    · have hPath := PairPath.cons he hPrefix
      simpa only [hEmit, List.length_cons, motifPower,
        List.cons_append, List.nil_append] using hPath

/-- The literal scalar/alias input prefix becomes an equally long pure
opposite-scalar output prefix, with the actual residual suffix and finish. -/
theorem scalar_growth_alias_prefix
    {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hGrowth : e.overflow = 1)
    (P R : List Nat) (hRight : a.right = P ++ R)
    (hLetters : ∀ r, r ∈ P →
      r = q ∨ r = (if q = 6 then 15 else 3)) :
    ∃ u : State, ∃ Y : List Nat,
      e.outRight = motifPower [18-q] P.length ++ Y ∧
      PairPath e.port P (motifPower [18-q] P.length) u ∧
      PairPath u R Y e.finish ∧
      u.overflow = 1 ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
      u.delay = Int.ofNat ((if q = 6 then 6 else 3) - u.low + u.high) := by
  let d : Nat := if q = 6 then 6 else 3
  have hd : 1 ≤ d := by
    rcases hq with rfl | rfl <;> dsimp only [d] <;> decide
  have hD : d ≤ 8 := by
    rcases hq with rfl | rfl <;> dsimp only [d] <;> decide
  have hOpp : 18-q = 2*d := by
    rcases hq with rfl | rfl <;> dsimp only [d] <;> decide
  have hPort := edge_scalar_port e q hq hMotif
  have hLedger : AliasLedger d e.port := by
    rw [hPort, hGrowth]
    rcases hq with rfl | rfl <;>
      dsimp only [d] <;> unfold AliasLedger scalarPort <;> decide
  have hInput : ∀ r, r ∈ P → r = d ∨ r = d+9 := by
    intro r hr
    have h := hLetters r hr
    rcases hq with rfl | rfl
    · simpa only [d, if_pos rfl] using h
    · have hn : ¬ (12 : Nat) = 6 := by decide
      simp only [d, if_neg hn]
      simp only [if_neg hn] at h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
  have hp : PairPath e.port (P ++ R) e.outRight e.finish := by
    simpa only [hRight] using e.suffix
  obtain ⟨u, Y, hOutput, hPrefix, hResidual, hEnd⟩ :=
    alias_prefix_path d hd hD P R hp hLedger hInput
  refine ⟨u, Y, ?_, ?_, hResidual, hEnd.1, hEnd.2.1,
    hEnd.2.2.1, hEnd.2.2.2⟩
  · simpa only [hOpp] using hOutput
  · simpa only [hOpp] using hPrefix

/-- At the first literal coefficient outside the scalar/alias alphabet,
the first output after the collapsed prefix is not the opposite scalar.
Both original path fragments, the actual transition, and finish survive. -/
theorem scalar_growth_alias_first_exit
    {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hGrowth : e.overflow = 1)
    (P : List Nat) (r : Nat) (R : List Nat)
    (hRight : a.right = P ++ (r :: R))
    (hLetters : ∀ z, z ∈ P →
      z = q ∨ z = (if q = 6 then 15 else 3))
    (hNotScalar : r ≠ q)
    (hNotAlias : r ≠ (if q = 6 then 15 else 3)) :
    ∃ u v : State, ∃ Y : List Nat,
      e.outRight = motifPower [18-q] P.length ++
        (emit u r v.high :: Y) ∧
      PairPath e.port P (motifPower [18-q] P.length) u ∧
      Transition u r v ∧ PairPath v R Y e.finish ∧
      emit u r v.high ≠ 18-q ∧
      u.overflow = 1 ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
      u.delay = Int.ofNat ((if q = 6 then 6 else 3) - u.low + u.high) := by
  obtain ⟨u, Z, hOutput, hPrefix, hResidual, ho, hl, hh, hDelay⟩ :=
    scalar_growth_alias_prefix e q hq hMotif hGrowth P (r :: R)
      hRight hLetters
  obtain ⟨v, Y, he, hZ, hTail⟩ := path_first hResidual
  let d : Nat := if q = 6 then 6 else 3
  have hd : 1 ≤ d := by
    rcases hq with rfl | rfl <;> dsimp only [d] <;> decide
  have hD : d ≤ 8 := by
    rcases hq with rfl | rfl <;> dsimp only [d] <;> decide
  have hOpp : 18-q = 2*d := by
    rcases hq with rfl | rfl <;> dsimp only [d] <;> decide
  have hLedger : AliasLedger d u := ⟨ho, hl, hh, hDelay⟩
  have hNot : ¬ (r = d ∨ r = d+9) := by
    intro h
    rcases hq with rfl | rfl
    · simp only [d, if_pos rfl] at h
      have h15 : r ≠ 15 := by
        simpa only [if_pos rfl] using hNotAlias
      rcases h with h | h
      · exact hNotScalar h
      · exact h15 h
    · have hn : ¬ (12 : Nat) = 6 := by decide
      simp only [d, if_neg hn] at h
      have h3 : r ≠ 3 := by
        simpa only [if_neg hn] using hNotAlias
      rcases h with h | h
      · exact h3 h
      · exact hNotScalar h
  have hDifferent : emit u r v.high ≠ 18-q := by
    intro hEmit
    have hEmit' : emit u r v.high = 2*d := by
      simpa only [hOpp] using hEmit
    exact hNot ((alias_emission_iff d hd hD hLedger he).mp hEmit')
  refine ⟨u, v, Y, ?_, hPrefix, he, hTail, hDifferent,
    ho, hl, hh, hDelay⟩
  simpa only [hZ] using hOutput

#print axioms P196.OriginalMotifScalarAliasPrefix.scalar_growth_alias_prefix
#print axioms P196.OriginalMotifScalarAliasPrefix.scalar_growth_alias_first_exit

end P196.OriginalMotifScalarAliasPrefix
