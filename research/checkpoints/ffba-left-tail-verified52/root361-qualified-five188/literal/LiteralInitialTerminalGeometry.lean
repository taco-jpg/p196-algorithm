import P196.VerticalStack.LiteralCore

namespace Fusion196.VerticalStack

open Agent107.FoldedTransducer FoldedDecimal

set_option autoImplicit false

private theorem empty_odd_vertical_zero
    {ps : List State} {c : Nat} {d : Option Nat}
    (h : Vertical ps [] (some c) [] d) :
    ∀ p ∈ ps, p.overflow = 0 := by
  induction ps generalizing c d with
  | nil => simp
  | cons p ps ih =>
    cases h with
    | terminal ht hv =>
      by_cases hz : p.overflow = 0
      · have hv' : Vertical ps [] (some (2 * ((c + p.low) % 10))) [] d := by
          simpa [terminalExtra, terminalCenter, hz] using hv
        have hs := ih hv'
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hz
        · exact hs q hq
      · have hv' :
            Vertical ps [((c + p.low) % 10 + p.delay.toNat)] none [] d := by
          simpa [terminalExtra, terminalCenter, hz] using hv
        cases hv'

private theorem initialized_zero_output
    {p r : State} {ps : List State} {a : Nat}
    (hi : initStack (p :: ps)) (ht : Transition p a r)
    (hz : r.overflow = 0) : p = initial 0 := by
  obtain ⟨g, hg, hp⟩ := hi p (by simp)
  have hc : r.overflow = p.overflow := by
    simpa [nextState] using congrArg State.overflow ht.2.2.2.2
  have hp0 : p.overflow = 0 := hc.symm.trans hz
  have hg0 : g = 0 := by
    rw [hp] at hp0
    simpa [initial] using hp0
  exact hp.trans (congrArg initial hg0)

private theorem high_zero_column_empty
    {ini ps : List State} {a b : Nat}
    (hi : initStack ini) (hc : Column ini a ps b)
    (hz : ∀ p ∈ ps, p.overflow = 0) (ha : 10 ≤ a) :
    ini = [] := by
  cases ini with
  | nil => rfl
  | cons p ini =>
    cases hc with
    | cons ht hc =>
      have hp : p = initial 0 := initialized_zero_output hi ht (hz _ (by simp))
      have hh := ht.2.2.2.1
      rw [hp] at hh
      simp only [initial] at hh
      omega

private theorem seed_column_cons
    {p : State} {ini ps : List State} {a : Nat}
    (h : Column (p :: ini) 7 ps a) :
    ∃ r rs, ps = r :: rs ∧
      Transition p 7 r ∧ Column ini (emit p 7 r.high) rs a := by
  cases h with
  | cons ht hc => exact ⟨_, _, rfl, ht, hc⟩

/-- A complete empty suffix after the literal first column leaves only
the original seed row or its first original successor. The initial
column and the terminal suffix use the same retained temporal states. -/
theorem literal_initial_terminal_cases
    {ini ps : List State} {a : Nat} {d : Option Nat}
    (hi : initStack ini) (hc : Column ini 7 ps a)
    (hv : Vertical ps [] (some 18) [] d) :
    (ini = [] ∧ a = 7 ∧ d = some 18) ∨
      (ini = [initial 0] ∧ a = 15 ∧ d = some 16) := by
  have hz := empty_odd_vertical_zero hv
  cases ini with
  | nil =>
    cases hc
    have hd := (vertical_nil [] (some 18) [] d).mp hv
    exact Or.inl ⟨rfl, rfl, hd.2.symm⟩
  | cons p ini =>
    obtain ⟨r, rs, hps, ht, htail⟩ := seed_column_cons hc
    subst ps
    have hr0 : r.overflow = 0 := hz r (by simp)
    have hp : p = initial 0 := initialized_zero_output hi ht hr0
    subst p
    have hiTail : initStack ini := by
      intro q hq
      exact hi q (List.mem_cons_of_mem _ hq)
    have hzTail : ∀ q ∈ rs, q.overflow = 0 := by
      intro q hq
      exact hz q (List.mem_cons_of_mem _ hq)
    have hh : r.high = 0 ∨ r.high = 1 := by
      have hb := ht.2.2.1
      omega
    have hlarge : 10 ≤ emit (initial 0) 7 r.high := by
      rcases hh with hh | hh <;> simp [emit, initial, hh]
    have hnil : ini = [] := high_zero_column_empty hiTail htail hzTail hlarge
    subst ini
    cases htail
    cases hv with
    | terminal hterm hrest =>
      have hlow : r.low = 0 := by
        simpa [nextState, initial] using congrArg State.low ht.2.2.2.2
      have hhigh : (18 + r.low) / 10 = r.high := hterm.2.2.2
      have hr1 : r.high = 1 := by
        simpa [hlow] using hhigh.symm
      have hrest' : Vertical [] [] (some 16) [] d := by
        simpa [terminalExtra, terminalCenter, hr0, hlow] using hrest
      have hd : some 16 = d := ((vertical_nil [] (some 16) [] d).mp hrest').2
      refine Or.inr ⟨rfl, ?_, hd.symm⟩
      simp [emit, initial, hr1]

theorem literal_initial_terminal_length
    {ini ps : List State} {a : Nat} {d : Option Nat}
    (hi : initStack ini) (hc : Column ini 7 ps a)
    (hv : Vertical ps [] (some 18) [] d) :
    ini.length ≤ 1 := by
  rcases literal_initial_terminal_cases hi hc hv with h | h
  · simp [h.1]
  · simp [h.1]


private theorem large_one_pair_word_not_bad
    {L : Nat} {q : Nat → Nat} {a c : Nat}
    (he : foldPrefix L q = ⟨[a], some c⟩)
    (ha : a ≠ 11) (hc : 9 < c) : ¬ BadWord L q := by
  have hlen : L / 2 = 1 := by
    simpa [foldPrefix] using congrArg (fun w : Word => w.pairs.length) he
  have hodd : L % 2 ≠ 0 := by
    intro hz
    have hcenter := congrArg Word.center he
    simpa [foldPrefix, inputCenter, hz] using hcenter
  have hL : L = 3 := by omega
  subst L
  have hhead : q 0 = a := by
    simpa [foldPrefix, List.ofFn_succ] using
      congrArg (fun w : Word => w.pairs.headD 0) he
  have hcenter : q 1 = c := by
    simpa [foldPrefix, inputCenter] using congrArg Word.center he
  intro hb
  rcases hb with hsmall | hexceptional
  · have hsmallCenter := hsmall 1 (by decide)
    omega
  · exact ha (hhead.symm.trans hexceptional.1)

/-- The same initialized literal first column cannot terminate in an
original BadWord. No temporal-window completion or reader abstraction
is used: the terminal suffix shares every retained state with Column. -/
theorem literal_initial_terminal_not_bad
    {ini ps : List State} {a : Nat} {d : Option Nat}
    (hi : initStack ini) (hc : Column ini 7 ps a)
    (hv : Vertical ps [] (some 18) [] d)
    {L : Nat} {q : Nat → Nat} (he : foldPrefix L q = ⟨[a], d⟩) :
    ¬ BadWord L q := by
  rcases literal_initial_terminal_cases hi hc hv with h | h
  · rcases h with ⟨_, ha, hd⟩
    subst a
    subst d
    exact large_one_pair_word_not_bad he (by decide) (by decide)
  · rcases h with ⟨_, ha, hd⟩
    subst a
    subst d
    exact large_one_pair_word_not_bad he (by decide) (by decide)

#print axioms literal_initial_terminal_cases
#print axioms literal_initial_terminal_length
#print axioms literal_initial_terminal_not_bad

end Fusion196.VerticalStack
