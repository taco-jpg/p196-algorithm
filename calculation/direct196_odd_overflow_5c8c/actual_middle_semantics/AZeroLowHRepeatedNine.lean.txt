import P196.Direct196Overflow.AZeroHighGTrapEntry
import P196.Direct196Overflow.AZeroHighGBinaryTail

/-!
The low-H suffix forces two successive G inputs9 unless its same
second successor enters the already established high trap.
All three original I/H/G/F/E columns share their intervening states.
-/
namespace Direct196Overflow.AZeroLowHRepeatedNine
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingHigh
set_option autoImplicit false
set_option Elab.async false

def NPort (s : State) (l h : Nat) : Prop :=
  s.overflow = 0 ∧ s.low = l ∧ s.high = h
def GPort (s : State) (l h d : Nat) : Prop :=
  s.overflow = 1 ∧ s.low = l ∧ s.high = h ∧ s.delay.toNat = d

/-- Original row order I,H,G,F,E. -/
def LowHSuffix (s : Nat → State) : Prop :=
  NPort (s 0) 1 0 ∧ GPort (s 1) 1 0 3 ∧ NPort (s 2) 1 0 ∧
  GPort (s 3) 1 1 0 ∧ NPort (s 4) 0 0

private def SixTail (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low = 0 ∧
    (s 1).delay.toNat = 2+(s 1).high) ∧
  NPort (s 2) 0 1 ∧
  ((s 3).overflow = 1 ∧ (s 3).low = 1 ∧
    (s 3).delay.toNat = 4+(s 3).high) ∧ NPort (s 4) 0 1

private def NineTail (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low = 0 ∧
    (s 1).delay.toNat = 5+(s 1).high) ∧
  NPort (s 2) 1 0 ∧ GPort (s 3) 1 1 0 ∧ NPort (s 4) 0 0

private def SmallTail (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).delay.toNat ≤ 2) ∧
  NPort (s 2) 0 1 ∧
  ((s 3).overflow = 1 ∧ (s 3).low = 1 ∧
    (s 3).delay.toNat = 4+(s 3).high) ∧ NPort (s 4) 0 1

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_overflow (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

/-- The input9 wrap is retained in the exact original G10 tail. -/
private theorem tail_numbers
    (g f e d bg bf be : Nat)
    (_hg : g ≤ 18) (_hf : f ≤ 18) (_he : e ≤ 18)
    (_hbg : bg ≤ 1) (_hbf : bf ≤ 1) (_hbe : be ≤ 1)
    (_qg : (g+bg)/10 = 0) (_qf : (f+bf)/10 = 1) (_qe : (e+be)/10 = 0)
    (_eg : (g+1)%10+(g+bg)%10 = f)
    (_ef : (f+1)%10 = e) (_ee : e%10+(e+be)%10 = d)
    (hd : d = 0 ∨ d = 11) :
    (g = 4 ∧ f = 9 ∧ e = 0 ∧ bg = 0 ∧ bf = 1 ∧ be = 0) ∨
    (g = 6 ∧ f = 14 ∧ e = 5 ∧ bg = 1 ∧ be = 1) ∨
    (g = 9 ∧ f = 9 ∧ e = 0 ∧ bg = 0 ∧ bf = 1 ∧ be = 0) := by
  have hg9 : g ≤ 9 := by omega
  have hf9 : 9 ≤ f := by omega
  have hfq : (f+1)/10 = 1 := by omega
  have hfm := Nat.mod_add_div (f+1) 10
  rw [hfq] at hfm
  have hem : e%10 = e := Nat.mod_eq_of_lt (by omega)
  have heb : (e+be)%10 = e+be := Nat.mod_eq_of_lt (by omega)
  rw [hem,heb] at _ee
  by_cases hg : g = 9
  · have bg0 : bg = 0 := by omega
    have f9 : f = 9 := by
      simpa only [hg,bg0,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using _eg.symm
    exact Or.inr (Or.inr (by omega))
  · have hgm : (g+1)%10 = g+1 := Nat.mod_eq_of_lt (by omega)
    have hgb : (g+bg)%10 = g+bg := Nat.mod_eq_of_lt (by omega)
    rw [hgm,hgb] at _eg
    rcases hd with hd | hd
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))

private theorem initial_inputs
    (i h g bi bh : Nat)
    (_hi : i ≤ 18) (_hh : h ≤ 18) (_bi : bi ≤ 1) (_bh : bh ≤ 1)
    (_qi : (i+bi)/10 = 0) (_qh : (h+bh)/10 = 0)
    (_ei : (i+1)%10+(i+bi)%10 = h)
    (_eh : (h+1)%10+3 = g)
    (hg : g = 4 ∨ g = 6 ∨ g = 9) :
    (g = 6 ∧ h = 2) ∨ (g = 9 ∧ h = 5) := by
  have hi9 : i ≤ 9 := by omega
  have hh9 : h ≤ 9 := by omega
  have hib : (i+bi)%10 = i+bi := Nat.mod_eq_of_lt (by omega)
  rw [hib] at _ei
  by_cases hh : h = 9
  · have g3 : g = 3 := by
      simpa only [hh,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using _eh.symm
    rcases hg with hg | hg | hg <;> omega
  · have hhm : (h+1)%10 = h+1 := Nat.mod_eq_of_lt (by omega)
    rw [hhm] at _eh
    rcases hg with h4 | h6 | h9
    · by_cases hi : i = 9
      · have bi0 : bi = 0 := by omega
        have h9 : h = 9 := by
          simpa only [hi,bi0,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using _ei.symm
        omega
      · have him : (i+1)%10 = i+1 := Nat.mod_eq_of_lt (by omega)
        rw [him] at _ei
        omega
    · exact Or.inl ⟨h6,by omega⟩
    · exact Or.inr ⟨h9,by omega⟩

private theorem first_after
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 5 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 5 → emit (s r) (a r) (t r).high = a (r+1))
    (hf : LowHSuffix s) (hb : a 5 = 0 ∨ a 5 = 11) :
    SixTail t ∨ (a 2 = 9 ∧ NineTail t) := by
  rcases hf with ⟨i,h,g,f,e⟩
  have bi := (ht 0 (by decide)).2.2.1
  have bh := (ht 1 (by decide)).2.2.1
  have bg := (ht 2 (by decide)).2.2.1
  have bf := (ht 3 (by decide)).2.2.1
  have be := (ht 4 (by decide)).2.2.1
  have qi := (ht 0 (by decide)).2.2.2.1.trans i.2.2
  have qh := (ht 1 (by decide)).2.2.2.1.trans h.2.2.1
  have qg := (ht 2 (by decide)).2.2.2.1.trans g.2.2
  have qf := (ht 3 (by decide)).2.2.2.1.trans f.2.2.1
  have qe := (ht 4 (by decide)).2.2.2.1.trans e.2.2
  have ei : (a 0+1)%10+(a 0+(t 0).high)%10 = a 1 := by
    simpa only [emit,i.1,if_true,i.2.1] using he 0 (by decide)
  have eh : (a 1+1)%10+3 = a 2 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2]
      using he 1 (by decide)
  have eg : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,g.1,if_true,g.2.1] using he 2 (by decide)
  have ef : (a 3+1)%10 = a 4 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,f.2.2.2,Nat.add_zero]
      using he 3 (by decide)
  have ee : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero] using he 4 (by decide)
  have tail := tail_numbers (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high
    (ht 2 (by decide)).1 (ht 3 (by decide)).1 (ht 4 (by decide)).1
    bg bf be qg qf qe eg ef ee hb
  have gcases : a 2 = 4 ∨ a 2 = 6 ∨ a 2 = 9 := by
    rcases tail with h4 | h6 | h9
    · exact Or.inl h4.1
    · exact Or.inr (Or.inl h6.1)
    · exact Or.inr (Or.inr h9.1)
  have ih := initial_inputs (a 0) (a 1) (a 2) (t 0).high (t 1).high
    (ht 0 (by decide)).1 (ht 1 (by decide)).1 bi bh qi qh ei eh gcases
  have oh : (t 1).overflow = 1 := (next_overflow _ _ _ (ht 1 (by decide))).trans h.1
  have og : (t 2).overflow = 0 := (next_overflow _ _ _ (ht 2 (by decide))).trans g.1
  have ofl : (t 3).overflow = 1 := (next_overflow _ _ _ (ht 3 (by decide))).trans f.1
  have oe : (t 4).overflow = 0 := (next_overflow _ _ _ (ht 4 (by decide))).trans e.1
  rcases ih with ⟨g6,h2⟩ | ⟨g9,h5⟩
  · have tf : a 3 = 14 ∧ a 4 = 5 ∧ (t 2).high = 1 ∧ (t 4).high = 1 := by
      rcases tail with h4 | h6 | h9 <;> omega
    rcases tf with ⟨f14,e5,bg1,be1⟩
    have lh : (t 1).low = 0 := by
      simpa only [h.2.1,h2,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 1 (by decide))
    have dh : (t 1).delay.toNat = 2+(t 1).high := by
      have hx := next_delay _ _ _ (ht 1 (by decide)) h.1
      have hm : (2+(t 1).high)%10 = 2+(t 1).high := Nat.mod_eq_of_lt (by omega)
      simpa only [h2,hm] using hx
    have lg : (t 2).low = 0 := by
      simpa only [g.2.1,g6,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 2 (by decide))
    have lf : (t 3).low = 1 := by
      simpa only [f.2.1,f14,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 3 (by decide))
    have df : (t 3).delay.toNat = 4+(t 3).high := by
      have hx := next_delay _ _ _ (ht 3 (by decide)) f.1
      have hm : (14+(t 3).high)%10 = 4+(t 3).high := by omega
      simpa only [f14,hm] using hx
    have le : (t 4).low = 0 := by
      simpa only [e.2.1,e5,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 4 (by decide))
    exact Or.inl ⟨⟨oh,lh,dh⟩,⟨og,lg,bg1⟩,⟨ofl,lf,df⟩,⟨oe,le,be1⟩⟩
  · have tf : a 3 = 9 ∧ a 4 = 0 ∧ (t 2).high = 0 ∧
        (t 3).high = 1 ∧ (t 4).high = 0 := by
      rcases tail with h4 | h6 | h9 <;> omega
    rcases tf with ⟨f9,e0,bg0,bf1,be0⟩
    have lh : (t 1).low = 0 := by
      simpa only [h.2.1,h5,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 1 (by decide))
    have dh : (t 1).delay.toNat = 5+(t 1).high := by
      have hx := next_delay _ _ _ (ht 1 (by decide)) h.1
      have hm : (5+(t 1).high)%10 = 5+(t 1).high := Nat.mod_eq_of_lt (by omega)
      simpa only [h5,hm] using hx
    have lg : (t 2).low = 1 := by
      simpa only [g.2.1,g9,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 2 (by decide))
    have lf : (t 3).low = 1 := by
      simpa only [f.2.1,f9,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 3 (by decide))
    have df : (t 3).delay.toNat = 0 := by
      simpa only [f9,bf1,Nat.reduceAdd,Nat.reduceMod]
        using next_delay _ _ _ (ht 3 (by decide)) f.1
    have le : (t 4).low = 0 := by
      simpa only [e.2.1,e0,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 4 (by decide))
    exact Or.inr ⟨g9,⟨oh,lh,dh⟩,⟨og,lg,bg0⟩,⟨ofl,lf,bf1,df⟩,⟨oe,le,be0⟩⟩

private theorem delayed_six
    (h bh eta : Nat)
    (_hh : h ≤ 18) (_hbh : bh ≤ 1)
    (_qh : (h+bh)/10 = eta)
    (_eh : h%10+(5+eta) = 6) : (h+bh)%10 ≤ 2 := by
  have he : eta = 0 ∨ eta = 1 := by omega
  rcases he with h0 | h1
  · have hq : h = 1 := by omega
    have hm : (h+bh)%10 = h+bh := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    omega
  · have hq : h = 10 := by omega
    have hm : (h+bh)%10 = bh := by omega
    rw [hm]
    exact Nat.le_trans _hbh (by decide)

private theorem second_after
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 5 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 5 → emit (s r) (a r) (t r).high = a (r+1))
    (hf : NineTail s) (hb : a 5 = 0 ∨ a 5 = 11) :
    SmallTail t ∨ a 2 = 9 := by
  rcases hf with ⟨h,g,f,e⟩
  have bh := (ht 1 (by decide)).2.2.1
  have bg := (ht 2 (by decide)).2.2.1
  have bf := (ht 3 (by decide)).2.2.1
  have be := (ht 4 (by decide)).2.2.1
  have qh := (ht 1 (by decide)).2.2.2.1
  have qg := (ht 2 (by decide)).2.2.2.1.trans g.2.2
  have qf := (ht 3 (by decide)).2.2.2.1.trans f.2.2.1
  have qe := (ht 4 (by decide)).2.2.2.1.trans e.2.2
  have eh : a 1%10+(5+(s 1).high) = a 2 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero,h.2.2]
      using he 1 (by decide)
  have eg : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,g.1,if_true,g.2.1] using he 2 (by decide)
  have ef : (a 3+1)%10 = a 4 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,f.2.2.2,Nat.add_zero]
      using he 3 (by decide)
  have ee : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero] using he 4 (by decide)
  have tail := tail_numbers (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high
    (ht 2 (by decide)).1 (ht 3 (by decide)).1 (ht 4 (by decide)).1
    bg bf be qg qf qe eg ef ee hb
  rcases tail with h4 | ⟨g6,f14,e5,bg1,be1⟩ | h9
  · omega
  · have oh : (t 1).overflow = 1 := (next_overflow _ _ _ (ht 1 (by decide))).trans h.1
    have dh : (t 1).delay.toNat ≤ 2 := by
      rw [next_delay _ _ _ (ht 1 (by decide)) h.1]
      exact delayed_six (a 1) (t 1).high (s 1).high
        (ht 1 (by decide)).1 bh qh (eh.trans g6)
    have og : (t 2).overflow = 0 := (next_overflow _ _ _ (ht 2 (by decide))).trans g.1
    have lg : (t 2).low = 0 := by
      simpa only [g.2.1,g6,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 2 (by decide))
    have ofl : (t 3).overflow = 1 := (next_overflow _ _ _ (ht 3 (by decide))).trans f.1
    have lf : (t 3).low = 1 := by
      simpa only [f.2.1,f14,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 3 (by decide))
    have df : (t 3).delay.toNat = 4+(t 3).high := by
      have hx := next_delay _ _ _ (ht 3 (by decide)) f.1
      have hm : (14+(t 3).high)%10 = 4+(t 3).high := by omega
      simpa only [f14,hm] using hx
    have oe : (t 4).overflow = 0 := (next_overflow _ _ _ (ht 4 (by decide))).trans e.1
    have le : (t 4).low = 0 := by
      simpa only [e.2.1,e5,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 4 (by decide))
    exact Or.inl ⟨⟨oh,dh⟩,⟨og,lg,bg1⟩,⟨ofl,lf,df⟩,⟨oe,le,be1⟩⟩
  · exact Or.inr h9.1

/-- A disjunction on the same original states, not a freely chosen trap witness. -/
theorem three_columns_trap_or_repeated_nine
    (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (ht : ∀ c, c < 3 → ∀ r, r < 5 →
      Transition (s c r) (a c r) (s (c+1) r))
    (he : ∀ c, c < 3 → ∀ r, r < 5 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (hf : LowHSuffix (s 0))
    (hb : ∀ c, c < 3 → a c 5 = 0 ∨ a c 5 = 11) :
    HighTrapped (s 2 1) (s 2 2) ∨ (a 0 2 = 9 ∧ a 1 2 = 9) := by
  have hfirst := first_after (s 0) (s 1) (a 0)
    (ht 0 (by decide)) (he 0 (by decide)) hf (hb 0 (by decide))
  rcases hfirst with ⟨h,g,f,e⟩ | ⟨g9,hnine⟩
  · exact Or.inl
      (Direct196Overflow.AZeroHighGTrapEntry.delay_two_column_forces_high_trap
        (fun r => s 1 (r+1)) (fun r => s 2 (r+1)) (fun r => a 1 (r+1))
        (by intro r hr; exact ht 1 (by decide) (r+1) (by omega))
        (by intro r hr; exact he 1 (by decide) (r+1) (by omega))
        h g f e (hb 1 (by decide)))
  · have hsecond := second_after (s 1) (s 2) (a 1)
      (ht 1 (by decide)) (he 1 (by decide)) hnine (hb 1 (by decide))
    rcases hsecond with ⟨h,g,f,e⟩ | g9'
    · exact False.elim
        (Direct196Overflow.AZeroHighGBinaryTail.small_delay_binary_tail_impossible
          (fun r => s 2 (r+1)) (fun r => s 3 (r+1)) (fun r => a 2 (r+1))
          (by intro r hr; exact ht 2 (by decide) (r+1) (by omega))
          (by intro r hr; exact he 2 (by decide) (r+1) (by omega))
          h.1 h.2 g f e (hb 2 (by decide)))
    · exact Or.inr ⟨g9,g9'⟩

#print axioms three_columns_trap_or_repeated_nine
end Direct196Overflow.AZeroLowHRepeatedNine
