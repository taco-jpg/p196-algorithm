import P196.Direct196Overflow.AZeroForkPB4Nine

/-! The PB3 first-nine follower has a forced next G9 and high H carry.
The alternative low-H successor contradicts the SAME next ordinary column. -/
namespace Direct196Overflow.AZeroForkPB3NineNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroForkPB4Nine
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

def ForkPB3NineNextColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 8+9*(s 1).high ∧ a 2 = 11 ∧ a 3 = 3 ∧ a 4 = 7 ∧
  a 5 = 16 ∧ a 6 = 13 ∧ a 7 = 9 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def ForkPB3NineNextFollower (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 8+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 4+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem first_nine_numbers
    (l k j i bl bk bj bi eta : Nat)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1) (bib : bi ≤ 1)
    (eb : eta ≤ 1)
    (ql : (l+bl)/10 = 1) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = 0) (qi : (i+bi)/10 = 1)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = 4+9*eta) :
    l = 11 ∧ k = 2+eta ∧ j = 5+2*eta ∧ i = 12+4*eta ∧
    bl = eta ∧ bk = 0 ∧ bj = 1 ∧ bi = eta := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have ii : i = 12+4*eta ∧ bi = eta := by
    by_cases i9 : i = 9
    · have bi1 : bi = 1 := by omega
      rw [i9,bi1] at ei
      rcases ec with e0 | e1 <;> omega
    · have iq : i/10 = 1 := by omega
      have im := Nat.mod_add_div i 10
      have ibm := Nat.mod_add_div (i+bi) 10
      rw [iq] at im
      rw [qi] at ibm
      rcases ec with e0 | e1 <;> omega
  have jj : j = 5+2*eta ∧ bj = 1 := by
    by_cases j9 : j = 9
    · have bj0 : bj = 0 := by omega
      rw [j9,bj0] at ej
      rcases ec with e0 | e1 <;> omega
    · have jlt : j+1 < 10 := by omega
      have jblt : j+bj < 10 := by omega
      rw [Nat.mod_eq_of_lt jlt,Nat.mod_eq_of_lt jblt] at ej
      rcases ec with e0 | e1 <;> omega
  have kk : k = 2+eta ∧ bk = 0 := by
    by_cases k9 : k = 9
    · have bk0 : bk = 0 := by omega
      rw [k9,bk0] at ek
      rcases ec with e0 | e1 <;> omega
    · have klt : k+1 < 10 := by omega
      have kblt : k+bk < 10 := by omega
      rw [Nat.mod_eq_of_lt klt,Nat.mod_eq_of_lt kblt] at ek
      rcases ec with e0 | e1 <;> omega
  have ll : l = 11 ∧ bl = eta := by
    by_cases l9 : l = 9
    · have bl1 : bl = 1 := by omega
      rw [l9,bl1] at el
      rcases ec with e0 | e1 <;> omega
    · have lq : l/10 = 1 := by omega
      have lm := Nat.mod_add_div l 10
      have lbm := Nat.mod_add_div (l+bl) 10
      rw [lq] at lm
      rw [ql] at lbm
      rcases ec with e0 | e1 <;> omega
  exact ⟨ll.1,kk.1,jj.1,ii.1,ll.2,kk.2,jj.2,ii.2⟩

private theorem low_balance_four_inputs
    (x b hi d y : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hh : hi ≤ 1)
    (hq : (x+b)/10 = hi) (hd : d = 4+hi)
    (he : x%10+d = y) (hy : y = 4 ∨ y = 6 ∨ y = 9) :
    x = 0 ∨ x = 2 ∨ x = 5 ∨ x = 11 ∨ x = 14 := by
  by_cases x9 : x = 9
  · rw [x9] at he
    rcases hy with h4 | h6 | h9 <;> omega
  · have q : x/10 = hi := by omega
    have xm := Nat.mod_add_div x 10
    rw [q] at xm
    have hbit : hi = 0 ∨ hi = 1 := by omega
    rcases hbit with h0 | h1 <;> rcases hy with h4 | h6 | h9 <;> omega

private theorem low_upper_numbers
    (l k j i h bl bk bj bi : Nat)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1) (bib : bi ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 0)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = h)
    (hh : h = 0 ∨ h = 2 ∨ h = 5 ∨ h = 11 ∨ h = 14) : l ≤ 2 := by
  have hle : h ≤ 14 := by rcases hh with h0 | h2 | h5 | h11 | h14 <;> omega
  have hne : h ≠ 9 := by rcases hh with h0 | h2 | h5 | h11 | h14 <;> omega
  have irange : i ≤ 6 := by
    by_cases i9 : i = 9
    · have bi0 : bi = 0 := by omega
      rw [i9,bi0] at ei
      omega
    · have ilt : i+1 < 10 := by omega
      have iblt : i+bi < 10 := by omega
      rw [Nat.mod_eq_of_lt ilt,Nat.mod_eq_of_lt iblt] at ei
      omega
  have jrange : j ≤ 13 := by
    by_cases j9 : j = 9
    · have bj1 : bj = 1 := by omega
      rw [j9,bj1] at ej
      omega
    · have jq : j/10 = 1 := by omega
      have jm := Nat.mod_add_div j 10
      have jbm := Nat.mod_add_div (j+bj) 10
      rw [jq] at jm
      rw [qj] at jbm
      omega
  have krange : k ≤ 6 := by
    have klt : k < 10 := by omega
    have kblt : k+bk < 10 := by omega
    rw [Nat.mod_eq_of_lt klt,Nat.mod_eq_of_lt kblt] at ek
    omega
  by_cases l9 : l = 9
  · have bl0 : bl = 0 := by omega
    rw [l9,bl0] at el
    omega
  · have llt : l+1 < 10 := by omega
    have lblt : l+bl < 10 := by omega
    rw [Nat.mod_eq_of_lt llt,Nat.mod_eq_of_lt lblt] at el
    omega

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_growth (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  change t.delay.toNat =
    (if s.overflow = 0 then (-1 : Int) else Int.ofNat ((q+t.high)%10)).toNat at hx
  rw [hg] at hx
  change t.delay.toNat = (q+t.high)%10 at hx
  exact hx

private def LowCandidate (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 8+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 0 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 4+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem low_candidate_one_binary_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hs : LowCandidate s)
    (hb : a 10 = 0 ∨ a 10 = 11) : False := by
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have tail := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
    (fun r => a (r+7))
    (by intro r hr; exact ht (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he (r+7) (by omega) (by omega))
    g f e hb
  have gcases : a 7 = 4 ∨ a 7 = 6 ∨ a 7 = 9 := by
    rcases tail with h4 | h6 | h9
    · exact Or.inl h4.1
    · exact Or.inr (Or.inl h6.1)
    · exact Or.inr (Or.inr h9.1)
  have eh : a 6%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero]
      using he 6 (by decide) (by decide)
  have ahcases := low_balance_four_inputs
    (a 6) (t 6).high (s 6).high (s 6).delay.toNat (a 7)
    (ht 6 (by decide) (by decide)).1
    (ht 6 (by decide) (by decide)).2.2.1 h.2.2.1
    (ht 6 (by decide) (by decide)).2.2.2.1
    (by simpa only [h.2.1,Nat.add_zero] using h.2.2.2) eh gcases
  have al := low_upper_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    (by simpa only [emit,l.1,if_true,l.2.1] using he 2 (by decide) (by decide))
    (by simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero] using he 3 (by decide) (by decide))
    (by simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero] using he 4 (by decide) (by decide))
    (by simpa only [emit,i.1,if_true,i.2.1] using he 5 (by decide) (by decide))
    ahcases
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false] using he 1 (by decide) (by decide)
  have pb := p.2.2.2
  have pl := p.2.1
  omega

theorem fork_pb3_nine_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkPB4NineFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    (s 6).high = 1 ∧ ForkPB3NineNextColumn s a ∧
    ForkPB3NineNextFollower t ∧ (t 1).low = (s 1).high := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hb1
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have etaBound := h.2.2.1
  have forced := balance_five_two_columns_trap_or_nine
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => u (r+6))
    (fun r => a (r+6)) (fun r => b (r+6))
    (by intro r hr; exact ht0 (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+6) (by omega) (by omega))
    (by intro r hr; exact ht1 (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he1 (r+6) (by omega) (by omega))
    h.1 (by have hl := h.2.1; omega) h.2.2.2 g f e hb0 hb1
  have hg9 : a 7 = 9 := by
    rcases forced with trapped | nine
    · have hl := trapped.1
      change (s 6).low = 1 at hl
      have zero := h.2.1
      omega
    · exact nine
  have tail := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
    (fun r => a (r+7))
    (by intro r hr; exact ht0 (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+7) (by omega) (by omega))
    g f e hb0
  have ninetail : a 8 = 9 ∧ a 9 = 0 ∧
      (t 7).high = 0 ∧ (t 8).high = 1 ∧ (t 9).high = 0 := by
    rcases tail with four | six | nine
    · have hh := four.1
      change a 7 = 4 at hh
      omega
    · have hh := six.1
      change a 7 = 6 at hh
      omega
    · exact nine.2
  rcases ninetail with ⟨f9,e0,bg0,bf1,be0⟩
  have eh : (a 6+(s 6).low)%10+(s 6).delay.toNat = 9 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,hg9]
      using he0 6 (by decide) (by decide)
  have bH := bounded_output_balance
    (a 6) (t 6).high (s 6).low (s 6).high (s 6).delay.toNat 5 9
    (ht0 6 (by decide) (by decide)).1
    (ht0 6 (by decide) (by decide)).2.2.1
    (by have hl := h.2.1; omega)
    (ht0 6 (by decide) (by decide)).2.2.2.1 h.2.2.2 eh
    (by decide) (by decide)
  have ah : a 6 = 4+9*(s 6).high := by
    have hm := Nat.mod_add_div (a 6+(s 6).low) 10
    rw [bH.1] at hm
    have hb := h.2.2.2
    omega
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he0 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he0 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he0 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = 4+9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,ah] using he0 5 (by decide) (by decide)
  obtain ⟨al,ak,aj,ai,bl,bk,bj,bi⟩ := first_nine_numbers
    (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high (t 5).high (s 6).high
    (ht0 2 (by decide) (by decide)).2.2.1
    (ht0 3 (by decide) (by decide)).2.2.1
    (ht0 4 (by decide) (by decide)).2.2.1
    (ht0 5 (by decide) (by decide)).2.2.1 h.2.2.1
    ((ht0 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht0 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht0 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht0 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false]
      using he0 1 (by decide) (by decide)
  have bp := (ht0 1 (by decide) (by decide)).2.2.1
  have qp := (ht0 1 (by decide) (by decide)).2.2.2.1
  have balance := bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 3 (a 2)
    (ht0 1 (by decide) (by decide)).1 bp p.2.1 qp p.2.2.2 ep
    (by omega) (by omega)
  have pl := next_low (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide))
  have plExact : (t 1).low = (s 1).high := pl.trans balance.1
  have pd := next_delay (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide)) p.1
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht0 1 (by decide) (by decide))).trans p.1
  have pnext : (t 1).delay.toNat+(t 1).low = 8+(t 1).high := by
    have hh := balance.2
    omega
  have ap : a 1 = 8+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [balance.1] at hm
    have hpB := p.2.2.2
    omega
  have lg := (next_growth (s 2) (t 2) (a 2)
    (ht0 2 (by decide) (by decide))).trans l.1
  have ll : (t 2).low = 1 := by
    simpa only [al,l.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 2) (t 2) (a 2) (ht0 2 (by decide) (by decide))
  have kg := (next_growth (s 3) (t 3) (a 3)
    (ht0 3 (by decide) (by decide))).trans k.1
  have kl : (t 3).low = 0 := by
    have hn := next_low (s 3) (t 3) (a 3) (ht0 3 (by decide) (by decide))
    rw [k.2.1] at hn
    omega
  have jg := (next_growth (s 4) (t 4) (a 4)
    (ht0 4 (by decide) (by decide))).trans j.1
  have jl : (t 4).low = 0 := by
    have hn := next_low (s 4) (t 4) (a 4) (ht0 4 (by decide) (by decide))
    rw [j.2.1] at hn
    omega
  have ig := (next_growth (s 5) (t 5) (a 5)
    (ht0 5 (by decide) (by decide))).trans i.1
  have il : (t 5).low = 1 := by
    have hn := next_low (s 5) (t 5) (a 5) (ht0 5 (by decide) (by decide))
    rw [i.2.1] at hn
    omega
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht0 6 (by decide) (by decide))).trans h.1
  have hl : (t 6).low = (s 6).high :=
    (next_low (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide))).trans bH.1
  have hd := next_delay (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide)) h.1
  have bhi := (ht0 6 (by decide) (by decide)).2.2.1
  have hnext : (t 6).delay.toNat+(t 6).low = 4+(t 6).high := by
    have hh := bH.2
    rw [← hd,← next_low (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide))] at hh
    omega
  have gg := (next_growth (s 7) (t 7) (a 7)
    (ht0 7 (by decide) (by decide))).trans g.1
  have gl : (t 7).low = 1 := by
    simpa only [hg9,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 7) (t 7) (a 7) (ht0 7 (by decide) (by decide))
  have fg := (next_growth (s 8) (t 8) (a 8)
    (ht0 8 (by decide) (by decide))).trans f.1
  have fl : (t 8).low = 1 := by
    simpa only [f9,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 8) (t 8) (a 8) (ht0 8 (by decide) (by decide))
  have fd := next_delay (s 8) (t 8) (a 8) (ht0 8 (by decide) (by decide)) f.1
  have fzero : (t 8).delay.toNat = 0 := by simpa [f9,bf1] using fd
  have eg := (next_growth (s 9) (t 9) (a 9)
    (ht0 9 (by decide) (by decide))).trans e.1
  have elow : (t 9).low = 0 := by
    simpa only [e0,e.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 9) (t 9) (a 9) (ht0 9 (by decide) (by decide))
  have d0 : a 10 = 0 := by
    simpa [emit,e.1,e.2.1,e0,be0] using (he0 9 (by decide) (by decide)).symm
  have etaOne : (s 6).high = 1 := by
    by_cases hz : (s 6).high = 0
    · have candidate : LowCandidate t :=
        ⟨⟨pg,by have ph := p.2.2.1; omega,bp,pnext⟩,
         ⟨lg,ll,by omega⟩,⟨kg,kl,bk⟩,⟨jg,jl,bj⟩,⟨ig,il,by omega⟩,
         ⟨hg,by omega,bhi,hnext⟩,⟨gg,gl,bg0⟩,⟨fg,fl,bf1,fzero⟩,
         ⟨eg,elow,be0⟩⟩
      exact (low_candidate_one_binary_impossible t u b ht1 he1 candidate hb1).elim
    · omega
  refine ⟨etaOne,?_,?_,plExact⟩
  · exact ⟨ap,al,by omega,by omega,by omega,by omega,hg9,f9,e0,d0⟩
  · exact ⟨⟨pg,by have ph := p.2.2.1; omega,bp,pnext⟩,
      ⟨lg,ll,by omega⟩,⟨kg,kl,bk⟩,⟨jg,jl,bj⟩,⟨ig,il,by omega⟩,
      ⟨hg,by omega,bhi,hnext⟩,⟨gg,gl,bg0⟩,⟨fg,fl,bf1,fzero⟩,
      ⟨eg,elow,be0⟩⟩

theorem physical_fork_pb3_nine_two_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : ForkPB4NineFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    (actualState (W 6) (q 6) j).high = 1 ∧
    ForkPB3NineNextColumn
      (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkPB3NineNextFollower
      (fun r => actualState (W r) (q r) (j+1)) ∧
    (actualState (W 1) (q 1) (j+1)).low =
      (actualState (W 1) (q 1) j).high := by
  intro W q j ha hcols hfit hs hb0 hb1
  exact fork_pb3_nine_two_columns
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => q r j) (fun r => q r (j+1))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) j
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) j
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl j
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) (j+1)
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) (j+1)
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl (j+1)
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    hs hb0 hb1

#print axioms Direct196Overflow.AZeroForkPB3NineNext.fork_pb3_nine_two_columns
#print axioms Direct196Overflow.AZeroForkPB3NineNext.physical_fork_pb3_nine_two_columns

end Direct196Overflow.AZeroForkPB3NineNext
