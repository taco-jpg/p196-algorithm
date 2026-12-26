import P196.Direct196Overflow.AZeroForkBareHighNineNext

/-! The first-G9 continuation of the PB4 follower.
Three SAME ordinary columns and their binary D inputs exclude the high-H arm. -/
namespace Direct196Overflow.AZeroForkPB4Nine
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroForkBareHighNineNext
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

def ForkPB4NineColumn (s : Nat → State) (a : Nat → Nat) : Prop :=
  a 1 = 3+9*(s 1).high ∧ a 2 = 7 ∧ a 3 = 15 ∧ a 4 = 11 ∧
  a 5 = 2 ∧ a 6 = 5 ∧ a 7 = 9 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def ForkPB4NineFollower (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 3+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 0 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 5+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private def HighCandidate (s : Nat → State) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = 4+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = 5+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem nine_upper_numbers
    (l k j i bl bk bj bi eta : Nat)
    (ak : k ≤ 18) (aj : j ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1) (bib : bi ≤ 1)
    (eb : eta ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 0)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = 5+9*eta) :
    l = 7+eta ∧ k = 15+eta ∧ j = 11+2*eta ∧ i = 2+5*eta ∧
    bl = 1-eta ∧ bk = 0 ∧ bj = eta ∧ bi = 1-eta := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have ii : i = 2+5*eta ∧ bi = 1-eta := by
    have ilt : i < 10 := by omega
    have iblt : i+bi < 10 := by omega
    rw [Nat.mod_eq_of_lt ilt,Nat.mod_eq_of_lt iblt] at ei
    rcases ec with e0 | e1 <;> omega
  have jj : j = 11+2*eta ∧ bj = eta := by
    by_cases j9 : j = 9
    · have bj1 : bj = 1 := by omega
      rw [j9,bj1] at ej
      rcases ec with e0 | e1 <;> omega
    · have jq : j/10 = 1 := by omega
      have jm := Nat.mod_add_div j 10
      have jbm := Nat.mod_add_div (j+bj) 10
      rw [jq] at jm
      rw [qj] at jbm
      rcases ec with e0 | e1 <;> omega
  have kk : k = 15+eta ∧ bk = 0 := by
    by_cases k9 : k = 9
    · have bk1 : bk = 1 := by omega
      rw [k9,bk1] at ek
      rcases ec with e0 | e1 <;> omega
    · have kq : (k+1)/10 = 1 := by omega
      have km := Nat.mod_add_div (k+1) 10
      have kbm := Nat.mod_add_div (k+bk) 10
      rw [kq] at km
      rw [qk] at kbm
      rcases ec with e0 | e1 <;> omega
  have ll : l = 7+eta ∧ bl = 1-eta := by
    have llt : l < 10 := by omega
    have lblt : l+bl < 10 := by omega
    rw [Nat.mod_eq_of_lt llt,Nat.mod_eq_of_lt lblt] at el
    rcases ec with e0 | e1 <;> omega
  exact ⟨ll.1,kk.1,jj.1,ii.1,ll.2,kk.2,jj.2,ii.2⟩

private theorem high_candidate_upper_numbers
    (l k j i h bl bk bj bi : Nat)
    (aj : j ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1) (bib : bi ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 0)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (hh : h = 4 ∨ h = 9 ∨ h = 13) : l = 2 := by
  have irange : 2 ≤ i ∧ i ≤ 6 := by
    have ilt : i < 10 := by omega
    have iblt : i+bi < 10 := by omega
    rw [Nat.mod_eq_of_lt ilt,Nat.mod_eq_of_lt iblt] at ei
    rcases hh with h4 | h9 | h13 <;> omega
  have jrange : 10 ≤ j ∧ j ≤ 12 := by
    by_cases j9 : j = 9
    · have bj1 : bj = 1 := by omega
      rw [j9,bj1] at ej
      omega
    · have jq : (j+1)/10 = 1 := by omega
      have jm := Nat.mod_add_div (j+1) 10
      have jbm := Nat.mod_add_div (j+bj) 10
      rw [jq] at jm
      rw [qj] at jbm
      omega
  have krange : 4 ≤ k ∧ k ≤ 5 := by
    by_cases k9 : k = 9
    · have bk0 : bk = 0 := by omega
      rw [k9,bk0] at ek
      omega
    · have klt : k+1 < 10 := by omega
      have kblt : k+bk < 10 := by omega
      rw [Nat.mod_eq_of_lt klt,Nat.mod_eq_of_lt kblt] at ek
      omega
  have llt : l < 10 := by omega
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

private theorem high_candidate_two_binary_impossible
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hs : HighCandidate s)
    (hb0 : a 10 = 0 ∨ a 10 = 11) (hb1 : b 10 = 0 ∨ b 10 = 11) : False := by
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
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
  have ahcases : a 6 = 4 ∨ a 6 = 9 ∨ a 6 = 13 := by
    rcases forced with trapped | nine
    · exact Or.inr (Or.inl trapped.2.2.1)
    · have eh : (a 6+(s 6).low)%10+(s 6).delay.toNat = 9 := by
        simpa only [emit,h.1,Nat.one_ne_zero,if_false,nine]
          using he0 6 (by decide) (by decide)
      have bH := bounded_output_balance
        (a 6) (t 6).high (s 6).low (s 6).high (s 6).delay.toNat 5 9
        (ht0 6 (by decide) (by decide)).1
        (ht0 6 (by decide) (by decide)).2.2.1
        (by have hl := h.2.1; omega)
        (ht0 6 (by decide) (by decide)).2.2.2.1 h.2.2.2 eh
        (by decide) (by decide)
      have hm := Nat.mod_add_div (a 6+(s 6).low) 10
      rw [bH.1] at hm
      have hbal := h.2.2.2
      have hb := h.2.2.1
      have hc : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
      rcases hc with hh0 | hh1
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (by omega))
  have al : a 2 = 2 := high_candidate_upper_numbers
    (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high
    (ht0 4 (by decide) (by decide)).1
    (ht0 2 (by decide) (by decide)).2.2.1
    (ht0 3 (by decide) (by decide)).2.2.1
    (ht0 4 (by decide) (by decide)).2.2.1
    (ht0 5 (by decide) (by decide)).2.2.1
    ((ht0 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht0 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht0 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht0 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    (by simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero] using he0 2 (by decide) (by decide))
    (by simpa only [emit,k.1,if_true,k.2.1] using he0 3 (by decide) (by decide))
    (by simpa only [emit,j.1,if_true,j.2.1] using he0 4 (by decide) (by decide))
    (by simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero] using he0 5 (by decide) (by decide))
    ahcases
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,al] using he0 1 (by decide) (by decide)
  have pb := p.2.2.2
  have pl := p.2.1
  omega

theorem fork_pb4_first_nine_three_columns :
    ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_ht2 : ∀ r, 1 ≤ r → r < 10 → Transition (u r) (c r) (v r))
    (_he2 : ∀ r, 1 ≤ r → r < 10 → emit (u r) (c r) (v r).high = c (r+1))
    (_hs : ForkBareHighNineNextFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11)
    (_hb1 : b 10 = 0 ∨ b 10 = 11) (_hb2 : c 10 = 0 ∨ c 10 = 11)
    (_hg9 : a 7 = 9),
    (s 6).high = 0 ∧ ForkPB4NineColumn s a ∧
    ForkPB4NineFollower t ∧ (t 1).low = (s 1).high := by
  intro s t u v a b c ht0 he0 ht1 he1 ht2 he2 hs hb0 hb1 hb2 hg9
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have etaBound := h.2.2.1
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
    · omega
    · omega
    · exact nine.2
  rcases ninetail with ⟨f9,e0,bg0,bf1,be0⟩
  have eh : (a 6+(s 6).low)%10+(s 6).delay.toNat = 9 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,hg9]
      using he0 6 (by decide) (by decide)
  have bH := bounded_output_balance
    (a 6) (t 6).high (s 6).low (s 6).high (s 6).delay.toNat 4 9
    (ht0 6 (by decide) (by decide)).1
    (ht0 6 (by decide) (by decide)).2.2.1
    (by have hl := h.2.1; omega)
    (ht0 6 (by decide) (by decide)).2.2.2.1 h.2.2.2 eh
    (by decide) (by decide)
  have ah : a 6 = 5+9*(s 6).high := by
    have hm := Nat.mod_add_div (a 6+(s 6).low) 10
    rw [bH.1] at hm
    have hb := h.2.2.2
    omega
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he0 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he0 3 (by decide) (by decide)
  have ej : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero] using he0 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = 5+9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,ah] using he0 5 (by decide) (by decide)
  obtain ⟨al,ak,aj,ai,bl,bk,bj,bi⟩ := nine_upper_numbers
    (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high (t 5).high (s 6).high
    (ht0 3 (by decide) (by decide)).1
    (ht0 4 (by decide) (by decide)).1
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
  have balance := Direct196Overflow.AZeroNineBalance.bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 4 (a 2)
    (ht0 1 (by decide) (by decide)).1 bp
    (by have plo := p.2.1; omega) qp p.2.2.2 ep (by omega) (by omega)
  have pl := next_low (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide))
  have plExact : (t 1).low = (s 1).high := pl.trans balance.1
  have pd := next_delay (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide)) p.1
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht0 1 (by decide) (by decide))).trans p.1
  have pnext : (t 1).delay.toNat+(t 1).low =
      3+(s 6).high+(t 1).high := by
    have hh := balance.2
    omega
  have ap : a 1 = 3+(s 6).high+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [balance.1] at hm
    have hpB := p.2.2.2
    have plo := p.2.1
    omega
  have lg := (next_growth (s 2) (t 2) (a 2)
    (ht0 2 (by decide) (by decide))).trans l.1
  have ll : (t 2).low = 0 := by
    have hn := next_low (s 2) (t 2) (a 2) (ht0 2 (by decide) (by decide))
    rw [l.2.1] at hn
    have etaBound := h.2.2.1
    omega
  have kg := (next_growth (s 3) (t 3) (a 3)
    (ht0 3 (by decide) (by decide))).trans k.1
  have kl : (t 3).low = 1 := by
    have hn := next_low (s 3) (t 3) (a 3) (ht0 3 (by decide) (by decide))
    rw [k.2.1] at hn
    have etaBound := h.2.2.1
    omega
  have jg := (next_growth (s 4) (t 4) (a 4)
    (ht0 4 (by decide) (by decide))).trans j.1
  have jl : (t 4).low = 1 := by
    have hn := next_low (s 4) (t 4) (a 4) (ht0 4 (by decide) (by decide))
    rw [j.2.1] at hn
    have etaBound := h.2.2.1
    omega
  have ig := (next_growth (s 5) (t 5) (a 5)
    (ht0 5 (by decide) (by decide))).trans i.1
  have il : (t 5).low = 0 := by
    have hn := next_low (s 5) (t 5) (a 5) (ht0 5 (by decide) (by decide))
    rw [i.2.1] at hn
    have etaBound := h.2.2.1
    omega
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht0 6 (by decide) (by decide))).trans h.1
  have hl : (t 6).low = (s 6).high :=
    (next_low (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide))).trans bH.1
  have hd := next_delay (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide)) h.1
  have bhi := (ht0 6 (by decide) (by decide)).2.2.1
  have hnext : (t 6).delay.toNat+(t 6).low = 5+(t 6).high := by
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
  have etaZero : (s 6).high = 0 := by
    by_cases hz : (s 6).high = 0
    · exact hz
    · have etaOne : (s 6).high = 1 := by omega
      have candidate : HighCandidate t :=
        ⟨⟨pg,by have pb := p.2.2.1; omega,bp,by omega⟩,
         ⟨lg,ll,by omega⟩,⟨kg,kl,bk⟩,⟨jg,jl,by omega⟩,
         ⟨ig,il,by omega⟩,⟨hg,by omega,bhi,hnext⟩,
         ⟨gg,gl,bg0⟩,⟨fg,fl,bf1,fzero⟩,⟨eg,elow,be0⟩⟩
      exact False.elim (high_candidate_two_binary_impossible
        t u v b c ht1 he1 ht2 he2 candidate hb1 hb2)
  refine ⟨etaZero,?_,?_,plExact⟩
  · exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,
      hg9,f9,e0,d0⟩
  · exact ⟨⟨pg,by have pb := p.2.2.1; omega,bp,by omega⟩,
      ⟨lg,ll,by omega⟩,⟨kg,kl,bk⟩,⟨jg,jl,by omega⟩,
      ⟨ig,il,by omega⟩,⟨hg,by omega,bhi,hnext⟩,
      ⟨gg,gl,bg0⟩,⟨fg,fl,bf1,fzero⟩,⟨eg,elow,be0⟩⟩

theorem physical_fork_pb4_first_nine_three_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hs : ForkBareHighNineNextFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11)
    (_hb2 : q 10 (j+2) = 0 ∨ q 10 (j+2) = 11)
    (_hg9 : q 7 j = 9),
    (actualState (W 6) (q 6) j).high = 0 ∧
    ForkPB4NineColumn
      (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkPB4NineFollower (fun r => actualState (W r) (q r) (j+1)) ∧
    (actualState (W 1) (q 1) (j+1)).low =
      (actualState (W 1) (q 1) j).high := by
  intro W q j ha hcols hfit hs hb0 hb1 hb2 hg9
  exact fork_pb4_first_nine_three_columns
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => actualState (W r) (q r) (j+3))
    (fun r => q r j)
    (fun r => q r (j+1))
    (fun r => q r (j+2))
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
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) (j+2)
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) (j+2)
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl (j+2)
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    hs hb0 hb1 hb2 hg9

#print axioms Direct196Overflow.AZeroForkPB4Nine.fork_pb4_first_nine_three_columns
#print axioms Direct196Overflow.AZeroForkPB4Nine.physical_fork_pb4_first_nine_three_columns

end Direct196Overflow.AZeroForkPB4Nine
