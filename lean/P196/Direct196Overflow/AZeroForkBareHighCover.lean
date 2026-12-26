import P196.Direct196Overflow.AZeroForkBareHighNine
import P196.Direct196Overflow.AZeroBalanceFourExit
import P196.Direct196Overflow.AZeroFullHighTrap
import P196.Direct196Overflow.AZeroHighGTrapEntry

/-! Complete two-column G4/G6/G9 cover after the PB8 bare-high follower.
Both first-G4 H carry choices remain explicit. -/
namespace Direct196Overflow.AZeroForkBareHighCover
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroForkBareNext
open Direct196Overflow.AZeroForkBareHighNine
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroBalanceFourExit
open Direct196Overflow.AZeroHighGBinaryTail
open Direct196Overflow.AZeroHighGTrapEntry
set_option autoImplicit false
set_option Elab.async false

def ForkBareHighFourColumn (s : Nat → State) (a : Nat → Nat) (eta : Nat) : Prop :=
  a 1 = 9*(s 1).high ∧ a 2 = 8 ∧ a 3 = 16 ∧ a 4 = 14 ∧
  a 5 = 10-eta ∧ a 6 = 9*eta ∧
  a 7 = 4 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0

def ForkBareHighFourFollower (s : Nat → State) (phi eta : Nat) : Prop :=
  ((s 1).overflow = 1 ∧ (s 1).low = phi ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat+(s 1).low = (s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1-eta) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1-eta ∧ (s 5).high = eta) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = eta ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = (s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

def ForkBareHighContinuation (s t : Nat → State) (a : Nat → Nat) : Prop :=
  (ForkBareHighFourColumn s a (s 6).high ∧
    ForkBareHighFourFollower t (s 1).high (s 6).high) ∨
  ((s 6).high = 1 ∧ ForkBareHighNineColumn s a ∧
    ForkBareHighNineFollower t (s 1).high)

private theorem bare_high_four_numbers
    (l k j i bl bk bj bi eta : Nat)
    (ak : k ≤ 18) (aj : j ≤ 18) (ai : i ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1)
    (bib : bi ≤ 1) (eb : eta ≤ 1)
    (ql : (l+bl)/10 = 0) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 1)
    (el : l%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = 9*eta) :
    l = 8 ∧
      ((k = 16 ∧ j = 14 ∧ i = 10-eta ∧ bl = 0 ∧ bk = 1 ∧
          bj = 1-eta ∧ bi = eta) ∨
       (eta = 1 ∧ k = 17 ∧ j = 16 ∧ i = 14 ∧
          bl = 1 ∧ bk = 1 ∧ bj = 1 ∧ bi = 1)) := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have ilist : (eta = 0 ∧ i = 10 ∧ bi = 0) ∨
      (eta = 1 ∧ i = 9 ∧ bi = 1) ∨
      (eta = 1 ∧ i = 14 ∧ bi = 1) := by
    by_cases i9 : i = 9
    · have bi1 : bi = 1 := by omega
      rw [i9,bi1] at ei
      exact Or.inr (Or.inl ⟨by omega,i9,bi1⟩)
    · have id : i/10 = 1 := by omega
      have im := Nat.mod_add_div i 10
      have ibm := Nat.mod_add_div (i+bi) 10
      rw [id] at im
      rw [qi] at ibm
      rcases ec with e0 | e1
      · exact Or.inl ⟨e0,by omega,by omega⟩
      · exact Or.inr (Or.inr ⟨e1,by omega,by omega⟩)
  have je : 2*j+1+bj = i+20 := by
    have jd : (j+1)/10 = 1 := by omega
    have jm := Nat.mod_add_div (j+1) 10
    have jbm := Nat.mod_add_div (j+bj) 10
    rw [jd] at jm
    rw [qj] at jbm
    omega
  have ke : 2*k+1+bk = j+20 := by
    have kd : (k+1)/10 = 1 := by omega
    have km := Nat.mod_add_div (k+1) 10
    have kbm := Nat.mod_add_div (k+bk) 10
    rw [kd] at km
    rw [qk] at kbm
    omega
  have le : 2*l+bl = k := by
    have ls : l < 10 := by omega
    have lbs : l+bl < 10 := by omega
    rw [Nat.mod_eq_of_lt ls,Nat.mod_eq_of_lt lbs] at el
    omega
  clear el ek ej ei
  rcases ilist with zero | nine | fourteen
  · exact ⟨by omega,Or.inl ⟨by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩⟩
  · exact ⟨by omega,Or.inl ⟨by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩⟩
  · exact ⟨by omega,Or.inr ⟨by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩⟩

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

theorem fork_bare_high_first_four_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkBareHighFollower s) (_hb0 : a 10 = 0 ∨ a 10 = 11)
    (_hg4 : a 7 = 4),
    ForkBareHighFourColumn s a (s 6).high ∧
    ForkBareHighFourFollower t (s 1).high (s 6).high := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hg4
  rcases hs with ⟨p,l,k,j,i,h,g,f,e⟩
  have etaBound := h.2.2.1
  have reset := balance_four_four_resets_suffix
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht0 (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+6) (by omega) (by omega))
    h.1 (by change (s 6).low ≤ 1; rw [h.2.1]; decide) h.2.2.2 g f e hb0 hg4
  rcases reset with ⟨hcases,hnew,gnew,fnew,enew,f9,e0,d0⟩
  have ah : a 6 = 9*(s 6).high := by
    rcases hcases with zero | nine
    · have input : a 6 = 0 := zero.1
      have high : (s 6).high = 0 := zero.2
      simp only [input,high,Nat.mul_zero]
    · have input : a 6 = 9 := nine.1
      have high : (s 6).high = 1 := nine.2.2
      simp only [input,high,Nat.mul_one]
  have el : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero] using he0 2 (by decide) (by decide)
  have ek : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he0 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he0 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = 9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,ah] using he0 5 (by decide) (by decide)
  obtain ⟨al,choices⟩ := bare_high_four_numbers
    (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high (t 5).high (s 6).high
    (ht0 3 (by decide) (by decide)).1 (ht0 4 (by decide) (by decide)).1
    (ht0 5 (by decide) (by decide)).1
    (ht0 2 (by decide) (by decide)).2.2.1
    (ht0 3 (by decide) (by decide)).2.2.1
    (ht0 4 (by decide) (by decide)).2.2.1
    (ht0 5 (by decide) (by decide)).2.2.1 etaBound
    ((ht0 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht0 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht0 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht0 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = 8 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,al]
      using he0 1 (by decide) (by decide)
  have bp := (ht0 1 (by decide) (by decide)).2.2.1
  have qp := (ht0 1 (by decide) (by decide)).2.2.2.1
  have balance := Direct196Overflow.AZeroNineBalance.bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 8 8
    (ht0 1 (by decide) (by decide)).1 bp
    (by have plo := p.2.1; omega) qp p.2.2.2 ep (by decide) (by decide)
  have pl := next_low (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide))
  have plExact : (t 1).low = (s 1).high := pl.trans balance.1
  have pd := next_delay (s 1) (t 1) (a 1) (ht0 1 (by decide) (by decide)) p.1
  have pg := (next_growth (s 1) (t 1) (a 1)
    (ht0 1 (by decide) (by decide))).trans p.1
  have pnext : (t 1).delay.toNat+(t 1).low = (t 1).high := by
    have hh := balance.2
    omega
  have ap : a 1 = 9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [balance.1] at hm
    have hpB := p.2.2.2
    omega
  have lg := (next_growth (s 2) (t 2) (a 2)
    (ht0 2 (by decide) (by decide))).trans l.1
  have ll : (t 2).low = 0 := by
    simpa only [al,l.2.1,Nat.add_zero,Nat.reduceDiv] using
      next_low (s 2) (t 2) (a 2) (ht0 2 (by decide) (by decide))
  have kg := (next_growth (s 3) (t 3) (a 3)
    (ht0 3 (by decide) (by decide))).trans k.1
  have selected : a 3 = 16 ∧ a 4 = 14 ∧ a 5 = 10-(s 6).high ∧
      (t 2).high = 0 ∧ (t 3).high = 1 ∧
      (t 4).high = 1-(s 6).high ∧ (t 5).high = (s 6).high := by
    rcases choices with good | bad
    · exact good
    · rcases bad with ⟨_eta,k17,_j16,_i14,bl1,bk1,bj1,_bi1⟩
      have kl : (t 3).low = 1 := by
        simpa only [k17,k.2.1,Nat.reduceAdd,Nat.reduceDiv] using
          next_low (s 3) (t 3) (a 3) (ht0 3 (by decide) (by decide))
      have lower := Direct196Overflow.AZeroUpperChainDelay.upper_chain_delay_lower
        (t 1) (t 2) (t 3) (t 4) (u 1) (u 2) (u 3) (u 4)
        (b 1) (b 2) (b 3) (b 4)
        (ht1 1 (by decide) (by decide)) (ht1 2 (by decide) (by decide))
        (ht1 3 (by decide) (by decide)) (ht1 4 (by decide) (by decide))
        (he1 1 (by decide) (by decide)) (he1 2 (by decide) (by decide))
        (he1 3 (by decide) (by decide))
        pg lg ll bl1 kg kl bk1 bj1
      omega
  rcases selected with ⟨ak,aj,ai,bl,bk,bj,bi⟩
  have kl : (t 3).low = 1 := by
    simpa only [ak,k.2.1,Nat.reduceAdd,Nat.reduceDiv] using
      next_low (s 3) (t 3) (a 3) (ht0 3 (by decide) (by decide))
  have jg := (next_growth (s 4) (t 4) (a 4)
    (ht0 4 (by decide) (by decide))).trans j.1
  have jl : (t 4).low = 1 := by
    simpa only [aj,j.2.1,Nat.reduceAdd,Nat.reduceDiv] using
      next_low (s 4) (t 4) (a 4) (ht0 4 (by decide) (by decide))
  have ig := (next_growth (s 5) (t 5) (a 5)
    (ht0 5 (by decide) (by decide))).trans i.1
  have il : (t 5).low = 1-(s 6).high := by
    have hn := next_low (s 5) (t 5) (a 5) (ht0 5 (by decide) (by decide))
    rw [i.2.1,Nat.add_zero] at hn
    have ec : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
    rcases ec with etaZero | etaOne <;> omega
  have hl : (t 6).low = (s 6).high := by
    have hn := next_low (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide))
    rw [h.2.1] at hn
    have ec : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
    rcases ec with etaZero | etaOne <;> omega
  exact ⟨⟨ap,al,ak,aj,ai,ah,hg4,f9,e0,d0⟩,
    ⟨⟨pg,plExact,bp,pnext⟩,⟨lg,ll,bl⟩,⟨kg,kl,bk⟩,
      ⟨jg,jl,bj⟩,⟨ig,il,bi⟩,
      ⟨hnew.1,hl,hnew.2.2.1,hnew.2.2.2⟩,gnew,fnew,enew⟩⟩

theorem balance_four_six_two_columns_high_trap
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hgrow : (s 6).overflow = 1) (hlow : (s 6).low ≤ 1)
    (hbalance : (s 6).delay.toNat+(s 6).low = 4+(s 6).high)
    (g : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0)
    (f : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (e : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)
    (hb0 : a 10 = 0 ∨ a 10 = 11) (hb1 : b 10 = 0 ∨ b 10 = 11)
    (hg6 : a 7 = 6) : HighTrapped (u 6) (u 7) := by
  have z := balance_four_six_next_cases
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht0 (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+6) (by omega) (by omega))
    hgrow hlow hbalance g f e hb0 hg6
  rcases z with ⟨hg,gg,ff,ee,hcases⟩
  rcases hcases with ⟨_eta,_input,hl,hd⟩ | ⟨_eta,_input,hsmall⟩
  · exact delay_two_column_forces_high_trap
      (fun r => t (r+6)) (fun r => u (r+6)) (fun r => b (r+6))
      (by intro r hr; exact ht1 (r+6) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.reduceAdd]
          using he1 (r+6) (by omega) (by omega))
      ⟨hg,hl,hd⟩ gg ff ee hb1
  · exact (small_delay_binary_tail_impossible
      (fun r => t (r+6)) (fun r => u (r+6)) (fun r => b (r+6))
      (by intro r hr; exact ht1 (r+6) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.reduceAdd]
          using he1 (r+6) (by omega) (by omega))
      hg hsmall gg ff ee hb1).elim

private theorem six_enters_high_trap
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hs : ForkBareHighFollower s)
    (hb0 : a 10 = 0 ∨ a 10 = 11) (hb1 : b 10 = 0 ∨ b 10 = 11)
    (hg6 : a 7 = 6) : HighTrapped (u 6) (u 7) := by
  rcases hs with ⟨_p,_l,_k,_j,_i,h,g,f,e⟩
  exact balance_four_six_two_columns_high_trap s t u a b ht0 he0 ht1 he1
    h.1 (by have z := h.2.1; omega) h.2.2.2 g f e hb0 hb1 hg6

theorem fork_bare_high_two_columns_cover :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkBareHighFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    HighTrapped (u 6) (u 7) ∨ ForkBareHighContinuation s t a := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hb1
  have hs0 := hs
  rcases hs with ⟨_p,_l,_k,_j,_i,_h,g,f,e⟩
  have tails := tail_cases
    (fun r => s (r+7)) (fun r => t (r+7)) (fun r => a (r+7))
    (by intro r hr; exact ht0 (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+7) (by omega) (by omega))
    g f e hb0
  rcases tails with four | six | nine
  · exact Or.inr (Or.inl
      (fork_bare_high_first_four_two_columns s t u a b
        ht0 he0 ht1 he1 hs0 hb0 four.1))
  · exact Or.inl (six_enters_high_trap s t u a b
      ht0 he0 ht1 he1 hs0 hb0 hb1 six.1)
  · exact Or.inr (Or.inr
      (fork_bare_high_first_nine_two_columns s t u a b
        ht0 he0 ht1 he1 hs0 hb0 nine.1))

theorem physical_fork_bare_high_two_columns_cover :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidthHG : W 6 ≤ W 7)
    (_hs : ForkBareHighFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    ForkBareHighContinuation
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1)) (fun r => q r j) := by
  intro W q j ha hcols hfit hwidthHG hs hb0 hb1
  have z := fork_bare_high_two_columns_cover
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
  have mapHG : ∀ i, i < W 6 → nextColumns (q 6) (W 6) i = q 7 i := by
    intro i hi
    exact (hcols 6 (by decide) i
      (by change i < W 7; exact Nat.lt_of_lt_of_le hi hwidthHG)).symm
  rcases z with trappedHG | kept
  · exact ((Direct196Overflow.AZeroFullHighTrap.physical_successor_avoids_high_trap_full
      (q 6) (q 7) (W 6) (W 7) (j+2)
      (ha 6 (by decide)) (ha 7 (by decide)) hwidthHG mapHG) trappedHG).elim
  · exact kept

#print axioms Direct196Overflow.AZeroForkBareHighCover.fork_bare_high_first_four_two_columns
#print axioms Direct196Overflow.AZeroForkBareHighCover.fork_bare_high_two_columns_cover
#print axioms Direct196Overflow.AZeroForkBareHighCover.physical_fork_bare_high_two_columns_cover

#print axioms Direct196Overflow.AZeroForkBareHighCover.balance_four_six_two_columns_high_trap
end Direct196Overflow.AZeroForkBareHighCover
