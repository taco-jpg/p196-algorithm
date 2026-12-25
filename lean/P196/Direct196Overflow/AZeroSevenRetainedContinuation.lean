import P196.Direct196Overflow.AZeroHighIResetSevenContinuation
import P196.Direct196Overflow.AZeroLowGThirdNine

/-!
Two original columns of SevenRetained exclude its G4 arm. The surviving
G0 arm keeps the SAME P..E successor tuple; its following binary tail
has three explicit alternatives, without an assertion of occurrence.
-/
namespace Direct196Overflow.AZeroSevenRetainedContinuation
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroHighIResetSevenContinuation
set_option autoImplicit false
set_option Elab.async false

/-- The exact successor of the retained G0 column. -/
def ZeroRetained (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
  (s 1).delay.toNat+(s 1).low = 6+(s 1).high ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high = 1 ∧
    (s 6).delay.toNat = 0) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 0 ∧ (s 8).high ≤ 1 ∧
    (s 8).delay.toNat = (s 8).high) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

/-- The following original column retains these three H/G/F/E/D alternatives. -/
def ZeroTailInputs (a : Nat → Nat) : Prop :=
  (a 6 = 9 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧ a 10 = 0) ∨
  (a 6 = 11 ∧ a 7 = 2 ∧ a 8 = 5 ∧ a 9 = 5 ∧ a 10 = 11) ∨
  (a 6 = 16 ∧ a 7 = 7 ∧ a 8 = 14 ∧ a 9 = 5 ∧ a 10 = 11)

private def FourAfter (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
  (s 1).delay.toNat+(s 1).low = 6+(s 1).high ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high ≤ 1 ∧
    (s 6).delay.toNat+1 = 4+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧ (s 8).high = 1 ∧
    (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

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
  simpa [nextState,hg] using hx

private theorem high_bit (s t : State) (q : Nat) (ht : Transition s q t) :
    s.high ≤ 1 := by
  have a := ht.1
  have b := ht.2.2.1
  have hq := ht.2.2.2.1
  omega

private theorem zero_zero_linear (q b z : Nat)
    (_hq : (q+b)/10 = 0) (he : q%10+(q+b)%10 = z) :
    2*q+b = z := by
  have hq : q < 10 := by omega
  have hqb : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt hqb] at he
  omega

private theorem one_one_linear (q b z : Nat)
    (_a : q ≤ 18) (_b : b ≤ 1) (_hq : (q+b)/10 = 1)
    (_he : (q+1)%10+(q+b)%10 = z) : 2*q+1+b = z+20 := by
  have qd : (q+1)/10 = 1 := by omega
  have m1 := Nat.mod_add_div (q+1) 10
  have m2 := Nat.mod_add_div (q+b) 10
  rw [qd] at m1
  rw [_hq] at m2
  omega

private theorem high_one_zero_delay (q b z : Nat)
    (_a : q ≤ 18) (_b : b ≤ 1) (_hq : (q+b)/10 = 1)
    (_he : (q+1)%10 = z) : q = z+9 := by
  have qd : (q+1)/10 = 1 := by omega
  have m := Nat.mod_add_div (q+1) 10
  rw [qd] at m
  omega

private theorem one_zero_binary (e b d : Nat)
    (_b : b ≤ 1) (_hq : (e+b)/10 = 0)
    (he : (e+1)%10+(e+b)%10 = d) (hd : d = 0 ∨ d = 11) :
    e = 5 ∧ b = 0 ∧ d = 11 := by
  have en9 : e ≠ 9 := by
    intro e9
    have b0 : b = 0 := by omega
    simp only [e9,b0,Nat.reduceAdd,(show (10 : Nat) % 10 = 0 by decide),(show (9 : Nat) % 10 = 9 by decide)] at he
    rcases hd with d0 | d11 <;> omega
  have el1 : e+1 < 10 := by omega
  have elb : e+b < 10 := by omega
  rw [Nat.mod_eq_of_lt el1,Nat.mod_eq_of_lt elb] at he
  rcases hd with d0 | d11 <;> omega

private theorem retained_upper_numbers
    (l k j i bl bk bj bi rho : Nat)
    (al : l ≤ 18) (aj : j ≤ 18) (ai : i ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1) (bib : bi ≤ 1)
    (_rho : rho ≤ 1)
    (ql : (l+bl)/10 = 1) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = 1) (qi : (i+bi)/10 = 1)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = 9+4*rho) :
    l = 13 ∧ k = 8 ∧ j = 16+rho ∧ i = 14+2*rho ∧
      bl = 1 ∧ bk = rho ∧ bj = 1 ∧ bi = 0 := by
  have il := one_one_linear i bi (9+4*rho) ai bib qi ei
  have jl := one_one_linear j bj i aj bjb qj ej
  have kl := zero_zero_linear k bk j qk ek
  have ll := one_one_linear l bl k al blb ql el
  have rc : rho = 0 ∨ rho = 1 := by omega
  clear el ek ej ei ql qk qj qi
  rcases rc with r0 | r1 <;> omega

private theorem four_upper_seventeen
    (l k j i bl bk bj bi eta : Nat)
    (al : l ≤ 18) (_ak : k ≤ 18) (aj : j ≤ 18)
    (blb : bl ≤ 1) (bkb : bk ≤ 1) (bjb : bj ≤ 1) (bib : bi ≤ 1)
    (_eta : eta ≤ 1)
    (ql : (l+bl)/10 = 1) (qk : (k+bk)/10 = 1)
    (qj : (j+bj)/10 = 1) (_qi : (i+bi)/10 = 0)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = 5+9*eta) : l = 17 := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have in9 : i ≠ 9 := by
    intro i9
    have b0 : bi = 0 := by omega
    simp only [i9,b0,Nat.reduceAdd,(show (10 : Nat) % 10 = 0 by decide),(show (9 : Nat) % 10 = 9 by decide)] at ei
    rcases ec with e0 | e1 <;> omega
  have il1 : i+1 < 10 := by omega
  have ilb : i+bi < 10 := by omega
  rw [Nat.mod_eq_of_lt il1,Nat.mod_eq_of_lt ilb] at ei
  have iv : i = 2+4*eta ∧ bi = eta := by
    rcases ec with e0 | e1 <;> omega
  have jl := one_one_linear j bj i aj bjb qj ej
  have jv : j = 10+2*eta ∧ bj = 1 := by
    rcases ec with e0 | e1 <;> omega
  have kn9 : k ≠ 9 := by
    intro k9
    have b1 : bk = 1 := by omega
    simp only [k9,b1,Nat.reduceAdd,(show (9 : Nat) % 10 = 9 by decide),(show (10 : Nat) % 10 = 0 by decide)] at ek
    omega
  have kd : k/10 = 1 := by omega
  have km1 := Nat.mod_add_div k 10
  have km2 := Nat.mod_add_div (k+bk) 10
  rw [kd] at km1
  rw [qk] at km2
  have kv : k = 15+eta ∧ bk = 0 := by
    rcases ec with e0 | e1 <;> omega
  have ll := one_one_linear l bl k al blb ql el
  omega


private theorem next_nongrowth (s t : State) (q l h : Nat)
    (ht : Transition s q t) (hg : s.overflow = 0)
    (hl : (q+s.low)/10 = l) (hh : t.high = h) :
    t.overflow = 0 ∧ t.low = l ∧ t.high = h :=
  ⟨(next_growth s t q ht).trans hg,(next_low s t q ht).trans hl,hh⟩

private theorem next_growing (s t : State) (q l h d : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1)
    (hl : (q+s.low)/10 = l) (hh : t.high = h)
    (hd : (q+t.high)%10 = d) :
    t.overflow = 1 ∧ t.low = l ∧ t.high = h ∧ t.delay.toNat = d :=
  ⟨(next_growth s t q ht).trans hg,(next_low s t q ht).trans hl,
    hh,(next_delay s t q ht hg).trans hd⟩

private theorem retained_successor_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (h : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (f : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).delay.toNat = 4+(s 8).high)
    (vj : a 4 = 16+(s 8).high) (vi : a 5 = 14+2*(s 8).high)
    (vh : a 6 = 9+4*(s 8).high)
    (vg : a 7 = 4*(s 8).high ∧ (t 7).high = (s 8).high)
    (vf : a 8 = 9*(s 8).high)
    (pnext : (t 1).overflow = 1 ∧ (t 1).low ≤ 1 ∧ (t 1).high ≤ 1 ∧
      (t 1).delay.toNat+(t 1).low = 6+(t 1).high)
    (lnext : (t 2).overflow = 0 ∧ (t 2).low = 1 ∧ (t 2).high = 1)
    (knext : (t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = (s 8).high)
    (jnext : (t 4).overflow = 0 ∧ (t 4).low = 1 ∧ (t 4).high = 1)
    (inext : (t 5).overflow = 0 ∧ (t 5).low = 1 ∧ (t 5).high = 0)
    (gnext : (t 7).overflow = 0 ∧ (t 7).low = 0 ∧ (t 7).high = (s 8).high)
    (enext : (t 9).overflow = 0 ∧ (t 9).low = 0 ∧ (t 9).high = 0)
    (fc : (s 8).high = 0 ∨ (s 8).high = 1) :
    ((a 4 = 16 ∧ a 5 = 14 ∧ a 6 = 9 ∧ a 7 = 0 ∧ a 8 = 0 ∧
        ZeroRetained t) ∨
     (a 4 = 17 ∧ a 5 = 16 ∧ a 6 = 13 ∧ a 7 = 4 ∧ a 8 = 9 ∧
        FourAfter t)) := by
  rcases fc with f0 | f1

  · have vj0 : a 4 = 16 := by omega
    have vi0 : a 5 = 14 := by omega
    have vh0 : a 6 = 9 := by omega
    have vg0 : a 7 = 0 := by omega
    have vf0 : a 8 = 0 := by omega
    have bh : (t 6).high = 1 := by
      have hb' := (ht 6 (by decide) (by decide)).2.2.1
      have hq := (ht 6 (by decide) (by decide)).2.2.2.1.trans h.2.2.1
      rw [vh0] at hq
      omega
    have hnext := next_growing (s 6) (t 6) (a 6) 1 1 0
      (ht 6 (by decide) (by decide)) h.1
      (by simp only [vh0,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) bh
      (by simp only [vh0,bh,Nat.reduceAdd,(show (10 : Nat) % 10 = 0 by decide)])
    have fnl : (t 8).low = 0 := by
      simpa only [vf0,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide))
    have fnb := (ht 8 (by decide) (by decide)).2.2.1
    have fnd : (t 8).delay.toNat = (t 8).high := by
      have hx := next_delay (s 8) (t 8) (a 8)
        (ht 8 (by decide) (by decide)) f.1
      have hr : (t 8).high < 10 := by omega
      simpa only [vf0,Nat.zero_add,Nat.mod_eq_of_lt hr] using hx
    refine Or.inl ⟨vj0,vi0,vh0,vg0,vf0,?_⟩
    exact ⟨pnext.1,pnext.2.1,pnext.2.2.1,pnext.2.2.2,
      lnext,by simpa only [f0] using knext,jnext,inext,hnext,
      by simpa only [f0] using gnext,
      ⟨(next_growth (s 8) (t 8) (a 8)
        (ht 8 (by decide) (by decide))).trans f.1,fnl,fnb,fnd⟩,enext⟩
  · have vj1 : a 4 = 17 := by omega
    have vi1 : a 5 = 16 := by omega
    have vh1 : a 6 = 13 := by omega
    have vg1 : a 7 = 4 := by omega
    have vf1 : a 8 = 9 := by omega
    have hnb := (ht 6 (by decide) (by decide)).2.2.1
    have hnl : (t 6).low = 1 := by
      simpa only [vh1,h.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
    have hnd := next_delay (s 6) (t 6) (a 6)
      (ht 6 (by decide) (by decide)) h.1
    rw [vh1] at hnd
    have hq : (13+(t 6).high)/10 = 1 := by omega
    have hm := Nat.mod_add_div (13+(t 6).high) 10
    rw [hq] at hm
    have hn : (t 6).delay.toNat+1 = 4+(t 6).high := by omega
    have bf1 : (t 8).high = 1 := by
      have fb' := (ht 8 (by decide) (by decide)).2.2.1
      have fq := (ht 8 (by decide) (by decide)).2.2.2.1
      rw [vf1,f1] at fq
      omega
    have fnext := next_growing (s 8) (t 8) (a 8) 1 1 0
      (ht 8 (by decide) (by decide)) f.1
      (by simp only [vf1,f.2.1,Nat.reduceAdd,Nat.reduceDiv]) bf1
      (by simp only [vf1,bf1,Nat.reduceAdd,(show (10 : Nat) % 10 = 0 by decide)])
    refine Or.inr ⟨vj1,vi1,vh1,vg1,vf1,?_⟩
    exact ⟨pnext.1,pnext.2.1,pnext.2.2.1,pnext.2.2.2,
      lnext,by simpa only [f1] using knext,jnext,inext,
      ⟨(next_growth (s 6) (t 6) (a 6)
        (ht 6 (by decide) (by decide))).trans h.1,hnl,hnb,hn⟩,
      by simpa only [f1] using gnext,fnext,enext⟩

private theorem retained_first_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : SevenRetained s) (hb : a 10 = 0 ∨ a 10 = 11) :
    a 1 = 6+9*(s 1).high ∧ a 2 = 13 ∧ a 3 = 8 ∧ a 9 = 5 ∧ a 10 = 11 ∧
    ((a 4 = 16 ∧ a 5 = 14 ∧ a 6 = 9 ∧ a 7 = 0 ∧ a 8 = 0 ∧
        ZeroRetained t) ∨
     (a 4 = 17 ∧ a 5 = 16 ∧ a 6 = 13 ∧ a 7 = 4 ∧ a 8 = 9 ∧
        FourAfter t)) := by
  rcases hp with ⟨pg,pl,ph,pb,l,k,j,i,h,g,f,e⟩
  have ee : (a 9+1)%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1] using he 9 (by decide) (by decide)
  obtain ⟨ve,be,vd⟩ := one_zero_binary (a 9) (t 9).high (a 10)
    (ht 9 (by decide) (by decide)).2.2.1
    ((ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2) ee hb
  have fb : (s 8).high ≤ 1 := high_bit (s 8) (t 8) (a 8)
    (ht 8 (by decide) (by decide))
  have fbal : (s 8).delay.toNat+(s 8).low = 5+(s 8).high := by
    rw [f.2.1,f.2.2]
    omega
  have ef : (a 8+(s 8).low)%10+(s 8).delay.toNat = 5 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,ve]
      using he 8 (by decide) (by decide)
  have fn := bounded_output_balance
    (a 8) (t 8).high (s 8).low (s 8).high (s 8).delay.toNat 5 5
    (ht 8 (by decide) (by decide)).1
    (ht 8 (by decide) (by decide)).2.2.1
    (by simpa only [f.2.1] using Nat.le_refl 1)
    (ht 8 (by decide) (by decide)).2.2.2.1
    fbal ef (by decide) (by decide)
  have fm := Nat.mod_add_div (a 8+(s 8).low) 10
  rw [fn.1] at fm
  have vf : a 8 = 9*(s 8).high := by omega
  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide) (by decide)
  have gl := zero_zero_linear (a 7) (t 7).high (a 8)
    ((ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2) eg
  have gb := (ht 7 (by decide) (by decide)).2.2.1
  have fc : (s 8).high = 0 ∨ (s 8).high = 1 := by omega
  have vg : a 7 = 4*(s 8).high ∧ (t 7).high = (s 8).high := by
    rcases fc with f0 | f1 <;> omega
  have eh : (a 6+1)%10 = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,Nat.add_zero]
      using he 6 (by decide) (by decide)
  have hv := high_one_zero_delay (a 6) (t 6).high (a 7)
    (ht 6 (by decide) (by decide)).1
    (ht 6 (by decide) (by decide)).2.2.1
    ((ht 6 (by decide) (by decide)).2.2.2.1.trans h.2.2.1) eh
  have vh : a 6 = 9+4*(s 8).high := by omega

  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
  have ei : (a 5+1)%10+(a 5+(t 5).high)%10 = 9+4*(s 8).high := by
    simpa only [emit,i.1,if_true,i.2.1,vh] using he 5 (by decide) (by decide)
  obtain ⟨vl,vk,vj,vi,bl,bk,bj,bi⟩ :=
    retained_upper_numbers (a 2) (a 3) (a 4) (a 5)
      (t 2).high (t 3).high (t 4).high (t 5).high (s 8).high
      (ht 2 (by decide) (by decide)).1 (ht 4 (by decide) (by decide)).1
      (ht 5 (by decide) (by decide)).1
      (ht 2 (by decide) (by decide)).2.2.1
      (ht 3 (by decide) (by decide)).2.2.1
      (ht 4 (by decide) (by decide)).2.2.1
      (ht 5 (by decide) (by decide)).2.2.1 fb
      ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
      ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
      ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
      ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
      el ek ej ei
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = 13 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false,vl]
      using he 1 (by decide) (by decide)
  have pn := bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 7 13
    (ht 1 (by decide) (by decide)).1
    (ht 1 (by decide) (by decide)).2.2.1 pl
    (ht 1 (by decide) (by decide)).2.2.2.1 pb ep (by decide) (by decide)
  have pm := Nat.mod_add_div (a 1+(s 1).low) 10
  rw [pn.1] at pm
  have vp : a 1 = 6+9*(s 1).high := by omega
  have pnl := next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
  have pnd := next_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) pg
  have pnext : (t 1).overflow = 1 ∧ (t 1).low ≤ 1 ∧ (t 1).high ≤ 1 ∧
      (t 1).delay.toNat+(t 1).low = 6+(t 1).high := by
    refine ⟨(next_growth (s 1) (t 1) (a 1)
      (ht 1 (by decide) (by decide))).trans pg,?_,
      (ht 1 (by decide) (by decide)).2.2.1,?_⟩
    · rw [pnl,pn.1]
      exact ph
    · have hx := pn.2
      omega
  have lnext := next_nongrowth (s 2) (t 2) (a 2) 1 1
    (ht 2 (by decide) (by decide)) l.1
    (by simp only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) bl
  have knext := next_nongrowth (s 3) (t 3) (a 3) 0 (s 8).high
    (ht 3 (by decide) (by decide)) k.1
    (by simp only [vk,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) bk
  have jnext := next_nongrowth (s 4) (t 4) (a 4) 1 1
    (ht 4 (by decide) (by decide)) j.1
    (by rw [j.2.1,vj]; omega) bj
  have inext := next_nongrowth (s 5) (t 5) (a 5) 1 0
    (ht 5 (by decide) (by decide)) i.1
    (by rw [i.2.1,vi]; omega) bi
  have gnext := next_nongrowth (s 7) (t 7) (a 7) 0 (s 8).high
    (ht 7 (by decide) (by decide)) g.1
    (by rw [g.2.1,vg.1]; omega) vg.2
  have enext := next_nongrowth (s 9) (t 9) (a 9) 0 0
    (ht 9 (by decide) (by decide)) e.1
    (by simp only [ve,e.2.1,Nat.reduceAdd,Nat.reduceDiv]) be
  refine ⟨vp,vl,vk,ve,vd,?_⟩
  exact retained_successor_cases s t a ht h f vj vi vh vg vf
    pnext lnext knext jnext inext gnext enext fc


private theorem four_after_binary_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : FourAfter s) (hb : a 10 = 0 ∨ a 10 = 11) : False := by
  rcases hp with ⟨pg,_pl,ph,pb,l,k,j,i,h,g,f,e⟩
  have eh : (a 6+1)%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1]
      using he 6 (by decide) (by decide)
  have hm := Nat.mod_lt (a 6+1) (by decide : 0 < 10)
  have hcap : a 7 ≤ 13 := by
    have hh := h.2.2.1
    have hd := h.2.2.2
    omega
  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide) (by decide)
  have ef : (a 8+1)%10 = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,f.2.2.2,Nat.add_zero]
      using he 8 (by decide) (by decide)
  have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using he 9 (by decide) (by decide)
  obtain ⟨gc,_f9,_e0,_bg,_bf,_be⟩ :=
    bounded_zero_one_tail (a 7) (a 8) (a 9) (a 10)
      (t 7).high (t 8).high (t 9).high
      (ht 8 (by decide) (by decide)).1
      (ht 7 (by decide) (by decide)).2.2.1
      (ht 8 (by decide) (by decide)).2.2.1
      (ht 9 (by decide) (by decide)).2.2.1 (by omega)
      ((ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2)
      ((ht 8 (by decide) (by decide)).2.2.2.1.trans f.2.2.1)
      ((ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2)
      eg ef ee hb
  have g9 : a 7 = 9 := by rcases gc with g9 | g14 <;> omega
  have hbal : (s 6).delay.toNat+(s 6).low = 4+(s 6).high := by
    simpa only [h.2.1] using h.2.2.2
  have hn := growth_nine_complements_balance (s 6) (t 6) (a 6) 4
    (ht 6 (by decide) (by decide))
    (by simpa only [g9] using he 6 (by decide) (by decide))
    h.1 (by simpa only [h.2.1] using Nat.le_refl 1)
    (by decide) (by decide) hbal
  have vh : a 6 = 5+9*(s 6).high := by omega
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
  have ei : (a 5+1)%10+(a 5+(t 5).high)%10 = 5+9*(s 6).high := by
    simpa only [emit,i.1,if_true,i.2.1,vh] using he 5 (by decide) (by decide)
  have l17 := four_upper_seventeen (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high (t 5).high (s 6).high
    (ht 2 (by decide) (by decide)).1
    (ht 3 (by decide) (by decide)).1
    (ht 4 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1 h.2.2.1
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false]
      using he 1 (by decide) (by decide)
  have pm := Nat.mod_lt (a 1+(s 1).low) (by decide : 0 < 10)
  omega

private theorem zero_retained_tail
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ZeroRetained s) (hb : a 10 = 0 ∨ a 10 = 11) :
    ZeroTailInputs a := by
  rcases hp with ⟨_pg,_pl,_ph,_pb,_l,_k,_j,_i,h,g,f,e⟩
  have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using he 9 (by decide) (by decide)
  have el := zero_zero_linear (a 9) (t 9).high (a 10)
    ((ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2) ee
  have eb := (ht 9 (by decide) (by decide)).2.2.1
  have ec : (a 9 = 0 ∧ a 10 = 0) ∨ (a 9 = 5 ∧ a 10 = 11) := by
    rcases hb with d0 | d11
    · exact Or.inl ⟨by omega,d0⟩
    · exact Or.inr ⟨by omega,d11⟩
  have ey : a 9 ≤ 9 := by rcases ec with e0 | e5 <;> omega
  have fbal : (s 8).delay.toNat+(s 8).low = 0+(s 8).high := by
    simp only [f.2.1,f.2.2.2,Nat.add_zero,Nat.zero_add]
  have ef : (a 8+(s 8).low)%10+(s 8).delay.toNat = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false]
      using he 8 (by decide) (by decide)
  have fn := bounded_output_balance
    (a 8) (t 8).high (s 8).low (s 8).high (s 8).delay.toNat 0 (a 9)
    (ht 8 (by decide) (by decide)).1
    (ht 8 (by decide) (by decide)).2.2.1
    (by simpa only [f.2.1] using Nat.zero_le 1)
    (ht 8 (by decide) (by decide)).2.2.2.1 fbal ef (Nat.zero_le _) ey
  have fm := Nat.mod_add_div (a 8+(s 8).low) 10
  rw [fn.1] at fm
  have fv : a 8 = a 9+9*(s 8).high := by omega
  have fc : (s 8).high = 0 ∨ (s 8).high = 1 := by
    have hbit := f.2.2.1
    omega
  have fs : (a 8 = 0 ∧ a 9 = 0 ∧ a 10 = 0) ∨
      (a 8 = 5 ∧ a 9 = 5 ∧ a 10 = 11) ∨
      (a 8 = 14 ∧ a 9 = 5 ∧ a 10 = 11) := by
    rcases ec with ⟨e0,d0⟩ | ⟨e5,d11⟩
    · rcases fc with f0 | f1
      · exact Or.inl ⟨by omega,e0,d0⟩
      · have f9 : a 8 = 9 := by omega
        have fq := fn.1
        simp only [f9,f.2.1,Nat.add_zero,Nat.reduceDiv] at fq
        omega
    · rcases fc with f0 | f1
      · exact Or.inr (Or.inl ⟨by omega,e5,d11⟩)
      · exact Or.inr (Or.inr ⟨by omega,e5,d11⟩)

  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide) (by decide)
  have gl := zero_zero_linear (a 7) (t 7).high (a 8)
    ((ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2) eg
  have gb := (ht 7 (by decide) (by decide)).2.2.1
  have eh : (a 6+1)%10 = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,Nat.add_zero]
      using he 6 (by decide) (by decide)
  have hv := high_one_zero_delay (a 6) (t 6).high (a 7)
    (ht 6 (by decide) (by decide)).1
    (ht 6 (by decide) (by decide)).2.2.1
    ((ht 6 (by decide) (by decide)).2.2.2.1.trans h.2.2.1) eh
  rcases fs with ⟨f0,e0,d0⟩ | ⟨f5,e5,d11⟩ | ⟨f14,e5,d11⟩
  · exact Or.inl ⟨by omega,by omega,f0,e0,d0⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,f5,e5,d11⟩)
  · exact Or.inr (Or.inr ⟨by omega,by omega,f14,e5,d11⟩)

/-- Two shared original columns remove the G4 arm and retain the exact G0 successor. -/
theorem seven_retained_two_columns :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_hp : SevenRetained s)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11),
    a 1 = 6+9*(s 1).high ∧ a 2 = 13 ∧ a 3 = 8 ∧ a 4 = 16 ∧
    a 5 = 14 ∧ a 6 = 9 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 5 ∧
    a 10 = 11 ∧ ZeroRetained t ∧ ZeroTailInputs b := by
  intro s t u a b ht he htn hen hp hb hbn
  obtain ⟨vp,vl,vk,ve,vd,arms⟩ := retained_first_cases s t a ht he hp hb
  rcases arms with ⟨vj,vi,vh,vg,vf,ports⟩ | ⟨_vj,_vi,_vh,_vg,_vf,bad⟩
  · exact ⟨vp,vl,vk,vj,vi,vh,vg,vf,ve,vd,ports,
      zero_retained_tail t u b htn hen ports hbn⟩
  · exact (four_after_binary_impossible t u b htn hen bad hbn).elim

/-- The two original columns use one admissible row per history time and all ten full maps. -/
theorem physical_seven_retained_two_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hp : SevenRetained (fun r => actualState (W r) (q r) j))
    (_hb : ∀ k, k < 2 → q 10 (j+k) = 0 ∨ q 10 (j+k) = 11),
    q 1 j = 6+9*(actualState (W 1) (q 1) j).high ∧
    q 2 j = 13 ∧ q 3 j = 8 ∧ q 4 j = 16 ∧ q 5 j = 14 ∧
    q 6 j = 9 ∧ q 7 j = 0 ∧ q 8 j = 0 ∧ q 9 j = 5 ∧ q 10 j = 11 ∧
    ZeroRetained (fun r => actualState (W r) (q r) (j+1)) ∧
    ZeroTailInputs (fun r => q r (j+1)) := by
  intro W q j ha hcols hfit hp hb
  have fits : ∀ k, k < 2 → ∀ r, 1 ≤ r → r < 11 → j+k < W r := by
    intro k hk r hr hrl
    have hx := hfit r hr hrl
    omega
  have th : ∀ k, k < 2 → ∀ r, 1 ≤ r → r < 10 →
      Transition (actualState (W r) (q r) (j+k)) (q r (j+k))
        (actualState (W r) (q r) (j+(k+1))) := by
    intro k hk r hr hrl
    simpa only [Nat.add_assoc] using
      actual_transition_full (W r) (q r) (ha r (by omega)) (j+k)
        (fits k hk r hr (by omega))
  have eh : ∀ k, k < 2 → ∀ r, 1 ≤ r → r < 10 →
      emit (actualState (W r) (q r) (j+k)) (q r (j+k))
        (actualState (W r) (q r) (j+(k+1))).high = q (r+1) (j+k) := by
    intro k hk r hr hrl
    have hx := (actual_emit_full (W r) (q r) (ha r (by omega)) (j+k)
      (fits k hk r hr (by omega))).trans
        (hcols r hrl (j+k) (fits k hk (r+1) (by omega) (by omega))).symm
    simpa only [Nat.add_assoc] using hx
  simpa only [Nat.add_zero,Nat.reduceAdd] using
    seven_retained_two_columns
      (fun r => actualState (W r) (q r) (j+0))
      (fun r => actualState (W r) (q r) (j+1))
      (fun r => actualState (W r) (q r) (j+2))
      (fun r => q r (j+0)) (fun r => q r (j+1))
      (th 0 (by decide)) (eh 0 (by decide))
      (th 1 (by decide)) (eh 1 (by decide))
      hp (hb 0 (by decide)) (hb 1 (by decide))

#print axioms seven_retained_two_columns
#print axioms physical_seven_retained_two_columns
end Direct196Overflow.AZeroSevenRetainedContinuation
